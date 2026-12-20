"""Deterministic independent exact oracle for the Euclidean floor-sum proof."""
from math import gcd
from random import Random
import json

report = dict(signed_floor_cases=0, signed_window_cases=0, literal_floor_terms=0,
              literal_window_terms=0, inverse_interval_cases=0, bigint_controls=0)


def euclid(n, m, a, b):
    """Mirror the positive-modulus recurrence; track actual modulus shrink."""
    assert n >= 0 and m > 0
    value = 0
    moduli = []
    while True:
        moduli.append(m)
        qa, a = divmod(a, m)
        qb, b = divmod(b, m)
        value += qa * (n * (n - 1) // 2) + qb * n
        if not a:
            break
        n, b = divmod(a * n + b, m)
        m, a = a, m
    assert all(a > b for a, b in zip(moduli, moduli[1:]))
    assert all(2 * b < a for a, b in zip(moduli, moduli[2:]))
    return value, len(moduli)


def clipped(n, m, start, a, b, lo, hi):
    assert 0 <= lo <= hi <= m
    offset = a * start + b
    return (euclid(n, m, a, offset + m - lo)[0] -
            euclid(n, m, a, offset + m - hi)[0])


def literal_floor(n, m, a, b):
    report["literal_floor_terms"] += n
    return sum((a * i + b) // m for i in range(n))


def literal_window(n, m, start, a, b, lo, hi):
    report["literal_window_terms"] += n
    return sum(lo <= (a * i + b) % m < hi for i in range(start, start + n))


def check_floor(n, m, a, b):
    assert euclid(n, m, a, b)[0] == literal_floor(n, m, a, b)
    report["signed_floor_cases"] += 1


def check_window(n, m, start, a, b, lo, hi):
    assert clipped(n, m, start, a, b, lo, hi) == literal_window(n, m, start, a, b, lo, hi)
    report["signed_window_cases"] += 1


for n in range(15):
    for m in range(1, 18):
        for a in range(-20, 21):
            for b in range(-10, 11):
                check_floor(n, m, a, b)

for m in range(1, 12):
    for a in range(-m, m + 1):
        for b in range(-m, m + 1):
            for start in (-m - 3, 0, m + 2):
                for n in (0, 1, m - 1, m + 2):
                    for lo, hi in ((0, m), (0, m // 2), (m // 2, m), (m // 3, 2 * m // 3)):
                        check_window(n, m, start, a, b, lo, hi)

rng = Random(99293)
for _ in range(512):
    m = rng.getrandbits(rng.randrange(1, 320)) + 1
    a = rng.getrandbits(550) * rng.choice((-1, 1))
    b = rng.getrandbits(575) * rng.choice((-1, 1))
    start = rng.getrandbits(620) * rng.choice((-1, 1))
    n = rng.randrange(70)
    lo, hi = sorted((rng.randrange(m + 1), rng.randrange(m + 1)))
    check_floor(n, m, a, b)
    check_window(n, m, start, a, b, lo, hi)

# Consecutive Fibonacci numbers give a large controlled Euclidean descent,
# and residues permute a complete period by elementary coprimality.
a, m = 0, 1
for _ in range(6300):
    a, m = m, a + m
assert gcd(a, m) == 1
val, depth = euclid(m, m, a, 0)
assert val == (m - 1) * (a - 1) // 2
report["largest_modulus_bits"] = m.bit_length()
report["fibonacci_euclid_steps"] = depth
report["bigint_controls"] += 1

# A separate interval oracle splits whole periods. For nonunit gcd, each
# complete orbit hits exactly the residues congruent to b modulo that gcd.
for g in (1, (1 << 4751) + 19):
    u = m * g
    aa = -a * g
    bb = -((1 << 6101) + 693)
    gg = gcd(aa, u)
    assert gg == g
    period = u // g
    s = (1 << 8905) + 92
    lo, hi = u // 17, (13 * u) // 17
    full, tail = (1 << 4551) + 11, 851
    orbit = (hi - 1 - bb % g) // g - (lo - 1 - bb % g) // g
    expect = full * orbit + literal_window(tail, u, -s, aa, bb, lo, hi)
    assert clipped(full * period + tail, u, -s, aa, bb, lo, hi) == expect
    report["largest_modulus_bits"] = max(report["largest_modulus_bits"], u.bit_length())
    report["bigint_controls"] += 1

# Independent inversion by additive lengths rather than floor quotient.
for m in range(1, 100):
    for v in range(m):
        direct = sum((7*i + 11) % m == v for i in range(-26, 63))
        assert clipped(89, m, -26, 7, 11, v, v+1) == direct
        report["inverse_interval_cases"] += 1

print(json.dumps(report, sort_keys=True, indent=2))
