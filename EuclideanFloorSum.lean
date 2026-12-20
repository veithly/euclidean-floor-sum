/- Copyright (c) 2026 Euclidean Floor Sum contributors. MIT license. -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Int.ModEq

open scoped BigOperators

namespace EuclideanFloorSum

open Finset

def floorSum (n m a b : ℕ) : ℕ :=
  ∑ i ∈ range n, (a * i + b) / m

def triangular (n : ℕ) : ℕ := n * (n - 1) / 2

theorem sum_lt_ones (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range n, if i < k then 1 else 0) = k := by
  rw [← Finset.sum_filter]
  have heq : (range n).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  simp [heq]

theorem sum_ge_ones (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range n, if k ≤ i then 1 else 0) = n - k := by
  have he :
      (∑ i ∈ range n, if k ≤ i then 1 else 0) + (∑ i ∈ range n, if i < k then 1 else 0) = n := by
    have hConst : (∑ _ ∈ range n, (1 : ℕ)) = n := by simp
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans hConst
    intro i _
    by_cases h : k ≤ i
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  rw [sum_lt_ones n k hk] at he
  omega

theorem floor_zero_coeff (n m b : ℕ) (hb : b < m) :
    floorSum n m 0 b = 0 := by
  simp [floorSum, Nat.div_eq_of_lt hb]

theorem floor_normalize (n m a b : ℕ) (hm : 0 < m) :
    floorSum n m a b =
      (a / m) * triangular n + (b / m) * n + floorSum n m (a % m) (b % m) := by
  unfold floorSum triangular
  rw [← Finset.sum_range_id, Finset.mul_sum]
  have hConst : (b / m) * n = ∑ _ ∈ range n, b / m := by simp [Nat.mul_comm]
  rw [hConst]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : a * i + b =
      m * ((a / m) * i + b / m) + (a % m * i + b % m) := by
    calc
      a * i + b =
          (a % m + m * (a / m)) * i + (b % m + m * (b / m)) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by ring
  rw [h, Nat.mul_add_div hm]

theorem normalized_swap (n m a b : ℕ) (hm : 0 < m) (ha : 0 < a)
    (hb : b < m) :
    floorSum n m a b =
      floorSum ((a * n + b) / m) a m ((a * n + b) % m) := by
  let q := (a * n + b) / m
  let r := (a * n + b) % m
  have hqr : r + q * m = a * n + b := Nat.mod_add_div' _ _
  let W (i j : ℕ) : ℕ := if (i + 1) * a ≤ m * j + r then 1 else 0
  have hRow (i : ℕ) (hi : i < n) :
      (∑ j ∈ range q, W i j) = (a * (n - 1 - i) + b) / m := by
    let k := (a * (n - 1 - i) + b) / m
    have hkn : k ≤ q := by
      apply Nat.div_le_div_right
      exact Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) b
    have hiSplit : a * (n - 1 - i) + (i + 1) * a = a * n := by
      have hs : n - 1 - i + (i + 1) = n := by omega
      calc
        a * (n - 1 - i) + (i + 1) * a = a * (n - 1 - i + (i + 1)) := by ring
        _ = _ := by rw [hs]
    calc
      (∑ j ∈ range q, W i j) = ∑ j ∈ range q, if q - k ≤ j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjq : j ≤ q := (Finset.mem_range.mp hj).le
        have hsplit : (q - j) * m + m * j = q * m := by
          calc
            (q - j) * m + m * j = (q - j + j) * m := by ring
            _ = _ := by rw [Nat.sub_add_cancel hjq]
        have hkDiv : q - j ≤ k ↔ (q - j) * m ≤ a * (n - 1 - i) + b :=
          Nat.le_div_iff_mul_le hm
        have he : ((i + 1) * a ≤ m * j + r) ↔ q - k ≤ j := by
          rw [show (q - k ≤ j) ↔ q - j ≤ k by omega, hkDiv]
          omega
        simp [W, he]
      _ = q - (q - k) := sum_ge_ones q (q - k) (Nat.sub_le _ _)
      _ = k := Nat.sub_sub_self hkn
  have hColumn (j : ℕ) (hj : j < q) :
      (∑ i ∈ range n, W i j) = (m * j + r) / a := by
    let k := (m * j + r) / a
    have h : m * j + r < n * a + a := by
      have hmul := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hmul
      rw [Nat.mul_comm m q] at hmul
      rw [Nat.mul_comm n a]
      omega
    have hkn : k ≤ n := by
      have hd : k < n + 1 := by
        apply (Nat.div_lt_iff_lt_mul ha).mpr
        simpa only [Nat.add_mul, Nat.one_mul] using h
      omega
    calc
      (∑ i ∈ range n, W i j) = ∑ i ∈ range n, if i < k then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have he : (i + 1) * a ≤ m * j + r ↔ i < k :=
          (Nat.le_div_iff_mul_le ha).symm
        simp [W, he]
      _ = k := sum_lt_ones n k hkn
  calc
    floorSum n m a b = ∑ i ∈ range n, (a * (n - 1 - i) + b) / m :=
      (Finset.sum_range_reflect (fun i => (a * i + b) / m) n).symm
    _ = ∑ i ∈ range n, ∑ j ∈ range q, W i j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hRow i (Finset.mem_range.mp hi)).symm
    _ = ∑ j ∈ range q, ∑ i ∈ range n, W i j := by rw [Finset.sum_comm]
    _ = floorSum q a m r := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hColumn j (Finset.mem_range.mp hj)

def fast (n m a b : ℕ) : ℕ :=
  if _hm : 0 < m then
    let A := a % m
    let B := b % m
    let v := (a / m) * triangular n + (b / m) * n
    if A = 0 then v else
      v + fast ((A * n + B) / m) A m ((A * n + B) % m)
  else 0
termination_by m
decreasing_by exact Nat.mod_lt a _hm

theorem fast_correct (n m a b : ℕ) (hm : 0 < m) :
    fast n m a b = floorSum n m a b := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | ind m ih =>
    rw [fast, dite_eq_left hm, floor_normalize n m a b hm]
    dsimp only
    split
    · rename_i hA
      rw [hA, floor_zero_coeff n m (b % m) (Nat.mod_lt _ hm), Nat.add_zero]
    · rename_i hA
      have hPos : 0 < a % m := Nat.pos_of_ne_zero hA
      rw [ih (a % m) (Nat.mod_lt _ hm) _ _ _ hPos, normalized_swap n m _ _ hm hPos (Nat.mod_lt _ hm)]

theorem two_remainders_halve (m a : ℕ) (ha : 0 < a) (hm : a < m) :
    2 * (m % a) < m := by
  by_cases h : 2 * a ≤ m
  · have hlt := Nat.mod_lt m ha
    omega
  · have h₁ : 1 ≤ m / a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using hm.le)
    have h₂ : m / a < 2 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
    have heq : m / a = 1 := by omega
    have hd := Nat.mod_add_div m a
    rw [heq, Nat.mul_one] at hd
    omega

theorem successive_fast_moduli_halve (m a : ℕ) (hm : 0 < m) (hne : a % m ≠ 0) :
    2 * (m % (a % m)) < m :=
  two_remainders_halve m (a % m) (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hm)

#print axioms two_remainders_halve
#print axioms successive_fast_moduli_halve
#print axioms sum_lt_ones
#print axioms sum_ge_ones
#print axioms floor_zero_coeff
#print axioms floor_normalize
#print axioms normalized_swap
#print axioms fast_correct

end EuclideanFloorSum

open scoped BigOperators

namespace EuclideanFloorSum

open Finset

def belowCount (n m a b r : ℕ) : ℕ :=
  ∑ i ∈ range n, if (a * i + b) % m < r then 1 else 0

def windowCount (n m a b lo hi : ℕ) : ℕ :=
  ∑ i ∈ range n, if lo ≤ (a * i + b) % m ∧ (a * i + b) % m < hi then 1 else 0

def fastBelow (n m a b r : ℕ) : ℕ :=
  n + fast n m a b - fast n m a (b + (m - r))

def fastWindow (n m a b lo hi : ℕ) : ℕ :=
  fastBelow n m a b hi - fastBelow n m a b lo

theorem shift_increases_floor (x m r : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    (x + (m - r)) / m = x / m + if x % m < r then 0 else 1 := by
  have hmod : x % m < m := Nat.mod_lt _ hm
  have hx : x + (m - r) = m * (x / m) + (x % m + (m - r)) := by
    have h := Nat.mod_add_div x m
    omega
  rw [hx, Nat.mul_add_div hm]
  by_cases h : x % m < r
  · have hq : (x % m + (m - r)) / m = 0 :=
      Nat.div_eq_of_lt (by omega)
    simp [h, hq]
  · have hl : 1 ≤ (x % m + (m - r)) / m := by
      apply (Nat.le_div_iff_mul_le hm).mpr
      simp only [Nat.one_mul]
      omega
    have hu : (x % m + (m - r)) / m < 2 := by
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      simp only [Nat.two_mul]
      omega
    have hq : (x % m + (m - r)) / m = 1 := by omega
    simp [h, hq]

theorem below_shift (n m a b r : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    belowCount n m a b r + floorSum n m a (b + (m - r)) =
      n + floorSum n m a b := by
  unfold belowCount floorSum
  rw [← Finset.sum_add_distrib]
  calc
    (∑ i ∈ range n, ((if (a * i + b) % m < r then 1 else 0) +
          (a * i + (b + (m - r))) / m)) =
        ∑ i ∈ range n, (1 + (a * i + b) / m) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.add_assoc, shift_increases_floor _ m r hm hr]
      split <;> omega
    _ = _ := by simp [Finset.sum_add_distrib]

theorem fastBelow_correct (n m a b r : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    fastBelow n m a b r = belowCount n m a b r := by
  unfold fastBelow
  rw [fast_correct n m a b hm, fast_correct n m a (b + (m - r)) hm]
  have h := below_shift n m a b r hm hr
  omega

theorem below_window (n m a b lo hi : ℕ) (h : lo ≤ hi) :
    belowCount n m a b lo + windowCount n m a b lo hi = belowCount n m a b hi := by
  unfold belowCount windowCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hL : (a * i + b) % m < lo
  · simp [hL, hL.trans_le h, not_le_of_gt hL]
  · simp [hL, le_of_not_gt hL]

theorem fastWindow_correct (n m a b lo hi : ℕ) (hm : 0 < m)
    (h₀ : lo ≤ hi) (h₁ : hi ≤ m) :
    fastWindow n m a b lo hi = windowCount n m a b lo hi := by
  unfold fastWindow
  rw [fastBelow_correct n m a b hi hm h₁, fastBelow_correct n m a b lo hm (h₀.trans h₁)]
  have h := below_window n m a b lo hi h₀
  omega

theorem windowCount_card (n m a b lo hi : ℕ) :
    windowCount n m a b lo hi =
      ((range n).filter (fun i => lo ≤ (a * i + b) % m ∧ (a * i + b) % m < hi)).card := by
  unfold windowCount
  rw [← Finset.sum_filter]
  simp

def residue (m : ℕ) (x : ℤ) : ℕ := (x % (m : ℤ)).toNat

theorem residue_affine (i m : ℕ) (a b : ℤ) (hm : 0 < m) :
    residue m (a * i + b) = (residue m a * i + residue m b) % m := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hc (x : ℤ) : (residue m x : ℤ) = x % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm')
  have h : (a % (m : ℤ) * i + b % (m : ℤ)) % (m : ℤ) = (a * i + b) % (m : ℤ) :=
    (((Int.mod_modEq a m).mul_right (i : ℤ)).add (Int.mod_modEq b m)).eq
  apply Int.ofNat.inj
  change (residue m (a * i + b) : ℤ) = (((residue m a * i + residue m b) % m : ℕ) : ℤ)
  rw [Int.natCast_mod, Nat.cast_add, Nat.cast_mul, hc, hc, hc]
  exact h.symm

def signedWindow (n m : ℕ) (start a b : ℤ) (lo hi : ℕ) : ℕ :=
  fastWindow n m (residue m a) (residue m (a * start + b)) lo hi

theorem signedWindow_card (n m : ℕ) (start a b : ℤ) (lo hi : ℕ)
    (hm : 0 < m) (h₀ : lo ≤ hi) (h₁ : hi ≤ m) :
    signedWindow n m start a b lo hi =
      ((range n).filter (fun i : ℕ =>
        lo ≤ residue m (a * (start + (i : ℤ)) + b) ∧ residue m (a * (start + (i : ℤ)) + b) < hi)).card := by
  rw [signedWindow, fastWindow_correct _ _ _ _ _ _ hm h₀ h₁, windowCount_card]
  congr 1
  ext i
  simp only [mem_filter]
  rw [show a * (start + i) + b = a * i + (a * start + b) by ring, residue_affine i m _ _ hm]

#print axioms shift_increases_floor
#print axioms below_shift
#print axioms fastBelow_correct
#print axioms below_window
#print axioms fastWindow_correct
#print axioms windowCount_card
#print axioms residue_affine
#print axioms signedWindow_card

end EuclideanFloorSum

open scoped BigOperators

namespace EuclideanFloorSum

open Finset

def signedFast (n m : ℕ) (a b : ℤ) : ℤ :=
  (a / (m : ℤ)) * (triangular n : ℤ) + (b / (m : ℤ)) * (n : ℤ) +
    (fast n m (residue m a) (residue m b) : ℤ)

theorem signed_floor_term (i m : ℕ) (a b : ℤ) (hm : 0 < m) :
    (a * (i : ℤ) + b) / (m : ℤ) =
      (a / (m : ℤ)) * (i : ℤ) + b / (m : ℤ) +
        (((residue m a * i + residue m b) / m : ℕ) : ℤ) := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hc (x : ℤ) : (residue m x : ℤ) = x % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm')
  have he : a * (i : ℤ) + b =
      (m : ℤ) * ((a / (m : ℤ)) * i + b / (m : ℤ)) +
        (a % (m : ℤ) * i + b % (m : ℤ)) := by
    calc
      _ = (a % (m : ℤ) + a / (m : ℤ) * (m : ℤ)) * i +
          (b % (m : ℤ) + b / (m : ℤ) * (m : ℤ)) := by
        rw [Int.emod_add_ediv_mul, Int.emod_add_ediv_mul]
      _ = _ := by ring
  rw [he, Int.mul_add_ediv_left _ _ hm', Int.natCast_ediv, Nat.cast_add, Nat.cast_mul, hc, hc]

theorem signedFast_correct (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    signedFast n m a b = ∑ i ∈ range n, (a * (i : ℤ) + b) / (m : ℤ) := by
  rw [signedFast, fast_correct n m _ _ hm]
  unfold floorSum triangular
  rw [← Finset.sum_range_id, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  have hConst : (b / (m : ℤ)) * (n : ℤ) = ∑ _ ∈ range n, b / (m : ℤ) := by
    simp [mul_comm]
  rw [hConst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (signed_floor_term i m a b hm).symm

#print axioms signed_floor_term
#print axioms signedFast_correct

end EuclideanFloorSum

open EuclideanFloorSum

namespace EuclideanFloorSumFixtures

theorem natural_example : fast 10 17 23 9 = 61 := by decide +kernel

theorem natural_empty : fast 0 13 55 4 = 0 := by decide +kernel

theorem signed_example : signedFast 11 13 (-8) 23 = -20 := by decide +kernel

theorem signed_window_example : signedWindow 31 17 (-9) (-14) 26 3 12 = 16 := by decide +kernel

theorem constant_modulo : signedWindow 29 17 (-24) 17 7 7 8 = 29 := by decide +kernel

theorem empty_window : signedWindow 99 17 (-77) (-89) 91 8 8 = 0 := by decide +kernel

theorem full_window : signedWindow 21 9 (-62) 70 (-4) 0 9 = 21 := by decide +kernel

theorem offset_cardinal :
    ((Finset.range 31).filter (fun i : ℕ =>
      3 ≤ residue 17 ((-14) * ((-9 : ℤ) + (i : ℤ)) + 26) ∧
      residue 17 ((-14) * ((-9 : ℤ) + (i : ℤ)) + 26) < 12)).card = 16 := by
  rw [← signedWindow_card 31 17 (-9) (-14) 26 3 12 (by decide) (by decide) (by decide)]
  exact signed_window_example

#print axioms natural_example
#print axioms natural_empty
#print axioms signed_example
#print axioms signed_window_example
#print axioms constant_modulo
#print axioms empty_window
#print axioms full_window
#print axioms offset_cardinal

end EuclideanFloorSumFixtures
