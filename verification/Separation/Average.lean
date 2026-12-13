module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Isolating the zero frequency by averaging a cosine sum on a finite dyadic grid. -/

@[expose] public section

namespace SignDyadic
noncomputable section

/-- The odd frequencies disappear in the average. -/
private def halve (z : ℤ) : ℤ := if z = 2 * (z / 2) then z / 2 else 0
private def retain (w : ℝ) (z : ℤ) : ℝ := if z = 2 * (z / 2) then w else 0

private theorem pair_cos (t w : ℝ) (z : ℤ) :
    2 * (retain w z * Real.cos (t * halve z)) =
      w * Real.cos (t / 2 * z) + w * Real.cos ((t / 2 + Real.pi) * z) := by
  by_cases h : z = 2 * (z / 2)
  · have hc := congrArg (fun n : ℤ => (n : ℝ)) h
    simp only [Int.cast_mul, Int.cast_ofNat] at hc
    have h1 : t / 2 * (z : ℝ) = t * ((z / 2 : ℤ) : ℝ) := by rw [hc]; ring
    have h2 : (t / 2 + Real.pi) * (z : ℝ) =
        t * ((z / 2 : ℤ) : ℝ) + ((z / 2 : ℤ) : ℝ) * (2 * Real.pi) := by rw [hc]; ring
    simp only [retain, halve, ite_eq_left h, h1, h2, Real.cos_add_int_mul_two_pi]
    rw [two_mul]
  · have ho : z = 2 * (z / 2) + 1 := by omega
    have hc := congrArg (fun n : ℤ => (n : ℝ)) ho
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hc
    have h2 : (t / 2 + Real.pi) * (z : ℝ) =
        (t / 2 * z + Real.pi) + ((z / 2 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hc]
      ring
    simp only [retain, ite_eq_right h, zero_mul, mul_zero, h2, Real.cos_add_int_mul_two_pi,
      Real.cos_add_pi, mul_neg, add_neg_cancel]

private theorem retain_zero (w : ℝ) (z : ℤ) :
    retain w z * (if halve z = 0 then 1 else 0) = w * (if z = 0 then 1 else 0) := by
  unfold retain halve
  split_ifs <;> first | rfl | omega | simp

private theorem grid_half (k : ℕ) (j : ℤ) :
    2 * Real.pi * (j : ℝ) / (2 : ℝ) ^ (k + 1) =
      (2 * Real.pi * j / (2 : ℝ) ^ k) / 2 := by
  rw [pow_succ, div_div]

private theorem grid_shift (k : ℕ) (j : ℤ) :
    2 * Real.pi * ((j + 2 ^ k : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1) =
      (2 * Real.pi * j / (2 : ℝ) ^ k) / 2 + Real.pi := by
  rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, pow_succ]
  field_simp

variable {Ω : Type} [Fintype Ω]

/-- A single dyadic grid suffices when its order exceeds every absolute frequency. -/
theorem zero_mass_at_depth (k : ℕ) (w : Ω → ℝ) (Z : Ω → ℤ) (a : ℝ)
    (hbound : ∀ i, (Z i).natAbs < 2 ^ k)
    (h : ∀ j : ℤ, a ≤ ∑ i, w i * Real.cos ((2 * Real.pi * j / (2 : ℝ)^k) * Z i)) :
    a ≤ ∑ i, w i * (if Z i = 0 then 1 else 0) := by
  induction k generalizing w Z with
  | zero =>
    have hz (i : Ω) : Z i = 0 := by
      have hi := hbound i
      rw [pow_zero] at hi
      omega
    simpa only [hz, ite_true, Int.cast_zero, mul_zero, Real.cos_zero] using h 0
  | succ k ih =>
    let w' (i : Ω) := retain (w i) (Z i)
    let Z' (i : Ω) := halve (Z i)
    have hb (i : Ω) : (Z' i).natAbs < 2 ^ k := by
      have hi := hbound i
      rw [pow_succ] at hi
      unfold Z' halve
      split <;> omega
    have hh (j : ℤ) :
        a ≤ ∑ i, w' i * Real.cos ((2 * Real.pi * j / (2 : ℝ)^k) * Z' i) := by
      have hl := h j
      have hr := h (j + 2 ^ k)
      simp only [grid_half k j] at hl
      simp only [grid_shift k j] at hr
      apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
      rw [two_mul a, Finset.mul_sum]
      simp only [w', Z', pair_cos, Finset.sum_add_distrib]
      exact add_le_add hl hr
    simpa only [w', Z', retain_zero] using ih w' Z' hb hh

/-- Dyadic lower bounds control the mass at zero even for signed weights. -/
theorem zero_mass (w : Ω → ℝ) (Z : Ω → ℤ) (a : ℝ)
    (h : ∀ k : ℕ, ∀ j : ℤ, a ≤ ∑ i, w i * Real.cos ((2 * Real.pi * j / (2 : ℝ)^k) * Z i)) :
    a ≤ ∑ i, w i * (if Z i = 0 then 1 else 0) := by
  let k := ∑ i, (Z i).natAbs
  apply zero_mass_at_depth k w Z a _ (h k)
  intro i
  have hi : (Z i).natAbs ≤ k :=
    Finset.single_le_sum (f := fun l => (Z l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hi.trans_lt Nat.lt_two_pow_self

end
end SignDyadic
