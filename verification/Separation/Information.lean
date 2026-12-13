module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A finite relative entropy bound via square roots of the two mass functions. -/

@[expose] public section

namespace SignInfo
open Real

private theorem root_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hac : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x * log (x / y) - x + y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [Real.sq_sqrt hy]
  have hy' := hac h
  have hrx := Real.sqrt_pos.mpr h
  have hry := Real.sqrt_pos.mpr hy'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hry hrx)
  rw [Real.log_div hry.ne' hrx.ne', Real.log_sqrt hy, Real.log_sqrt hx] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hx
  have he : x * (√y / √x) = √x * √y := by
    rw [← mul_div_assoc, div_eq_iff hrx.ne', mul_right_comm, Real.mul_self_sqrt hx]
  rw [mul_sub x _ 1, he, mul_one] at hm
  rw [Real.log_div h.ne' hy'.ne']
  nlinarith only [hm, Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- For finite probability laws with p absolutely continuous with respect to q,
the squared ℓ¹ distance is at most four times the relative entropy. -/
theorem l1_le {ι : Type} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp' : ∑ i, p i = 1) (hq' : ∑ i, q i = 1)
    (hac : ∀ i, 0 < p i → 0 < q i) :
    (∑ i, |p i - q i|)^2 ≤ 4 * ∑ i, p i * Real.log (p i / q i) := by
  have hplus : ∑ i, (√(p i) + √(q i))^2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * p i + 2 * q i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith only [sq_nonneg (√(p i) - √(q i)), Real.sq_sqrt (hp i),
          Real.sq_sqrt (hq i)]
      _ = 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp', hq']
        norm_num
  have hminus : ∑ i, |√(p i) - √(q i)|^2 ≤ ∑ i, p i * Real.log (p i / q i) := by
    calc
      _ ≤ ∑ i, (p i * Real.log (p i / q i) - p i + q i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq_abs]
        exact root_sq_le (hp i) (hq i) (hac i)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp', hq', sub_add_cancel]
  have he (i : ι) : |p i - q i| = (√(p i) + √(q i)) * |√(p i) - √(q i)| := by
    calc
      _ = |(√(p i) + √(q i)) * (√(p i) - √(q i))| := by
        rw [← sq_sub_sq, Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
      _ = _ := by rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simp_rw [he]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(p i) + √(q i)) (fun i => |√(p i) - √(q i)|)).trans
    (mul_le_mul hplus hminus (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

end SignInfo
