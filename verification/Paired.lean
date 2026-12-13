module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Entropy and paired-coordinate estimates for the order-32 construction. -/

@[expose] public section
namespace SignPair
open Finset Real

private theorem binary_formula (a : ℝ) :
    binEntropy a = a * log a⁻¹ + (1-a) * log (1-a)⁻¹ := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, log_inv, log_inv]
  ring

theorem binary_margin : (0.32 : ℝ) < binEntropy (9/10) := by
  rw [binary_formula]
  rw [show (1 : ℝ) - 9/10 = 1/10 by norm_num, log_inv, log_inv,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    log_one, show (9 : ℝ) = 3^2 by norm_num, log_pow, log_ten_eq]
  norm_num
  linarith only [log_two_gt_d9, log_five_gt_d9, log_three_lt_d9]

variable {ι : Type} [Fintype ι]

/-- Entropy cost of specifying a residue when no class has mass above 9/10. -/
theorem residue_entropy (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hm : ∀ i, p i ≤ 9/10) :
    (0.32 : ℝ) < ∑ i, p i * log (p i)⁻¹ := by
  classical
  have hterm (i : ι) (b : ℝ) (hi : p i ≤ b) :
      p i * log b⁻¹ ≤ p i * log (p i)⁻¹ := by
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    rw [log_inv, log_inv]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log h hi)) h.le
  by_cases h : ∀ i, p i ≤ 2⁻¹
  · apply lt_of_lt_of_le _ (sum_le_sum fun i _ => hterm i _ (h i))
    rw [← sum_mul, hn, one_mul, inv_inv]
    linarith only [log_two_gt_d9]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have he : ∑ i ∈ univ.erase j, p i = 1 - p j :=
    eq_sub_of_add_eq (by rw [sum_erase_add _ _ (mem_univ _), hn])
  have hb : binEntropy (9/10) ≤ binEntropy (p j) :=
    binEntropy_strictAntiOn.antitoneOn ⟨hj.le, by linarith [hm j]⟩
      ⟨by norm_num, by norm_num⟩ (hm j)
  apply lt_of_lt_of_le (binary_margin.trans_le hb)
  rw [binary_formula, ← add_sum_erase _ (fun i => p i * log (p i)⁻¹) (mem_univ j)]
  apply add_le_add le_rfl
  rw [← he, sum_mul]
  exact sum_le_sum fun i hi => hterm i _ (single_le_sum (fun k _ => hp k) hi)

/-- Once the pair constraints are fixed, the second half-word is a permutation
of the space of first half-words. A type bounds the probability of each pair. -/
theorem paired_mass (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (e : Equiv.Perm ι) (S : Finset ι) {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ i ∈ S, p i * p (e i) ≤ b^2) :
    ∑ i ∈ S, p i * p (e i) ≤ b := by
  calc
    _ ≤ ∑ i ∈ S, b * (p i + p (e i)) / 2 := by
      apply sum_le_sum
      intro i hi
      by_cases h : p i + p (e i) ≤ 2*b
      · nlinarith only [sq_nonneg (p i - p (e i)),
          mul_le_mul_of_nonneg_right h (add_nonneg (hp i) (hp (e i)))]
      · nlinarith only [hw i hi, mul_le_mul_of_nonneg_left (le_of_not_ge h) hb]
    _ ≤ ∑ i, b * (p i + p (e i)) / 2 := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => by have := hp i; have := hp (e i); positivity)
    _ = b := by
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, sum_add_distrib, Equiv.sum_comp e p, hn]
      ring

theorem separation_margin :
    (0.143 + 0.008 + 0.006 : ℝ) < binEntropy (9/10) / 2 := by
  linarith only [binary_margin]

theorem gap : (1 / 512 : ℝ)^2 / 128 = 1 / 2^25 := by norm_num

end SignPair

#print axioms SignPair.residue_entropy
#print axioms SignPair.paired_mass
#print axioms SignPair.gap
