module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Optimizing the entropy cost and checking the numerical separation margin. -/

@[expose] public section
namespace SignEntropyCost
open Real

/-- The active fraction can be arbitrarily small. The common variance cutoff
$u=Kd$ gives the same bound for every positive fraction. -/
theorem optimize {p u K d : ℝ} (hp : 0 < p) (hK : 0 < K) (hd : 0 < d)
    (hu : u = K*d) :
    (1/2)*log (1+u/d^2) + (p/2)*log (exp 1 * K^2 / (p*u)) ≤ K/d := by
  subst u
  have h₁ := log_le_sub_one_of_pos (show 0 < 1+K/d by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < K/(p*d) by positivity)
  have he : exp 1 * K^2 / (p*(K*d)) = exp 1 * (K/(p*d)) := by
    field_simp
  rw [show K*d/d^2 = K/d by field_simp, he, log_mul (exp_pos _).ne' (by positivity),
    log_exp]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [mul_sub, show p * (K / (p*d)) = K/d by field_simp] at h₃
  linarith only [h₁, h₃]

theorem diagonal : log 41 / 64 < (0.059 : ℝ) := by
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 64), log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem rejection : (0.103 : ℝ) < -log 0.9 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 0.9 / (0.974)^3 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow] at h
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < 0.974 by norm_num)
  norm_num at h ht
  linarith only [h, ht]

theorem margin :
    log 41 / 64 + 1/1000 + 902000*(44/10^9) + 9/5000 < -log 0.9 := by
  linarith only [diagonal, rejection]

theorem gap : (43 / 10^9 : ℝ)^2 / 128 > 1 / 2^56 := by
  norm_num

end SignEntropyCost

#print axioms SignEntropyCost.optimize
#print axioms SignEntropyCost.margin
#print axioms SignEntropyCost.gap
