module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The coefficient of the lower-tail estimate for rectangular sign matrices
at aspect ratio 1/2 exceeds the normalized half bound by more than 1/2000.
We use a continuous integrand and a polynomial minorant of degree four. -/

@[expose] public section
noncomputable section
namespace CrossMargin

def fiveTerms : ℝ := 1 / 3 + (1 / 8) / 7 + (5 / 128) / 11 + (15 / 1024) / 15 + (195 / 32768) / 19

/-- The integral after the substitution s = 1 - u^4. -/
def J : ℝ := 8 / Real.pi *
    ∫ u : ℝ in 0..1, u^2 / Real.sqrt (Real.sqrt (2 - u^4))

private def poly (z : ℝ) : ℝ :=
  1 + (1/8)*z + (5/128)*z^2 + (15/1024)*z^3 + (195/32768)*z^4

/-- After expansion the difference has only nonnegative coefficients. -/
private theorem poly_bound {z : ℝ} (hz : 0 ≤ z) : poly z ^ 4 * (2-z) ≤ 2 := by
  apply sub_nonneg.mp
  unfold poly
  ring_nf
  positivity

private theorem inside {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) : 0 < 2 - u^4 := by
  linarith [pow_le_one₀ h.1 h.2 (n := 4)]

private theorem integrand {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    u^2 * poly (u^4) / (11893/10000) ≤ u^2 / Real.sqrt (Real.sqrt (2-u^4)) := by
  have hp := inside h
  have ht : poly (u^4) * Real.sqrt (Real.sqrt (2-u^4)) ≤ 11893 / 10000 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [mul_pow, show Real.sqrt (Real.sqrt (2-u^4)) ^ 4 = 2-u^4 by
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hp.le]]
    exact (poly_bound (by positivity)).trans (by norm_num)
  rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

private theorem integrated :
    (∫ u : ℝ in 0..1, u^2 * poly (u^4)) = fiveTerms := by
  have e (u : ℝ) : u^2 * poly (u^4) =
      u^2 + 1/8*u^6 + 5/128*u^10 + 15/1024*u^14 + 195/32768*u^18 := by
    unfold poly
    ring
  simp_rw [e]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [fiveTerms]

theorem lower_J : 8 / (Real.pi * (11893 / 10000)) * fiveTerms ≤ J := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (show (0:ℝ) ≤ 1 by norm_num)
    (f := fun u => u^2 * poly (u^4) / (11893/10000))
    (g := fun u => u^2 / Real.sqrt (Real.sqrt (2-u^4)))
    (by apply Continuous.intervalIntegrable; unfold poly; fun_prop)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun u hu => by
        have := inside hu
        positivity))
    (fun _ hu => integrand hu)
  rw [intervalIntegral.integral_div, integrated] at h
  unfold J
  rw [div_mul_eq_div_div, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

open Real

private theorem score_cap : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) / 2 < 91856 / 100000 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs : √(1 + 1 / 2) < 1224745 / 1000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith only [hs]

/-- A positive margin for the rectangular coefficient at the 2 to 1 split. -/
theorem integral_margin :
    J * (1 / Real.sqrt 2 + 1 / 2) > (3 / 2 : ℝ) ^ (3 / 2 : ℝ) / 2 + 1 / 2000 := by
  have hπ : Real.pi ≤ 22 / 7 := by linarith only [Real.pi_lt_d4]
  have h₁ : (762 : ℝ) / 1000 < J := by
    calc
      _ < 8 / ((22 / 7) * (11893 / 10000)) * fiveTerms := by norm_num [fiveTerms]
      _ ≤ 8 / (π * (11893 / 10000)) * fiveTerms := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num [fiveTerms])
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hπ (by norm_num))
      _ ≤ J := lower_J
  have h₂ : 7071 / 10000 < 1 / √2 := by
    rw [lt_one_div (by norm_num) (by positivity), Real.sqrt_lt' (by norm_num)]
    norm_num
  have h := mul_lt_mul_of_pos_right h₁ (by positivity : 0 < 1 / √2 + 1 / 2)
  linarith only [score_cap, h₂, h]

#print axioms integral_margin
end CrossMargin
