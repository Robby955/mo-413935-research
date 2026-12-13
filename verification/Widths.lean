module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Increment comparisons for replacing a linear Gaussian field by a quadratic field.
The probability estimate on pairs of centers is an input to the finite inequality.
The lower increment calculation assumes the estimates for the two blocks. -/

@[expose] public section
noncomputable section
namespace SignWidths
open Finset

/-- Half the difference between two increment variances, at overlap r.
The variance of the quadratic process has been multiplied by c. -/
def gap (c r : ℝ) : ℝ := c * (1-r^2) - (1-r)

theorem cross_comparison {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1) :
    1-r*s ≤ (1-r)+(1-s) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]

theorem gap_floor {r c : ℝ} (hr : |r| ≤ 1) (hc : 0 ≤ c) :
    -2 ≤ gap c r := by
  have h := abs_le.mp hr
  have h' : 0 ≤ 1-r^2 := by nlinarith [h.1, h.2]
  unfold gap
  linarith only [mul_nonneg hc h', h.1]

/-- Nearby representatives of a pair have overlap R. Only pairs with
R below the cutoff can make a negative contribution. -/
theorem gap_sign {r R c d : ℝ} (hr : |r| ≤ 1) (hc : 0 ≤ c)
    (hcd : 1 ≤ c*(1-3*d)) (hnear : |r-R| ≤ 2*d) (hR : -d ≤ R) :
    0 ≤ gap c r := by
  have hl : 1-3*d ≤ 1+r := by linarith [(abs_le.mp hnear).1]
  have hm := hcd.trans (mul_le_mul_of_nonneg_left hl hc)
  have h := mul_nonneg (sub_nonneg.mpr (abs_le.mp hr).2) (sub_nonneg.mpr hm)
  unfold gap
  linarith only [h]

variable {ι : Type*} [Fintype ι]

/-- The two terms from differentiating the nested smooth maximum.
The inner weights are supported on pairs from a common cell. -/
theorem two_temperatures (w u r R : ι → ℝ) {c d β γ η : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hr : ∀ i, |r i| ≤ 1) (hnear : ∀ i, |r i-R i| ≤ 2*d)
    (hsame : ∀ i, u i ≠ 0 → R i = 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 1 ≤ c*(1-3*d))
    (hb : 0 ≤ β) (hg : β ≤ γ)
    (hbad : (∑ i, if R i ≤ -d then w i else 0) ≤ η) :
    -β*η ≤ (β/2)*(∑ i, w i * gap c (r i)) +
      ((γ-β)/2)*(∑ i, u i * gap c (r i)) := by
  have hi : 0 ≤ ∑ i, u i * gap c (r i) := by
    apply sum_nonneg
    intro i _
    by_cases h : u i = 0
    · simp [h]
    apply mul_nonneg (hu i) (gap_sign (hr i) hc hcd (hnear i) _)
    rw [hsame i h]
    linarith
  have ho : -2*η ≤ ∑ i, w i * gap c (r i) := by
    refine le_trans (mul_le_mul_of_nonpos_left hbad (by norm_num : (-2:ℝ) ≤ 0)) ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    split
    · rw [mul_comm (-2:ℝ)]
      exact mul_le_mul_of_nonneg_left (gap_floor (hr i) hc) (hw i)
    · next h =>
      rw [mul_zero]
      exact mul_nonneg (hw i) (gap_sign (hr i) hc hcd (hnear i) (le_of_not_ge h))
  linarith only [mul_le_mul_of_nonneg_left ho hb, mul_nonneg (sub_nonneg.mpr hg) hi]

/-- Choose the net-size and exceptional-pair budgets independently. -/
theorem width_budget {b w H η ε : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    (hh : H ≤ b*ε*(1+w)^2/2) (he : b*η ≤ ε/2) :
    H/(b*(1+w)) + b*(1+w)*η ≤ ε*(1+w) := by
  have hp : 0 < 1+w := by positivity
  have ha : H/(b*(1+w)) ≤ ε*(1+w)/2 := by
    rw [div_le_iff₀ (mul_pos hb hp)]
    linarith only [hh]
  linarith only [ha, mul_le_mul_of_nonneg_right he hp.le]

/-- Splitting a rectangle into two quadratic fields reduces its increments. -/
theorem cross_reverse (r u : ℝ) :
    ((1 - r^2) + (1 - u^2)) / 2 ≤ 1 - r*u := by
  linarith only [sq_nonneg (r - u)]

/-- Split a fraction a of the variance and leave the remaining rectangle intact.
All increment variances are divided by twice the variance of the rectangle. -/
theorem cross_split {a : ℝ} (ha : 0 ≤ a) (r u : ℝ) :
    (1 - a) * (1 - r*u) + a / 2 * ((1 - r^2) + (1 - u^2)) ≤ 1 - r*u := by
  linarith only [mul_le_mul_of_nonneg_left (cross_reverse r u) ha]

end SignWidths

#print axioms SignWidths.two_temperatures
#print axioms SignWidths.width_budget

namespace SignNoise

/-- The tangent line to the three-halves power at one gives the loss
from restricting a normalized score to a proportion h of the vertices. -/
theorem restriction_loss {h : ℝ} (hh : 0 ≤ h) :
    1 - h * Real.sqrt h ≤ 3/2 * (1 - h) := by
  have hsq := Real.sq_sqrt hh
  have hcube := congrArg (fun y : ℝ => y * Real.sqrt h) hsq
  have hpos : 0 ≤ 1 + 2 * Real.sqrt h := by linarith only [Real.sqrt_nonneg h]
  linarith only [hsq, hcube, mul_nonneg (sq_nonneg (1 - Real.sqrt h)) hpos]

/-- An order comparison with h = m/n gives the same modulus for both
directions of the normalized difference whenever α is at least 3/2. -/
theorem modulus {h α u v : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) (hα : 3/2 ≤ α)
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hlo : h * Real.sqrt h * u ≤ v)
    (hhi : v ≤ h * Real.sqrt h * u + α * (1 - h)) :
    |v - u| ≤ α * (1 - h) := by
  have hw : h * Real.sqrt h ≤ 1 :=
    (mul_le_of_le_one_right hh.1.le (Real.sqrt_le_one.mpr hh.2)).trans hh.2
  refine abs_le.mpr ⟨?_, ?_⟩
  · have loss := (mul_le_of_le_one_right (sub_nonneg.mpr hw) hu.2).trans
      ((restriction_loss hh.1.le).trans
        (mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hh.2)))
    linarith only [hlo, loss]
  · linarith only [hhi, mul_le_of_le_one_left hu.1 hw]

/-- Increasing the variance by δ changes its positive standard deviation
by at most δ/(2t). -/
theorem sqrt_noise_shift {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) :
    Real.sqrt (t^2 + δ) - t ≤ δ / (2*t) := by
  apply (le_div_iff₀ (mul_pos zero_lt_two ht)).mpr
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg t) hδ)
  linarith only [hs, sq_nonneg (Real.sqrt (t^2 + δ) - t)]

/-- Lower tangent estimate with an explicit second-order error. -/
theorem sqrt_lower_shift {δ : ℝ} (hδ : 0 ≤ δ) :
    δ / 2 - δ^2 / 8 ≤ Real.sqrt (1 + δ) - 1 := by
  set r := Real.sqrt (1 + δ)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith only [hδ])
  have hsq : r^2 = 1 + δ := Real.sq_sqrt (by linarith only [hδ])
  have h : δ = r^2 - 1 := by linarith only [hsq]
  rw [h]
  have hprod : 0 ≤ (r - 1)^3 * (r + 3) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr) 3) (by linarith only [hr])
  linarith only [hprod]

/-- The normalized angle penalty is at most the square root of the fraction. -/
theorem angle_bound {a : ℝ} (ha : a ≤ 1) :
    2 / Real.pi * Real.arcsin (Real.sqrt a) ≤ Real.sqrt a := by
  have hp := Real.sqrt_nonneg a
  have h := Real.mul_le_sin (Real.arcsin_nonneg.mpr hp) (Real.arcsin_le_pi_div_two _)
  rwa [Real.sin_arcsin (by linarith only [hp]) (Real.sqrt_le_one.mpr ha)] at h

/-- The explicit variance fraction for the lower increment. -/
theorem split_mem {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    t^4 / 25 ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht0 := ht.1
  exact ⟨by positivity, by linarith only [pow_le_one₀ ht.1.le ht.2 (n := 4)]⟩

/-- Combine the greedy old score with the square-root estimate for the fresh loss. -/
theorem greedy_gap (μ t : ℝ) :
    (t^4 / 25) * t^2 / 2 * (2 / 3 * t * μ) +
      t * μ * (1 - (t^4 / 25) * Real.sqrt (t^4 / 25)) =
      μ * t * (1 + 2 * t^6 / 375) := by
  have hs : Real.sqrt (t^4 / 25) = t^2 / 5 := by
    rw [show t^4 / 25 = (t^2 / 5)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [hs]
  ring

/-- If p is at least the greedy value, the two limiting contributions already
exceed the fresh linear gain. The estimate includes the full angle term. -/
theorem lower_increment {μ t p : ℝ} (hμ : 0 ≤ μ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : 2 / 3 * t * μ ≤ p) :
    let a := t^4 / 25
    μ * t * (1 + 2 * t^6 / 375) ≤
      a * t^2 / 2 * p + t * μ * (1 - a * (2 / Real.pi * Real.arcsin (Real.sqrt a))) := by
  dsimp only
  rw [← greedy_gap μ t]
  have ha := split_mem ht
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left hp (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht.1.le hμ)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (angle_bound ha.2.le) ha.1.le) 1

theorem strict_increment {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    μ * t < μ * t * (1 + 2 * t^6 / 375) := by
  exact lt_mul_of_one_lt_right (by positivity) (lt_add_of_pos_right _ (by positivity))

end SignNoise

#print axioms SignNoise.modulus
#print axioms SignNoise.sqrt_noise_shift
#print axioms SignWidths.cross_split
#print axioms SignNoise.sqrt_lower_shift
#print axioms SignNoise.lower_increment
#print axioms SignNoise.strict_increment
