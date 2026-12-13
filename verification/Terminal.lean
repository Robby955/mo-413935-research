module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring

/-! Finite algebra for the terminal perturbation. The projection identities
and numerical enclosures are hypotheses. -/

@[expose] public section

namespace SignTerminal

/-- Collect both contributions proportional to D before estimating its size. -/
theorem cancellation (P b g σ u q D η : ℝ) :
    2 * P * (b * g + σ * u - q * D) -
        4 * P ^ 2 * ((g - b * u / σ) * D + (u / σ) * η) =
      2 * P * (b * g + σ * u - (q + 2 * P * (g - b * u / σ)) * D -
        2 * P * (u / σ) * η) := by
  ring

/-- Expand the product of the perturbed coefficients in two finite systems.
Here a and r are the original coefficient vectors before the factor q,
and d records the conditional means in the first system. -/
theorem product_expansion {ι : Type*} (s : Finset ι) (a r d : ι → ℝ)
    (P b g σ u q D η : ℝ) (hσ : σ ≠ 0)
    (har : ∑ j ∈ s, a j * r j = b) (haa : ∑ j ∈ s, a j ^ 2 = b ^ 2 + σ ^ 2)
    (hdr : ∑ j ∈ s, d j * r j = D) (hda : ∑ j ∈ s, d j * a j = η) :
    ∑ j ∈ s, (a j - 2 * P * d j) *
        (q * r j + 2 * P * (g * r j + u * (a j - b * r j) / σ)) =
      q * b + 2 * P * (b * g + σ * u - (q + 2 * P * (g - b * u / σ)) * D -
        2 * P * (u / σ) * η) := by
  calc
    _ = ∑ j ∈ s, ((q + 2 * P * (g - b * u / σ)) * (a j * r j - 2 * P * (d j * r j)) +
          (2 * P * (u / σ)) * (a j ^ 2 - 2 * P * (d j * a j))) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        har, haa, hdr, hda, ← cancellation]
      field_simp
      ring

/-- The exact rational endpoint for the stated one-sided bounds. -/
theorem lower_exact {L P H d coef penalty : ℝ} (hP : 0.0002203 ≤ P)
    (hH : 1.0682 ≤ H) (hc : 0 ≤ coef) (hc' : coef ≤ 0.61314)
    (hd : d ≤ 1.550) (hp : penalty ≤ 0.01277)
    (hL : 0.455104621988 + 2 * P * (H - coef * d - penalty) ≤ L) :
    0.455150912745800 ≤ L := by
  have hm : 0.10506300 ≤ H - coef * d - penalty := by
    linarith only [hH, hc', hp, mul_le_mul_of_nonneg_left hd hc]
  have hP0 : 0 ≤ P := by linarith only [hP]
  linarith only [hP, hL, mul_le_mul_of_nonneg_left hm hP0]

/-- Rounded lower bound for the terminal test. -/
theorem lower {L P H d coef penalty : ℝ} (hP : 0.0002203 ≤ P)
    (hH : 1.0682 ≤ H) (hc : 0 ≤ coef) (hc' : coef ≤ 0.61314)
    (hd : d ≤ 1.550) (hp : penalty ≤ 0.01277)
    (hL : 0.455104621988 + 2 * P * (H - coef * d - penalty) ≤ L) :
    0.45515 < L := by
  exact lt_of_lt_of_le (by norm_num) (lower_exact hP hH hc hc' hd hp hL)

end SignTerminal

#print axioms SignTerminal.cancellation
#print axioms SignTerminal.product_expansion
#print axioms SignTerminal.lower_exact
#print axioms SignTerminal.lower
