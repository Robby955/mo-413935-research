module

public import UpperBound
public import Separation.Family

/-! The integer input alphabet and the scaled output alphabet of Section 7. -/

@[expose] public section

namespace SignConcrete
noncomputable section

open Matrix Finset SignGap

def integers (n : ℕ) : Finset ℝ :=
  (Icc (-(n : ℤ)) (n : ℤ)).image fun z : ℤ => (z : ℝ)

private theorem mem_integers {n : ℕ} {x : ℝ} :
    x ∈ integers n ↔ grid n x := by
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have h : |z| ≤ (n : ℤ) := abs_le.mpr (mem_Icc.mp hz)
    exact ⟨⟨z, rfl⟩, by exact_mod_cast h⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    have h : |z| ≤ (n : ℤ) := by exact_mod_cast hz
    exact mem_image.mpr ⟨z, mem_Icc.mpr (abs_le.mp h), rfl⟩

/-- All integers from -32 through 32. -/
def inputs : Finset ℝ := integers 32

/-- All integers from -1024 through 1024 divided by √32. -/
def targets : Finset ℝ := (integers 1024).image fun w => (Real.sqrt 32)⁻¹ * w

theorem mem_inputs {x : ℝ} : x ∈ inputs ↔ grid 32 x := by
  simp only [inputs, mem_integers, Nat.cast_ofNat]

theorem inputs_nonempty : inputs.Nonempty :=
  ⟨0, mem_inputs.mpr ⟨⟨0, by norm_num⟩, by norm_num⟩⟩

theorem inputs_bound (x : ℝ) (hx : x ∈ inputs) : |x| ≤ 32 := (mem_inputs.mp hx).2

theorem mem_targets {x : ℝ} :
    x ∈ targets ↔ ∃ w, grid 1024 w ∧ (Real.sqrt 32)⁻¹ * w = x := by
  simp only [targets, mem_image, mem_integers, Nat.cast_ofNat]

private theorem target_integer (x : ℝ) (hx : x ∈ targets) :
    ∃ z : ℤ, x = (Real.sqrt 32)⁻¹ * z := by
  obtain ⟨w, ⟨⟨z, rfl⟩, _⟩, rfl⟩ := mem_targets.mp hx
  exact ⟨z, rfl⟩

private theorem target_bound (x : ℝ) (hx : x ∈ targets) :
    |x| ≤ (Real.sqrt 32)⁻¹ * 1024 := by
  obtain ⟨w, hw, rfl⟩ := mem_targets.mp hx
  rw [abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 32)⁻¹)]
  exact mul_le_mul_of_nonneg_left hw.2 (by positivity)

private theorem target_spacing (x : ℝ) (hx : x ∈ targets) (y : ℝ) (hy : y ∈ targets)
    (hne : x ≠ y) : (Real.sqrt 32)⁻¹ ≤ |x-y| := by
  obtain ⟨z, rfl⟩ := target_integer x hx
  obtain ⟨w, rfl⟩ := target_integer y hy
  have hzw : z ≠ w := fun h => hne (by rw [h])
  have h : (1 : ℝ) ≤ |(z : ℝ) - w| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hzw)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 32)⁻¹)]
  exact le_mul_of_one_le_right (by positivity) h

private theorem rescale {n : ℕ} (u w : Fin n → ℝ) :
    energy (Real.sqrt 32 • u - w) =
      32 * ∑ i, (u i - (Real.sqrt 32)⁻¹ * w i)^2 := by
  rw [energy_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  have h : Real.sqrt 32 * (u i - (Real.sqrt 32)⁻¹ * w i) = Real.sqrt 32 * u i - w i := by
    rw [mul_sub, mul_inv_cancel_left₀ (by positivity)]
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← h, mul_pow, Real.sq_sqrt (by norm_num)]

/-- The count of exceptional inputs for lattice targets suffices for the
uniform separation hypothesis of the strict upper bound. -/
theorem family_of_rare
    (hrare : ∀ E : Finset ℝ, (∃ d : ℝ, 0 < d ∧ ∀ v ∈ E, ∃ z : ℤ, v = d*z) →
      SignFamily.Rare inputs E) : ∃ c, 0 < c ∧ SeparationFamily c := by
  obtain ⟨c, hc, t₀, hs⟩ := SignFamily.of_rare inputs_bound
    ⟨(Real.sqrt 32)⁻¹, by positivity, target_integer⟩ target_bound
    (by positivity) target_spacing hrare
  refine ⟨c, hc, t₀, ?_⟩
  intro b t ht
  obtain ⟨U, hU, hu, hsep⟩ := hs b t ht
  refine ⟨U, hU, hu, ?_⟩
  intro v w hv hw he
  rw [energy_sum] at he
  rw [rescale, mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact hsep v (fun i => (Real.sqrt 32)⁻¹ * w i) (fun i => mem_inputs.mpr (hv i))
    (fun i => mem_targets.mpr ⟨w i, hw i, rfl⟩) he

end
end SignConcrete
