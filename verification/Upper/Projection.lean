module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/- The energy estimate in Section 7, with the separation radius squared. -/
open Matrix
open scoped Kronecker
noncomputable section
namespace SignGap

variable {ι : Type*} [Fintype ι]

def energy (x : ι → ℝ) : ℝ := x ⬝ᵥ x

theorem energy_sum (x : ι → ℝ) : energy x = ∑ i, (x i)^2 := by
  simp only [energy, dotProduct, pow_two]

theorem energy_nonneg (x : ι → ℝ) : 0 ≤ energy x := by
  rw [energy_sum]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_mul (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    energy (A *ᵥ x) = x ⬝ᵥ (Aᵀ * A) *ᵥ x := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem energy_smul (a : ℝ) (x : ι → ℝ) : energy (a • x) = a^2 * energy x := by
  simp only [energy, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two, mul_assoc]

theorem energy_sub (x y : ι → ℝ) :
    energy (x-y) = energy x + energy y - 2 * (x ⬝ᵥ y) := by
  simp only [energy, sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
  ring

theorem energy_le (x y : ι → ℝ) : energy y ≤ 2 * (energy x + energy (x-y)) := by
  have hp := energy_nonneg ((2 : ℝ) • x - y)
  rw [energy_sub, energy_smul, smul_dotProduct, smul_eq_mul] at hp
  rw [energy_sub]
  linarith

theorem projection_energy {S : Matrix ι ι ℝ} (hs : Sᵀ = S) (hsq : S * S = (32 : ℝ) • S)
    (x : ι → ℝ) : energy (S *ᵥ x) = 32 * (x ⬝ᵥ S *ᵥ x) := by
  rw [energy_mul, hs, hsq, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem projection_le {S : Matrix ι ι ℝ} (hs : Sᵀ = S) (hsq : S * S = (32 : ℝ) • S)
    (x : ι → ℝ) : energy (S *ᵥ x) ≤ 1024 * energy x := by
  have hp := energy_nonneg ((32 : ℝ) • x - S *ᵥ x)
  rw [energy_sub, energy_smul, smul_dotProduct, smul_eq_mul, projection_energy hs hsq] at hp
  rw [projection_energy hs hsq]
  linarith

/-- The projected error controls both copies of the frame. -/
theorem projected_lower {A R S W : Matrix ι ι ℝ}
    (hs : S = A * Aᵀ) (hsq : S * S = (32 : ℝ) • S)
    (hr : Rᵀ * R = Aᵀ * A) (hw : S * W = Real.sqrt 32 • R)
    (x : ι → ℝ) {t m : ℝ} (ht : t^2 = 1)
    (hcol : m ≤ energy (A *ᵥ x) + energy (Aᵀ *ᵥ x))
    (herr : 512 * energy (W *ᵥ x - t • x) ≤ m) :
    m / 4 ≤ energy (A *ᵥ x) := by
  have symm : Sᵀ = S := by rw [hs, transpose_mul, transpose_transpose]
  have h := energy_le (Real.sqrt 32 • (R *ᵥ x)) (t • (S *ᵥ x))
  have he : Real.sqrt 32 • (R *ᵥ x) - t • (S *ᵥ x) = S *ᵥ (W *ᵥ x - t • x) := by
    rw [mulVec_sub, mulVec_mulVec, hw, smul_mulVec, mulVec_smul]
  have hA : energy (Aᵀ *ᵥ x) = x ⬝ᵥ S *ᵥ x := by rw [energy_mul, transpose_transpose, hs]
  have hR : energy (R *ᵥ x) = energy (A *ᵥ x) := by rw [energy_mul, hr, ← energy_mul]
  rw [he, energy_smul, energy_smul, ht, Real.sq_sqrt (by norm_num), hR,
    projection_energy symm hsq, ← hA] at h
  have hproj := projection_le symm hsq (W *ᵥ x - t • x)
  linarith only [hproj, hcol, herr, h, energy_nonneg (W *ᵥ x - t • x)]

theorem score_gap [DecidableEq ι] {W : Matrix ι ι ℝ} (ho : Wᵀ * W = 1)
    (x : ι → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) {r : ℝ}
    (hg : ∀ t : ℝ, t = 1 ∨ t = -1 → r ≤ energy (W *ᵥ x - t • x)) :
    |x ⬝ᵥ W *ᵥ x| ≤ Fintype.card ι - r / 2 := by
  have ex : energy x = Fintype.card ι := by
    rw [energy_sum, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (by
      intro i _
      rcases hx i with h|h <;> norm_num [h])]
    simp
  have ew : energy (W *ᵥ x) = energy x := by rw [energy_mul, ho, one_mulVec]; rfl
  have g (t : ℝ) (h : t = 1 ∨ t = -1) := hg t h
  have gp := g 1 (.inl rfl)
  have gm := g (-1) (.inr rfl)
  rw [energy_sub, energy_smul, dotProduct_smul, smul_eq_mul, ew, ex,
    dotProduct_comm (W *ᵥ x)] at gp gm
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end SignGap
