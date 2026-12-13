module

public import Upper.Alphabet
public import Upper.Restriction

@[expose] public section

/- Quantitative score gap from the fixed pair of finite alphabets. -/
open Matrix Frame SignLift
open scoped Kronecker
namespace SignGap
noncomputable section

variable {h : ℕ} {U H : Small h} {c : ℝ}

theorem frame_columns (x : Block h → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    (h : ℝ) ≤ energy (A h *ᵥ x) + energy ((A h)ᵀ *ᵥ x) := by
  unfold A
  rw [← kroneckerMap_transpose, transpose_one, energy_cols, energy_cols, ← Finset.sum_add_distrib]
  calc
    (h : ℝ) = ∑ _j : Fin h, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [energy_sum, energy_sum]
      exact sign_energy (col x j) (fun i => hx (i,j))

theorem large_row {z : Block h → ℝ} (he : (h : ℝ) / 4 ≤ energy z) :
    ∃ i, (h : ℝ) / 128 ≤ energy (row z i) := by
  by_contra! hsmall
  have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => hsmall i)
  rw [energy_rows] at he
  simp only [Finset.sum_const, Finset.card_univ, Frame.Idx, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  linarith

theorem row_le (z : Block h → ℝ) (i : Idx) : energy (row z i) ≤ energy z := by
  rw [energy_rows z]
  exact Finset.single_le_sum (f := fun l => energy (row z l))
    (fun _ _ => energy_nonneg _) (Finset.mem_univ i)

/-- The two eigenspaces stay away from every sign vector. Here c is the
square of the separation constant in the paper, and is at most 1/16. -/
theorem residual_gap (hc : c ≤ 1 / 16) (hu : Uᵀ * U = 1) (sep : Separates c U)
    (x : Block h → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (t : ℝ) (ht : t = 1 ∨ t = -1) :
    c * h / 32 ≤ energy (W Dr Pr U H *ᵥ x - t • x) := by
  let e := W Dr Pr U H *ᵥ x - t • x
  by_contra! he
  change energy e < c * h / 32 at he
  have hsmall : 512 * energy e ≤ (h : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) h)]
  have proj : S h * W Dr Pr U H = Real.sqrt 32 • (Dr ⊗ₖ U) :=
    W_project Pr_symm Dr_sq Pr_Dr Dr_Pr real_products
  have ht2 : t^2 = 1 := by rcases ht with rfl|rfl <;> norm_num
  have big := projected_lower (S_eq h) (S_sq h) (R_eq hu) proj x ht2
    (frame_columns x hx) hsmall
  obtain ⟨i, hi⟩ := large_row big
  have ha := sep (row (A h *ᵥ x) i) (row (t • (S h *ᵥ x)) i)
    (fun j => (row_grids x hx ht i j).1) (fun j => (row_grids x hx ht i j).2) hi
  have eq : row (S h *ᵥ e) i =
      Real.sqrt 32 • (U *ᵥ row (A h *ᵥ x) i) - row (t • (S h *ᵥ x)) i := by
    unfold e
    rw [mulVec_sub, mulVec_mulVec, proj, smul_mulVec, mulVec_smul, ← on_row]
    rfl
  rw [← eq] at ha
  have symm : (S h)ᵀ = S h := by rw [S_eq, transpose_mul, transpose_transpose]
  have upper := (row_le (S h *ᵥ e) i).trans (projection_le symm (S_sq h) e)
  linarith only [ha, he, upper]

/-- On each admissible order the gap holds simultaneously on every smaller order. -/
theorem finite_bound {n : ℕ} (hc : c ≤ 1 / 16) (hu : Uᵀ * U = 1)
    (hU : ∀ i j, |U i j| = (Real.sqrt h)⁻¹) (sep : Separates c U)
    (hs : Hᵀ = H) (hh : Hᵀ * H = 1) (hH : ∀ i j, |H i j| = (Real.sqrt h)⁻¹)
    (hn : n ≤ 32 * h) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, SignRestriction.Signing B ∧
      ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
      |SignRestriction.score B x| ≤
        (1 - c / 2048) * (↑(32 * h) : ℝ) * Real.sqrt (32 * h : ℕ) / 2 + (↑(32 * h) : ℝ) / 2 := by
  have card : Fintype.card (Block h) = 32 * h := by simp [Block, Idx]
  apply SignRestriction.restrict (δ := c / 2048) (W Dr Pr U H) card
    (W_transpose Pr_symm hs) _ _ hn
  · intro i j
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact W_abs Dr_abs real_support hU hH i j
  · intro x hx
    have ho := W_orthogonal Pr_symm Dr_sq Pr_Dr Dr_Pr real_products hs hu hh
    have g := score_gap ho x hx (residual_gap hc hu sep x hx)
    rw [card] at g
    push_cast at g ⊢
    linarith

/-- Without separation the symmetric lift still gives the spectral upper bound. -/
theorem spectral_bound {n : ℕ} (hs : Hᵀ = H) (hh : Hᵀ * H = 1)
    (hH : ∀ i j, |H i j| = (Real.sqrt h)⁻¹) (hn : n ≤ 32 * h) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, SignRestriction.Signing B ∧
      ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
      |SignRestriction.score B x| ≤
        (1 - (0 : ℝ)) * (↑(32 * h) : ℝ) * Real.sqrt (32 * h : ℕ) / 2 + (↑(32 * h) : ℝ) / 2 := by
  have card : Fintype.card (Block h) = 32 * h := by simp [Block, Idx]
  apply SignRestriction.restrict (δ := 0) (SignLift.W Dr Pr H H) card
    (SignLift.W_transpose Pr_symm hs) _ _ hn
  · intro i j
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact SignLift.W_abs Dr_abs real_support hH hH i j
  · intro x hx
    have ho := SignLift.W_orthogonal Pr_symm Dr_sq Pr_Dr Dr_Pr real_products hs hh hh
    have g := score_gap (r := 0) ho x hx (fun _ _ => energy_nonneg _)
    simpa only [card, zero_div, sub_zero, one_mul] using g
end
end SignGap
