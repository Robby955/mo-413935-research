module

public import Upper.Projection
public import Upper.RealFrame
public import Upper.Lift

@[expose] public section

/- From the real frame to the two finite alphabets used in Section 7. -/
open Matrix Frame SignLift
open scoped Kronecker
namespace SignGap
noncomputable section

/-- A real coordinate in the integer interval from -m to m. -/
def grid (m a : ℝ) : Prop := (∃ z : ℤ, a = (z : ℝ)) ∧ |a| ≤ m

theorem grid_sign {a : ℝ} (ha : a = 1 ∨ a = -1) : grid 1 a := by
  rcases ha with rfl|rfl
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨-1, by simp⟩, by simp⟩

theorem grid_mul {a b m l : ℝ} (ha : grid m a) (hb : grid l b) : grid (m * l) (a * b) := by
  obtain ⟨⟨z,rfl⟩,hz⟩ := ha
  obtain ⟨⟨w,rfl⟩,hw⟩ := hb
  refine ⟨⟨z * w, by simp⟩, ?_⟩
  rw [abs_mul]
  exact mul_le_mul hz hw (abs_nonneg _) (le_trans (abs_nonneg _) hz)

theorem grid_sum {f : Idx → ℝ} {m : ℝ} (h : ∀ i, grid m (f i)) :
    grid (32 * m) (∑ i, f i) := by
  choose z hz using fun i => (h i).1
  refine ⟨⟨∑ i, z i, by simp only [hz, Int.cast_sum]⟩, ?_⟩
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun i _ => (h i).2)).trans (by simp [Idx])

theorem grid_D (i j : Idx) : grid 1 (Dr i j) := by
  refine ⟨⟨D i j, rfl⟩, ?_⟩
  rcases Dr_abs i j with hz|hz
  · simp [hz]
  · exact hz.le

variable {h : ℕ}
abbrev Block (h : ℕ) := Idx × Fin h
abbrev Small (h : ℕ) := Matrix (Fin h) (Fin h) ℝ

def row (x : Block h → ℝ) (i : Idx) : Fin h → ℝ := fun j => x (i,j)
def col (x : Block h → ℝ) (j : Fin h) : Idx → ℝ := fun i => x (i,j)

/-- Squared separation for the fixed alphabets. The target is scaled by √32. -/
def Separates (c : ℝ) (U : Small h) : Prop :=
  ∀ v w : Fin h → ℝ, (∀ j, grid 32 (v j)) → (∀ j, grid 1024 (w j)) →
    (h : ℝ) / 128 ≤ energy v →
    32 * c * h < energy (Real.sqrt 32 • (U *ᵥ v) - w)

def A (h : ℕ) := Dr ⊗ₖ (1 : Small h)
def S (h : ℕ) := (Dr * Drᵀ) ⊗ₖ (1 : Small h)

theorem S_eq (h : ℕ) : S h = A h * (A h)ᵀ := by
  simp only [S, A, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
    Matrix.one_mul]

theorem S_sq (h : ℕ) : S h * S h = (32 : ℝ) • S h := by
  unfold S
  rw [← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc,
    D_mul_transpose_mul Dr_sq Pr_Dr real_products, Matrix.smul_mul, smul_kronecker]

theorem R_eq {U : Small h} (hu : Uᵀ * U = 1) :
    (Dr ⊗ₖ U)ᵀ * (Dr ⊗ₖ U) = (A h)ᵀ * A h := by
  simp only [A, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
    hu, Matrix.one_mul]

theorem on_col (B : Matrix Idx Idx ℝ) (x : Block h → ℝ) (j : Fin h) :
    col ((B ⊗ₖ (1 : Small h)) *ᵥ x) j = B *ᵥ col x j := by
  funext i
  simp [col, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem on_row (U : Small h) (x : Block h → ℝ) (i : Idx) :
    row ((Dr ⊗ₖ U) *ᵥ x) i = U *ᵥ row (A h *ᵥ x) i := by
  funext j
  have he : row (A h *ᵥ x) i = fun l => (Dr *ᵥ col x l) i :=
    funext fun l => congrFun (on_col Dr x l) i
  rw [he]
  simp only [row, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, col, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem row_grids (x : Block h → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    {t : ℝ} (ht : t = 1 ∨ t = -1) (i : Idx) (j : Fin h) :
    grid 32 (row (A h *ᵥ x) i j) ∧ grid 1024 (row (t • (S h *ᵥ x)) i j) := by
  have hd (a b : Idx) : grid 32 ((Dr * Drᵀ) a b) := by
    simpa only [one_mul, mul_one, Matrix.mul_apply, transpose_apply] using
      grid_sum (fun l => grid_mul (grid_D a l) (grid_D b l))
  have hv : grid 32 ((Dr *ᵥ col x j) i) := by
    simpa only [mul_one, col, mulVec, dotProduct] using
      grid_sum (fun l => grid_mul (grid_D i l) (grid_sign (hx (l,j))))
  have hw : grid 1024 (t * (((Dr * Drᵀ) *ᵥ col x j) i)) := by
    convert grid_mul (grid_sign ht)
      (grid_sum (fun l => grid_mul (hd i l) (grid_sign (hx (l,j))))) using 1
    · norm_num
    · rfl
  rw [← on_col] at hv hw
  exact ⟨hv,hw⟩

theorem energy_rows (x : Block h → ℝ) : energy x = ∑ i, energy (row x i) := by
  simp only [energy_sum, row, Fintype.sum_prod_type]

theorem energy_cols (B : Matrix Idx Idx ℝ) (x : Block h → ℝ) :
    energy ((B ⊗ₖ (1 : Small h)) *ᵥ x) = ∑ j, energy (B *ᵥ col x j) := by
  have e (y : Block h → ℝ) : energy y = ∑ j, energy (col y j) := by
    simp only [energy_sum, col, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [e]
  simp only [on_col]
end
end SignGap
