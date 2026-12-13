module

public import Separation.Binary
public import Separation.Forest
public import Separation.Weight

/-! Reindex a binary step on two copies of Fin n by Fin (n * 2). -/

@[expose] public section
noncomputable section
namespace SignStage

open Matrix Finset SignBinary SignForest SignDyadic SignMagnitude

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ} {D : Type}

def inputs (n : ℕ) : Bool × Fin n ≃ Fin (n*2) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

def outputs (n : ℕ) : Fin n × Bool ≃ Fin (n*2) :=
  Fintype.equivFinOfCardEq (by simp)

def halves (n : ℕ) (D : Type) :
    (Fin (n*2) → D) ≃ (Fin n → D) × (Fin n → D) :=
  (Equiv.arrowCongr (inputs n).symm (Equiv.refl D)).trans
    ((Equiv.curry Bool (Fin n) D).trans
      ((Equiv.boolArrowEquivProd (Fin n → D)).trans (Equiv.prodComm _ _)))

theorem halves_left (x : Fin (n*2) → D) :
    (halves n D x).1 = fun j => x (inputs n (true,j)) := rfl

theorem halves_right (x : Fin (n*2) → D) :
    (halves n D x).2 = fun j => x (inputs n (false,j)) := rfl

def combine (σ : Equiv.Perm (Fin n)) (U : Mat n) : Mat (n*2) :=
  reindex (outputs n) (inputs n) (mergeMatrix σ U U)

def duplicate (V : Mat n) : Mat (n*2) :=
  reindex (inputs n) (inputs n) (prefixMatrix V V)

private theorem ortho {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]
    {U : Matrix ι α ℝ} (h : Uᵀ * U = 1) (e : ι ≃ Fin n) (f : α ≃ Fin n) :
    (reindex e f U)ᵀ * reindex e f U = 1 := by
  rw [reindex_apply, transpose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]

theorem combine_ortho (σ : Equiv.Perm (Fin n)) {U : Mat n} (h : Uᵀ * U = 1) :
    (combine σ U)ᵀ * combine σ U = 1 :=
  ortho (merge_orthogonal σ h h) _ _

theorem duplicate_ortho {V : Mat n} (h : Vᵀ * V = 1) :
    (duplicate V)ᵀ * duplicate V = 1 :=
  ortho (prefix_orthogonal h h) _ _

theorem combine_abs (σ : Equiv.Perm (Fin n)) {U : Mat n}
    (h : ∀ i j, |U i j| = (Real.sqrt n)⁻¹) (i j : Fin (n*2)) :
    |combine σ U i j| = (Real.sqrt (n*2 : ℕ))⁻¹ :=
  merge_abs σ h h ((outputs n).symm i) ((inputs n).symm j)

theorem H_comp {α ι : Type} [Fintype α] [Fintype ι] (e : α ≃ ι) (z : ι → ℤ) :
    H (z ∘ e) = H z := by
  unfold H signedEntropy entropy
  rw [Fintype.card_congr e]
  congr 1
  let E := Equiv.prodCongr e (Equiv.refl (Bool × Bool))
  apply Fintype.sum_equiv E
  intro i
  refine congrArg₂ (· * ·) rfl (congrArg Real.log ?_)
  unfold mass
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

theorem combine_error (σ : Equiv.Perm (Fin n)) (U : Mat n) (d : ℝ)
    (x : Fin (n*2) → ℝ) (z : Fin (n*2) → ℤ) :
    residual d (combine σ U *ᵥ x) z =
      residual (d/Real.sqrt 2) (U *ᵥ (halves n ℝ x).1) (left (z ∘ outputs n)) +
      residual (d/Real.sqrt 2) (U *ᵥ (halves n ℝ x).2) (right (z ∘ outputs n) σ) := by
  unfold SignMagnitude.residual combine
  rw [reindex_apply, submatrix_mulVec_equiv, ← Equiv.sum_comp (outputs n)]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  exact inverse_error σ U U (x ∘ inputs n) (z ∘ outputs n) d

end SignStage
end
