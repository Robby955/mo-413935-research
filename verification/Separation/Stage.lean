module

public import Separation.Doubling
public import Separation.Cover

/-! The inductive invariant for the rare-input construction. Each stage records
one full normalized transform, one orthogonal map per earlier level, and a
single real cost for each input. The cost is independent of the target labels. -/

@[expose] public section
noncomputable section
namespace SignStage
open Matrix Finset SignForest SignMagnitude SignCover
variable {n k K : ℕ} {D : Finset ℝ} {d δ r η B : ℝ}

def readWord (x : Fin n → ↥D) : Fin n → ℝ := fun i => (x i).val

def Good (D : Finset ℝ) (n k K : ℕ) (d δ r η B : ℝ) : Prop :=
  ∃ (U : Mat n) (V : Fin k → Mat n) (p : (Fin n → ↥D) → ℝ),
    Uᵀ * U = 1 ∧ (∀ i j, |U i j| = (Real.sqrt n)⁻¹) ∧
    (∀ t, (V t)ᵀ * V t = 1) ∧
    (∑ x, Real.exp (p x) ≤ Real.exp (((D.card : ℝ) + η)*n)) ∧
    ∀ x z, (∀ i, |z i| ≤ (K : ℤ)) →
      (∑ t, load r (V t *ᵥ readWord x)) ≤
        4*δ*k*n + (8/δ^2)*(2*p x + (n : ℝ)*H z) +
          B * residual d (U *ᵥ readWord x) z

theorem base (D : Finset ℝ) (K : ℕ) (d δ r : ℝ) (hη : 0 < η) (U : Mat n)
    (ho : Uᵀ * U = 1) (hu : ∀ i j, |U i j| = (Real.sqrt n)⁻¹) :
    Good D n 0 K d δ r η 0 := by
  refine ⟨U, Fin.elim0, fun _ => 0, ho, hu, fun i => Fin.elim0 i, ?_, ?_⟩
  · simp only [Real.exp_zero, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith only [hη, Real.add_one_le_exp ((D.card : ℝ) + η)]) _
  · intro x z _
    simp only [sum_of_isEmpty, Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero]
    have hh := H_nonneg z
    positivity

theorem duplicate_load (r : ℝ) (V : Mat n) (x : Fin (n*2) → ℝ) :
    load r (duplicate V *ᵥ x) = load r (V *ᵥ (halves n ℝ x).1) +
      load r (V *ᵥ (halves n ℝ x).2) := by
  unfold duplicate
  rw [reindex_apply, submatrix_mulVec_equiv]
  refine Eq.trans ?_ (prefix_load r V V (x ∘ inputs n))
  unfold load
  exact Equiv.sum_comp (inputs n).symm
    (fun i => if r < |(SignBinary.prefixMatrix V V *ᵥ (x ∘ inputs n)) i| then (1:ℝ) else 0)

/-- One extra stopping level, with two copies of each earlier one. -/
def extend (U : Mat n) (V : Fin k → Mat n) : Fin (k+1) → Mat (n*2) :=
  Fin.cons (duplicate U) (fun i => duplicate (V i))

theorem extend_ortho {U : Mat n} {V : Fin k → Mat n}
    (ho : Uᵀ * U = 1) (hv : ∀ t, (V t)ᵀ * V t = 1) (i : Fin (k+1)) :
    (extend U V i)ᵀ * extend U V i = 1 := by
  cases i using Fin.cases with
  | zero => simpa [extend] using duplicate_ortho ho
  | succ j => simpa [extend] using duplicate_ortho (hv j)

theorem extend_load (r : ℝ) (U : Mat n) (V : Fin k → Mat n) (x : Fin (n*2) → ℝ) :
    (∑ t, load r (extend U V t *ᵥ x)) =
      load r (U *ᵥ (halves n ℝ x).1) + load r (U *ᵥ (halves n ℝ x).2) +
      ((∑ t, load r (V t *ᵥ (halves n ℝ x).1)) +
       (∑ t, load r (V t *ᵥ (halves n ℝ x).2))) := by
  rw [Fin.sum_univ_succ]
  simp only [extend, Fin.cons_zero, Fin.cons_succ, duplicate_load, sum_add_distrib]

end SignStage
end
