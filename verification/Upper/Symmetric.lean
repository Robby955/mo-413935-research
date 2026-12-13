module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! Symmetric normalized Hadamard matrices at all orders 12^b · 2^t. -/

namespace SignLift

open Matrix
open scoped Kronecker

private def HasSymmetricSigns (n : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = A ∧ Aᵀ * A = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    ∀ i j, |A i j| = 1

/-- Pass a finite integer check to a real matrix identity. -/
private theorem of_integer_signs {n : ℕ} (S : Fin n → Fin n → ℤ)
    (h : ∀ i j, S j i = S i j ∧ (S i j = 1 ∨ S i j = -1) ∧
      ((List.finRange n).map (fun l => S l i * S l j)).sum =
        (if i = j then (n : ℤ) else 0)) : HasSymmetricSigns n := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (S i j : ℝ)
  refine ⟨A, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    exact congrArg (fun z : ℤ => (z : ℝ)) (h i j).1
  · apply Matrix.ext
    intro i j
    have hij : ∑ l, S l i * S l j = (if i = j then (n : ℤ) else 0) := by
      rw [Fin.sum_univ_def]
      exact (h i j).2.2
    rw [Matrix.mul_apply]
    change (∑ l, (S l i : ℝ) * (S l j : ℝ)) = _
    simp only [← Int.cast_mul, ← Int.cast_sum,
      hij, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  · intro i j
    rcases (h i j).2.1 with hs | hs <;> simp [A, hs]

private theorem order_one : HasSymmetricSigns 1 := by
  apply of_integer_signs (fun _ _ => 1)
  decide +kernel

private theorem order_two : HasSymmetricSigns 2 := by
  apply of_integer_signs (fun i j => if i = 1 ∧ j = 1 then -1 else 1)
  decide +kernel

/-- Index zero is infinity. The nonzero squares modulo five are 1 and 4. -/
private def conference (i j : ℕ) : ℤ :=
  if i = j then 0
  else if i = 0 ∨ j = 0 then 1
  else if (i + 5 - j) % 5 = 1 ∨ (i + 5 - j) % 5 = 4 then 1 else -1

/-- The four blocks are C + I, C - I, C - I, and -(C + I). -/
private def twelve (i j : Fin 12) : ℤ :=
  let a := i.val % 6
  let b := j.val % 6
  let c := conference a b
  let d : ℤ := if a = b then 1 else 0
  if i.val < 6 then
    if j.val < 6 then c + d else c - d
  else
    if j.val < 6 then c - d else -(c + d)

private theorem order_twelve : HasSymmetricSigns 12 := by
  apply of_integer_signs twelve
  decide +kernel

private theorem tensor {m n : ℕ} (hm : HasSymmetricSigns m) (hn : HasSymmetricSigns n) :
    HasSymmetricSigns (m * n) := by
  obtain ⟨A, hA, hA2, hAs⟩ := hm
  obtain ⟨B, hB, hB2, hBs⟩ := hn
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  refine ⟨reindex e e (A ⊗ₖ B), ?_, ?_, ?_⟩
  · rw [transpose_reindex, ← kroneckerMap_transpose, hA, hB]
  · rw [transpose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv,
      ← kroneckerMap_transpose, ← mul_kronecker_mul, hA2, hB2, smul_kronecker,
      kronecker_smul, one_kronecker_one, smul_smul, Nat.cast_mul]
    change ((m : ℝ) * n) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ).submatrix
      e.symm e.symm = _
    rw [submatrix_one_equiv]
  · intro i j
    rw [reindex_apply, submatrix_apply]
    obtain ⟨a, b⟩ := e.symm i
    obtain ⟨c, d⟩ := e.symm j
    rw [kronecker_apply, abs_mul, hAs, hBs, one_mul]

private theorem power {m : ℕ} (hm : HasSymmetricSigns m) (l : ℕ) :
    HasSymmetricSigns (m ^ l) := by
  induction l with
  | zero => rw [pow_zero]; exact order_one
  | succ l ih => rw [pow_succ]; exact tensor ih hm

private theorem normalize {n : ℕ} (hn : 0 < n) (ha : HasSymmetricSigns n) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, Hᵀ = H ∧ Hᵀ * H = 1 ∧
      ∀ i j, |H i j| = (Real.sqrt n)⁻¹ := by
  obtain ⟨A, hA, hA2, hs⟩ := ha
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨(Real.sqrt n)⁻¹ • A, ?_, ?_, ?_⟩
  · rw [transpose_smul, hA]
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hn'.le, hA2, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul]
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      hs, mul_one]

/-- Symmetric orthogonal sign transforms at every order in the multiplicative family. -/
theorem symmetric_exists (b t : ℕ) :
    ∃ H : Matrix (Fin (12 ^ b * 2 ^ t)) (Fin (12 ^ b * 2 ^ t)) ℝ,
      Hᵀ = H ∧ Hᵀ * H = 1 ∧
      ∀ i j, |H i j| = (Real.sqrt (12 ^ b * 2 ^ t : ℕ))⁻¹ :=
  normalize (by positivity) (tensor (power order_twelve b) (power order_two t))

end SignLift
