module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Binary normalized transforms. The true bit is the left child on input and
the sum coordinate on output. The paired right child uses the permutation σ. -/

@[expose] public section

namespace SignBinary
open Matrix
noncomputable section

variable {α ι : Type} {s : ℕ}

/-- The two real output coordinates from a paired sample. -/
def merge (σ : Equiv.Perm ι) (u v : ι → ℝ) (p : ι × Bool) : ℝ :=
  (u p.1 + if p.2 then v (σ p.1) else -v (σ p.1)) / Real.sqrt 2

def mergeMatrix (σ : Equiv.Perm ι) (U V : Matrix ι α ℝ) :
    Matrix (ι × Bool) (Bool × α) ℝ :=
  Matrix.of fun p q =>
    (if q.1 then U p.1 q.2 else if p.2 then V (σ p.1) q.2 else -V (σ p.1) q.2) /
      Real.sqrt 2

/-- Apply the two partial transforms without yet pairing the outputs. -/
def prefixMatrix (U V : Matrix ι α ℝ) : Matrix (Bool × ι) (Bool × α) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if p.1 then U p.2 q.2 else V p.2 q.2) else 0

def leftLabel (z : ι × Bool → ℤ) (i : ι) : ℤ := z (i,true) + z (i,false)

def rightLabel (σ : Equiv.Perm ι) (z : ι × Bool → ℤ) (i : ι) : ℤ :=
  z (σ.symm i,true) - z (σ.symm i,false)

variable {U V : Matrix ι α ℝ}

theorem merge_abs (σ : Equiv.Perm ι)
    (hU : ∀ i j, |U i j| = (Real.sqrt s)⁻¹)
    (hV : ∀ i j, |V i j| = (Real.sqrt s)⁻¹)
    (p : ι × Bool) (q : Bool × α) :
    |mergeMatrix σ U V p q| = (Real.sqrt (s * 2 : ℕ))⁻¹ := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨c,j⟩
  cases b <;> cases c <;>
    simp [mergeMatrix, abs_of_nonneg (Real.sqrt_nonneg _), hU, hV,
      Real.sqrt_mul (Nat.cast_nonneg s), div_eq_mul_inv, mul_comm]

variable [Fintype α]

theorem merge_action (σ : Equiv.Perm ι) (U V : Matrix ι α ℝ) (x : Bool × α → ℝ) :
    mergeMatrix σ U V *ᵥ x =
      merge σ (U *ᵥ fun j => x (true,j)) (V *ᵥ fun j => x (false,j)) := by
  funext ⟨i,b⟩
  cases b <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      mergeMatrix, Matrix.of_apply, merge, Bool.false_eq_true, ite_true, ite_false,
      div_mul_eq_mul_div, neg_mul] <;>
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib] <;> ring

theorem prefix_action (U V : Matrix ι α ℝ) (x : Bool × α → ℝ) :
    prefixMatrix U V *ᵥ x =
      fun p => if p.1 then (U *ᵥ fun j => x (true,j)) p.2
                else (V *ᵥ fun j => x (false,j)) p.2 := by
  funext ⟨b,i⟩
  cases b <;> simp [prefixMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

variable [Fintype ι] [DecidableEq α]

omit [Fintype α] in
theorem prefix_orthogonal (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (prefixMatrix U V)ᵀ * prefixMatrix U V = 1 := by
  ext ⟨b,j⟩ ⟨c,k⟩
  have h (W : Matrix ι α ℝ) (hw : Wᵀ * W = 1) :
      ∑ i, W i j * W i k = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      using congrArg (fun B : Matrix α α ℝ => B j k) hw
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      prefixMatrix, h U hU, h V hV]

omit [Fintype α] in
theorem merge_orthogonal (σ : Equiv.Perm ι) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (mergeMatrix σ U V)ᵀ * mergeMatrix σ U V = 1 := by
  ext ⟨b,j⟩ ⟨c,k⟩
  have h (W : Matrix ι α ℝ) (hw : Wᵀ * W = 1) :
      ∑ i, W i j * W i k = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      using congrArg (fun B : Matrix α α ℝ => B j k) hw
  have hperm : (∑ i, V (σ i) j * V (σ i) k) = if j = k then 1 else 0 :=
    (Equiv.sum_comp σ (fun i => V i j * V i k)).trans (h V hV)
  have hrow (i : ι) :
      (∑ d : Bool, mergeMatrix σ U V (i,d) (b,j) * mergeMatrix σ U V (i,d) (c,k)) =
      if b = c then (if b then U i j * U i k else V (σ i) j * V (σ i) k) else 0 := by
    cases b <;> cases c <;>
      simp only [Fintype.sum_bool, mergeMatrix, Matrix.of_apply, Bool.false_eq_true,
        Bool.true_eq_false, ite_true, ite_false, div_mul_div_comm,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, hrow]
  cases b <;> cases c <;> simp [Matrix.one_apply, h U hU, hperm]


private theorem pair_error (x y a b d : ℝ) :
    ((x + y) / Real.sqrt 2 - d * a)^2 + ((x + -y) / Real.sqrt 2 - d * b)^2 =
      (x - d / Real.sqrt 2 * (a + b))^2 + (y - d / Real.sqrt 2 * (a - b))^2 := by
  have he : (Real.sqrt 2)⁻¹ ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  simp only [div_eq_mul_inv]
  ring_nf
  rw [he]
  ring

omit [Fintype α] [DecidableEq α] in
/-- The inverse labels remain integral after one common rescaling by 1/√2.
The permutation acts on indices of the right child only. -/
theorem merge_inverse_error (σ : Equiv.Perm ι) (u v : ι → ℝ)
    (z : ι × Bool → ℤ) (d : ℝ) :
    (∑ p, (merge σ u v p - d * z p)^2) =
      (∑ i, (u i - d / Real.sqrt 2 * leftLabel z i)^2) +
      (∑ i, (v i - d / Real.sqrt 2 * rightLabel σ z i)^2) := by
  rw [Fintype.sum_prod_type,
    ← Equiv.sum_comp σ (fun i => (v i - d / Real.sqrt 2 * rightLabel σ z i)^2),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, merge, Bool.false_eq_true, ite_true, ite_false,
    leftLabel, rightLabel, Equiv.symm_apply_apply, Int.cast_add, Int.cast_sub]
  exact pair_error _ _ _ _ _

omit [DecidableEq α] in
theorem inverse_error (σ : Equiv.Perm ι) (U V : Matrix ι α ℝ)
    (x : Bool × α → ℝ) (z : ι × Bool → ℤ) (d : ℝ) :
    (∑ p, ((mergeMatrix σ U V *ᵥ x) p - d * z p)^2) =
      (∑ i, ((U *ᵥ (fun j => x (true,j))) i - d / Real.sqrt 2 * leftLabel z i)^2) +
      (∑ i, ((V *ᵥ (fun j => x (false,j))) i - d / Real.sqrt 2 * rightLabel σ z i)^2) := by
  rw [merge_action, merge_inverse_error]

omit [DecidableEq α] in
/-- At a common stopping level the two squared approximation errors add. -/
theorem prefix_error (U V : Matrix ι α ℝ) (x : Bool × α → ℝ) (y : Bool × ι → ℝ) :
    (∑ p, ((prefixMatrix U V *ᵥ x) p - y p)^2) =
      (∑ i, ((U *ᵥ (fun j => x (true,j))) i - y (true,i))^2) +
      (∑ i, ((V *ᵥ (fun j => x (false,j))) i - y (false,i))^2) := by
  rw [prefix_action, Fintype.sum_prod_type, Fintype.sum_bool]
  simp

omit [Fintype α] [DecidableEq α] in
/-- Counting nonzero labels commutes with joining two disjoint prefixes. -/
theorem prefix_support {K : Type} [Zero K] [DecidableEq K] (y : Bool × ι → K) :
    (Finset.univ.filter fun p => y p ≠ 0).card =
      (Finset.univ.filter fun i => y (true,i) ≠ 0).card +
      (Finset.univ.filter fun i => y (false,i) ≠ 0).card := by
  have aux {J : Type} [Fintype J] (f : J → K) :
      (Finset.univ.filter fun p => f p ≠ 0).card =
      ∑ p, if f p ≠ 0 then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [aux y, Fintype.sum_prod_type, Fintype.sum_bool, aux (fun i => y (true,i)),
    aux (fun i => y (false,i))]

omit [Fintype α] [Fintype ι] [DecidableEq α] in
theorem inverse_label_bounds (σ : Equiv.Perm ι) {z : ι × Bool → ℤ} {K : ℤ}
    (hz : ∀ p, |z p| ≤ K) (i : ι) :
    |leftLabel z i| ≤ 2 * K ∧ |rightLabel σ z i| ≤ 2 * K := by
  rw [two_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add (hz _) (hz _)),
    (abs_sub _ _).trans (add_le_add (hz _) (hz _))⟩

end
end SignBinary
