module

public import Separation.Swaps
public import Separation.Mixer
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

/-! The final signed-permutation transform is a normalized Hadamard matrix. -/

@[expose] public section

namespace SignBlock
open Matrix SignMixer SignSwaps
noncomputable section

abbrev Index (m l : ℕ) := Fin m × Fin l

variable {m l : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin l) (Fin l) ℝ}

/-- Apply U in each stream, permute and sign the streams independently,
then apply R simultaneously to the tuples at each position. -/
def block (R : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin l) (Fin l) ℝ)
    (ω : Outcome m l) : Matrix (Index m l) (Index m l) ℝ :=
  Matrix.of fun p q => R p.1 q.1 * signed 1 ((ω q.1).2 p.2) * U ((ω q.1).1 p.2) q.2

theorem sign_sq (b : Bool) : signed 1 b * signed 1 b = 1 := by
  cases b <;> simp [signed]

theorem sign_abs (b : Bool) : |signed 1 b| = 1 := by
  cases b <;> simp [signed]

theorem sign_mul (x : ℝ) (b : Bool) : signed 1 b * x = signed x b := by
  cases b <;> simp [signed]

theorem block_abs (hR : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (hU : ∀ t u, |U t u| = (Real.sqrt l)⁻¹)
    (ω : Outcome m l) (p q : Index m l) :
    |block R U ω p q| = (Real.sqrt (m * l : ℕ))⁻¹ := by
  simp only [block, Matrix.of_apply, abs_mul, hR, hU, sign_abs, mul_one,
    Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), _root_.mul_inv_rev]
  ring

/-- Pointwise agreement with the same signed tuples tested by the mixer. -/
theorem block_action (R : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin l) (Fin l) ℝ)
    (ω : Outcome m l) (x : Index m l → ℝ) (i : Fin m) (t : Fin l) :
    (block R U ω *ᵥ x) (i,t) =
    (R *ᵥ tuple (fun j => U *ᵥ (fun u => x (j,u))) ω t) i := by
  simp only [block, Matrix.of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    tuple]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [← sign_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem block_orthogonal (hR : Rᵀ * R = 1) (hU : Uᵀ * U = 1)
    (ω : Outcome m l) : (block R U ω)ᵀ * block R U ω = 1 := by
  ext ⟨j,u⟩ ⟨k,v⟩
  let b (j : Fin m) (u t : Fin l) := signed 1 ((ω j).2 t) * U ((ω j).1 t) u
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hcol (t : Fin l) :
      (∑ i : Fin m, (block R U ω)ᵀ (j,u) (i,t) * block R U ω (i,t) (k,v)) =
        (1 : Matrix (Fin m) (Fin m) ℝ) j k * (b j u t * b k v t) := by
    rw [← hR, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [block, Matrix.of_apply, Matrix.transpose_apply, b]
    ring
  simp only [hcol]
  by_cases hj : j = k
  · subst k
    have hb (t : Fin l) : b j u t * b j v t = U ((ω j).1 t) u * U ((ω j).1 t) v := by
      unfold b
      rw [mul_mul_mul_comm, sign_sq, one_mul]
    simp only [Matrix.one_apply_eq, one_mul, hb]
    rw [Equiv.sum_comp (ω j).1 (fun t => U t u * U t v)]
    have he := congrArg (fun M : Matrix (Fin l) (Fin l) ℝ => M u v) hU
    simpa [Matrix.mul_apply, Matrix.one_apply] using he
  · simp [hj]

/-- Squared distances are preserved by each orthogonal factor. -/
theorem distance_sq (hR : Rᵀ * R = 1) (x y : Fin m → ℝ) :
    (∑ i, ((R *ᵥ x) i - (R *ᵥ y) i)^2) = ∑ j, (x j - y j)^2 := by
  have he (u : Fin m → ℝ) : (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ u := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec, hR, one_mulVec]
  simpa only [mulVec_sub, dotProduct, Pi.sub_apply, sq] using he (x - y)

/-- Mixing the streams and applying R preserves the total rounding error. -/
theorem mix_distance_sq (hR : Rᵀ * R = 1)
    (ω : Outcome m l) (u w : Fin m → Fin l → ℝ) :
    (∑ t, ∑ i, ((R *ᵥ tuple u ω t) i - (R *ᵥ tuple w ω t) i)^2) =
    ∑ j, ∑ s, (u j s - w j s)^2 := by
  simp only [distance_sq hR]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp (ω j).1 (fun s => (u j s - w j s)^2)]
  apply Finset.sum_congr rfl
  intro t _
  cases hb : (ω j).2 t <;> simp [tuple, signed, hb]; ring

/-- Reindex the residual on the product into the convention of the mixer. -/
theorem block_error (R : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin l) (Fin l) ℝ)
    (ω : Outcome m l) (x y : Index m l → ℝ) :
    (∑ p, ((block R U ω *ᵥ x) p - y p)^2) =
    ∑ t, ∑ i, ((R *ᵥ tuple (fun j => U *ᵥ (fun s => x (j,s))) ω t) i - y (i,t))^2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [block_action]

/-- Transfer the mixer's lower bound for a rounded candidate to an actual input.
The two additive allowances are for the rounding and the target distance. -/
theorem transfer_gap (hR : Rᵀ * R = 1) (U : Matrix (Fin l) (Fin l) ℝ)
    (ω : Outcome m l) (x y : Index m l → ℝ) (w : Fin m → Fin l → ℝ) {a b : ℝ}
    (hround : (∑ j, ∑ s, ((U *ᵥ (fun u => x (j,u))) s - w j s)^2) ≤ a)
    (hgap : 2 * a + 2 * b <
      ∑ t, ∑ i, ((R *ᵥ tuple w ω t) i - y (i,t))^2) :
    b < ∑ p, ((block R U ω *ᵥ x) p - y p)^2 := by
  let u := fun j => U *ᵥ (fun s => x (j,s))
  rw [block_error]
  have hdist := (mix_distance_sq hR ω u w).trans_le hround
  have htri :
      (∑ t, ∑ i, ((R *ᵥ tuple w ω t) i - y (i,t))^2) ≤
      2 * (∑ t, ∑ i, ((R *ᵥ tuple u ω t) i - (R *ᵥ tuple w ω t) i)^2) +
      2 * (∑ t, ∑ i, ((R *ᵥ tuple u ω t) i - y (i,t))^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro i _
    linarith only [sq_nonneg
      (2 * (R *ᵥ tuple u ω t) i - (R *ᵥ tuple w ω t) i - y (i,t))]
  change b < ∑ t, ∑ i, ((R *ᵥ tuple u ω t) i - y (i,t))^2
  linarith only [hdist, hgap, htri]

/-- Undo R at each position, then undo the signed permutations. -/
def unmix (R : Matrix (Fin m) (Fin m) ℝ) (ω : Outcome m l)
    (y : Index m l → ℝ) (j : Fin m) (s : Fin l) : ℝ :=
  let t := (ω j).1.symm s
  signed ((Rᵀ *ᵥ (fun i => y (i,t))) j) ((ω j).2 t)

theorem unmix_action (hR : Rᵀ * R = 1) (ω : Outcome m l)
    (y : Index m l → ℝ) (t : Fin l) :
    R *ᵥ tuple (unmix R ω y) ω t = fun i => y (i,t) := by
  have he : tuple (unmix R ω y) ω t = Rᵀ *ᵥ (fun i => y (i,t)) := by
    funext j
    simp only [tuple, unmix, Equiv.symm_apply_apply]
    cases h : (ω j).2 t <;> simp [signed]
  rw [he, mulVec_mulVec, mul_eq_one_comm.mp hR, one_mulVec]

theorem inverse_error (hR : Rᵀ * R = 1) (U : Matrix (Fin l) (Fin l) ℝ)
    (ω : Outcome m l) (x y : Index m l → ℝ) :
    (∑ j, ∑ s, ((U *ᵥ (fun u => x (j,u))) s - unmix R ω y j s)^2) =
      ∑ p, ((block R U ω *ᵥ x) p - y p)^2 := by
  rw [block_error, ← mix_distance_sq hR ω (fun j => U *ᵥ (fun s => x (j,s))) (unmix R ω y)]
  simp only [unmix_action hR]

/-- A small total output error supplies an admissible inverse-alphabet word
with the same error allowance in every individual stream. -/
theorem inverse_small_error {E F : Finset ℝ} (hR : Rᵀ * R = 1)
    (hsym : ∀ z ∈ E, -z ∈ E)
    (htarget : ∀ v : Fin m → ℝ, (∀ i, v i ∈ F) → ∀ j, (Rᵀ *ᵥ v) j ∈ E)
    (U : Matrix (Fin l) (Fin l) ℝ) (ω : Outcome m l) (x y : Index m l → ℝ)
    (hy : ∀ p, y p ∈ F) {b : ℝ} (hb : (∑ p, ((block R U ω *ᵥ x) p - y p)^2) ≤ b)
    (j : Fin m) :
    ∃ w : Fin l → ℝ, (∀ s, w s ∈ E) ∧
      (∑ s, ((U *ᵥ (fun u => x (j,u))) s - w s)^2) ≤ b := by
  refine ⟨unmix R ω y j, ?_, ?_⟩
  · intro s
    let t := (ω j).1.symm s
    exact signed_mem hsym (htarget (fun i => y (i,t)) (fun i => hy (i,t)) j) _
  · rw [← inverse_error hR U ω x y] at hb
    refine le_trans ?_ hb
    exact Finset.single_le_sum (f := fun k =>
      ∑ s, ((U *ᵥ (fun u => x (k,u))) s - unmix R ω y k s)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end
end SignBlock
