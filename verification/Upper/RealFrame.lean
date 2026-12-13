module

public import Frame
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Real matrix consequences of the order-32 integer certificate in Frame. -/

open scoped Matrix

namespace Frame

def Dr : Matrix Idx Idx ℝ := fun i j => (D i j : ℝ)
def Pr : Matrix Idx Idx ℝ := fun i j => (P i j : ℝ)

theorem Pr_symm : Prᵀ = Pr := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun z : ℤ => (z : ℝ)) (support j i).2.1

theorem real_support (i j : Idx) : |Pr i j| + |Dr i j| + |Dr j i| = 1 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (support i j).2.2
  simpa only [Dr, Pr, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one] using h

private theorem abs_of_entry {x : ℤ} (h : x.natAbs ≤ 1) :
    (x : ℝ) = 0 ∨ |(x : ℝ)| = 1 := by
  have hx : x.natAbs = 0 ∨ x.natAbs = 1 := by omega
  rcases hx with hx | hx
  · left
    rw [Int.natAbs_eq_zero.mp hx, Int.cast_zero]
  · right
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℝ)) hx

theorem Dr_abs (i j : Idx) : Dr i j = 0 ∨ |Dr i j| = 1 := by
  apply abs_of_entry (x := D i j)
  have h := (support i j).2.2
  omega

theorem Pr_abs (i j : Idx) : Pr i j = 0 ∨ |Pr i j| = 1 := by
  apply abs_of_entry (x := P i j)
  have h := (support i j).2.2
  omega

theorem Dr_sign (i j : Idx) : Dr i j = 0 ∨ Dr i j = 1 ∨ Dr i j = -1 :=
  (Dr_abs i j).imp_right (abs_eq zero_le_one).mp

theorem Pr_sign (i j : Idx) : Pr i j = 0 ∨ Pr i j = 1 ∨ Pr i j = -1 :=
  (Pr_abs i j).imp_right (abs_eq zero_le_one).mp

private def castMat (A : Mat) : Matrix Idx Idx ℝ := fun i j => (A i j : ℝ)

private theorem cast_mul (A B : Mat) (i j : Idx) :
    (castMat A * castMat B) i j = (mul A B i j : ℝ) := by
  have h : mul A B i j = ∑ l, A i l * B l j := by
    rw [Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
    rfl
  rw [Matrix.mul_apply, h, Int.cast_sum]
  simp only [castMat, Int.cast_mul]

private theorem zero_product (A B : Mat) (h : ∀ i j, mul A B i j = 0) :
    castMat A * castMat B = 0 := by
  apply Matrix.ext
  intro i j
  rw [cast_mul, h, Int.cast_zero]
  rfl

theorem Dr_sq : Dr * Dr = 0 :=
  zero_product D D (fun i j => (products i j).1)

theorem Dr_Pr : Dr * Pr = 0 :=
  zero_product D P (fun i j => (products i j).2.2.1)

theorem Pr_Dr : Pr * Dr = 0 :=
  zero_product P D (fun i j => (products i j).2.1)

theorem real_products :
    Dr * Drᵀ + Drᵀ * Dr + Pr * Pr = (32 : ℝ) • (1 : Matrix Idx Idx ℝ) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change (castMat D * castMat T) i j + (castMat T * castMat D) i j +
    (castMat P * castMat P) i j = _
  rw [cast_mul, cast_mul, cast_mul, ← Int.cast_add, ← Int.cast_add, (products i j).2.2.2]
  split <;> simp

private def castVec (x : Vec) : Idx → ℝ := fun i => (x i : ℝ)

private theorem lift_sign {z : Idx → ℝ} (hz : ∀ i, z i = 1 ∨ z i = -1) :
    ∃ x : Vec, (∀ i, x i = 1 ∨ x i = -1) ∧ castVec x = z := by
  let x : Vec := fun i => if z i = 1 then 1 else -1
  refine ⟨x, ?_, ?_⟩
  · intro i
    unfold x
    split <;> simp
  · funext i
    by_cases hi : z i = 1
    · simp [castVec, x, hi]
    · simpa only [castVec, x, ite_eq_right hi, Int.cast_neg, Int.cast_one] using
        ((hz i).resolve_left hi).symm

private def intMulVec (A : Mat) (x : Vec) : Vec := fun i => ∑ j, A i j * x j

private theorem cast_mulVec (A : Mat) (x : Vec) :
    castMat A *ᵥ castVec x = castVec (intMulVec A x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, castMat, castVec, intMulVec, Int.cast_sum, Int.cast_mul]

/-- A sign vector cannot be killed by both rectangular parts of the frame.
The frame identity would supply the integer witness y = P x to the excluded equation. -/
theorem sign_kernel (z : Idx → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) :
    ¬ (Dr *ᵥ z = 0 ∧ Drᵀ *ᵥ z = 0) := by
  intro h
  have hz' := congrArg (fun M : Matrix Idx Idx ℝ => M *ᵥ z) real_products
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h.1, h.2, Matrix.mulVec_zero,
    zero_add, Matrix.smul_mulVec, Matrix.one_mulVec] at hz'
  obtain ⟨x, hx, rfl⟩ := lift_sign hz
  change castMat P *ᵥ (castMat P *ᵥ castVec x) = (32 : ℝ) • castVec x at hz'
  rw [cast_mulVec, cast_mulVec] at hz'
  apply excludes_sign x (intMulVec P x) hx
  intro i
  rw [← Fin.sum_univ_def]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_ofNat]
  exact (congrFun hz' i).symm

/-- The real image of the symmetric part of the frame contains no sign vector. -/
theorem real_excludes_sign (y : Idx → ℝ) :
    ¬ ∀ i, (Pr *ᵥ y) i = 1 ∨ (Pr *ᵥ y) i = -1 := by
  intro h
  have ht := congrArg Matrix.transpose Pr_Dr
  rw [Matrix.transpose_mul, Pr_symm, Matrix.transpose_zero] at ht
  apply sign_kernel (Pr *ᵥ y) h
  constructor
  · rw [Matrix.mulVec_mulVec, Dr_Pr, Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec, ht, Matrix.zero_mulVec]

private theorem cast_energy (x : Vec) (hx : castVec x ≠ 0) :
    1 ≤ ∑ i, (castVec x i) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i ≠ 0 := by
    intro h
    apply hi
    simp only [castVec, h, Int.cast_zero, Pi.zero_apply]
  have hi' : 1 ≤ x i ^ 2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero hxi)
  have h : (1 : ℤ) ≤ ∑ j, x j ^ 2 :=
    hi'.trans (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  simpa only [Int.cast_one, Int.cast_sum, Int.cast_pow, castVec] using
    (Int.cast_le (R := ℝ)).mpr h

/-- At least one of the integer coordinates of the two images is nonzero. -/
theorem sign_energy (z : Idx → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) :
    1 ≤ (∑ i, ((Dr *ᵥ z) i) ^ 2) + ∑ i, ((Drᵀ *ᵥ z) i) ^ 2 := by
  have hk := sign_kernel z hz
  obtain ⟨x, _, rfl⟩ := lift_sign hz
  have hd : Dr *ᵥ castVec x = castVec (intMulVec D x) := cast_mulVec D x
  have ht : Drᵀ *ᵥ castVec x = castVec (intMulVec T x) := cast_mulVec T x
  rw [hd, ht] at hk ⊢
  by_cases h : castVec (intMulVec D x) = 0
  · exact le_add_of_nonneg_of_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (cast_energy _ (fun ht' => hk ⟨h, ht'⟩))
  · exact le_add_of_le_of_nonneg (cast_energy _ h) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end Frame
