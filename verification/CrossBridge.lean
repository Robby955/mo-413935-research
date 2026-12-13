module

public import Upper.Restriction

/-! A cross block cannot be canceled by the internal scores of a partition.
The two evaluations obtained by flipping one group already certify the bound. -/

@[expose] public section
noncomputable section
namespace SignCross
open SignRestriction

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Each edge between the groups is counted once. -/
def cross (C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * x i * y j

theorem cross_neg (C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    cross C x (-y) = -cross C x y := by
  simp only [cross, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Only the internal score of the group being flipped needs to be even. -/
theorem cross_le_pair (C : Matrix ι κ ℝ) (f : (ι → ℝ) → ℝ) (g : (κ → ℝ) → ℝ)
    (hg : ∀ y, g (-y) = g y) (x : ι → ℝ) (y : κ → ℝ) :
    |cross C x y| ≤ max |f x + g y + cross C x y| |f x + g (-y) + cross C x (-y)| := by
  rw [hg, cross_neg]
  set a := f x + g y
  set b := cross C x y
  have ht := abs_sub (a+b) (a + -b)
  rw [show a+b - (a + -b) = 2*b by ring, abs_mul, abs_two] at ht
  linarith only [ht, le_max_left |a+b| |a + -b|, le_max_right |a+b| |a + -b|]

theorem cross_le_of_bound (C : Matrix ι κ ℝ) (f : (ι → ℝ) → ℝ) (g : (κ → ℝ) → ℝ)
    (hg : ∀ y, g (-y) = g y) {M : ℝ}
    (h : ∀ x y, (∀ i, x i = 1 ∨ x i = -1) → (∀ j, y j = 1 ∨ y j = -1) →
      |f x + g y + cross C x y| ≤ M)
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ j, y j = 1 ∨ y j = -1) : |cross C x y| ≤ M := by
  refine (cross_le_pair C f g hg x y).trans (max_le (h x y hx hy) (h x (-y) hx ?_))
  intro j
  rcases hy j with hj | hj <;> simp [hj]

/-- An arbitrary bipartition, with any ordering of the vertices on each side. -/
def block (A : Matrix (Fin n) (Fin n) ℝ) (e : ι ⊕ κ ≃ Fin n) : Matrix ι κ ℝ :=
  A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)

/-- The full unordered-edge score is the sum of the two internal scores
and a single copy of the cross score, even for an interleaved partition. -/
theorem score_split {A : Matrix (Fin n) (Fin n) ℝ} (hA : Signing A)
    (e : ι ⊕ κ ≃ Fin n) (x : ι → ℝ) (y : κ → ℝ) :
    score A (Sum.elim x y ∘ e.symm) =
      quadratic (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) x / 2 +
      quadratic (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) y / 2 +
      cross (block A e) x y := by
  have h := quadratic_eq_twice_score hA.1 hA.2.1 (Sum.elim x y ∘ e.symm)
  have he : quadratic A (Sum.elim x y ∘ e.symm) =
      ∑ i, ∑ j, A (e i) (e j) * Sum.elim x y i * Sum.elim x y j := by
    unfold quadratic
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have ht : (∑ j, ∑ i, A (e (.inr j)) (e (.inl i)) * y j * x i) =
      ∑ i, ∑ j, A (e (.inl i)) (e (.inr j)) * x i * y j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.1.apply, mul_right_comm]
  rw [he] at h
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ht] at h
  simp only [quadratic, cross, block, Matrix.submatrix_apply, Function.comp_apply]
  linarith only [h]

/-- Every uniform ceiling for the full signing bounds every cross score. -/
theorem cross_le_of_signing {A : Matrix (Fin n) (Fin n) ℝ} (hA : Signing A)
    (e : ι ⊕ κ ≃ Fin n) {M : ℝ}
    (h : ∀ z, (∀ i, z i = 1 ∨ z i = -1) → |score A z| ≤ M)
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ j, y j = 1 ∨ y j = -1) : |cross (block A e) x y| ≤ M := by
  refine cross_le_of_bound (block A e)
    (fun u => quadratic (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) u / 2)
    (fun v => quadratic (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) v / 2)
    ?_ ?_ x y hx hy
  · intro v
    simp only [quadratic, Pi.neg_apply, mul_neg, neg_mul, neg_neg]
  · intro u v hu hv
    rw [← score_split hA e u v]
    apply h
    intro i
    simp only [Function.comp_apply]
    cases e.symm i with
    | inl j => exact hu j
    | inr j => exact hv j

end SignCross
end

#print axioms SignCross.cross_le_of_signing
