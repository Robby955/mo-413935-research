module

public import Upper.Orders
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Restriction of a normalized symmetric sign transform to smaller orders. -/
namespace SignRestriction

open Matrix
variable {ι : Type*} [Fintype ι] {N n : ℕ} {δ : ℝ}

noncomputable def quadratic (B : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * x i * x j

/-- Setting some spins to zero preserves a uniform bound if the diagonal vanishes. -/
theorem bound_zeros {B : Matrix ι ι ℝ} (hdiag : ∀ i, B i i = 0)
    {C : ℝ} (h : ∀ x : ι → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |quadratic B x| ≤ C)
    (x : ι → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) :
    |quadratic B x| ≤ C := by
  classical
  suffices H : ∀ (s : Finset ι) (y : ι → ℝ),
      (∀ i, (y i = 0 ∧ i ∈ s) ∨ y i = 1 ∨ y i = -1) → |quadratic B y| ≤ C by
    apply H Finset.univ x
    simpa using hx
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    exact h y (by simpa using hy)
  | @insert a s ha ih =>
    intro y hy
    by_cases hz : y a = 0
    · let z (t : ℝ) := fun i : ι => if i = a then t else y i
      have hfill (t : ℝ) (ht : t = 1 ∨ t = -1) : |quadratic B (z t)| ≤ C := by
        apply ih
        intro i
        by_cases hi : i = a
        · simp [z, hi, ht]
        · simpa [z, hi] using hy i
      have hsum : quadratic B (z 1) + quadratic B (z (-1)) = 2 * quadratic B y := by
        simp only [quadratic, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hi : i = a <;> by_cases hj : j = a <;>
          simp [z, hi, hj, hz, hdiag]; ring
      have hpm := (abs_add_le (quadratic B (z 1)) (quadratic B (z (-1)))).trans
        (add_le_add (hfill 1 (Or.inl rfl)) (hfill (-1) (Or.inr rfl)))
      rw [hsum, abs_mul, abs_two] at hpm
      linarith
    · apply ih
      intro i
      by_cases hi : i = a
      · simpa [hi, hz] using hy a
      · simpa [hi] using hy i

/-- Extension by zero identifies the quadratic forms of the principal submatrix
and the original matrix. -/
theorem quadratic_submatrix {κ : Type*} [Fintype κ] (B : Matrix ι ι ℝ)
    (e : κ ↪ ι) (x : κ → ℝ) :
    quadratic (B.submatrix e e) x =
      quadratic B (Function.extend e x (fun _ => 0)) := by
  let y : ι → ℝ := Function.extend e x (fun _ => 0)
  have hout (i : ι) (hi : i ∉ Set.range e) : y i = 0 :=
    Function.extend_apply' x (fun _ => 0) i hi
  have hin (i : κ) : y (e i) = x i := e.injective.extend_apply x _ i
  change (∑ i, ∑ j, B (e i) (e j) * x i * x j) = ∑ i, ∑ j, B i j * y i * y j
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    simp [hout i hi]
  · intro i
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      simp [hout j hj]
    · intro j
      rw [hin, hin]

/-- Each unordered off-diagonal pair contributes twice in the quadratic form. -/
theorem quadratic_eq_twice_score {A : Matrix (Fin n) (Fin n) ℝ}
    (hsym : A.IsSymm) (hdiag : ∀ i, A i i = 0) (x : Fin n → ℝ) :
    quadratic A x = 2 * score A x := by
  let f (i j : Fin n) := if i < j then A i j * x i * x j else 0
  have hterm (i j : Fin n) : A i j * x i * x j = f i j + f j i := by
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [f, hij, not_lt.mpr hij.le]
    · simp [f, hij, hdiag]
    · simp [f, hij, not_lt.mpr hij.le, hsym.apply i j]
      ring
  calc
    quadratic A x = ∑ i, ∑ j, (f i j + f j i) := by simp only [quadratic, hterm]
    _ = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by simp only [Finset.sum_add_distrib]
    _ = 2 * score A x := by
      rw [Finset.sum_comm (f := fun i j => f j i), two_mul]
      rfl

/-- Embed the new coordinates and extend by zero. The uniform bound on the
full quadratic form becomes half that bound on the upper-triangular sum. -/
theorem restrict_zero_diag (B : Matrix ι ι ℝ) (hsym : B.IsSymm)
    (hdiag : ∀ i, B i i = 0)
    (hentry : ∀ i j, i ≠ j → |B i j| = 1)
    {C : ℝ} (h : ∀ x : ι → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |quadratic B x| ≤ C)
    (hn : n ≤ Fintype.card ι) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Signing A ∧
      ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |score A x| ≤ C / 2 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card ι by simpa using hn)
  have hs : (B.submatrix e e).IsSymm :=
    Matrix.IsSymm.ext (fun i j => hsym.apply (e i) (e j))
  have hd (i) : (B.submatrix e e) i i = 0 := hdiag (e i)
  refine ⟨B.submatrix e e, ⟨hs, hd, ?_⟩, ?_⟩
  · intro i j hij
    exact (abs_eq zero_le_one).mp (hentry (e i) (e j) (e.injective.ne hij))
  · intro x hx
    let y : ι → ℝ := Function.extend e x (fun _ => 0)
    have hy (i : ι) : y i = 0 ∨ y i = 1 ∨ y i = -1 := by
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        right
        rw [show y (e j) = x j from e.injective.extend_apply x _ j]
        exact hx j
      · exact Or.inl (Function.extend_apply' x (fun _ => 0) i hi)
    have hb := bound_zeros hdiag h y hy
    change |quadratic B (Function.extend e x (fun _ => 0))| ≤ C at hb
    rw [← quadratic_submatrix, quadratic_eq_twice_score hs hd, abs_mul, abs_two] at hb
    linarith

/-- Restrict a symmetric normalized sign matrix with a uniform spectral gap
on sign vectors. Removing the diagonal costs at most one per original vertex. -/
theorem restrict (W : Matrix ι ι ℝ) (hN : Fintype.card ι = N) (hsym : W.IsSymm)
    (hentry : ∀ i j, |W i j| = (Real.sqrt N)⁻¹)
    (hbound : ∀ x : ι → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
      |x ⬝ᵥ W *ᵥ x| ≤ (1 - δ) * N)
    (hn : n ≤ N) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Signing A ∧
      ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
        |score A x| ≤ (1 - δ) * N * Real.sqrt N / 2 + N / 2 := by
  classical
  let B : Matrix ι ι ℝ := Matrix.of (fun i j => if i = j then 0 else W i j * Real.sqrt N)
  have hs : B.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [B, Matrix.of_apply, hsym.apply i j, eq_comm (a := j) (b := i)]
  have hd (i) : B i i = 0 := by simp [B]
  have hu (i j : ι) : |W i j * Real.sqrt N| = 1 := by
    have hnpos : 0 < N := hN ▸ Fintype.card_pos_iff.mpr ⟨i⟩
    have hpos : 0 < Real.sqrt N := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hnpos)
    rw [abs_mul, hentry, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have he (i j : ι) (hij : i ≠ j) : |B i j| = 1 := by
    simpa [B, hij] using hu i j
  simp only [← add_div]
  apply restrict_zero_diag B hs hd he _ (hN.symm ▸ hn)
  intro x hx
  have hx2 (i : ι) : x i * x i = 1 := by
    rcases hx i with h|h <;> simp [h]
  have identity : quadratic B x = (x ⬝ᵥ W *ᵥ x) * Real.sqrt N -
      ∑ i, W i i * Real.sqrt N := by
    calc
      quadratic B x = ∑ i, ∑ j, (x i * (W i j * x j) * Real.sqrt N -
          (if i = j then W i j * Real.sqrt N else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          simp only [hd, ite_true, zero_mul]
          rw [show x i * (W i i * x i) = W i i * (x i * x i) by ring, hx2]
          ring
        · simp only [B, Matrix.of_apply, ite_eq_right hij]
          ring
      _ = _ := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_sub_distrib, Fintype.sum_ite_eq]
  have hdiag : |∑ i, W i i * Real.sqrt N| ≤ (N : ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp [hu, hN]
  rw [identity]
  apply (abs_sub _ _).trans
  apply add_le_add _ hdiag
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hbound x hx) (Real.sqrt_nonneg _)

end SignRestriction
