module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A support obstruction for the final finite-alphabet transform. -/

@[expose] public section

open scoped Matrix

namespace SignSupport
noncomputable section

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {E : Fin m → Finset ℝ}
  {F : Finset ℝ} {B Δ M : ℝ}

/-- Indices whose input support contains a nonzero atom. -/
def active (E : Fin m → Finset ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ x ∈ E j, x ≠ 0

theorem mem_active (j : Fin m) : j ∈ active E ↔ ∃ x ∈ E j, x ≠ 0 := by
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem aligned (r : Fin m) (hr : ∀ j, R r j ≠ 0)
    (hne : ∀ j, (E j).Nonempty) (hsym : ∀ j x, x ∈ E j → -x ∈ E j) (j : Fin m) :
    ∃ x ∈ E j, 0 ≤ R r j * x ∧ (j ∈ active E → 0 < R r j * x) := by
  by_cases ha : j ∈ active E
  · obtain ⟨x, hx, hx0⟩ := (mem_active j).mp ha
    rcases lt_or_gt_of_ne (mul_ne_zero (hr j) hx0) with h | h
    · have hp : 0 < R r j * -x := by rw [mul_neg]; exact neg_pos.mpr h
      exact ⟨-x, hsym j x hx, hp.le, fun _ => hp⟩
    · exact ⟨x, hx, h.le, fun _ => h⟩
  · obtain ⟨x, hx⟩ := hne j
    have h0 : x = 0 := by
      by_contra h
      exact ha ((mem_active j).mpr ⟨x, hx, h⟩)
    exact ⟨x, hx, by simp [h0], fun h => (ha h).elim⟩

/-- Flipping one coordinate changes the chosen output by twice that contribution. -/
private theorem flip (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → ℝ) (r j : Fin m) :
    (R *ᵥ z) r - (R *ᵥ Function.update z j (-z j)) r = 2 * (R r j * z j) := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [Function.update_self, mul_neg, sub_neg_eq_add, two_mul]
  · intro i _ hi
    rw [Function.update_of_ne hi, sub_self]
  · simp

/-- Only one row with no zero entries is needed. -/
theorem support_bound (r : Fin m) (hr : ∀ j, R r j ≠ 0)
    (hne : ∀ j, (E j).Nonempty) (hsym : ∀ j x, x ∈ E j → -x ∈ E j)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (hok : ∀ z : Fin m → ℝ, (∀ j, z j ∈ E j) → ∀ i, (R *ᵥ z) i ∈ F) :
    ((active E).card : ℝ) ≤ 2 * B / Δ := by
  choose z hz hz0 hza using aligned r hr hne hsym
  have hzF := hok z hz r
  have hl (j : Fin m) (hj : j ∈ active E) : Δ ≤ 2 * (R r j * z j) := by
    have hw (l : Fin m) : Function.update z j (-z j) l ∈ E l := by
      by_cases h : l = j
      · subst l
        rw [Function.update_self]
        exact hsym j _ (hz j)
      · rw [Function.update_of_ne h]
        exact hz l
    have hd := flip R z r j
    have hp : 0 < (R *ᵥ z) r - (R *ᵥ Function.update z j (-z j)) r := by
      rw [hd]
      exact mul_pos (by norm_num) (hza j hj)
    have h := hsep _ hzF _ (hok _ hw r) (sub_pos.mp hp).ne'
    rwa [abs_of_pos hp, hd] at h
  apply (le_div_iff₀ hΔ).mpr
  calc
    ((active E).card : ℝ) * Δ = ∑ _j ∈ active E, Δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ active E, 2 * (R r j * z j) := Finset.sum_le_sum hl
    _ ≤ ∑ j, 2 * (R r j * z j) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ => mul_nonneg (by norm_num) (hz0 j))
    _ = 2 * (R *ᵥ z) r := by rw [← Finset.mul_sum]; rfl
    _ ≤ 2 * B := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB _ hzF)) (by norm_num)

/-- Excess total energy forces an incompatible supported tuple. -/
theorem energy_incompatible (r : Fin m) (hr : ∀ j, R r j ≠ 0)
    (hne : ∀ j, (E j).Nonempty) (hsym : ∀ j x, x ∈ E j → -x ∈ E j)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (p : Fin m → ℝ) (hcap : ∀ j, p j ≤ M ^ 2)
    (hzero : ∀ j, (∀ x ∈ E j, x = 0) → p j = 0)
    (htotal : 2 * B / Δ * M ^ 2 < ∑ j, p j) :
    ∃ z : Fin m → ℝ, (∀ j, z j ∈ E j) ∧ ∃ i, (R *ᵥ z) i ∉ F := by
  by_contra h
  have hok (z : Fin m → ℝ) (hz : ∀ j, z j ∈ E j) (i : Fin m) : (R *ᵥ z) i ∈ F := by
    by_contra hi
    exact h ⟨z, hz, i, hi⟩
  have hc := support_bound r hr hne hsym hB hΔ hsep hok
  apply htotal.not_ge
  calc
    ∑ j, p j = ∑ j ∈ active E, p j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hzero j
      intro x hx
      by_contra hx0
      exact hj ((mem_active j).mpr ⟨x, hx, hx0⟩)
    _ ≤ ∑ _j ∈ active E, M ^ 2 := Finset.sum_le_sum fun j _ => hcap j
    _ = ((active E).card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * B / Δ * M ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- Second moment of a finite input law. -/
def moment (A : Finset ℝ) (w : ℝ → ℝ) : ℝ := ∑ x ∈ A, w x * x ^ 2

/-- Total product weight of inputs with at least one output outside the target alphabet. -/
def badMass (R : Matrix (Fin m) (Fin m) ℝ) (A F : Finset ℝ) (w : Fin m → ℝ → ℝ) : ℝ :=
  ∑ z ∈ Fintype.piFinset (fun _ : Fin m => A) with ∃ i, (R *ᵥ z) i ∉ F, ∏ j, w j (z j)

theorem product_mass (A : Finset ℝ) (w : Fin m → ℝ → ℝ)
    (hnorm : ∀ j, ∑ x ∈ A, w j x = 1) :
    (∑ z ∈ Fintype.piFinset (fun _ : Fin m => A), ∏ j, w j (z j)) = 1 := by
  rw [← Finset.prod_univ_sum]
  simp only [hnorm, Finset.prod_const_one]

private theorem heavy_nonempty {A : Finset ℝ} {w : ℝ → ℝ} {τ : ℝ}
    (hnorm : ∑ x ∈ A, w x = 1) (hsmall : (A.card : ℝ) * τ < 1) :
    (A.filter fun x => τ ≤ w x).Nonempty := by
  by_contra h
  apply hsmall.not_ge
  rw [← hnorm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x hx
  exact le_of_not_ge fun hw => h ⟨x, Finset.mem_filter.mpr ⟨hx, hw⟩⟩

private theorem moment_trim {A : Finset ℝ} {w : ℝ → ℝ} {τ : ℝ} (ht : 0 ≤ τ) :
    moment A w ≤ moment (A.filter fun x => τ ≤ w x) w + τ * (∑ x ∈ A, x ^ 2) := by
  unfold moment
  rw [← Finset.sum_filter_add_sum_filter_not A (fun x => τ ≤ w x) (fun x => w x * x ^ 2)]
  apply add_le_add_right
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ A with ¬ τ ≤ w x, τ * x ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right (le_of_not_ge (Finset.mem_filter.mp hx).2) (sq_nonneg x)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => mul_nonneg ht (sq_nonneg _))

/-- Retain atoms of weight at least τ. The discarded second moment costs at most
τ times the sum of the squared alphabet symbols in each stream. -/
theorem heavy_incompatible (r : Fin m) (hr : ∀ j, R r j ≠ 0)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (A : Finset ℝ) (hsym : ∀ x ∈ A, -x ∈ A)
    (w : Fin m → ℝ → ℝ) (hw : ∀ j x, x ∈ A → 0 ≤ w j x)
    (hnorm : ∀ j, ∑ x ∈ A, w j x = 1) (heven : ∀ j x, x ∈ A → w j (-x) = w j x)
    (hcap : ∀ j, moment A (w j) ≤ M ^ 2)
    {τ : ℝ} (ht : 0 < τ) (hsmall : (A.card : ℝ) * τ < 1)
    (htotal : 2 * B / Δ * M ^ 2 + (m : ℝ) * (τ * ∑ x ∈ A, x ^ 2) <
      ∑ j, moment A (w j)) :
    ∃ z : Fin m → ℝ, (∀ j, z j ∈ A) ∧ (∀ j, τ ≤ w j (z j)) ∧
      ∃ i, (R *ᵥ z) i ∉ F := by
  let S (j : Fin m) := A.filter fun x => τ ≤ w j x
  have hne (j : Fin m) : (S j).Nonempty := heavy_nonempty (hnorm j) hsmall
  have hs (j : Fin m) (x : ℝ) (hx : x ∈ S j) : -x ∈ S j := by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsym x ha, (heven j x ha).symm ▸ hb⟩
  let p (j : Fin m) := moment (S j) (w j)
  have hc (j : Fin m) : p j ≤ M ^ 2 := by
    apply le_trans _ (hcap j)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x hx _ => mul_nonneg (hw j x hx) (sq_nonneg x))
  have hz (j : Fin m) (h : ∀ x ∈ S j, x = 0) : p j = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [h x hx]
  have htot : 2 * B / Δ * M ^ 2 < ∑ j, p j := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun (j : Fin m) _ => moment_trim (A := A) (w := w j) ht.le)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin] at h
    exact lt_of_add_lt_add_right (htotal.trans_le h)
  obtain ⟨z, hzS, hbad⟩ := energy_incompatible r hr hne hs hB hΔ hsep p hc hz htot
  have hza (j : Fin m) : z j ∈ A := (Finset.mem_filter.mp (hzS j)).1
  have hzw (j : Fin m) : τ ≤ w j (z j) := (Finset.mem_filter.mp (hzS j)).2
  exact ⟨z, hza, hzw, hbad⟩

private theorem mass_of_bad_tuple {A : Finset ℝ} {w : Fin m → ℝ → ℝ}
    (hw : ∀ j x, x ∈ A → 0 ≤ w j x) {τ : ℝ} (ht : 0 < τ) (z : Fin m → ℝ)
    (hza : ∀ j, z j ∈ A) (hzw : ∀ j, τ ≤ w j (z j)) (hbad : ∃ i, (R *ᵥ z) i ∉ F) :
    τ ^ m ≤ badMass R A F w := by
  calc
    τ ^ m = ∏ _j : Fin m, τ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j, w j (z j) := Finset.prod_le_prod₀ (fun _ _ => ht.le) (fun j _ => hzw j)
    _ ≤ badMass R A F w := by
      unfold badMass
      apply Finset.single_le_sum (f := fun z : Fin m → ℝ => ∏ j, w j (z j))
      · intro y hy
        have hym := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1
        exact Finset.prod_nonneg (fun j _ => hw j _ (hym j))
      · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hza, hbad⟩

/-- The incompatible tuple retained at level τ has product mass at least τ^m. -/
theorem badMass_lower (r : Fin m) (hr : ∀ j, R r j ≠ 0)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (A : Finset ℝ) (hsym : ∀ x ∈ A, -x ∈ A)
    (w : Fin m → ℝ → ℝ) (hw : ∀ j x, x ∈ A → 0 ≤ w j x)
    (hnorm : ∀ j, ∑ x ∈ A, w j x = 1) (heven : ∀ j x, x ∈ A → w j (-x) = w j x)
    (hcap : ∀ j, moment A (w j) ≤ M ^ 2)
    {τ : ℝ} (ht : 0 < τ) (hsmall : (A.card : ℝ) * τ < 1)
    (htotal : 2 * B / Δ * M ^ 2 + (m : ℝ) * (τ * ∑ x ∈ A, x ^ 2) <
      ∑ j, moment A (w j)) :
    τ ^ m ≤ badMass R A F w := by
  obtain ⟨z, hza, hzw, hbad⟩ :=
    heavy_incompatible r hr hB hΔ hsep A hsym w hw hnorm heven hcap ht hsmall htotal
  exact mass_of_bad_tuple hw ht z hza hzw hbad

/-- Threshold for the individual atoms, with energy slack d. -/
def tau (m : ℕ) (A : Finset ℝ) (d : ℝ) : ℝ :=
  min (1 / ((A.card : ℝ) + 1)) (d / (1 + (m : ℝ) * ∑ x ∈ A, x ^ 2))

theorem tau_bounds (m : ℕ) (A : Finset ℝ) {d : ℝ} (hd : 0 < d) :
    0 < tau m A d ∧ (A.card : ℝ) * tau m A d < 1 ∧
      (m : ℝ) * (tau m A d * ∑ x ∈ A, x ^ 2) < d := by
  let S := (m : ℝ) * ∑ x ∈ A, x ^ 2
  have hs : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ha1 : 0 < (A.card : ℝ) + 1 := by positivity
  have hs1 : 0 < 1 + S := by positivity
  have ht : 0 < tau m A d := lt_min (div_pos one_pos ha1) (div_pos hd hs1)
  refine ⟨ht, ?_, ?_⟩
  · have h : tau m A d * (A.card + 1 : ℝ) ≤ 1 := (le_div_iff₀ ha1).mp (min_le_left _ _)
    linarith only [ht, h]
  · have h : tau m A d * (1 + S) ≤ d := (le_div_iff₀ hs1).mp (min_le_right _ _)
    unfold S at h
    linarith only [ht, h]

/-- A single incompatible tuple has at least the same explicit positive threshold in
every input coordinate, uniformly over all admissible laws and transforms. -/
theorem uniform_heavy_tuple (hm : 0 < m) (A : Finset ℝ) (hsym : ∀ x ∈ A, -x ∈ A)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (L : ℝ) (hL : 2 * B / Δ * M ^ 2 < L) :
    0 < tau m A (L - 2 * B / Δ * M ^ 2) ∧ ∀ R : Matrix (Fin m) (Fin m) ℝ,
      (∀ i j, |R i j| = (Real.sqrt m)⁻¹) →
      ∀ w : Fin m → ℝ → ℝ, (∀ j x, x ∈ A → 0 ≤ w j x) →
        (∀ j, ∑ x ∈ A, w j x = 1) → (∀ j x, x ∈ A → w j (-x) = w j x) →
        (∀ j, moment A (w j) ≤ M ^ 2) → L ≤ ∑ j, moment A (w j) →
        ∃ z : Fin m → ℝ, (∀ j, z j ∈ A) ∧
          (∀ j, tau m A (L - 2 * B / Δ * M ^ 2) ≤ w j (z j)) ∧
          ∃ i, (R *ᵥ z) i ∉ F := by
  obtain ⟨ht, hsmall, hmargin⟩ := tau_bounds m A (sub_pos.mpr hL)
  refine ⟨ht, ?_⟩
  intro R hR w hw hnorm heven hcap htotal
  let r : Fin m := ⟨0, hm⟩
  have hr (j : Fin m) : R r j ≠ 0 := by
    have hp : 0 < |R r j| := by rw [hR]; positivity
    exact abs_pos.mp hp
  apply heavy_incompatible r hr hB hΔ hsep A hsym w hw hnorm heven hcap ht hsmall
  linarith only [hmargin, htotal]

/-- A uniform positive failure probability for all transforms of normalized Hadamard
magnitude and all symmetric independent input laws satisfying the moment bounds.
The threshold depends only on the alphabet, the dimension, and the energy slack. -/
theorem uniform_incompatibility (hm : 0 < m) (A : Finset ℝ) (hsym : ∀ x ∈ A, -x ∈ A)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (L : ℝ) (hL : 2 * B / Δ * M ^ 2 < L) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R : Matrix (Fin m) (Fin m) ℝ,
      (∀ i j, |R i j| = (Real.sqrt m)⁻¹) →
      ∀ w : Fin m → ℝ → ℝ, (∀ j x, x ∈ A → 0 ≤ w j x) →
        (∀ j, ∑ x ∈ A, w j x = 1) → (∀ j x, x ∈ A → w j (-x) = w j x) →
        (∀ j, moment A (w j) ≤ M ^ 2) → L ≤ ∑ j, moment A (w j) →
        κ ≤ badMass R A F w := by
  obtain ⟨ht, htuple⟩ := uniform_heavy_tuple hm A hsym hB hΔ hsep L hL
  refine ⟨tau m A (L - 2 * B / Δ * M ^ 2) ^ m, pow_pos ht _, ?_⟩
  intro R hR w hw hnorm heven hcap htotal
  obtain ⟨z, hza, hzw, hbad⟩ := htuple R hR w hw hnorm heven hcap htotal
  exact mass_of_bad_tuple hw ht z hza hzw hbad

end
end SignSupport
