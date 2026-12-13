module

public import Separation.Removal
public import Upper.Symmetric

/-! Reduction of uniform separation to the count of exceptional inputs.
The number of streams, inverse alphabet and all distance constants are
chosen before the order varies. -/

@[expose] public section

namespace SignFamily
noncomputable section

open Matrix Finset SignMixer SignSupport SignBlock

/-- Subexponentially few inputs can approach the prescribed target alphabet.
Here and below, distance constants multiply the dimension in *squared* distance. -/
def Rare (D E : Finset ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∃ t₀ : ℕ, ∀ b t : ℕ, t₀ ≤ t →
    ∃ U : Matrix (Fin (12^b*2^t)) (Fin (12^b*2^t)) ℝ, Uᵀ * U = 1 ∧
      (∀ i j, |U i j| = (Real.sqrt (12^b*2^t : ℕ))⁻¹) ∧
      ((exceptional D E U (a*(12^b*2^t : ℕ))).card : ℝ) ≤ Real.exp (ε*(12^b*2^t : ℕ))

/-- Uniform positive separation of all inputs above the energy threshold. -/
def Separated (D F : Finset ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ b t : ℕ, t₀ ≤ t →
    ∃ U : Matrix (Fin (12^b*2^t)) (Fin (12^b*2^t)) ℝ, Uᵀ * U = 1 ∧
      (∀ i j, |U i j| = (Real.sqrt (12^b*2^t : ℕ))⁻¹) ∧
      ∀ x y : Fin (12^b*2^t) → ℝ, (∀ i, x i ∈ D) → (∀ i, y i ∈ F) →
        (12^b*2^t : ℕ) / (128 : ℝ) ≤ ∑ i, (x i)^2 →
        c*(12^b*2^t : ℕ) < ∑ i, ((U *ᵥ x) i - y i)^2

variable {D E F : Finset ℝ} {m l : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}

/-- Each inverse coordinate lies in the lattice with spacing d / √m. -/
private theorem inverse_integer {d : ℝ} (hd : ∀ v ∈ F, ∃ z : ℤ, v = d*z)
    (hr : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (v : Fin m → ℝ) (hv : ∀ i, v i ∈ F) (j : Fin m) :
    ∃ z : ℤ, (Rᵀ *ᵥ v) j = ((Real.sqrt m)⁻¹ * d) * z := by
  have hterm (i : Fin m) : ∃ z : ℤ, R i j * v i = ((Real.sqrt m)⁻¹ * d) * z := by
    obtain ⟨z, hz⟩ := hd _ (hv i)
    rcases (abs_eq (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp (hr i j) with hi | hi
    · exact ⟨z, by rw [hi, hz, mul_assoc]⟩
    · exact ⟨-z, by rw [hi, hz, Int.cast_neg]; ring⟩
  choose z hz using hterm
  refine ⟨∑ i, z i, ?_⟩
  simp only [mulVec, dotProduct, transpose_apply, hz, Int.cast_sum, mul_sum]

/-- Adjoin the negatives of the finitely many possible inverse coordinates. -/
private theorem inverse_alphabet (hm : 0 < m)
    (hr : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (hF : ∃ d : ℝ, 0 < d ∧ ∀ v ∈ F, ∃ z : ℤ, v = d*z) :
    ∃ E : Finset ℝ, (∃ d : ℝ, 0 < d ∧ ∀ v ∈ E, ∃ z : ℤ, v = d*z) ∧
      (∀ z ∈ E, -z ∈ E) ∧
      ∀ v : Fin m → ℝ, (∀ i, v i ∈ F) → ∀ j, (Rᵀ *ᵥ v) j ∈ E := by
  classical
  obtain ⟨d, hd, hlat⟩ := hF
  let S := ((Fintype.piFinset fun _ : Fin m => F) ×ˢ (univ : Finset (Fin m))).image
    fun p => (Rᵀ *ᵥ p.1) p.2
  have hS (x : ℝ) (hx : x ∈ S) : ∃ z : ℤ, x = ((Real.sqrt m)⁻¹ * d) * z := by
    obtain ⟨⟨v, j⟩, h, rfl⟩ := mem_image.mp hx
    exact inverse_integer hlat hr v (Fintype.mem_piFinset.mp (mem_product.mp h).1) j
  refine ⟨S ∪ S.image Neg.neg, ⟨(Real.sqrt m)⁻¹ * d, by positivity, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact hS _ h
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨z, hz⟩ := hS _ hy
      exact ⟨-z, by simp [hz]⟩
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (by simpa using hy)
  · intro v hv j
    exact mem_union_left _ (mem_image.mpr ⟨(v, j),
      mem_product.mpr ⟨Fintype.mem_piFinset.mpr hv, mem_univ _⟩, rfl⟩)

/-- Put the product coordinates in the standard order without changing any norms. -/
private theorem flatten {c : ℝ} {A : Matrix (Index m l) (Index m l) ℝ}
    (hA : Aᵀ * A = 1) (hs : ∀ i j, |A i j| = (Real.sqrt (m*l : ℕ))⁻¹)
    (h : ∀ x y : Index m l → ℝ, (∀ i, x i ∈ D) → (∀ i, y i ∈ F) →
      (m*l : ℕ) / (128 : ℝ) ≤ ∑ i, (x i)^2 →
      c*(m*l : ℕ) < ∑ i, ((A *ᵥ x) i - y i)^2) :
    ∃ U : Matrix (Fin (m*l)) (Fin (m*l)) ℝ, Uᵀ * U = 1 ∧
      (∀ i j, |U i j| = (Real.sqrt (m*l : ℕ))⁻¹) ∧
      ∀ x y : Fin (m*l) → ℝ, (∀ i, x i ∈ D) → (∀ i, y i ∈ F) →
        (m*l : ℕ) / (128 : ℝ) ≤ ∑ i, (x i)^2 →
        c*(m*l : ℕ) < ∑ i, ((U *ᵥ x) i - y i)^2 := by
  let e : Index m l ≃ Fin (m*l) := finProdFinEquiv
  refine ⟨reindex e e A, ?_, ?_, ?_⟩
  · rw [transpose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, hA,
      submatrix_one_equiv]
  · intro i j
    rw [reindex_apply, submatrix_apply, hs]
  · intro x y hx hy henergy
    rw [← e.sum_comp (fun i => (x i)^2)] at henergy
    rw [reindex_apply, submatrix_mulVec_equiv, ← e.sum_comp]
    simp only [Equiv.symm_symm, Function.comp_apply, Equiv.symm_apply_apply]
    exact h (x ∘ e) (y ∘ e) (fun i => hx _) (fun i => hy _) henergy

private theorem shrink {a α ε : ℝ} {U : Matrix (Fin l) (Fin l) ℝ}
    (h : ((exceptional D E U (a*l)).card : ℝ) ≤ Real.exp (ε*l))
    (hα : α ≤ a) :
    ((exceptional D E U (α*l)).card : ℝ) ≤ Real.exp (ε*l) := by
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hxD, w, hw, hclose⟩ := (mem_exceptional _).mp hx
  exact (mem_exceptional _).mpr ⟨hxD, w, hw,
    hclose.trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))⟩

private theorem cap {α : ℝ} (hD : ∀ x ∈ D, |x| ≤ 32) (hα : α ≤ 1/512)
    (x : Fin l → ℝ) (hx : ∀ i, x i ∈ D) :
    2 * (∑ i, (x i)^2) + 2*(α*l) ≤ (l : ℝ)*64^2 := by
  have h : (∑ i, (x i)^2) ≤ ∑ _ : Fin l, (32 : ℝ)^2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD _ (hx i)) _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg l), Nat.cast_nonneg (α := ℝ) l]

/-- Use a common squared radius α per inner coordinate, hence α/m per final
coordinate. Reserve half the energy threshold for the rounding error. -/
private theorem remove_at_radius {B Δ τ ε α : ℝ} {U : Matrix (Fin l) (Fin l) ℝ}
    (hm : 0 < m) (hR : Rᵀ * R = 1) (hU : Uᵀ * U = 1)
    (hr : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (hu : ∀ i j, |U i j| = (Real.sqrt l)⁻¹)
    (hsym : ∀ z ∈ E, -z ∈ E)
    (htarget : ∀ v : Fin m → ℝ, (∀ i, v i ∈ F) → ∀ j, (Rᵀ *ᵥ v) j ∈ E)
    (hD : ∀ x ∈ D, |x| ≤ 32)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x-y|)
    (hL : 2 * B / Δ * 64^2 < (m : ℝ)/512)
    (hτ : τ = tau m E ((m : ℝ)/512 - 2 * B / Δ * 64^2))
    (hl : 6 ≤ τ * l) (hε : (m : ℝ) * ε < (τ / 2)^m * τ / 24)
    (hα : α ≤ 1/512)
    (hgap : α * (2 * m + 2) ≤ (τ / 2)^m * τ / 12 * (gap R E F)^2)
    (hrare : ((exceptional D E U (α*l)).card : ℝ) ≤ Real.exp (ε*l)) :
    ∃ V : Matrix (Fin (m*l)) (Fin (m*l)) ℝ, Vᵀ * V = 1 ∧
      (∀ i j, |V i j| = (Real.sqrt (m*l : ℕ))⁻¹) ∧
      ∀ x y : Fin (m*l) → ℝ, (∀ i, x i ∈ D) → (∀ i, y i ∈ F) →
        (m*l : ℕ) / (128 : ℝ) ≤ ∑ i, (x i)^2 →
        (α / m)*(m*l : ℕ) < ∑ i, ((V *ᵥ x) i - y i)^2 := by
  have hgap' : 2 * (m * (α*l)) + 2*(α*l) ≤ (τ / 2)^m * τ * l / 12 * (gap R E F)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg l)]
  obtain ⟨A, hA, hs, he⟩ := remove_exceptions hm hR hU hr hu hsym htarget hB hΔ hsep
    (cap hD hα) hL hτ hl hε hgap' hrare
  apply flatten hA hs
  intro x y hx hy henergy
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  apply he x y hx hy
  rw [Nat.cast_mul] at henergy
  linarith only [henergy, mul_le_mul_of_nonneg_right hα
    (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg l))]

private theorem streams (B Δ : ℝ) :
    ∃ k m : ℕ, m = 2^k ∧ 0 < m ∧ 2 * B / Δ * 64^2 < (m : ℝ)/512 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / Δ * 64^2 * 512)
  exact ⟨k, 2^k, rfl, by positivity, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 512)).mpr
    (hk.trans (Nat.cast_lt.mpr Nat.lt_two_pow_self))⟩

private theorem long_enough {τ : ℝ} (hτ : 0 < τ) :
    ∃ t₁ : ℕ, ∀ b t : ℕ, t₁ ≤ t → 6 ≤ τ * (12^b*2^t : ℕ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (6/τ)
  refine ⟨n, fun b t ht => ?_⟩
  rw [mul_comm, ← div_le_iff₀ hτ]
  exact hn.le.trans (Nat.cast_le.mpr (ht.trans (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_left _ (by positivity)))))

/-- A rare-input estimate for every lattice target alphabet yields a uniform
separation theorem for the given lattice target. All choices are uniform in
both the factor 12^b and the sufficiently large dyadic exponent. -/
theorem of_rare {B Δ : ℝ} (hD : ∀ x ∈ D, |x| ≤ 32)
    (hF : ∃ d : ℝ, 0 < d ∧ ∀ v ∈ F, ∃ z : ℤ, v = d*z)
    (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x-y|)
    (hrare : ∀ E : Finset ℝ, (∃ d : ℝ, 0 < d ∧ ∀ v ∈ E, ∃ z : ℤ, v = d*z) → Rare D E) :
    Separated D F := by
  obtain ⟨k, m, hmk, hm, hL⟩ := streams B Δ
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hex := SignLift.symmetric_exists 0 k
  rw [pow_zero, one_mul, ← hmk] at hex
  obtain ⟨R, _, hR, hr⟩ := hex
  obtain ⟨E, hE, hsym, htarget⟩ := inverse_alphabet hm hr hF
  let τ := tau m E ((m : ℝ)/512 - 2 * B / Δ * 64^2)
  have hτ : 0 < τ := (tau_bounds m E (sub_pos.mpr hL)).1
  obtain ⟨ε, hε, hsmall⟩ := exists_between (show 0 < (τ / 2)^m * τ / 24 / m by positivity)
  have hε' : (m : ℝ) * ε < (τ / 2)^m * τ / 24 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hm').mp hsmall
  obtain ⟨a, ha, t₀, hcount⟩ := hrare E hE ε hε
  let g := (τ / 2)^m * τ / 12 * (gap R E F)^2
  have hg : 0 < g := by
    have := gap_pos R E F
    unfold g
    positivity
  let α := min (min a (1/512)) (g / (2 * m + 2))
  have hα : 0 < α := lt_min (lt_min ha (by norm_num)) (by positivity)
  have ha' : α ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hcap : α ≤ 1/512 := (min_le_left _ _).trans (min_le_right _ _)
  have hgap : α * (2 * m + 2) ≤ g :=
    (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ) + 2)).mp (min_le_right _ _)
  obtain ⟨t₁, hlong⟩ := long_enough hτ
  refine ⟨α / m, div_pos hα hm', k + max t₀ t₁, ?_⟩
  intro b t ht
  have horder : 12^b * 2^t = m * (12^b * 2^(t-k)) := by
    rw [hmk, mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ t)]
  rw [horder]
  obtain ⟨U, hU, hu, hcard⟩ := hcount b (t-k) (by omega)
  exact remove_at_radius hm hR hU hr hu hsym htarget hD hB hΔ hsep hL rfl
    (hlong b (t-k) (by omega)) hε' hcap hgap (shrink hcard ha')

end
end SignFamily
