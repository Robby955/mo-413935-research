module

public import Separation.Support
public import Separation.Swaps

/-! A common signed permutation in each stream separates a finite family of words. -/

@[expose] public section

namespace SignMixer

open SignSwaps SignSupport
open scoped Matrix
noncomputable section

variable {m l : ℕ} {A F : Finset ℝ} {τ B Δ M L ε : ℝ}

/-- The bit records whether to keep the original sign. -/
def signed (x : ℝ) (b : Bool) : ℝ := if b then x else -x

def matchesAtom (u : Fin l → ℝ) (z : ℝ) (i : Fin l) (b : Bool) : Bool :=
  decide (signed (u i) b = z)

/-- Select an index uniformly, then multiply its entry by an independent fair sign. -/
def empirical (u : Fin l → ℝ) (z : ℝ) : ℝ := hits (matchesAtom u z) / (2 * l)

theorem empirical_nonneg (u : Fin l → ℝ) (z : ℝ) : 0 ≤ empirical u z := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro b _
  split <;> norm_num

theorem empirical_even (u : Fin l → ℝ) (z : ℝ) : empirical u (-z) = empirical u z := by
  unfold empirical hits
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, matchesAtom, signed, Bool.false_eq_true, ite_false, ite_true,
    decide_eq_true_eq, neg_neg, neg_eq_iff_eq_neg]
  rw [add_comm]

theorem signed_mem (hsym : ∀ x ∈ A, -x ∈ A) {x : ℝ} (hx : x ∈ A) (b : Bool) :
    signed x b ∈ A := by
  cases b
  · exact hsym x hx
  · exact hx

private theorem expectation (hsym : ∀ x ∈ A, -x ∈ A) (u : Fin l → ℝ)
    (hu : ∀ i, u i ∈ A) (f : ℝ → ℝ) :
    ∑ z ∈ A, empirical u z * f z = (∑ i, (f (u i) + f (-u i))) / (2 * l) := by
  simp only [empirical, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  unfold hits
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have h (b : Bool) :
      ∑ z ∈ A, (if matchesAtom u z i b then (1 : ℝ) else 0) * f z = f (signed (u i) b) := by
    simp only [matchesAtom, decide_eq_true_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (signed_mem hsym (hu i) b)]
  rw [Fintype.sum_bool, h, h]
  rfl

theorem empirical_sum (hl : 0 < l) (hsym : ∀ x ∈ A, -x ∈ A) (u : Fin l → ℝ)
    (hu : ∀ i, u i ∈ A) : ∑ z ∈ A, empirical u z = 1 := by
  have h := expectation hsym u hu (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  apply (div_eq_iff (by positivity : (2 : ℝ) * l ≠ 0)).mpr
  ring

theorem empirical_moment (hsym : ∀ x ∈ A, -x ∈ A) (u : Fin l → ℝ)
    (hu : ∀ i, u i ∈ A) : moment A (empirical u) = (∑ i, (u i)^2) / l := by
  unfold moment
  rw [expectation hsym u hu (fun x => x ^ 2)]
  simp only [neg_sq, ← two_mul, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The signed input tuple at one position of the simultaneous permutations. -/
def tuple (u : Fin m → Fin l → ℝ) (ω : Outcome m l) (i : Fin l) (j : Fin m) : ℝ :=
  signed (u j ((ω j).1 i)) ((ω j).2 i)

/-- Positions where the final transform has a coordinate outside the target. -/
def badPositions (R : Matrix (Fin m) (Fin m) ℝ) (F : Finset ℝ)
    (u : Fin m → Fin l → ℝ) (ω : Outcome m l) : Finset (Fin l) :=
  Finset.univ.filter fun i => ∃ r, (R *ᵥ tuple u ω i) r ∉ F

private theorem pick_tuple (hm : 0 < m) (hl : 0 < l)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (hsym : ∀ x ∈ A, -x ∈ A) (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (hL : 2 * B / Δ * M ^ 2 < L) (hτ : τ = tau m A (L - 2 * B / Δ * M ^ 2))
    (u : Fin m → Fin l → ℝ) (hu : ∀ j i, u j i ∈ A)
    (hcap : ∀ j, ∑ i, (u j i)^2 ≤ (l : ℝ) * M ^ 2)
    (hfloor : (l : ℝ) * L ≤ ∑ j, ∑ i, (u j i)^2) :
    ∃ z : Fin m → ℝ, (∀ j, 2 * τ * l ≤ hits (matchesAtom (u j) (z j))) ∧
      ∃ r, (R *ᵥ z) r ∉ F := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hv (j : Fin m) : moment A (empirical (u j)) ≤ M ^ 2 := by
    rw [empirical_moment hsym _ (hu j), div_le_iff₀ hl', mul_comm]
    exact hcap j
  have hvsum : L ≤ ∑ j, moment A (empirical (u j)) := by
    simp only [empirical_moment hsym _ (hu _), div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, le_div_iff₀ hl', mul_comm]
    exact hfloor
  obtain ⟨z, _, hz, hbad⟩ := (uniform_heavy_tuple hm A hsym hB hΔ hsep L hL).2 R hR
    (fun j => empirical (u j)) (fun _ _ _ => empirical_nonneg _ _)
    (fun j => empirical_sum hl hsym _ (hu j)) (fun _ _ _ => empirical_even _ _) hv hvsum
  refine ⟨z, fun j => ?_, hbad⟩
  rw [hτ, mul_comm (2 : ℝ), mul_assoc]
  exact (le_div_iff₀ (by positivity : 0 < 2 * (l : ℝ))).mp (hz j)

variable {J : Type} [Fintype J]

/-- One set of signed permutations produces many incompatible positions for every
candidate. The hypotheses are the original word energies, alphabet bounds and size. -/
theorem exists_mixer (hm : 0 < m)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (hsym : ∀ x ∈ A, -x ∈ A) (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (hL : 2 * B / Δ * M ^ 2 < L) (hτ : τ = tau m A (L - 2 * B / Δ * M ^ 2))
    (W : J → Fin m → Fin l → ℝ) (hW : ∀ c j i, W c j i ∈ A)
    (hcap : ∀ c j, ∑ i, (W c j i)^2 ≤ (l : ℝ) * M ^ 2)
    (hfloor : ∀ c, (l : ℝ) * L ≤ ∑ j, ∑ i, (W c j i)^2)
    (hl : 6 ≤ τ * l) (hε : (m : ℝ) * ε < (τ / 2) ^ m * τ / 24)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp ((m : ℝ) * ε * l)) :
    ∃ ω : Outcome m l, ∀ c, (τ / 2) ^ m * τ * l / 12 <
      ((badPositions R F (W c) ω).card : ℝ) := by
  have hl' : 0 < l := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hl
  have ht : 0 < τ := by rw [hτ]; exact (tau_bounds m A (sub_pos.mpr hL)).1
  have h1 : τ ≤ 1 := by
    rw [hτ]
    apply (min_le_left _ _).trans
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  choose z hz hbad using fun c =>
    pick_tuple hm hl' R hR hsym hB hΔ hsep hL hτ (W c) (hW c) (hcap c) (hfloor c)
  let test (c : J) : Test m l := fun j => matchesAtom (W c j) (z c j)
  obtain ⟨ω, hω⟩ := exists_good_exp test ht h1 hz hl hε hsize
  refine ⟨ω, fun c => (hω c).trans_le (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro i hi
  have hs := (Finset.mem_filter.mp hi).2
  have he : tuple (W c) ω i = z c := by
    funext j
    exact of_decide_eq_true (hs j)
  unfold badPositions
  apply Finset.mem_filter.mpr
  rw [he]
  exact ⟨Finset.mem_univ _, hbad c⟩

def differences (R : Matrix (Fin m) (Fin m) ℝ) (A F : Finset ℝ) : Finset ℝ :=
  let inputs := Fintype.piFinset (fun _ : Fin m => A)
  let cases := inputs.product (Finset.univ.product F)
  cases.image (fun x => |(R *ᵥ x.1) x.2.1 - x.2.2|)

/-- The minimum of one and the nonzero output-to-symbol distances. -/
def gap (R : Matrix (Fin m) (Fin m) ℝ) (A F : Finset ℝ) : ℝ :=
  (insert 1 ((differences R A F).filter fun d => 0 < d)).min' (Finset.insert_nonempty _ _)

theorem gap_pos (R : Matrix (Fin m) (Fin m) ℝ) (A F : Finset ℝ) : 0 < gap R A F := by
  have h := Finset.min'_mem (insert 1 ((differences R A F).filter fun d => 0 < d))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp h with he | he
  · unfold gap
    rw [he]
    exact one_pos
  · exact (Finset.mem_filter.mp he).2

theorem gap_le_one (R : Matrix (Fin m) (Fin m) ℝ) (A F : Finset ℝ) : gap R A F ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem gap_le {R : Matrix (Fin m) (Fin m) ℝ} {z : Fin m → ℝ} (hz : ∀ j, z j ∈ A)
    {r : Fin m} (hr : (R *ᵥ z) r ∉ F) {y : ℝ} (hy : y ∈ F) :
    gap R A F ≤ |(R *ᵥ z) r - y| := by
  have hne : (R *ᵥ z) r ≠ y := by
    intro he
    exact hr (he.symm ▸ hy)
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  apply Finset.mem_filter.mpr
  refine ⟨?_, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
  exact Finset.mem_image.mpr ⟨(z,r,y), Finset.mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr hz, Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩⟩, rfl⟩

/-- Every incompatible position contributes at least one squared gap to the error. -/
theorem badPositions_energy (R : Matrix (Fin m) (Fin m) ℝ) (hsym : ∀ x ∈ A, -x ∈ A)
    (u : Fin m → Fin l → ℝ) (hu : ∀ j i, u j i ∈ A) (ω : Outcome m l)
    (v : Fin m → Fin l → ℝ) (hv : ∀ r i, v r i ∈ F) :
    ((badPositions R F u ω).card : ℝ) * (gap R A F)^2 ≤
      ∑ i, ∑ r, ((R *ᵥ tuple u ω i) r - v r i)^2 := by
  calc
    _ = ∑ _i ∈ badPositions R F u ω, (gap R A F)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ badPositions R F u ω, ∑ r, ((R *ᵥ tuple u ω i) r - v r i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
      have hz (j : Fin m) : tuple u ω i j ∈ A := signed_mem hsym (hu j _) _
      have he := pow_le_pow_left₀ (gap_pos R A F).le (gap_le hz hr (hv r i)) 2
      rw [sq_abs] at he
      exact he.trans (Finset.single_le_sum
        (f := fun r => ((R *ᵥ tuple u ω i) r - v r i)^2)
        (fun r _ => sq_nonneg _) (Finset.mem_univ r))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The permutations work simultaneously for every input candidate and every word
over the output alphabet. The gap is fixed before the stream length is chosen. -/
theorem exists_mixer_distance (hm : 0 < m)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (hsym : ∀ x ∈ A, -x ∈ A) (hB : ∀ x ∈ F, |x| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x - y|)
    (hL : 2 * B / Δ * M ^ 2 < L) (hτ : τ = tau m A (L - 2 * B / Δ * M ^ 2))
    (W : J → Fin m → Fin l → ℝ) (hW : ∀ c j i, W c j i ∈ A)
    (hcap : ∀ c j, ∑ i, (W c j i)^2 ≤ (l : ℝ) * M ^ 2)
    (hfloor : ∀ c, (l : ℝ) * L ≤ ∑ j, ∑ i, (W c j i)^2)
    (hl : 6 ≤ τ * l) (hε : (m : ℝ) * ε < (τ / 2) ^ m * τ / 24)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp ((m : ℝ) * ε * l)) :
    ∃ ω : Outcome m l, ∀ c, ∀ v : Fin m → Fin l → ℝ, (∀ r i, v r i ∈ F) →
      (τ / 2) ^ m * τ * l / 12 * (gap R A F)^2 <
        ∑ i, ∑ r, ((R *ᵥ tuple (W c) ω i) r - v r i)^2 := by
  obtain ⟨ω, hω⟩ := exists_mixer hm R hR hsym hB hΔ hsep hL hτ W hW hcap hfloor hl hε hsize
  refine ⟨ω, fun c v hv => ?_⟩
  exact (mul_lt_mul_of_pos_right (hω c) (pow_pos (gap_pos R A F) 2)).trans_le
    (badPositions_energy R hsym (W c) (hW c) ω v hv)

end
end SignMixer
