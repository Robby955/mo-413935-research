module

public import Separation.Tree
public import Mathlib.Data.Int.Interval

/-! The nonzero count for the children of a reverse Walsh merge. -/

@[expose] public section
noncomputable section
namespace SignForest
open SignDyadic SignPairing Finset

variable {ι : Type} [Fintype ι]

def nz (v : ι → ℤ) : ℝ := (univ.filter fun i => v i ≠ 0).card

def H (v : ι → ℤ) : ℝ :=
  signedEntropy (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun i => |v i|)

def left (z : ι × Bool → ℤ) (i : ι) := z (i,true) + z (i,false)

def right (z : ι × Bool → ℤ) (σ : Equiv.Perm ι) (i : ι) :=
  z (σ.symm i,true) - z (σ.symm i,false)

private theorem uniform_total [Nonempty ι] :
    (∑ _ : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

private theorem entropy_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (v : ι → ℤ) : 0 ≤ entropy w v := by
  unfold entropy
  apply neg_nonneg.mpr
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
    (Real.log_nonpos (mass_nonneg hw _ _) ?_)
  rw [← h1]
  refine sum_le_sum fun j _ => ?_
  split <;> first | exact le_rfl | exact hw j

theorem H_nonneg (v : ι → ℤ) : 0 ≤ H v := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [H, signedEntropy, entropy]
  | inr h =>
    exact entropy_nonneg (signWeight_nonneg (fun _ => by positivity))
      ((signWeight_sum _).trans uniform_total) _

private theorem log_bound {p n : ℝ} (hp : 0 ≤ p) (hn : 0 < n) :
    -(p * Real.log p) ≤ p * Real.log n + n⁻¹ - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using (inv_nonneg.mpr hn.le)
  have ht := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hn) h)
  rw [Real.log_div (inv_pos.mpr hn).ne' h.ne', Real.log_inv] at ht
  have hm := mul_le_mul_of_nonneg_left ht hp
  rw [mul_sub p _ 1, mul_div_cancel₀ _ h.ne', mul_one] at hm
  linarith only [hm]

private theorem entropy_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (v : ι → ℤ) (s : Finset ℤ) (hv : ∀ i, v i ∈ s) (hs : 0 < (s.card : ℝ)) :
    entropy w v ≤ Real.log s.card := by
  have he (φ : ℤ → ℝ) : ∑ z ∈ s, mass w v z * φ z = ∑ i, w i * φ (v i) := by
    simp only [mass, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq, ite_eq_left (hv i)]
  have ht : ∑ z ∈ s, mass w v z = 1 := by
    simpa [h1] using he (fun _ => 1)
  unfold entropy
  rw [← he (fun z => Real.log (mass w v z)), ← sum_neg_distrib]
  exact (sum_le_sum (fun i _ => log_bound (mass_nonneg hw v i) hs)).trans (by
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ht, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hs.ne', one_mul, add_sub_cancel_right])

/-- The signed empirical law of a bounded string has at most 2K+1 possible values. -/
theorem H_le (v : ι → ℤ) {K : ℕ} (hk : ∀ i, |v i| ≤ (K : ℤ)) :
    H v ≤ Real.log (2 * (K : ℝ) + 1) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp only [H, signedEntropy, entropy, sum_of_isEmpty, neg_zero]
    exact Real.log_nonneg (by simp)
  | inr h =>
    let s := Icc (-(K : ℤ)) (K : ℤ)
    have hc : (s.card : ℝ) = 2 * (K : ℝ) + 1 := by
      have hc' : s.card = 2 * K + 1 := by
        unfold s
        rw [Int.card_Icc]
        omega
      rw [hc']
      push_cast
      rfl
    rw [← hc]
    refine entropy_le (signWeight_nonneg (fun _ => by positivity))
      ((signWeight_sum _).trans uniform_total) _ _ ?_ (by rw [hc]; positivity)
    intro i
    apply mem_Icc.mpr
    apply abs_le.mp
    simp [signedLeft, withSign, apply_ite abs, hk]

private theorem pair_abs (a b : ℤ) :
    (abs (|a + b| + |a - b|) = 2 * |a| ∧ abs (|a + b| + -|a - b|) = 2 * |b|) ∨
    (abs (|a + b| + |a - b|) = 2 * |b| ∧ abs (|a + b| + -|a - b|) = 2 * |a|) := by
  simp only [Int.abs_eq_natAbs]
  omega

private theorem signedEntropy_double (w : ι → ℝ) (x : ι → ℤ) :
    signedEntropy w (fun i => 2 * x i) = signedEntropy w x := by
  have hd (i : ι × Bool × Bool) :
      signedLeft (fun j => 2 * x j) i = 2 * signedLeft x i := by
    simp [signedLeft, withSign, mul_ite]
  simp only [signedEntropy, entropy, mass, hd, mul_right_inj' (show (2 : ℤ) ≠ 0 by decide)]

private theorem merge_entropy (z : ι × Bool → ℤ) (σ : Equiv.Perm ι) :
    signedEntropy (mergeWeight (fun _ : ι => (Fintype.card ι : ℝ)⁻¹))
      (mergeLabels (fun i => |left z i|) ((fun i => |right z σ i|) ∘ σ)) = H z := by
  let p (i : ι) := abs (|left z i| + |right z σ (σ i)|) = 2 * |z (i, true)| ∧
    abs (|left z i| + -|right z σ (σ i)|) = 2 * |z (i, false)|
  let : DecidablePred p := fun i => by unfold p; infer_instance
  let τ : Equiv.Perm (ι × Bool) := Equiv.prodCongrRight
    (fun i => if p i then Equiv.refl Bool else Equiv.swap true false)
  have hl : mergeLabels (fun i => |left z i|) ((fun i => |right z σ i|) ∘ σ) =
      (fun i => 2 * |z i|) ∘ τ := by
    funext ⟨i,b⟩
    by_cases h : p i
    · cases b <;> simp [mergeLabels, withSign, τ, h, h.1, h.2]
    · have hp := pair_abs (z (i, true)) (z (i, false))
      have h' : abs (|left z i| + |right z σ (σ i)|) = 2 * |z (i, false)| ∧
          abs (|left z i| + -|right z σ (σ i)|) = 2 * |z (i, true)| := by
        simp only [p, left, right, Equiv.symm_apply_apply] at h ⊢
        exact hp.resolve_left h
      cases b <;> simp [mergeLabels, withSign, τ, h, h'.1, h'.2]
  have hw : mergeWeight (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) =
      fun _ : ι × Bool => (Fintype.card (ι × Bool) : ℝ)⁻¹ := by
    funext i
    simp [mergeWeight, Fintype.card_prod, div_eq_mul_inv, mul_comm]
  rw [hl, hw, signedEntropy_perm _ _ τ (fun _ => rfl),
    signedEntropy_double _ (fun i => |z i|)]
  rfl

private theorem nz_eq [Nonempty ι] (v : ι → ℤ) :
    nz v = (Fintype.card ι : ℝ) *
      nonzeroMass (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun i => |v i|) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold nz nonzeroMass
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_inv_cancel₀ hn]
  simp [ne_eq]

theorem nz_perm (v : ι → ℤ) (σ : Equiv.Perm ι) : nz (v ∘ σ) = nz v := by
  unfold nz
  rw [← sum_boole, ← sum_boole]
  exact Equiv.sum_comp σ (fun i => if v i ≠ 0 then (1 : ℝ) else 0)

private theorem nz_pair [Nonempty ι] (x y : ι → ℤ) (σ : Equiv.Perm ι) :
    nz x + nz y = 2 * (Fintype.card ι : ℝ) *
      density (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i => |x i|) ((fun i => |y i|) ∘ σ) := by
  rw [← nz_perm y σ, nz_eq x, nz_eq (y ∘ σ)]
  unfold density
  simp only [Function.comp_def]
  ring

/-- Each inverse pairing is charged its own information and the change in
total signed entropy. The entropy terms cancel at the common nodes of a tree. -/
theorem merge_bound (z : ι × Bool → ℤ) (σ : Equiv.Perm ι)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 1000) :
    nz (left z) + nz (right z σ) ≤
      8 * δ * (Fintype.card ι : ℝ) + (8 / δ^2) *
        (2 * signedCost id (fun i => |left z i|) (fun i => |right z σ i|) σ +
          (2 * (Fintype.card ι : ℝ)) * H z -
          (Fintype.card ι : ℝ) * H (left z) - (Fintype.card ι : ℝ) * H (right z σ)) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [nz, signedCost]
  | inr h =>
    let w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
    let X := fun i => |left z i|
    let Y := fun i => |right z σ i|
    have hw : ∀ i, 0 ≤ w i := fun _ => by unfold w; positivity
    have hx : ∀ i, 0 ≤ X i := fun _ => abs_nonneg _
    have hy : ∀ i, 0 ≤ (Y ∘ σ) i := fun _ => abs_nonneg _
    have hE := signed_merge_identity hw hx hy
    rw [merge_entropy z σ, signedEntropy_perm w Y σ (fun _ => rfl)] at hE
    have hD := signed_density_bound hw uniform_total hd hd' hx hy
    rw [show mutualInfo (signWeight w) (signedLeft X + signedRight (Y ∘ σ))
        (signedLeft X - signedRight (Y ∘ σ)) =
      2 * H z - (H (left z) + H (right z σ) - mutualInfo w X (Y ∘ σ)) from
      (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hE.symm))] at hD
    have hC : signedCost id X Y σ =
        (Fintype.card ι : ℝ) * mutualInfo w X (Y ∘ σ) :=
      congrArg (fun q => (Fintype.card ι : ℝ) * q) (signed_mutualInfo w hx hy)
    rw [nz_pair _ _ σ, hC]
    exact (mul_le_mul_of_nonneg_left hD
      (show 0 ≤ 2 * (Fintype.card ι : ℝ) by positivity)).trans (by ring_nf; exact le_rfl)

end SignForest
end
