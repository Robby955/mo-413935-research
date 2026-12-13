module

public import Separation.Stage

/-! A single step of the induction. The same smaller matrix is used on both
children. Averaging chooses a permutation before the reverse labels are known. -/

@[expose] public section
noncomputable section
namespace SignStage

open Matrix Finset SignBinary SignForest SignMagnitude SignCover SignPairing
variable {n k K : ℕ} {D : Finset ℝ} {d δ r η B β : ℝ}

def charge (d δ r β : ℝ) :=
  1/r^2 + (8/δ^2)*2*(β*(4/(d/Real.sqrt 2)^2))

private theorem children_bound (σ : Equiv.Perm (Fin n)) {z : Fin n × Bool → ℤ}
    (hz : ∀ i, |z i| ≤ (K : ℤ)) :
    (∀ i, |left z i| ≤ ((2*K : ℕ) : ℤ)) ∧
    (∀ i, |right z σ i| ≤ ((2*K : ℕ) : ℤ)) := by
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨fun i => (inverse_label_bounds σ hz i).1, fun i => (inverse_label_bounds σ hz i).2⟩

/-- The information cost controls the large coordinates at a merge.
The error is measured against the actual real output, so no label or
rounding decision is required to be consistent with any other level. -/
theorem merge_estimate (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000)
    (hr : 0 < r) (hβ : 0 ≤ β) (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (z : Fin n × Bool → ℤ) (hz : ∀ i, |z i| ≤ (K : ℤ)) :
    load r x + load r y ≤
      8*δ*n + (8/δ^2) * (2*Real.log (weight (2*K) (d/Real.sqrt 2) β x y σ) +
        (2*(n:ℝ))*H z - (n:ℝ)*H (left z) - (n:ℝ)*H (right z σ)) +
      charge d δ r β * residual d (merge σ x y) z := by
  have hl : load r x ≤ nz (left z) +
      1/r^2 * residual (d/Real.sqrt 2) x (left z) := load_bound hr _ _ _
  have hy : load r y ≤ nz (right z σ) +
      1/r^2 * residual (d/Real.sqrt 2) y (right z σ) := load_bound hr _ _ _
  obtain ⟨hleft, hright⟩ := children_bound σ hz
  have hi := information (show 0 < d/Real.sqrt 2 by positivity) hβ x y σ
    (left z) (right z σ) hleft hright
  have hm := merge_bound z σ hδ hδ'
  rw [Fintype.card_fin] at hm
  have he : residual d (merge σ x y) z =
      residual (d/Real.sqrt 2) x (left z) +
      residual (d/Real.sqrt 2) y (right z σ) := merge_inverse_error σ x y z d
  rw [he, charge]
  linarith only [hl, hy, hm, mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ (8/δ^2)*2)]

private theorem advance_load (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000)
    (hr : 0 < r) (hβ : 0 ≤ β) (U : Mat n) (V : Fin k → Mat n)
    (p : (Fin n → ↥D) → ℝ)
    (hc : ∀ x z, (∀ i, |z i| ≤ ((2*K : ℕ) : ℤ)) →
      (∑ t, load r (V t *ᵥ readWord x)) ≤
        4*δ*k*n + (8/δ^2)*(2*p x + (n : ℝ)*H z) +
          B * residual (d/Real.sqrt 2) (U *ᵥ readWord x) z)
    (σ : Equiv.Perm (Fin n)) (x : Fin (n*2) → ↥D) (z : Fin (n*2) → ℤ)
    (hz : ∀ i, |z i| ≤ (K : ℤ)) :
    (∑ t, load r (extend U V t *ᵥ readWord x)) ≤
      4*δ*(k+1 : ℕ)*(n*2 : ℕ) + (8/δ^2) *
        (2*paired (2*K) (d/Real.sqrt 2) β p (fun a => U *ᵥ readWord a) σ (halves n _ x) +
          ((n*2 : ℕ) : ℝ)*H z) +
        (B + charge d δ r β) * residual d (combine σ U *ᵥ readWord x) z := by
  let a := (halves n _ x).1
  let b := (halves n _ x).2
  let v := z ∘ outputs n
  have hv : ∀ i, |v i| ≤ (K : ℤ) := fun i => hz _
  obtain ⟨hl, hy⟩ := children_bound σ hv
  have hL := hc a (left v) hl
  have hR := hc b (right v σ) hy
  have h := merge_estimate hd hδ hδ' hr hβ (U *ᵥ readWord a) (U *ᵥ readWord b) σ v hv
  have herr : residual d (merge σ (U *ᵥ readWord a) (U *ᵥ readWord b)) v =
      residual (d/Real.sqrt 2) (U *ᵥ readWord a) (left v) +
      residual (d/Real.sqrt 2) (U *ᵥ readWord b) (right v σ) :=
    merge_inverse_error σ _ _ _ _
  have hh : H v = H z := H_comp (outputs n) z
  rw [herr, hh] at h
  rw [extend_load, combine_error]
  have ha : (halves n ℝ (readWord x)).1 = readWord a := rfl
  have hb : (halves n ℝ (readWord x)).2 = readWord b := rfl
  rw [ha,hb,paired]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  change _ ≤ _ + (8/δ^2)*(2*(p a + p b + Real.log
    (weight (2*K) (d/Real.sqrt 2) β (U *ᵥ readWord a) (U *ᵥ readWord b) σ)) +
    ((n:ℝ)*2)*H z) + (B + charge d δ r β) *
    (residual (d/Real.sqrt 2) (U *ᵥ readWord a) (left v) +
      residual (d/Real.sqrt 2) (U *ᵥ readWord b) (right v σ))
  linarith only [h, hL, hR]

theorem advance (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000)
    (hr : 0 < r) (hβ : 0 ≤ β)
    (hcost : budget (Fin n) (Fin (2*K+1)) (Real.exp (-β)) ≤ Real.exp (η*n))
    (h : Good D n k (2*K) (d/Real.sqrt 2) δ r (η/2) B) :
    Good D (n*2) (k+1) K d δ r η (B + charge d δ r β) := by
  obtain ⟨U,V,p,ho,hu,hv,hp,hc⟩ := h
  let u := fun a => U *ᵥ readWord (D := D) a
  obtain ⟨σ,hσ⟩ := choose_pairing (2*K) (d/Real.sqrt 2) β p u hp hcost
  refine ⟨combine σ U, extend U V, paired (2*K) (d/Real.sqrt 2) β p u σ ∘ halves n _,
    combine_ortho σ ho, combine_abs σ hu, extend_ortho ho hv, ?_, ?_⟩
  · simpa only [Function.comp_apply, Equiv.sum_comp (halves n ↥D)
      (fun a => Real.exp (paired (2*K) (d/Real.sqrt 2) β p u σ a))] using
      (Equiv.sum_comp (halves n ↥D) (fun a =>
        Real.exp (paired (2*K) (d/Real.sqrt 2) β p u σ a))).trans_le hσ
  · exact advance_load hd hδ hδ' hr hβ U V p hc σ

end SignStage
end
