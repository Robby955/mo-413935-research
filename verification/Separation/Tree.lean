module

public import Separation.Penalty
public import Separation.Signed

/-! Information budget simultaneously for all reverse labels in a sequence of merges. -/

@[expose] public section
noncomputable section
namespace SignPairing

open SignDyadic Finset

variable {ι B : Type} [Fintype ι] [DecidableEq B]

def errors (u x : ι → B) := (univ.filter fun i => x i ≠ u i).card

def signedCost (f : B → ℤ) (x y : ι → B) (σ : Equiv.Perm ι) :=
  (Fintype.card ι : ℝ) * mutualInfo (signWeight (fun _ : ι => (Fintype.card ι : ℝ)⁻¹))
    (signedLeft (f ∘ x)) (signedRight (f ∘ (y ∘ σ)))

variable [Fintype B]

private theorem exp_cost (β : ℝ) (f : B → ℤ) (hf : Function.Injective f)
    (hf0 : ∀ a, 0 ≤ f a) (u v x y : ι → B) (σ : Equiv.Perm ι) :
    Real.exp (signedCost f x y σ - β * ((errors u x : ℝ) + errors v y)) =
    penalty (Real.exp (-β)) u x * penalty (Real.exp (-β)) v y *
      Real.exp (logRatio x y (y ∘ σ)) := by
  rw [penalty_eq, penalty_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, logRatio_signed x y σ hf hf hf0 hf0]
  unfold errors signedCost
  congr 1
  ring

variable {I X : Type} [Fintype I] [LinearOrder I] [Fintype X]
  {J A : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The right side only uses the sizes of the candidate set, the local alphabets
and the blocks. Only the rounded labels u,v must be determined by past choices. -/
theorem simultaneous_info (β : ℝ) (f : (i : I) → A i → ℤ)
    (hf : ∀ i, Function.Injective (f i)) (hf0 : ∀ i a, 0 ≤ f i a)
    (u v : X → (i : I) → ((j : I) → Equiv.Perm (J j)) → J i → A i)
    (hu : ∀ a i j, j ≤ i → ∀ ω σ, u a j (Function.update ω i σ) = u a j ω)
    (hv : ∀ a i j, j ≤ i → ∀ ω σ, v a j (Function.update ω i σ) = v a j ω)
    (B₀ : ℝ) (hsize : (Fintype.card X : ℝ) *
      (∏ i, budget (J i) (A i) (Real.exp (-β))) ≤ Real.exp B₀) :
    ∃ ω : (i : I) → Equiv.Perm (J i), ∀ (a : X) (x y : (i : I) → J i → A i),
      ∑ i, signedCost (f i) (x i) (y i) (ω i) ≤
      B₀ + β * ∑ i, ((errors (u a i ω) (x i) : ℝ) + errors (v a i ω) (y i)) := by
  obtain ⟨ω, hω⟩ := simultaneous_pairings (Real.exp_pos (-β)).le u v hu hv
  refine ⟨ω, fun a x y => ?_⟩
  rw [← sub_le_iff_le_add, mul_sum, ← sum_sub_distrib, ← Real.exp_le_exp, Real.exp_sum]
  exact le_trans (prod_congr rfl (fun i _ =>
    exp_cost β (f i) (hf i) (hf0 i) _ _ _ _ _)).le ((hω a x y).trans hsize)

end SignPairing
end
