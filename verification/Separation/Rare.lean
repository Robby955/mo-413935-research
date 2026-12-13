module

public import Separation.Stage
public import Separation.Family
public import Separation.Depth

/-! A uniform stage invariant at each depth implies subexponential counts
for all finite target alphabets in a fixed one-dimensional lattice. -/

@[expose] public section
namespace SignStage
open Matrix Finset SignBlock SignForest SignMagnitude SignCover

/-- Convert the cost bound at one stage into a load bound on the entire exceptional set. -/
private theorem exceptional_load {D E : Finset ℝ} {n k K : ℕ} {d δ r B ρ a : ℝ}
    (hstage : Good D n k K d δ r 1 B) (hB : 0 ≤ B)
    (hK : ∀ v ∈ E, ∃ z : ℤ, v = d*z ∧ |z| ≤ (K:ℤ))
    (hbound : 4*δ*k*n + (8/δ^2) * (2*(((D.card:ℝ)+1)*n) +
      (n:ℝ)*Real.log (2*(K:ℝ)+1)) + B*(a*n) ≤ ρ*k*n) :
    ∃ (U : Mat n) (V : Fin k → Mat n),
      Uᵀ * U = 1 ∧ (∀ i j, |U i j| = (Real.sqrt n)⁻¹) ∧
      (∀ t, (V t)ᵀ * V t = 1) ∧ ∀ x ∈ exceptional D E U (a*n),
        (∑ t, load r (V t *ᵥ x)) ≤ ρ*k*n := by
  obtain ⟨U,V,p,hU,hflat,hV,hexp,hload⟩ := hstage
  refine ⟨U,V,hU,hflat,hV,?_⟩
  intro x hx
  obtain ⟨hxD,w,hw,hnear⟩ := (mem_exceptional x).mp hx
  let u : Fin n → ↥D := fun i => ⟨x i,hxD i⟩
  have hp : p u ≤ ((D.card : ℝ)+1)*n :=
    Real.exp_le_exp.mp ((single_le_sum (fun v _ => (Real.exp_pos (p v)).le)
      (mem_univ u)).trans hexp)
  choose z hz hzk using fun i => hK (w i) (hw i)
  have herr : residual d (U *ᵥ readWord u) z ≤ a*n := by
    simp only [hz] at hnear
    exact hnear
  refine (hload u z hzk).trans (le_trans ?_ hbound)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
      (mul_le_mul_of_nonneg_left (H_le z hzk) (Nat.cast_nonneg _))) (by positivity)))
    (mul_le_mul_of_nonneg_left herr hB)

/-- Choose a fixed depth using half the requested rate. The coefficient B can
depend on the depth, so the squared tolerance is chosen after the stage. -/
theorem rare_of_good (D : Finset ℝ) (hD : D.Nonempty) (hmax : ∀ x ∈ D, |x| ≤ 32)
    (hgood : ∀ (k K : ℕ) (d δ r η : ℝ), 0 < d → 0 < δ → δ ≤ 1/1000 → 0 < r →
      0 < η → ∃ B : ℝ, 0 ≤ B ∧ ∃ t₀ : ℕ, ∀ b t : ℕ, t₀ ≤ t →
        Good D (12^b*2^t) k K d δ r η B)
    (E : Finset ℝ) (hE : ∃ d : ℝ, 0 < d ∧ ∀ v ∈ E, ∃ z : ℤ, v = d*z) :
    SignFamily.Rare D E := by
  intro ε hε
  obtain ⟨d,hd,hlat⟩ := hE
  obtain ⟨K,hK⟩ := SignDepth.bounded E d hlat
  obtain ⟨ρ,r,hρ,_,hr,hcover⟩ := cover D hD hmax (half_pos hε)
  obtain ⟨k,hk,δ,hδ,hδ',hchoose⟩ := SignDepth.choose K D.card ρ hρ
  obtain ⟨B,hB,t₁,hstage⟩ := hgood k K d δ r 1 hd hδ hδ' hr zero_lt_one
  obtain ⟨a,ha,hbound⟩ := hchoose B hB
  obtain ⟨t₂,habsorb⟩ := SignDepth.absorb k hε
  refine ⟨a,ha,max t₁ t₂,?_⟩
  intro b t ht
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  obtain ⟨U,V,hU,hflat,hV,hload⟩ :=
    exceptional_load (hstage b t ht₁) hB hK (hbound _)
  refine ⟨U,hU,hflat,?_⟩
  exact (hcover hk V hV _ (fun x hx => ((mem_exceptional x).mp hx).1) hload).trans
    (habsorb b t ht₂)

end SignStage
