module

public import Separation.Sparse
public import Separation.Binary

/-! A low average number of large coordinates gives a small cover by sparse approximations. -/

@[expose] public section

namespace SignCover
open Matrix SignBinary
noncomputable section

variable {ι α : Type} [Fintype ι]

/-- Number of coordinates exceeding the threshold in magnitude. -/
def load (r : ℝ) (x : ι → ℝ) : ℝ := ∑ i, if r < |x i| then (1 : ℝ) else 0

theorem prefix_load [Fintype α] (r : ℝ) (U V : Matrix ι α ℝ) (x : Bool × α → ℝ) :
    load r (prefixMatrix U V *ᵥ x) =
      load r (U *ᵥ fun j => x (true,j)) + load r (V *ᵥ fun j => x (false,j)) := by
  rw [prefix_action]
  unfold load
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp

private theorem support_sum {K : Type} [Zero K] [DecidableEq K] (z : ι → K) :
    ((Finset.univ.filter fun i => z i ≠ 0).card : ℝ) =
      ∑ i, if z i ≠ 0 then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Every large coordinate outside the label support incurs squared error at least r². -/
theorem load_bound {r : ℝ} (hr : 0 < r) (x : ι → ℝ) (z : ι → ℤ) (d : ℝ) :
    load r x ≤ ((Finset.univ.filter fun i => z i ≠ 0).card : ℝ) +
      (1 / r^2) * ∑ i, (x i - d * z i)^2 := by
  rw [load, support_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hp : 0 ≤ (1 / r^2) * (x i - d * z i)^2 := by positivity
  by_cases hz : z i ≠ 0
  · rw [ite_eq_left hz]
    split <;> linarith
  rw [ite_eq_right hz]
  split
  · next hi =>
      have hsq := pow_le_pow_left₀ hr.le hi.le 2
      rw [sq_abs] at hsq
      rw [not_ne_iff.mp hz, Int.cast_zero, mul_zero, sub_zero, zero_add, one_div,
        inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hr), one_mul]
      exact hsq
  · simpa only [zero_add] using hp

private theorem sparse_of_load {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x : Fin n → ℝ)
    (hx : load (Real.sqrt ρ) x ≤ ρ * n) :
    ∃ v : Fin n → ℝ, ((SignSparse.support v).card : ℝ) ≤ ρ * n ∧
      SignSparse.energy (x - v) ≤ ρ * n := by
  let v (i : Fin n) := if Real.sqrt ρ < |x i| then x i else 0
  refine ⟨v, le_trans ?_ hx, ?_⟩
  · rw [SignSparse.support, support_sum, load]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : Real.sqrt ρ < |x i|
    · rw [ite_eq_left h]
      split <;> norm_num
    · simp [v,h]
  · calc
      _ ≤ ∑ _i : Fin n, ρ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : Real.sqrt ρ < |x i|
        · simpa [v,h] using hρ.le
        · have hs := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h) 2
          rw [sq_abs, Real.sq_sqrt hρ.le] at hs
          simpa [v,h] using hs
      _ = _ := by simp [mul_comm]

private theorem spacing (D : Finset ℝ) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ d e : ↥D, d ≠ e → Δ ≤ |(d : ℝ) - e| := by
  let S := (D.product D).image fun p => |p.1 - p.2|
  let T := insert 1 (S.filter fun a => 0 < a)
  have ht : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' ht, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (T.min'_mem ht) with h|h
    · exact h.symm ▸ zero_lt_one
    · exact (Finset.mem_filter.mp h).2
  · intro d e hne
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    refine Finset.mem_filter.mpr ⟨?_, abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h)))⟩
    exact Finset.mem_image.mpr ⟨(d.val,e.val), Finset.mem_product.mpr ⟨d.property,e.property⟩, rfl⟩

/-- One of the k transforms must have small load. Truncating there gives both
small support and small error, so each of these k classes obeys the sparse count. -/
theorem cover (D : Finset ℝ) (hD : D.Nonempty) (hmax : ∀ x ∈ D, |x| ≤ 32)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < r ∧ ∀ {n k : ℕ}, 0 < k →
      ∀ V : Fin k → Matrix (Fin n) (Fin n) ℝ, (∀ t, (V t)ᵀ * V t = 1) →
      ∀ S : Finset (Fin n → ℝ), (∀ x ∈ S, ∀ i, x i ∈ D) →
      (∀ x ∈ S, (∑ t, load r (V t *ᵥ x)) ≤ ρ * k * n) →
      (S.card : ℝ) ≤ k * Real.exp (ε * n) := by
  classical
  let _ : Nonempty ↥D := ⟨⟨hD.choose,hD.choose_spec⟩⟩
  obtain ⟨Δ,hΔ,hsep⟩ := spacing D
  obtain ⟨ρ,hρ,hρ',hsparse⟩ := SignSparse.sparse_exponential (fun d : ↥D => (d : ℝ))
    (by norm_num : (0:ℝ) ≤ 32) hΔ hε (fun d => hmax d d.property) hsep
  refine ⟨ρ,Real.sqrt ρ,hρ,hρ',Real.sqrt_pos.mpr hρ,?_⟩
  intro n k hk V hV S hS hsum
  let C (t : Fin k) := S.filter fun x => load (Real.sqrt ρ) (V t *ᵥ x) ≤ ρ * n
  have hcount (t : Fin k) : ((C t).card : ℝ) ≤ Real.exp (ε * n) := by
    let word : ↥(C t) → Fin n → ↥D :=
      fun x i => ⟨x.val i, hS x.val (Finset.mem_filter.mp x.property).1 i⟩
    have hinj : Function.Injective word := by
      intro a b eq
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun eq i)
    have hb := hsparse word hinj (V t) (hV t)
      (fun a => sparse_of_load hρ (V t *ᵥ a.val) (Finset.mem_filter.mp a.property).2)
    simpa only [Fintype.card_coe] using hb
  have hsub : S ⊆ Finset.univ.biUnion C := by
    intro x hx
    have hex : ∃ t, load (Real.sqrt ρ) (V t *ᵥ x) ≤ ρ * n := by
      let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
      by_contra! h
      have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      linarith only [hlt, hsum x hx]
    obtain ⟨t,ht⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx,ht⟩⟩
  calc
    _ ≤ ((∑ t, (C t).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ ≤ ∑ _t : Fin k, Real.exp (ε * n) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun t _ => hcount t
    _ = _ := by simp

end
end SignCover
