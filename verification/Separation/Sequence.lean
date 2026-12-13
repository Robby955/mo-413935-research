module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Conditional moment bounds on a finite product of possibly different sample spaces. -/

@[expose] public section
namespace SignSequence
noncomputable section
open Finset

variable {I : Type} [Fintype I] [LinearOrder I] {Ω : I → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

private def swap (i : I) (p : ((j : I) → Ω j) × Ω i) :=
  (Function.update p.1 i p.2, p.1 i)

omit [Fintype I] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] in
private theorem swap_inv (i : I) : Function.Involutive (swap (Ω := Ω) i) := by
  rintro ⟨ω, a⟩
  simp only [swap, Function.update_self, Function.update_idem, Function.update_eq_self]

/-- A bound averaged only in the current coordinate can be multiplied by
a nonnegative function that does not depend on that coordinate. -/
theorem single (i : I) (F G : ((j : I) → Ω j) → ℝ) (C : ℝ)
    (hg : ∀ ω, 0 ≤ G ω) (hgi : ∀ ω a, G (Function.update ω i a) = G ω)
    (hf : ∀ ω, ∑ a, F (Function.update ω i a) ≤ (Fintype.card (Ω i) : ℝ) * C) :
    ∑ ω, F ω * G ω ≤ C * ∑ ω, G ω := by
  let e := (swap_inv (Ω := Ω) i).toPerm _
  have h := Equiv.sum_comp e (fun p => F p.1 * G p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ ω, ∑ a, F (Function.update ω i a) * G (Function.update ω i a)) =
    ∑ ω, ∑ _a : Ω i, F ω * G ω at h
  simp only [hgi, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_assoc, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := Ω i)) : (0 : ℝ) < _)
  rw [← h, ← mul_assoc, mul_sum]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hf ω) (hg ω)

/-- A finite version of iterated conditional expectation. -/
theorem product (Z : I → ((j : I) → Ω j) → ℝ) (C : I → ℝ)
    (hz : ∀ i ω, 0 ≤ Z i ω) (hc : ∀ i, 0 ≤ C i)
    (hpast : ∀ i j, j < i → ∀ ω a, Z j (Function.update ω i a) = Z j ω)
    (hstep : ∀ i ω, ∑ a, Z i (Function.update ω i a) ≤ (Fintype.card (Ω i) : ℝ) * C i)
    (s : Finset I) :
    ∑ ω, ∏ i ∈ s, Z i ω ≤ (Fintype.card ((j : I) → Ω j) : ℝ) * ∏ i ∈ s, C i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hlt ih =>
    have hmem : i ∉ s := fun h => lt_irrefl i (hlt i h)
    simp only [prod_insert hmem]
    have h := single i (Z i) (fun ω => ∏ j ∈ s, Z j ω) (C i)
      (fun ω => prod_nonneg fun j _ => hz j ω)
      (fun ω a => prod_congr rfl fun j hj => hpast i j (hlt j hj) ω a) (hstep i)
    exact h.trans ((mul_le_mul_of_nonneg_left ih (hc i)).trans_eq (mul_left_comm _ _ _))

/-- One common outcome controls the products for every candidate input. -/
theorem simultaneous {X : Type} [Fintype X] (Z : X → I → ((j : I) → Ω j) → ℝ) (C : I → ℝ)
    (hz : ∀ x i ω, 0 ≤ Z x i ω) (hc : ∀ i, 0 ≤ C i)
    (hpast : ∀ x i j, j < i → ∀ ω a, Z x j (Function.update ω i a) = Z x j ω)
    (hstep : ∀ x i ω, ∑ a, Z x i (Function.update ω i a) ≤ (Fintype.card (Ω i) : ℝ) * C i) :
    ∃ ω, ∀ x, (∏ i, Z x i ω) ≤ Fintype.card X * ∏ i, C i := by
  classical
  have h : (∑ ω, ∑ x, ∏ i, Z x i ω) ≤
      ∑ _ω : (j : I) → Ω j, (Fintype.card X : ℝ) * ∏ i, C i := by
    rw [sum_comm]
    refine (sum_le_sum fun x _ => product (Z x) C (hz x) hc (hpast x) (hstep x) univ).trans_eq ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_left_comm]
  obtain ⟨ω, _, hω⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨ω, fun x => le_trans (single_le_sum (f := fun x => ∏ i, Z x i ω)
    (fun y _ => prod_nonneg fun i _ => hz y i ω) (mem_univ x)) hω⟩

end
end SignSequence
