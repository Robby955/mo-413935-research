module

public import Separation.Pairing
public import Separation.Sequence

/-! Charge discrepancies with a rounded string before summing over all trial labels. -/

@[expose] public section
noncomputable section
namespace SignPairing

open Finset

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]

def penalty (r : ℝ) (u x : ι → B) := ∏ i, if x i = u i then (1 : ℝ) else r

omit [Fintype B] [DecidableEq ι] in
theorem penalty_eq (r : ℝ) (u x : ι → B) :
    penalty r u x = r ^ (univ.filter fun i => x i ≠ u i).card := by
  rw [← Finset.prod_const, prod_filter]
  simp [penalty, ite_not]

omit [Fintype B] [DecidableEq ι] in
theorem penalty_nonneg {r : ℝ} (hr : 0 ≤ r) (u x : ι → B) :
    0 ≤ penalty r u x := by rw [penalty_eq]; exact pow_nonneg hr _

theorem penalty_sum (r : ℝ) (u : ι → B) :
    ∑ x, penalty r u x = (1 + ((Fintype.card B : ℝ) - 1) * r) ^ Fintype.card ι := by
  have he (i : ι) : ∑ b, (if b = u i then (1 : ℝ) else r) =
      1 + ((Fintype.card B : ℝ) - 1) * r := by
    have h (b : B) : (if b = u i then (1 : ℝ) else r) =
        (if b = u i then 1 - r else 0) + r := by split <;> ring
    simp_rw [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, nsmul_eq_mul]
    ring
  unfold penalty
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (f := fun i b => if b = u i then (1 : ℝ) else r)]
  simp_rw [he, prod_const, card_univ]

def trial (r : ℝ) (u v : ι → B) (σ : Equiv.Perm ι) :=
  ∑ x, ∑ y, penalty r u x * penalty r v y * Real.exp (logRatio x y (y ∘ σ))

def budget (ι B : Type) [Fintype ι] [Fintype B] (r : ℝ) :=
  ((Fintype.card ι : ℝ) + 1) ^ (Fintype.card B * Fintype.card B + Fintype.card B) *
    (1 + ((Fintype.card B : ℝ) - 1) * r) ^ (2 * Fintype.card ι)

theorem trial_le {r : ℝ} (hr : 0 ≤ r) (u v x y : ι → B) (σ : Equiv.Perm ι) :
    penalty r u x * penalty r v y * Real.exp (logRatio x y (y ∘ σ)) ≤ trial r u v σ := by
  have h (a b : ι → B) : 0 ≤ penalty r u a * penalty r v b * Real.exp (logRatio a b (b ∘ σ)) :=
    mul_nonneg (mul_nonneg (penalty_nonneg hr _ _) (penalty_nonneg hr _ _)) (Real.exp_pos _).le
  exact (single_le_sum (fun b _ => h x b) (mem_univ y)).trans
    (single_le_sum (fun a _ => sum_nonneg fun b _ => h a b) (mem_univ x))

/-- One conditional estimate allows arbitrary trial pairs, including labels chosen
after seeing the permutation. -/
theorem trial_moment {r : ℝ} (hr : 0 ≤ r) (u v : ι → B) :
    ∑ σ, trial r u v σ ≤ (Fintype.card (Equiv.Perm ι) : ℝ) * budget ι B r := by
  unfold trial
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, penalty r u x * penalty r v y *
          ((Fintype.card (Equiv.Perm ι) : ℝ) *
          ((Fintype.card ι : ℝ)+1) ^ (Fintype.card B * Fintype.card B + Fintype.card B)) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (pairing_moment x y)
        (mul_nonneg (penalty_nonneg hr _ _) (penalty_nonneg hr _ _))
    _ = _ := by
      simp only [← sum_mul, ← mul_sum, penalty_sum, budget, mul_comm 2 (Fintype.card ι),
        pow_mul]
      ring

section
variable {I X : Type} [Fintype I] [LinearOrder I] [Fintype X]
  {J A : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The two rounded strings at each node are fixed before the current or later
permutations are drawn. The trial labels x and y have no such restriction. -/
theorem simultaneous_pairings {r : ℝ} (hr : 0 ≤ r)
    (u v : X → (i : I) → ((j : I) → Equiv.Perm (J j)) → J i → A i)
    (hu : ∀ a i j, j ≤ i → ∀ ω σ, u a j (Function.update ω i σ) = u a j ω)
    (hv : ∀ a i j, j ≤ i → ∀ ω σ, v a j (Function.update ω i σ) = v a j ω) :
    ∃ ω : (i : I) → Equiv.Perm (J i), ∀ (a : X) (x y : (i : I) → J i → A i),
      (∏ i, penalty r (u a i ω) (x i) * penalty r (v a i ω) (y i) *
        Real.exp (logRatio (x i) (y i) (y i ∘ ω i))) ≤ Fintype.card X * ∏ i, budget (J i) (A i) r := by
  let Z (a : X) (i : I) (ω : (j : I) → Equiv.Perm (J j)) :=
    trial r (u a i ω) (v a i ω) (ω i)
  have hz (a : X) (i : I) (ω : (j : I) → Equiv.Perm (J j)) : 0 ≤ Z a i ω := by
    unfold Z trial
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
      (mul_nonneg (penalty_nonneg hr _ _) (penalty_nonneg hr _ _)) (Real.exp_pos _).le
  have hc (i : I) : 0 ≤ budget (J i) (A i) r := by
    unfold budget
    rw [mul_comm 2 (Fintype.card (J i)), pow_mul]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have hpast (a : X) (i j : I) (hij : j < i) (ω : (k : I) → Equiv.Perm (J k)) (σ) :
      Z a j (Function.update ω i σ) = Z a j ω := by
    unfold Z
    rw [hu a i j hij.le, hv a i j hij.le, Function.update_of_ne hij.ne]
  have hstep (a : X) (i : I) (ω : (j : I) → Equiv.Perm (J j)) :
      ∑ σ, Z a i (Function.update ω i σ) ≤
        (Fintype.card (Equiv.Perm (J i)) : ℝ) * budget (J i) (A i) r := by
    simp only [Z, hu a i i le_rfl, hv a i i le_rfl, Function.update_self]
    exact trial_moment hr _ _
  obtain ⟨ω, hω⟩ := SignSequence.simultaneous Z _ hz hc hpast hstep
  refine ⟨ω, fun a x y => le_trans ?_ (hω a)⟩
  exact prod_le_prod₀ (fun i _ => mul_nonneg
    (mul_nonneg (penalty_nonneg hr _ _) (penalty_nonneg hr _ _)) (Real.exp_pos _).le)
    (fun i _ => trial_le hr _ _ _ _ _)
end
end SignPairing
end
