module

public import Separation.Magnitude
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Selecting a single permutation after fixing the two child transforms.
An exponential sum over all inputs factorizes, so identical children suffice. -/

@[expose] public section
noncomputable section
namespace SignMagnitude
open SignPairing Finset

private theorem polynomial (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ((n : ℝ)+1)^a ≤ Real.exp (ε*n) := by
  let c := ε / (a+1 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (4 / c^2)
  refine ⟨N+1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : (4 : ℝ) ≤ n * c^2 :=
    (div_le_iff₀ (sq_pos_of_pos hc)).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))
  have hq : (n : ℝ) + 1 ≤ Real.exp (c*n) := by
    have hx := Real.pow_div_factorial_le_exp (c*n) (by positivity) 2
    norm_num [Nat.factorial] at hx
    nlinarith only [hx, hn1, mul_le_mul_of_nonneg_right hn2 (Nat.cast_nonneg n)]
  refine (pow_le_pow_left₀ (by positivity) hq a).trans ?_
  rw [← Real.exp_nat_mul, ← mul_assoc, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : c * (a+1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

/-- For any fixed alphabet, choose one penalty parameter valid above a
common order threshold. Only the requested rate and alphabet size matter. -/
theorem small_budget (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ β : ℝ, 0 ≤ β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      budget (Fin n) (Fin (K+1)) (Real.exp (-β)) ≤ Real.exp (η*n) := by
  let β := 4 * (K+1 : ℝ) / η
  have hb : 0 ≤ β := by unfold β; positivity
  obtain ⟨N,hN⟩ := polynomial ((K+1)*(K+1)+(K+1)) (half_pos hη)
  refine ⟨β, hb, N, fun n hn => ?_⟩
  have hpen : 1 + (K : ℝ) * Real.exp (-β) ≤ Real.exp (η/4) := by
    have hprod : β * η = 4 * (K+1 : ℝ) := div_mul_cancel₀ _ hη.ne'
    have h' : (K : ℝ) * Real.exp (-β) ≤ η/4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith only [hprod, hη, mul_le_mul_of_nonneg_right (Real.add_one_le_exp β) hη.le]
    linarith only [h', Real.add_one_le_exp (η/4)]
  simp only [budget, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  refine (mul_le_mul (hN n hn) (pow_le_pow_left₀ (by positivity) hpen (2*n))
      (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  congr 1
  ring

variable {X : Type} [Fintype X] {n : ℕ}

def paired (K : ℕ) (d β : ℝ) (p : X → ℝ) (u : X → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (a : X × X) :=
  p a.1 + p a.2 + Real.log (weight K d β (u a.1) (u a.2) σ)

/-- Summing over both children lets one choose the same permutation for
all inputs without taking a worst case separately at every node. -/
theorem choose_pairing (K : ℕ) (d β : ℝ) (p : X → ℝ) (u : X → Fin n → ℝ)
    {C η : ℝ} (hc : ∑ x, Real.exp (p x) ≤ Real.exp ((C+η/2)*n))
    (hb : budget (Fin n) (Fin (K+1)) (Real.exp (-β)) ≤ Real.exp (η*n)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∑ a, Real.exp (paired K d β p u σ a) ≤ Real.exp ((C+η)*(n*2 : ℕ)) := by
  let q := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hstep (a : X × X) :
      ∑ σ, Real.exp (paired K d β p u σ a) ≤
        Real.exp (p a.1) * Real.exp (p a.2) * (q * Real.exp (η*n)) := by
    simp only [paired, Real.exp_add, Real.exp_log (weight_pos _ _ _ _ _ _), ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (trial_moment (Real.exp_pos (-β)).le (nearest K d ∘ u a.1)
      (nearest K d ∘ u a.2)).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  have hsum : (∑ σ, ∑ a, Real.exp (paired K d β p u σ a)) ≤
      ∑ _σ : Equiv.Perm (Fin n), Real.exp ((C+η)*(n*2 : ℕ)) := by
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul]
    refine (sum_le_sum fun a _ => hstep a).trans ?_
    rw [← sum_mul, Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul]
    have hp : 0 ≤ ∑ x, Real.exp (p x) := sum_nonneg fun _ _ => (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hc hc hp (Real.exp_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 2
    ring
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨σ, hσ⟩

end SignMagnitude
end
