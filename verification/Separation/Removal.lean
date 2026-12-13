module

public import Separation.Block

/-! Eliminating the exceptional inputs of substantial energy.
The only counting input is the cardinality of the exceptional set for U. -/

@[expose] public section

namespace SignBlock
noncomputable section

open Matrix Finset SignSwaps SignMixer SignSupport

variable {m l : ℕ} {D E F : Finset ℝ} {τ M B Δ L b ε : ℝ}
  {R : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin l) (Fin l) ℝ}

/-- Inputs whose transforms are within squared distance b of the target alphabet. -/
def exceptional (D E : Finset ℝ) (U : Matrix (Fin l) (Fin l) ℝ) (b : ℝ) :
    Finset (Fin l → ℝ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin l => D).filter fun x =>
    ∃ w : Fin l → ℝ, (∀ s, w s ∈ E) ∧ ∑ s, ((U *ᵥ x) s - w s)^2 ≤ b

theorem mem_exceptional (x : Fin l → ℝ) :
    x ∈ exceptional D E U b ↔ (∀ i, x i ∈ D) ∧
      ∃ w : Fin l → ℝ, (∀ s, w s ∈ E) ∧ ∑ s, ((U *ᵥ x) s - w s)^2 ≤ b := by
  classical
  simp only [exceptional, mem_filter, Fintype.mem_piFinset]

private theorem energy_eq (hU : Uᵀ * U = 1) (x : Fin l → ℝ) :
    (∑ s, ((U *ᵥ x) s)^2) = ∑ s, (x s)^2 := by
  simpa using distance_sq hU x 0

private theorem approx_energy (hU : Uᵀ * U = 1) (x w : Fin l → ℝ)
    (h : ∑ s, ((U *ᵥ x) s - w s)^2 ≤ b) :
    (∑ s, (w s)^2) ≤ 2 * (∑ s, (x s)^2) + 2*b ∧
    (∑ s, (x s)^2) ≤ 2 * (∑ s, (w s)^2) + 2*b := by
  rw [← energy_eq hU x]
  constructor
  · refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (2 * (U *ᵥ x) i - w i)]
  · refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (2 * w i - (U *ᵥ x) i)]

/-- Finite reduction from a bound on exceptions for U to a single normalized
Hadamard matrix that excludes every high-energy input. The variable b is
a squared Euclidean distance, common to the small blocks and the conclusion. -/
theorem remove_exceptions (hm : 0 < m) (hR : Rᵀ * R = 1) (hU : Uᵀ * U = 1)
    (hr : ∀ i j, |R i j| = (Real.sqrt m)⁻¹)
    (hu : ∀ i j, |U i j| = (Real.sqrt l)⁻¹)
    (hsym : ∀ z ∈ E, -z ∈ E)
    (htarget : ∀ v : Fin m → ℝ, (∀ i, v i ∈ F) → ∀ j, (Rᵀ *ᵥ v) j ∈ E)
    (hB : ∀ z ∈ F, |z| ≤ B) (hΔ : 0 < Δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Δ ≤ |x-y|)
    (hcap : ∀ x : Fin l → ℝ, (∀ i, x i ∈ D) →
      2 * (∑ s, (x s)^2) + 2*b ≤ (l : ℝ) * M^2)
    (hL : 2 * B / Δ * M ^ 2 < L) (hτ : τ = tau m E (L - 2 * B / Δ * M ^ 2))
    (hl : 6 ≤ τ * l) (hε : (m : ℝ) * ε < (τ / 2) ^ m * τ / 24)
    (hgap : 2 * (m * b) + 2*b ≤ (τ / 2)^m * τ * l / 12 * (gap R E F)^2)
    (hrare : ((exceptional D E U b).card : ℝ) ≤ Real.exp (ε*l)) :
    ∃ A : Matrix (Index m l) (Index m l) ℝ, Aᵀ * A = 1 ∧
      (∀ i j, |A i j| = (Real.sqrt (m * l : ℕ))⁻¹) ∧
      ∀ x y : Index m l → ℝ, (∀ i, x i ∈ D) → (∀ i, y i ∈ F) →
        2 * ((l : ℝ)*L) + 2*(m*b) ≤ ∑ p, (x p)^2 →
        b < ∑ p, ((A *ᵥ x) p - y p)^2 := by
  classical
  let S := exceptional D E U b
  choose w hw hclose using fun x : ↥S => ((mem_exceptional x.val).mp x.property).2
  let T := {a : Fin m → ↥S // 2 * ((l : ℝ)*L) + 2*(m*b) ≤ ∑ j, ∑ i, ((a j).val i)^2}
  let W (a : T) (j : Fin m) := w (a.val j)
  have hsize : (Fintype.card T : ℝ) ≤ Real.exp ((m : ℝ)*ε*l) := by
    refine le_trans (Nat.cast_le.mpr (Fintype.card_subtype_le _)) ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow,
      mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrare _
  have hmax (a : T) (j : Fin m) : ∑ i, (W a j i)^2 ≤ (l : ℝ)*M^2 :=
    (approx_energy hU _ _ (hclose (a.val j))).1.trans
      (hcap _ ((mem_exceptional _).mp (a.val j).property).1)
  have hmin (a : T) : (l : ℝ)*L ≤ ∑ j, ∑ i, (W a j i)^2 := by
    have h := sum_le_sum (s := univ) (fun j _ =>
      (approx_energy hU _ _ (hclose (a.val j))).2)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    unfold W
    linarith only [a.property, h]
  obtain ⟨ω, hω⟩ := exists_mixer_distance hm R hr hsym hB hΔ hsep hL hτ W
    (fun a j => hw (a.val j)) hmax hmin hl hε hsize
  refine ⟨block R U ω, block_orthogonal hR hU ω, block_abs hr hu ω, ?_⟩
  intro x y hx hy he
  by_contra! hbad
  let a : Fin m → ↥S := fun j => ⟨fun i => x (j,i),
    (mem_exceptional _).mpr ⟨fun i => hx (j,i),
      inverse_small_error hR hsym htarget U ω x y hy hbad j⟩⟩
  rw [Fintype.sum_prod_type] at he
  let c : T := ⟨a, he⟩
  have hd : (∑ j, ∑ s, ((U *ᵥ (fun u => x (j,u))) s - W c j s)^2) ≤ (m : ℝ) * b := by
    refine (sum_le_sum (s := univ) (fun j _ => hclose (a j))).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (transfer_gap hR U ω x y (W c) hd (hgap.trans_lt
    (hω c (fun i t => y (i,t)) (fun i t => hy (i,t))))).not_ge hbad

end
end SignBlock
