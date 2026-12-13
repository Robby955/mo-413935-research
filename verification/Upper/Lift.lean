module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The order-32 frame lifts a pair of orthogonal transforms to one
symmetric orthogonal transform. All hypotheses here are real matrix
identities, independent of the finite certificate for the frame. -/

namespace SignLift

open Matrix
open scoped Kronecker

/-- The normalized symmetric lift of the two transforms. -/
noncomputable def W (D P : Matrix (Fin 32) (Fin 32) ℝ) {h : ℕ} (U H : Matrix (Fin h) (Fin h) ℝ) :
    Matrix (Fin 32 × Fin h) (Fin 32 × Fin h) ℝ :=
  (Real.sqrt 32)⁻¹ • (D ⊗ₖ U + Dᵀ ⊗ₖ Uᵀ + P ⊗ₖ H)

variable {h : ℕ} {D P : Matrix (Fin 32) (Fin 32) ℝ} {U H : Matrix (Fin h) (Fin h) ℝ}

theorem W_transpose (hp : Pᵀ = P) (hs : Hᵀ = H) : (W D P U H)ᵀ = W D P U H := by
  simp only [W, transpose_smul, transpose_add, ← kroneckerMap_transpose,
    transpose_transpose, hp, hs]
  rw [add_comm (Dᵀ ⊗ₖ Uᵀ)]

private theorem transposed_zeros (hp : Pᵀ = P) (hd : D * D = 0)
    (hpd : P * D = 0) (hdp : D * P = 0) :
    Dᵀ * Dᵀ = 0 ∧ Dᵀ * P = 0 ∧ P * Dᵀ = 0 := by
  exact ⟨by simpa only [transpose_mul, transpose_zero] using congrArg transpose hd,
    by simpa only [transpose_mul, transpose_zero, hp] using congrArg transpose hpd,
    by simpa only [transpose_mul, transpose_zero, hp] using congrArg transpose hdp⟩

theorem W_sq (hp : Pᵀ = P) (hd : D * D = 0) (hpd : P * D = 0) (hdp : D * P = 0)
    (hf : D * Dᵀ + Dᵀ * D + P * P = (32 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ))
    (hs : Hᵀ = H) (hu : Uᵀ * U = 1) (hh : Hᵀ * H = 1) :
    W D P U H * W D P U H = 1 := by
  obtain ⟨htt, htp, hpt⟩ := transposed_zeros hp hd hpd hdp
  have hut : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  rw [hs] at hh
  unfold W
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, hd, htt,
    hpd, hdp, htp, hpt, zero_kronecker, add_zero, zero_add, hu, hut, hh]
  rw [← add_kronecker, ← add_kronecker, add_comm (Dᵀ * D), hf,
    smul_kronecker, one_kronecker_one,
    smul_smul, inv_mul_cancel₀ (by norm_num : (32 : ℝ) ≠ 0), one_smul]

theorem W_orthogonal (hp : Pᵀ = P) (hd : D * D = 0) (hpd : P * D = 0) (hdp : D * P = 0)
    (hf : D * Dᵀ + Dᵀ * D + P * P = (32 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ))
    (hs : Hᵀ = H) (hu : Uᵀ * U = 1) (hh : Hᵀ * H = 1) :
    (W D P U H)ᵀ * W D P U H = 1 := by
  rw [W_transpose hp hs, W_sq hp hd hpd hdp hf hs hu hh]

/-- The frame identity makes the first summand a scaled partial isometry. -/
theorem D_mul_transpose_mul (hd : D * D = 0) (hpd : P * D = 0)
    (hf : D * Dᵀ + Dᵀ * D + P * P = (32 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ)) :
    D * Dᵀ * D = (32 : ℝ) • D := by
  have ht := congrArg (fun A => A * D) hf
  simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc Dᵀ D D, Matrix.mul_assoc P P D, hd, hpd,
    Matrix.mul_zero, add_zero] using ht

/-- Multiplying by the unnormalized projector isolates the U term. -/
theorem W_project (hp : Pᵀ = P) (hd : D * D = 0) (hpd : P * D = 0) (hdp : D * P = 0)
    (hf : D * Dᵀ + Dᵀ * D + P * P = (32 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ)) :
    ((D * Dᵀ) ⊗ₖ (1 : Matrix (Fin h) (Fin h) ℝ)) * W D P U H =
      Real.sqrt 32 • (D ⊗ₖ U) := by
  obtain ⟨htt, htp, _⟩ := transposed_zeros hp hd hpd hdp
  have ht : D * Dᵀ * Dᵀ = 0 := by rw [Matrix.mul_assoc, htt, Matrix.mul_zero]
  have ht' : D * Dᵀ * P = 0 := by rw [Matrix.mul_assoc, htp, Matrix.mul_zero]
  have hroot : (Real.sqrt 32)⁻¹ * 32 = Real.sqrt 32 := by
    simpa only [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32)] using
      inv_mul_cancel_left₀ (show Real.sqrt 32 ≠ 0 by positivity) (Real.sqrt 32)
  simp only [W, Matrix.mul_smul, Matrix.mul_add, ← mul_kronecker_mul,
    D_mul_transpose_mul hd hpd hf, ht, ht', Matrix.one_mul, zero_kronecker,
    add_zero, smul_kronecker, smul_smul, hroot]

private theorem abs_choice {a b p u v w r : ℝ}
    (ha : a = 0 ∨ |a| = 1) (hb : b = 0 ∨ |b| = 1)
    (hpart : |p| + |a| + |b| = 1) (hu : |u| = r) (hv : |v| = r) (hw : |w| = r) :
    |a * u + b * v + p * w| = r := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · simp only [ha, hb, abs_zero, add_zero] at hpart
      simp only [ha, hb, zero_mul, zero_add, abs_mul, hpart, hw, one_mul]
    · have hp : p = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg p])
      simp only [ha, hp, zero_mul, zero_add, add_zero, abs_mul, hb, hv, one_mul]
  · have hp : p = 0 := abs_eq_zero.mp (by linarith [abs_nonneg b, abs_nonneg p])
    have hb' : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg b, abs_nonneg p])
    simp only [hp, hb', zero_mul, add_zero, abs_mul, ha, hu, one_mul]

theorem W_abs (hD : ∀ i j, D i j = 0 ∨ |D i j| = 1)
    (hpart : ∀ i j, |P i j| + |D i j| + |D j i| = 1)
    (hU : ∀ i j, |U i j| = (Real.sqrt h)⁻¹) (hH : ∀ i j, |H i j| = (Real.sqrt h)⁻¹)
    (i j : Fin 32 × Fin h) : |W D P U H i j| = (Real.sqrt (32 * (h : ℝ)))⁻¹ := by
  obtain ⟨i, a⟩ := i
  obtain ⟨j, b⟩ := j
  simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, kronecker_apply,
    transpose_apply]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt 32)⁻¹),
    abs_choice (hD i j) (hD j i) (hpart i j) (hU a b) (hU b a) (hH a b),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32), mul_inv]

end SignLift
