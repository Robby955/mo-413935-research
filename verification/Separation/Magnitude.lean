module

public import Separation.Tree

/-! Charge the distance from a real vector to integer labels at a fixed scale.
The rounded word depends only on the observed vector, not on later pairings. -/

@[expose] public section
noncomputable section
namespace SignMagnitude
open SignPairing Finset

variable {ι : Type} [Fintype ι] {K : ℕ} {d β : ℝ}

def code (i : Fin (K+1)) : ℤ := i.val

theorem code_injective : Function.Injective (code (K := K)) := by
  intro i j h
  apply Fin.ext
  unfold code at h
  exact_mod_cast h

def label (z : ι → ℤ) (hz : ∀ i, |z i| ≤ (K : ℤ)) (i : ι) : Fin (K+1) :=
  ⟨(z i).natAbs, Nat.lt_succ_of_le (by exact_mod_cast (Int.natCast_natAbs _).trans_le (hz i))⟩

omit [Fintype ι] in
theorem code_label (z : ι → ℤ) (hz : ∀ i, |z i| ≤ (K : ℤ)) (i : ι) :
    code (label z hz i) = |z i| := Int.natCast_natAbs _

def residual (d : ℝ) (x : ι → ℝ) (z : ι → ℤ) := ∑ i, (x i - d * z i)^2

theorem residual_nonneg (d : ℝ) (x : ι → ℝ) (z : ι → ℤ) : 0 ≤ residual d x z :=
  sum_nonneg fun _ _ => sq_nonneg _

def nearest (K : ℕ) (d u : ℝ) : Fin (K+1) :=
  (exists_min_image univ (fun i : Fin (K+1) => |(|u|) - d * code i|) univ_nonempty).choose

theorem nearest_spec (d u : ℝ) (i : Fin (K+1)) :
    |(|u|) - d * code (nearest K d u)| ≤ |(|u|) - d * code i| :=
  (exists_min_image univ (fun j : Fin (K+1) => |(|u|) - d * code j|) univ_nonempty).choose_spec.2
    i (mem_univ _)

theorem mismatch (hd : 0 < d) (u : ℝ) (z : ℤ) (i : Fin (K+1))
    (he : code i = |z|) (hne : i ≠ nearest K d u) :
    1 ≤ 4/d^2 * (u - d * z)^2 := by
  let j := nearest K d u
  have hsep : 1 ≤ |(code i : ℝ) - code j| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (code_injective.ne hne))
  have h : d ≤ 2 * |u - d * z| := by
    calc
      d ≤ d * |(code i : ℝ) - code j| := le_mul_of_one_le_right hd.le hsep
      _ = |d * code i - d * code j| := by rw [← mul_sub, abs_mul, abs_of_pos hd]
      _ ≤ |d * code i - (|u|)| + |(|u|) - d * code j| := abs_sub_le _ _ _
      _ ≤ 2 * |(|u|) - d * code i| := by
        rw [abs_sub_comm (d * code i), two_mul]
        exact add_le_add le_rfl (nearest_spec _ _ _)
      _ ≤ 2 * |u - d * z| := by
        rw [he, Int.cast_abs, show d * |(z : ℝ)| = |d * z| by rw [abs_mul, abs_of_pos hd]]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num)
  have hs := pow_le_pow_left₀ hd.le h 2
  rw [mul_pow, sq_abs] at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hd)]
  linarith only [hs]

theorem errors_bound (hd : 0 < d) (x : ι → ℝ) (z : ι → ℤ)
    (hz : ∀ i, |z i| ≤ (K : ℤ)) :
    (errors (nearest K d ∘ x) (label z hz) : ℝ) ≤ 4/d^2 * residual d x z := by
  unfold errors residual
  rw [← sum_boole, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · next h => exact mismatch hd _ _ _ (code_label z hz i) h
  · positivity

variable [DecidableEq ι]

def weight (K : ℕ) (d β : ℝ) (x y : ι → ℝ) (σ : Equiv.Perm ι) :=
  trial (Real.exp (-β)) (nearest K d ∘ x) (nearest K d ∘ y) σ

omit [DecidableEq ι] in
private theorem term_pos (r : ℝ) (hr : 0 < r) (u v p q : ι → Fin (K+1)) (σ : Equiv.Perm ι) :
    0 < penalty r u p * penalty r v q * Real.exp (logRatio p q (q ∘ σ)) := by
  rw [penalty_eq, penalty_eq]
  positivity

theorem weight_pos (K : ℕ) (d β : ℝ) (x y : ι → ℝ) (σ : Equiv.Perm ι) :
    0 < weight K d β x y σ :=
  (term_pos _ (Real.exp_pos _) _ _ (fun _ => 0) (fun _ => 0) σ).trans_le
    (trial_le (Real.exp_pos _).le (nearest K d ∘ x) (nearest K d ∘ y) _ _ _)

/-- A bound simultaneous in all exact labels, even those recovered from the output. -/
theorem information (hd : 0 < d) (hb : 0 ≤ β) (x y : ι → ℝ) (σ : Equiv.Perm ι)
    (z w : ι → ℤ) (hz : ∀ i, |z i| ≤ (K : ℤ)) (hw : ∀ i, |w i| ≤ (K : ℤ)) :
    signedCost id (fun i => |z i|) (fun i => |w i|) σ ≤
      Real.log (weight K d β x y σ) + β * (4/d^2) * (residual d x z + residual d y w) := by
  let u := nearest K d ∘ x
  let v := nearest K d ∘ y
  let p := label z hz
  let q := label w hw
  have hinfo : logRatio p q (q ∘ σ) = signedCost id (fun i => |z i|) (fun i => |w i|) σ := by
    rw [logRatio_signed p q σ code_injective code_injective (fun _ => Int.natCast_nonneg _)
      (fun _ => Int.natCast_nonneg _)]
    simp only [signedCost, Function.comp_def, id_eq, p, q, code_label]
  have ht := Real.log_le_log (term_pos _ (Real.exp_pos (-β)) u v p q σ)
    (trial_le (Real.exp_pos _).le u v p q σ)
  rw [penalty_eq, penalty_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, Real.log_exp, hinfo] at ht
  have ha : (errors u p : ℝ) + errors v q ≤ 4/d^2 * residual d x z + 4/d^2 * residual d y w :=
    add_le_add (errors_bound hd x z hz) (errors_bound hd y w hw)
  change _ ≤ Real.log (trial _ u v σ) + _
  unfold errors at ha
  linarith only [ht, mul_le_mul_of_nonneg_left ha hb]

end SignMagnitude
end
