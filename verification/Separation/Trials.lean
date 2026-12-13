module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exponential lower tails for finite weighted trials. Independence is unnecessary. -/

@[expose] public section

namespace SignTrials

variable {Ω : Type} [Fintype Ω]

/-- The increment probability is bounded below on each level set of the old count.
This formulation also handles levels of weight zero. -/
def Step (w : Ω → ℝ) (p : ℝ) (X Y : Ω → ℕ) : Prop :=
  (∀ i, Y i = X i ∨ Y i = X i + 1) ∧
  ∀ l : ℕ, p * (∑ i with X i = l, w i) ≤ ∑ i with X i = l ∧ Y i = X i + 1, w i

private theorem step_level {w : Ω → ℝ} {p : ℝ} {X Y : Ω → ℕ} (hs : Step w p X Y)
    (l : ℕ) : (∑ i with X i = l, w i * (1 / 2 : ℝ) ^ Y i) ≤
      (1 - p / 2) * ∑ i with X i = l, w i * (1 / 2 : ℝ) ^ X i := by
  let S := Finset.univ.filter (fun i => X i = l)
  have h : p * (∑ i ∈ S, w i) ≤ ∑ i ∈ S, if Y i = X i + 1 then w i else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    exact hs.2 l
  have he (i : Ω) (hi : i ∈ S) :
      w i * (1 / 2 : ℝ) ^ Y i =
      (w i - (1 / 2) * (if Y i = X i + 1 then w i else 0)) * (1 / 2 : ℝ) ^ l := by
    have hx := (Finset.mem_filter.mp hi).2
    rcases hs.1 i with hy | hy
    · simp [hy, hx]
    · rw [ite_eq_left hy, hy, hx, pow_succ]
      ring
  have hx (i : Ω) (hi : i ∈ S) :
      w i * (1 / 2 : ℝ) ^ X i = w i * (1 / 2 : ℝ) ^ l := by
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr (s₁ := S) rfl he, Finset.sum_congr (s₁ := S) rfl hx,
    ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [h]

/-- Each increase of the count halves its weight. -/
theorem mgf_step {w : Ω → ℝ} {p : ℝ} {X Y : Ω → ℕ} (hs : Step w p X Y) :
    (∑ i, w i * (1 / 2 : ℝ) ^ Y i) ≤ (1 - p / 2) * ∑ i, w i * (1 / 2 : ℝ) ^ X i := by
  have hX (i : Ω) (hi : i ∈ Finset.univ) : X i ∈ Finset.univ.image X :=
    Finset.mem_image_of_mem X hi
  have h := Finset.sum_le_sum (s := Finset.univ.image X) (fun l _ => step_level hs l)
  rwa [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hX,
    Finset.sum_fiberwise_of_maps_to hX] at h

/-- The geometric moment decays at least as fast as for trials of probability p. -/
theorem mgf (w : Ω → ℝ) (K : ℕ → Ω → ℕ) (p : ℝ) (r : ℕ)
    (hnorm : ∑ i, w i = 1) (hp : p ≤ 1) (hzero : ∀ i, K 0 i = 0)
    (hstep : ∀ t < r, Step w p (K t) (K (t + 1))) :
    (∑ i, w i * (1 / 2 : ℝ) ^ K r i) ≤ (1 - p / 2) ^ r := by
  induction r with
  | zero => simp [hzero, hnorm]
  | succ r ih =>
    rw [pow_succ']
    exact (mgf_step (hstep r (Nat.lt_succ_self r))).trans
      (mul_le_mul_of_nonneg_left (ih fun t ht => hstep t (Nat.lt_succ_of_lt ht)) (by linarith))

private theorem half_pow (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  simpa only [← Real.exp_nat_mul, mul_neg, mul_one] using
    pow_le_pow_left₀ (Real.exp_pos _).le he n

/-- A weighted lower-tail bound at an arbitrary real threshold. -/
theorem tail_le (w : Ω → ℝ) (K : ℕ → Ω → ℕ) (p : ℝ) (r : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1) (hp : p ≤ 1) (hzero : ∀ i, K 0 i = 0)
    (hstep : ∀ t < r, Step w p (K t) (K (t + 1))) (s : ℝ) :
    (∑ i with (K r i : ℝ) ≤ s, w i) ≤ Real.exp (s - p * r / 2) := by
  have h1 : 1 - p / 2 ≤ Real.exp (-(p / 2)) := by
    linarith only [Real.add_one_le_exp (-(p / 2))]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s))
  calc
    Real.exp (-s) * (∑ i with (K r i : ℝ) ≤ s, w i) ≤
        ∑ i with (K r i : ℝ) ≤ s, w i * (1 / 2 : ℝ) ^ K r i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact (Real.exp_le_exp.mpr (neg_le_neg (Finset.mem_filter.mp hi).2)).trans (half_pow _)
    _ ≤ ∑ i, w i * (1 / 2 : ℝ) ^ K r i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (hw i) (by positivity))
    _ ≤ (1 - p / 2) ^ r := mgf w K p r hnorm hp hzero hstep
    _ ≤ Real.exp (-(p / 2)) ^ r := pow_le_pow_left₀ (by linarith only [hp]) h1 r
    _ = Real.exp (-s) * Real.exp (s - p * r / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- At most a quarter of the nominal count occurs with exponentially small weight. -/
theorem lower_tail (w : Ω → ℝ) (K : ℕ → Ω → ℕ) (p : ℝ) (r : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1) (hp : p ≤ 1) (hzero : ∀ i, K 0 i = 0)
    (hstep : ∀ t < r, Step w p (K t) (K (t + 1))) :
    (∑ i with (K r i : ℝ) ≤ p * r / 4, w i) ≤ Real.exp (-(p * r / 4)) := by
  have h := tail_le w K p r hw hnorm hp hzero hstep (p * r / 4)
  rwa [show p * r / 4 - p * r / 2 = -(p * r / 4) by ring] at h

variable {J : Type} [Fintype J]

/-- The different counts can use the same random experiment. -/
theorem union_tail (w : Ω → ℝ) (K : J → ℕ → Ω → ℕ) (p : ℝ) (r : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1) (hp : p ≤ 1)
    (hzero : ∀ j i, K j 0 i = 0)
    (hstep : ∀ j t, t < r → Step w p (K j t) (K j (t + 1))) :
    (∑ i with ∃ j, (K j r i : ℝ) ≤ p * r / 4, w i) ≤
      (Fintype.card J : ℝ) * Real.exp (-(p * r / 4)) := by
  calc
    _ ≤ ∑ i, ∑ j : J, if (K j r i : ℝ) ≤ p * r / 4 then w i else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      have hn (j : J) (_ : j ∈ Finset.univ) :
          0 ≤ if (K j r i : ℝ) ≤ p * r / 4 then w i else 0 := by
        split
        · exact hw i
        · exact le_rfl
      split
      · next h =>
        obtain ⟨j, hj⟩ := h
        simpa only [ite_eq_left hj] using Finset.single_le_sum hn (Finset.mem_univ j)
      · exact Finset.sum_nonneg hn
    _ = ∑ j, ∑ i with (K j r i : ℝ) ≤ p * r / 4, w i := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _j : J, Real.exp (-(p * r / 4)) :=
      Finset.sum_le_sum fun j _ => lower_tail w (K j) p r hw hnorm hp (hzero j) (hstep j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A strict union estimate gives one positive-weight outcome working for every count. -/
theorem exists_good (w : Ω → ℝ) (K : J → ℕ → Ω → ℕ) (p : ℝ) (r : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1) (hp : p ≤ 1)
    (hzero : ∀ j i, K j 0 i = 0)
    (hstep : ∀ j t, t < r → Step w p (K j t) (K j (t + 1)))
    (hsize : (Fintype.card J : ℝ) * Real.exp (-(p * r / 4)) < 1) :
    ∃ i, 0 < w i ∧ ∀ j, p * r / 4 < (K j r i : ℝ) := by
  by_contra h
  have hbad := (union_tail w K p r hw hnorm hp hzero hstep).trans_lt hsize
  apply hbad.ne
  refine Eq.trans ?_ hnorm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hnot
  apply le_antisymm _ (hw i)
  by_contra! hpw
  apply h
  refine ⟨i, hpw, ?_⟩
  intro j
  exact lt_of_not_ge fun hj => hnot (Finset.mem_filter.mpr ⟨hi, j, hj⟩)

end SignTrials
