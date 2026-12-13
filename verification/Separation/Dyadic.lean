module

public import Separation.Average
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Concentration from approximate independence on both sides of a binary Walsh step. -/

@[expose] public section

namespace SignDyadic
noncomputable section

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {X Y : Ω → ℤ} {δ : ℝ}

/-- The joint law and the product law differ by at most δ on every bounded test. -/
def AlmostIndependent (w : Ω → ℝ) (X Y : Ω → ℤ) (δ : ℝ) : Prop :=
  ∀ φ : ℤ → ℤ → ℝ, (∀ x y, |φ x y| ≤ 1) →
    |(∑ i, w i * φ (X i) (Y i)) - ∑ i, ∑ j, w i * w j * φ (X i) (Y j)| ≤ δ

/-- Invariance under flipping either of the two signs. -/
def FlipInvariant (w : Ω → ℝ) (X Y : Ω → ℤ) : Prop :=
  ∀ φ : ℤ → ℤ → ℝ,
    (∑ i, w i * φ (X i) (Y i)) = ∑ i, w i * φ (X i) (-Y i) ∧
    (∑ i, w i * φ (X i) (Y i)) = ∑ i, w i * φ (-X i) (Y i)

def cosine (w : Ω → ℝ) (X : Ω → ℤ) (t : ℝ) : ℝ :=
  ∑ i, w i * Real.cos (t * X i)

private theorem cosine_bound (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (Z : Ω → ℤ) (t : ℝ) : |cosine w Z t| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← h1]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_of_le_one_right (hw i) (Real.abs_cos_le_one _)

private theorem cosine_period (h1 : ∑ i, w i = 1) (Z : Ω → ℤ) (j : ℤ) :
    cosine w Z (2 * Real.pi * j) = 1 := by
  unfold cosine
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  rw [show 2 * Real.pi * (j : ℝ) * Z i = ((j * Z i : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; ring, Real.cos_int_mul_two_pi, mul_one]

private theorem product_cosine (h : AlmostIndependent w X Y δ) (t : ℝ)
    (hs : ∑ i, w i * Real.sin (t * Y i) = 0) (s : ℝ) (hsign : s = 1 ∨ s = -1) :
    |(∑ i, w i * Real.cos (t * X i + s * (t * Y i))) -
      cosine w X t * cosine w Y t| ≤ δ := by
  have htest := h (fun x y => Real.cos (t * x + s * (t * y))) (fun _ _ =>
    Real.abs_cos_le_one _)
  suffices he : (∑ i, ∑ j, w i * w j * Real.cos (t * X i + s * (t * Y j))) =
      cosine w X t * cosine w Y t by rwa [he] at htest
  unfold cosine
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, ((w i * Real.cos (t * X i)) * (w j * Real.cos (t * Y j)) -
        (s * w i * Real.sin (t * X i)) * (w j * Real.sin (t * Y j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hsign with rfl | rfl <;>
        simp only [one_mul, neg_one_mul, Real.cos_add, Real.cos_neg, Real.sin_neg] <;> ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
      mul_zero, sub_zero]

private theorem estimates (hi : AlmostIndependent w X Y δ)
    (ho : AlmostIndependent w (X + Y) (X - Y) δ)
    (hs : FlipInvariant w X Y) (t : ℝ) :
    |cosine w (X + Y) t - cosine w X t * cosine w Y t| ≤ δ ∧
    |cosine w X (2*t) - cosine w (X + Y) t ^ 2| ≤ δ ∧
    |cosine w Y (2*t) - cosine w (X + Y) t ^ 2| ≤ δ := by
  have hy := (hs (fun _ y => Real.sin (t * y))).1
  simp only [Int.cast_neg, mul_neg, Real.sin_neg, Finset.sum_neg_distrib] at hy
  have inv (φ : ℤ → ℤ → ℝ) :
      (∑ i, w i * φ (X i) (Y i)) = ∑ i, w i * φ (-X i) (-Y i) :=
    (hs φ).1.trans (hs (fun x y => φ x (-y))).2
  have hsin := inv (fun x y => Real.sin (t * ((x : ℝ) - y)))
  have hneg (x y : ℝ) : -x - -y = -(x - y) := by ring
  simp only [Int.cast_neg, hneg, mul_neg, Real.sin_neg, Finset.sum_neg_distrib] at hsin
  have hc : cosine w (X + Y) t = cosine w (X - Y) t := by
    simpa only [cosine, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
      Int.cast_neg, sub_eq_add_neg] using (hs (fun x y => Real.cos (t * ((x : ℝ) + y)))).1
  have hz : ∑ i, w i * Real.sin (t * (↑((X - Y) i) : ℝ)) = 0 := by
    simp only [Pi.sub_apply, Int.cast_sub]
    linarith
  have hplus := product_cosine ho t hz 1 (.inl rfl)
  have hminus := product_cosine ho t hz (-1) (.inr rfl)
  rw [← hc, ← sq] at hplus hminus
  refine ⟨?_, ?_, ?_⟩
  · simpa only [cosine, Pi.add_apply, Int.cast_add, mul_add, one_mul] using
      product_cosine hi t (by linarith) 1 (.inl rfl)
  · suffices h : (∑ i, w i * Real.cos (t * ↑((X + Y) i) + 1 * (t * ↑((X - Y) i)))) =
        cosine w X (2*t) by rwa [h] at hplus
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
    congr 2
    ring
  · suffices h : (∑ i, w i * Real.cos (t * ↑((X + Y) i) + -1 * (t * ↑((X - Y) i)))) =
        cosine w Y (2*t) by rwa [h] at hminus
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
    congr 2
    ring
private theorem half_step {x y h z : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/1000)
    (hx : -δ ≤ x) (hy : |y| ≤ 1)
    (hh : |h - x*y| ≤ δ) (hz : |z - h^2| ≤ δ) (hz' : 1-4*δ ≤ z) :
    1-4*δ ≤ x := by
  have hlarge : 1-3*δ ≤ |h| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    nlinarith only [(abs_le.mp hz).2, hz', mul_nonneg hd (sub_nonneg.mpr hd')]
  have ht := abs_add_le (h - x*y) (x*y)
  rw [sub_add_cancel, abs_mul] at ht
  have hbig : 1-4*δ ≤ |x| := by
    linarith only [ht, hh, hlarge, mul_le_of_le_one_right (abs_nonneg x) hy]
  rcases le_abs.mp hbig with he | he
  · exact he
  · linarith

/-- Independent signs and small errors at both ends force both inputs to vanish
with probability at least 1 − 4δ. The estimate is uniform in the integer support. -/
theorem concentration (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/1000) (hs : FlipInvariant w X Y)
    (hi : AlmostIndependent w X Y δ) (ho : AlmostIndependent w (X + Y) (X - Y) δ) :
    (1 - 4 * δ ≤ ∑ i, w i * (if X i = 0 then 1 else 0)) ∧
    (1 - 4 * δ ≤ ∑ i, w i * (if Y i = 0 then 1 else 0)) := by
  have hb (t : ℝ) : -δ ≤ cosine w X t ∧ -δ ≤ cosine w Y t := by
    obtain ⟨_, hx, hy⟩ := estimates hi ho hs (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hx hy
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hy).1, sq_nonneg (cosine w (X+Y) (t/2))]
  have grid (k : ℕ) (j : ℤ) :
      1 - 4 * δ ≤ cosine w X (2 * Real.pi * j / 2^k) ∧
      1 - 4 * δ ≤ cosine w Y (2 * Real.pi * j / 2^k) := by
    induction k with
    | zero =>
      rw [pow_zero, div_one, cosine_period h1, cosine_period h1]
      constructor <;> linarith
    | succ k ih =>
      let t := 2 * Real.pi * j / 2^(k+1)
      have ht : 1-4*δ ≤ cosine w X (2*t) := by
        rw [show 2*t = 2 * Real.pi * j / 2^k by
          dsimp [t]; rw [pow_succ, ← div_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]]
        exact ih.1
      obtain ⟨hh, hx, _⟩ := estimates hi ho hs t
      constructor
      · exact half_step hd hd' (hb t).1 (cosine_bound hw h1 Y t) hh hx ht
      · rw [mul_comm (cosine w X t)] at hh
        exact half_step hd hd' (hb t).2 (cosine_bound hw h1 X t) hh hx ht
  exact ⟨zero_mass w X _ (fun k j => (grid k j).1),
    zero_mass w Y _ (fun k j => (grid k j).2)⟩

end
end SignDyadic
