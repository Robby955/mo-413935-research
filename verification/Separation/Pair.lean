module

public import Separation.Dyadic
public import Separation.Information
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Joint and product probabilities for integer samples on a finite space. -/

@[expose] public section
noncomputable section
namespace SignDyadic

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {X Y : Ω → ℤ} {δ : ℝ}

/-- Mass of a single atom of a finite law. -/
def mass {α : Type} [DecidableEq α] (w : Ω → ℝ) (X : Ω → α) (x : α) : ℝ :=
  ∑ i, if X i = x then w i else 0

theorem mass_nonneg {α : Type} [DecidableEq α] (hw : ∀ i, 0 ≤ w i)
    (Z : Ω → α) (z : α) : 0 ≤ mass w Z z :=
  Finset.sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl

theorem mass_pos {α : Type} [DecidableEq α] (hw : ∀ i, 0 ≤ w i)
    (Z : Ω → α) (i : Ω) (hi : 0 < w i) : 0 < mass w Z (Z i) :=
  Finset.sum_pos' (fun j _ => ite_nonneg (hw j) le_rfl)
    ⟨i, Finset.mem_univ _, by simp [hi]⟩

def joint (w : Ω → ℝ) (X Y : Ω → ℤ) (z : ℤ × ℤ) :=
  mass w (fun i => (X i, Y i)) z

def prodMass (w : Ω → ℝ) (X Y : Ω → ℤ) (z : ℤ × ℤ) :=
  mass w X z.1 * mass w Y z.2

theorem prod_pos (hw : ∀ i, 0 ≤ w i) (z : ℤ × ℤ)
    (h : 0 < joint w X Y z) : 0 < prodMass w X Y z := by
  unfold joint mass at h
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ => ite_nonneg (hw i) le_rfl)).mp h
  split at hi
  · subst z
    exact mul_pos (mass_pos hw X i hi) (mass_pos hw Y i hi)
  · exact absurd hi (lt_irrefl _)

def grid (X Y : Ω → ℤ) := Finset.univ.image X ×ˢ Finset.univ.image Y

theorem joint_sum (w : Ω → ℝ) (X Y : Ω → ℤ) (f : ℤ × ℤ → ℝ) :
    ∑ z ∈ grid X Y, joint w X Y z * f z = ∑ i, w i * f (X i, Y i) := by
  simp only [joint, mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq, ite_eq_left]
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i),
    Finset.mem_image_of_mem Y (Finset.mem_univ i)⟩

theorem prod_sum (w : Ω → ℝ) (X Y : Ω → ℤ) (f : ℤ × ℤ → ℝ) :
    ∑ z ∈ grid X Y, prodMass w X Y z * f z = ∑ i, ∑ j, w i * w j * f (X i, Y j) := by
  simp only [prodMass, mass, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold grid
  rw [Finset.sum_eq_single_of_mem (X i,Y j) (Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), Finset.mem_image_of_mem Y (Finset.mem_univ j)⟩)]
  · simp
  · rintro ⟨x,y⟩ _ h
    by_cases he : X i = x
    · have hn : Y j ≠ y := fun h' => h (Prod.ext he.symm h'.symm)
      simp [hn]
    · simp [he]

/-- Mutual information in nats. -/
def mutualInfo (w : Ω → ℝ) (X Y : Ω → ℤ) :=
  ∑ z ∈ grid X Y, joint w X Y z * Real.log (joint w X Y z / prodMass w X Y z)

def entropy {α : Type} [DecidableEq α] (w : Ω → ℝ) (Z : Ω → α) :=
  -(∑ i, w i * Real.log (mass w Z (Z i)))

theorem mutualInfo_eq (hw : ∀ i, 0 ≤ w i) (X Y : Ω → ℤ) :
    mutualInfo w X Y = entropy w X + entropy w Y - entropy w (fun i => (X i,Y i)) := by
  unfold mutualInfo entropy
  rw [joint_sum w X Y (fun z => Real.log (joint w X Y z / prodMass w X Y z))]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with hi | hi
  · simp [← hi]
  · have hx := (mass_pos hw X i hi).ne'
    have hy := (mass_pos hw Y i hi).ne'
    have hxy := (mass_pos hw (fun j => (X j, Y j)) i hi).ne'
    simp only [joint, prodMass, Real.log_div hxy (mul_ne_zero hx hy), Real.log_mul hx hy]
    ring

theorem almost_of_l1 (h : ∑ z ∈ grid X Y, |joint w X Y z - prodMass w X Y z| ≤ δ) :
    AlmostIndependent w X Y δ := by
  intro φ hφ
  rw [← joint_sum w X Y (fun z => φ z.1 z.2), ← prod_sum w X Y (fun z => φ z.1 z.2),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans h)
  intro z _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hφ _ _)

theorem l1_sq_le_info (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (X Y : Ω → ℤ) :
    (∑ z ∈ grid X Y, |joint w X Y z - prodMass w X Y z|)^2 ≤ 4 * mutualInfo w X Y := by
  have hj : ∑ z ∈ grid X Y, joint w X Y z = 1 := by
    simpa only [mul_one, h1] using joint_sum w X Y (fun _ => 1)
  have hp : ∑ z ∈ grid X Y, prodMass w X Y z = 1 := by
    simpa only [mul_one, ← Finset.mul_sum, h1] using prod_sum w X Y (fun _ => 1)
  have h := SignInfo.l1_le (fun z : ↥(grid X Y) => joint w X Y z)
    (fun z => prodMass w X Y z) (fun _ => mass_nonneg hw _ _)
    (fun _ => mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _))
    (by simpa only [Finset.sum_coe_sort] using hj)
    (by simpa only [Finset.sum_coe_sort] using hp)
    (fun z => prod_pos hw z)
  rw [Finset.sum_coe_sort (grid X Y) (fun z => |joint w X Y z - prodMass w X Y z|),
    Finset.sum_coe_sort (grid X Y) (fun z =>
      joint w X Y z * Real.log (joint w X Y z / prodMass w X Y z))] at h
  exact h

theorem mutualInfo_nonneg (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (X Y : Ω → ℤ) :
    0 ≤ mutualInfo w X Y := by
  have h := l1_sq_le_info hw h1 X Y
  linarith only [le_trans (sq_nonneg _) h]

theorem almost_of_info (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hd : 0 ≤ δ) (hi : mutualInfo w X Y ≤ δ ^ 2 / 4) :
    AlmostIndependent w X Y δ := by
  apply almost_of_l1
  apply le_of_sq_le_sq _ hd
  exact (l1_sq_le_info hw h1 X Y).trans (by linarith only [hi])

/-- A finite form of the concentration step, with hypotheses on information alone. -/
theorem concentration_of_info (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/1000) (hs : FlipInvariant w X Y)
    (hi : mutualInfo w X Y ≤ δ ^ 2 / 4)
    (ho : mutualInfo w (X + Y) (X - Y) ≤ δ ^ 2 / 4) :
    (1 - 4 * δ ≤ ∑ i, w i * (if X i = 0 then 1 else 0)) ∧
    (1 - 4 * δ ≤ ∑ i, w i * (if Y i = 0 then 1 else 0)) :=
  concentration hw h1 hd hd' hs (almost_of_info hw h1 hd hi) (almost_of_info hw h1 hd ho)

end SignDyadic
end
