module

public import Separation.LogRatio
public import Separation.Merge

/-! Independent sign choices preserve the information of nonnegative labels. -/

@[expose] public section

noncomputable section
namespace SignDyadic

open Finset
variable {ι : Type} [Fintype ι]

/-- Two fresh fair signs at each sample point. -/
def signWeight (w : ι → ℝ) (i : ι × Bool × Bool) := w i.1 / 4

def withSign (x : ℤ) (e : Bool) := if e then x else -x

def signedLeft (X : ι → ℤ) (i : ι × Bool × Bool) := withSign (X i.1) i.2.1
def signedRight (Y : ι → ℤ) (i : ι × Bool × Bool) := withSign (Y i.1) i.2.2

omit [Fintype ι] in
theorem signWeight_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι × Bool × Bool) :
    0 ≤ signWeight w i := div_nonneg (hw _) (by norm_num)

theorem signWeight_sum (w : ι → ℝ) : ∑ i, signWeight w i = ∑ i, w i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, signWeight]
  ring

/-- The two independent flips act by permutations of the four outcomes. -/
theorem signed_flip (w : ι → ℝ) (X Y : ι → ℤ) :
    FlipInvariant (signWeight w) (signedLeft X) (signedRight Y) := by
  intro φ
  constructor <;> rw [Fintype.sum_prod_type, Fintype.sum_prod_type] <;>
    refine sum_congr rfl fun i _ => ?_
  all_goals
    simp [Fintype.sum_prod_type, signWeight, signedLeft, signedRight, withSign]
    ring

/-- The conditional probability of one fixed choice of signed value.
At zero the two possible sign choices agree. -/
def atomFactor (x : ℤ) : ℝ := if x = 0 then 1 else 1 / 2

private theorem factor_pos (x : ℤ) : 0 < atomFactor x := by
  unfold atomFactor
  split <;> norm_num

private theorem sum_match {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : Bool) :
    (∑ t, if withSign x t = withSign y s then (1 : ℝ) else 0) =
      if x = y then 2 * atomFactor y else 0 := by
  rw [Fintype.sum_bool]
  cases s <;> simp [withSign, atomFactor] <;>
    split_ifs <;> first | omega | norm_num

/-- The two factors for the independent signs multiply the joint mass. -/
theorem signed_joint (w : ι → ℝ) {X Y : ι → ℤ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) (t : ι × Bool × Bool) :
    joint (signWeight w) (signedLeft X) (signedRight Y) (signedLeft X t, signedRight Y t) =
      atomFactor (X t.1) * atomFactor (Y t.1) * joint w X Y (X t.1,Y t.1) := by
  obtain ⟨i,a,b⟩ := t
  unfold joint mass
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  calc
    _ = ((∑ c, if withSign (X j) c = withSign (X i) a then (1 : ℝ) else 0) *
         (∑ d, if withSign (Y j) d = withSign (Y i) b then (1 : ℝ) else 0)) * (w j / 4) := by
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      simp only [signedLeft, signedRight, signWeight, Prod.mk.injEq, ite_and,
        ite_mul, zero_mul, one_mul]
    _ = _ := by
      rw [sum_match (hx j) (hx i), sum_match (hy j) (hy i)]
      simp only [Prod.mk.injEq, ite_and]
      split_ifs <;> ring

private theorem signed_mass_left (w : ι → ℝ) {X : ι → ℤ}
    (hx : ∀ i, 0 ≤ X i) (t : ι × Bool × Bool) :
    mass (signWeight w) (signedLeft X) (signedLeft X t) =
      atomFactor (X t.1) * mass w X (X t.1) := by
  have h := signed_joint w hx (Y := fun _ => 0) (fun _ => le_rfl) t
  have hz (i : ι × Bool × Bool) : signedRight (fun _ => 0) i = 0 := by
    simp [signedRight, withSign]
  simpa only [joint, hz, mass, Prod.mk.injEq, and_true,
    show atomFactor 0 = 1 by simp [atomFactor], mul_one] using h

private theorem signed_mass_right (w : ι → ℝ) {Y : ι → ℤ}
    (hy : ∀ i, 0 ≤ Y i) (t : ι × Bool × Bool) :
    mass (signWeight w) (signedRight Y) (signedRight Y t) =
      atomFactor (Y t.1) * mass w Y (Y t.1) := by
  have h := signed_joint w (X := fun _ => 0) (fun _ => le_rfl) hy t
  have hz (i : ι × Bool × Bool) : signedLeft (fun _ => 0) i = 0 := by
    simp [signedLeft, withSign]
  simpa only [joint, hz, mass, Prod.mk.injEq, true_and,
    show atomFactor 0 = 1 by simp [atomFactor], one_mul] using h


private theorem signed_ratio (w : ι → ℝ) {X Y : ι → ℤ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) (t : ι × Bool × Bool) :
    joint (signWeight w) (signedLeft X) (signedRight Y) (signedLeft X t,signedRight Y t) /
        prodMass (signWeight w) (signedLeft X) (signedRight Y) (signedLeft X t,signedRight Y t) =
      joint w X Y (X t.1,Y t.1) / prodMass w X Y (X t.1,Y t.1) := by
  unfold prodMass
  rw [signed_joint w hx hy t, signed_mass_left w hx t, signed_mass_right w hy t,
    mul_mul_mul_comm (atomFactor (X t.1)) (mass w X (X t.1))]
  exact mul_div_mul_left _ _ (mul_pos (factor_pos _) (factor_pos _)).ne'

/-- Adding independent signs to nonnegative labels preserves mutual information. -/
theorem signed_mutualInfo (w : ι → ℝ) {X Y : ι → ℤ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) :
    mutualInfo (signWeight w) (signedLeft X) (signedRight Y) = mutualInfo w X Y := by
  unfold mutualInfo
  rw [joint_sum (signWeight w) (signedLeft X) (signedRight Y)
    (fun z => Real.log (joint (signWeight w) (signedLeft X) (signedRight Y) z /
      prodMass (signWeight w) (signedLeft X) (signedRight Y) z)),
    joint_sum w X Y (fun z => Real.log (joint w X Y z / prodMass w X Y z))]
  simp_rw [signed_ratio w hx hy]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, signWeight]
  ring

theorem signed_density (w : ι → ℝ) (X Y : ι → ℤ) :
    density (signWeight w) (signedLeft X) (signedRight Y) = density w X Y := by
  have hz (x : ℤ) (e : Bool) : withSign x e = 0 ↔ x = 0 := by
    cases e <;> simp [withSign]
  unfold density nonzeroMass
  congr 2
  all_goals
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, signWeight, signedLeft,
      signedRight, hz]
    ring

/-- A small total information cost forces sparse original magnitudes. -/
theorem signed_density_bound {w : ι → ℝ} {X Y : ι → ℤ} {δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) :
    density w X Y ≤ 4 * δ + (4 / δ^2) * (mutualInfo w X Y +
      mutualInfo (signWeight w) (signedLeft X + signedRight Y) (signedLeft X - signedRight Y)) := by
  have h := density_bound (signWeight_nonneg hw) ((signWeight_sum w).trans h1) hd hd'
    (signed_flip w X Y)
  rwa [signed_density, cost, signed_mutualInfo w hx hy] at h

/-- The empirical weights and magnitudes on the two halves of the merged block. -/
def mergeWeight (w : ι → ℝ) (i : ι × Bool) := w i.1 / 2

def mergeLabels (X Y : ι → ℤ) (i : ι × Bool) :=
  |X i.1 + withSign (Y i.1) i.2|

def signedEntropy (w : ι → ℝ) (X : ι → ℤ) :=
  entropy (signWeight w) (signedLeft X)

private theorem entropy_of_same_law {κ : Type} [Fintype κ]
    {w : ι → ℝ} {w' : κ → ℝ} {X : ι → ℤ} {Y : κ → ℤ}
    (h : ∀ φ : ℤ → ℝ, (∑ i, w i * φ (X i)) = ∑ j, w' j * φ (Y j)) :
    entropy w X = entropy w' Y := by
  have hm (z : ℤ) : mass w X z = mass w' Y z := by
    simpa only [mass, mul_ite, mul_one, mul_zero] using h (fun v => if v = z then 1 else 0)
  unfold entropy
  simp_rw [hm]
  exact congrArg Neg.neg (h (fun z => Real.log (mass w' Y z)))

theorem entropy_signedRight (w : ι → ℝ) (Y : ι → ℤ) :
    entropy (signWeight w) (signedRight Y) = signedEntropy w Y := by
  apply entropy_of_same_law
  intro φ
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, signWeight, signedLeft, signedRight]
  ring

private theorem abs_pair (φ : ℤ → ℝ) (x : ℤ) :
    φ |x| + φ (-|x|) = φ x + φ (-x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_neg, add_comm]

/-- The signed law of the merged magnitudes counts the two halves equally. -/
theorem merged_entropy (w : ι → ℝ) (X Y : ι → ℤ) :
    signedEntropy (mergeWeight w) (mergeLabels X Y) =
      entropy (signWeight w) (signedLeft X + signedRight Y) := by
  apply entropy_of_same_law
  intro φ
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (α₁ := ι) (α₂ := Bool × Bool)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Pi.add_apply, signWeight,
    signedLeft, signedRight, mergeWeight, mergeLabels, withSign, Bool.false_eq_true,
    ite_false, ite_true]
  have h₁ := abs_pair φ (X i + Y i)
  have h₂ := abs_pair φ (X i + -Y i)
  rw [neg_add] at h₁
  rw [neg_add, neg_neg] at h₂
  linarith only [congrArg (fun a => w i * a) h₁, congrArg (fun a => w i * a) h₂]

/-- The entropy increment when two strings of magnitudes are merged. -/
theorem signed_merge_identity {w : ι → ℝ} {X Y : ι → ℤ}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) :
    2 * signedEntropy (mergeWeight w) (mergeLabels X Y) =
      signedEntropy w X + signedEntropy w Y - mutualInfo w X Y +
        mutualInfo (signWeight w) (signedLeft X + signedRight Y) (signedLeft X - signedRight Y) := by
  rw [merged_entropy, merge_identity (signWeight_nonneg hw) (signed_flip w X Y),
    signed_mutualInfo w hx hy, entropy_signedRight]
  rfl

/-- Pairing the second child by a permutation does not change its signed entropy. -/
theorem signedEntropy_perm (w : ι → ℝ) (Y : ι → ℤ) (σ : Equiv.Perm ι)
    (hw : ∀ i, w (σ i) = w i) : signedEntropy w (Y ∘ σ) = signedEntropy w Y := by
  apply entropy_of_same_law
  intro φ
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp σ (fun i => ∑ j : Bool × Bool,
    signWeight w (i, j) * φ (signedLeft Y (i, j)))]
  simp only [signWeight, signedLeft, Function.comp_apply, hw]

theorem mergeWeight_sum (w : ι → ℝ) : ∑ i, mergeWeight w i = ∑ i, w i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, mergeWeight]
  ring

omit [Fintype ι] in
theorem mergeWeight_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι × Bool) :
    0 ≤ mergeWeight w i := div_nonneg (hw _) (by norm_num)

omit [Fintype ι] in
theorem mergeLabels_nonneg (X Y : ι → ℤ) (i : ι × Bool) :
    0 ≤ mergeLabels X Y i := abs_nonneg _

end SignDyadic

namespace SignPairing

open SignDyadic

variable {ι A B : Type} [Fintype ι] [DecidableEq A] [DecidableEq B] [Fintype B]

/-- The permutation statistic is the information in the independently signed pair. -/
theorem logRatio_signed (x : ι → A) (y : ι → B) (σ : Equiv.Perm ι)
    {f : A → ℤ} {g : B → ℤ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    logRatio x y (y ∘ σ) = (Fintype.card ι : ℝ) *
      mutualInfo (signWeight (fun _ : ι => (Fintype.card ι : ℝ)⁻¹))
        (signedLeft (f ∘ x)) (signedRight (g ∘ (y ∘ σ))) := by
  rw [logRatio_eq x y σ hf hg,
    signed_mutualInfo (X := f ∘ x) (Y := g ∘ (y ∘ σ)) _ (fun _ => hf0 _) (fun _ => hg0 _)]

variable [DecidableEq ι] [Fintype A]

theorem signed_moment (x : ι → A) (y : ι → B)
    {f : A → ℤ} {g : B → ℤ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    (∑ σ : Equiv.Perm ι, Real.exp ((Fintype.card ι : ℝ) *
      mutualInfo (signWeight (fun _ : ι => (Fintype.card ι : ℝ)⁻¹))
        (signedLeft (f ∘ x)) (signedRight (g ∘ (y ∘ σ))))) ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) *
        ((Fintype.card ι : ℝ) + 1) ^ (Fintype.card A * Fintype.card B + Fintype.card B) := by
  simpa only [logRatio_signed x y _ hf hg hf0 hg0] using pairing_moment x y

end SignPairing
end
