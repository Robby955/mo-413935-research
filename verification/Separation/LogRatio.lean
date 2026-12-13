module

public import Separation.Pairing
public import Separation.Pair

/-! Identifying the conditional likelihood statistic with empirical mutual information. -/

@[expose] public section
namespace SignPairing

open Finset SignDyadic
variable {ι A B : Type} [Fintype ι] [DecidableEq A] [DecidableEq B]

private theorem encoded_mass (x : ι → A) {C : Type} [DecidableEq C]
    {f : A → C} (hf : Function.Injective f) (a : A) :
    mass (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (f ∘ x) (f a) = marginal x a := by
  unfold mass marginal
  simp only [Function.comp_apply, hf.eq_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem marginal_comp (y : ι → B) (σ : Equiv.Perm ι) (b : B) :
    marginal (y ∘ σ) b = marginal y b := by
  unfold marginal
  rw [← sum_boole, ← sum_boole]
  exact congrArg (fun v : ℝ => v / Fintype.card ι)
    (Equiv.sum_comp σ (fun i => if y i = b then (1 : ℝ) else 0))

variable [Fintype B]

private theorem row_count (x : ι → A) (z : ι → B) (a : A) :
    (∑ b, ((histogram x z (a,b)).val : ℝ)) = (counts x a : ℝ) := by
  have h := sum_fiberwise (univ.filter fun i => x i = a) z (fun _ => (1 : ℝ))
  simpa only [histogram, counts, Prod.mk.injEq, filter_filter, sum_const, nsmul_eq_mul,
    mul_one] using h

private theorem kernel_eq (x : ι → A) (z : ι → B) (i : ι) :
    kernel (histogram x z) (x i) (z i) =
      marginal (fun j => (x j, z j)) (x i,z i) / marginal x (x i) := by
  unfold kernel
  rw [row_count]
  unfold marginal
  have hp : (Fintype.card ι : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)).ne'
  rw [div_div_div_cancel_right₀ hp]
  rfl

/-- The unnormalized log ratio is the sample size times mutual information,
for any injective integer codes of the two alphabets. -/
theorem logRatio_eq (x : ι → A) (y : ι → B) (σ : Equiv.Perm ι)
    {f : A → ℤ} {g : B → ℤ} (hf : Function.Injective f) (hg : Function.Injective g) :
    logRatio x y (y ∘ σ) = (Fintype.card ι : ℝ) *
      mutualInfo (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (f ∘ x) (g ∘ (y ∘ σ)) := by
  let z := y ∘ σ
  let X := f ∘ x
  let Y := g ∘ z
  let w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  let fg (v : A × B) := (f v.1, g v.2)
  have hfg : Function.Injective fg :=
    fun _ _ h => Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))
  have hj (i : ι) : joint w X Y (X i,Y i) = marginal (fun j => (x j,z j)) (x i,z i) :=
    encoded_mass (fun j => (x j,z j)) hfg (x i,z i)
  have hp (i : ι) : prodMass w X Y (X i,Y i) = marginal x (x i) * marginal y (z i) := by
    unfold prodMass
    rw [show mass w X (X i) = marginal x (x i) from encoded_mass x hf (x i),
      show mass w Y (Y i) = marginal z (z i) from encoded_mass z hg (z i),
      marginal_comp y σ]
  change logRatio x y z = (Fintype.card ι : ℝ) * mutualInfo w X Y
  unfold logRatio mutualInfo
  rw [joint_sum w X Y (fun t => Real.log (joint w X Y t / prodMass w X Y t)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hn : (Fintype.card ι : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)).ne'
  rw [hj, hp, kernel_eq, div_div]
  simp [w, hn]

variable [DecidableEq ι] [Fintype A]

/-- Exponential moment bound for the empirical mutual information of a paired sample. -/
theorem mutualInfo_moment (x : ι → A) (y : ι → B)
    {f : A → ℤ} {g : B → ℤ} (hf : Function.Injective f) (hg : Function.Injective g) :
    (∑ σ : Equiv.Perm ι, Real.exp ((Fintype.card ι : ℝ) *
      mutualInfo (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (f ∘ x) (g ∘ (y ∘ σ)))) ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) *
        ((Fintype.card ι : ℝ) + 1) ^ (Fintype.card A * Fintype.card B + Fintype.card B) := by
  simpa only [logRatio_eq x y _ hf hg] using pairing_moment x y

end SignPairing
