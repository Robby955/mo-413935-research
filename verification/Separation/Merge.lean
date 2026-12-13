module

public import Separation.Pair

/-! The entropy identity at one Walsh merge and sparsity at a level of small total cost. -/

@[expose] public section
noncomputable section
namespace SignDyadic
variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {X Y : Ω → ℤ} {δ : ℝ}

private theorem entropy_outputs (hs : FlipInvariant w X Y) :
    entropy w (X + Y) = entropy w (X - Y) := by
  have hm (z : ℤ) : mass w (X + Y) z = mass w (X - Y) z := by
    have h := (hs (fun x y => if x + y = z then 1 else 0)).1
    simpa only [mass, Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, mul_ite, mul_one, mul_zero] using h
  have h := (hs (fun x y => Real.log (mass w (X - Y) (x+y)))).1
  unfold entropy
  simp_rw [hm]
  simpa only [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg] using congrArg Neg.neg h

/-- The sum of marginal entropies changes by the difference of the two mutual
informations. Dividing both outputs by √2 would only relabel their atoms. -/
theorem merge_identity (hw : ∀ i, 0 ≤ w i) (hs : FlipInvariant w X Y) :
    2 * entropy w (X + Y) = entropy w X + entropy w Y -
      mutualInfo w X Y + mutualInfo w (X + Y) (X - Y) := by
  have he : entropy w (fun i => ((X+Y) i, (X-Y) i)) =
      entropy w (fun i => (X i, Y i)) := by
    have hiff (i j : Ω) :
        ((X+Y) i, (X-Y) i) = ((X+Y) j, (X-Y) j) ↔ (X i,Y i) = (X j,Y j) := by
      simp only [Prod.mk.injEq, Pi.add_apply, Pi.sub_apply]
      omega
    simp only [entropy, mass, hiff]
  rw [mutualInfo_eq hw, mutualInfo_eq hw, he, ← entropy_outputs hs]
  ring

def nonzeroMass (w : Ω → ℝ) (X : Ω → ℤ) := ∑ i, w i * (if X i = 0 then 0 else 1)

def density (w : Ω → ℝ) (X Y : Ω → ℤ) := (nonzeroMass w X + nonzeroMass w Y) / 2

def cost (w : Ω → ℝ) (X Y : Ω → ℤ) :=
  mutualInfo w X Y + mutualInfo w (X + Y) (X - Y)

theorem density_bound (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) (hs : FlipInvariant w X Y) :
    density w X Y ≤ 4*δ + (4 / δ^2) * cost w X Y := by
  have hz (Z : Ω → ℤ) : nonzeroMass w Z + (∑ i, w i * (if Z i = 0 then 1 else 0)) = 1 := by
    unfold nonzeroMass
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) h1
    intro i _
    split <;> ring
  have hi := mutualInfo_nonneg hw h1 X Y
  have ho := mutualInfo_nonneg hw h1 (X+Y) (X-Y)
  have hc : 0 ≤ cost w X Y := add_nonneg hi ho
  unfold density
  by_cases h : cost w X Y ≤ δ^2 / 4
  · obtain ⟨hx,hy⟩ := concentration_of_info hw h1 hd.le hd' hs
      ((le_add_of_nonneg_right ho).trans h) ((le_add_of_nonneg_left hi).trans h)
    linarith [hz X, hz Y, mul_nonneg (show 0 ≤ 4 / δ^2 by positivity) hc]
  · have hm (Z : Ω → ℤ) : nonzeroMass w Z ≤ 1 := by
      apply le_of_add_le_of_nonneg_left (hz Z).le
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
      split <;> norm_num
    have : 1 ≤ (4 / δ^2) * cost w X Y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hd)]
      linarith
    linarith [hm X, hm Y]

/-- A bounded total information cost across levels forces a sparse level.
The node weights can encode different numbers of equally sized merges per level. -/
theorem exists_sparse_level {L M : Type} [Fintype L] [Nonempty L] [Fintype M]
    (b : L → M → ℝ) (w : L → M → Ω → ℝ) (X Y : L → M → Ω → ℤ)
    (hb : ∀ l j, 0 ≤ b l j) (hb1 : ∀ l, ∑ j, b l j = 1)
    (hw : ∀ l j i, 0 ≤ w l j i) (hw1 : ∀ l j, ∑ i, w l j i = 1)
    (hs : ∀ l j, FlipInvariant (w l j) (X l j) (Y l j))
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) {C : ℝ}
    (h : (∑ l, ∑ j, b l j * cost (w l j) (X l j) (Y l j)) ≤ C) :
    ∃ l, ∑ j, b l j * density (w l j) (X l j) (Y l j) ≤
      4*δ + (4/δ^2) * (C / Fintype.card L) := by
  have hmean : ∃ l, ∑ j, b l j * cost (w l j) (X l j) (Y l j) ≤ C / Fintype.card L := by
    by_contra! h'
    have ha := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun l _ => h' l)
    have hc : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc] at ha
    exact ha.not_ge h
  obtain ⟨l, hl⟩ := hmean
  refine ⟨l, ?_⟩
  calc
    _ ≤ ∑ j, b l j * (4*δ + (4/δ^2) * cost (w l j) (X l j) (Y l j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (density_bound (hw l j) (hw1 l j) hd hd' (hs l j)) (hb l j)
    _ = 4*δ + (4/δ^2) * ∑ j, b l j * cost (w l j) (X l j) (Y l j) := by
      simp_rw [mul_add, mul_left_comm (b l _) (4/δ^2)]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hb1, one_mul, ← Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))

end SignDyadic
end
