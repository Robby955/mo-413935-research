module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! Shifted sign tests and selection of a channel from nine paired finite laws. -/

@[expose] public section

namespace SignChannel
noncomputable section
open Finset

variable {ι : Type} [Fintype ι]

/-- Mass at a specified absolute value. -/
def atom (w x : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i, w i * (if |x i| = a then 1 else 0)

def nonzero (w x : ι → ℝ) : ℝ :=
  ∑ i, if x i ≠ 0 then w i else 0

def energy (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i)^2

/-- Probability that the shifted amplitude is a sign. -/
def hit (w x : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i, w i * (if |b + x i| = 1 then 1 else 0)

/-- Success probability after multiplying the amplitude by a fair independent sign. -/
def success (w x : ι → ℝ) (b : ℝ) : ℝ := (hit w x b + hit w (-x) b) / 2

/-- The law of the amplitude is invariant under negation. -/
def Symmetric (w x : ι → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, (∑ i, w i * f (x i)) = ∑ i, w i * f (-x i)

private theorem hit_unit_shift {b : ℝ} (hb : |b| = 1) (w x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) : hit w x b = atom w x 0 := by
  apply sum_congr rfl
  intro i _
  have he : |b + x i| = 1 ↔ |x i| = 0 := by
    rw [abs_eq_zero]
    constructor
    · intro h
      have hi := abs_le.mp (hx i)
      rcases (abs_eq zero_le_one).mp hb with h₁ | h₁ <;>
        rcases (abs_eq zero_le_one).mp h with h₂ | h₂ <;> linarith
    · intro h
      simpa [h] using hb
  simp only [he]

/-- At shifts zero or ±1 only the corresponding atom contributes. At all other
shifts each amplitude can succeed for at most one of the two signs. -/
theorem shift_bound (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hx : ∀ i, |x i| ≤ 1) (b : ℝ) :
    success w x b ≤ max (max (atom w x 1) (atom w x 0)) (1/2) := by
  unfold success
  by_cases hb : b = 0
  · apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    simp only [hit, atom, hb, zero_add, Pi.neg_apply, abs_neg]
    linarith
  by_cases hu : |b| = 1
  · apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    rw [hit_unit_shift hu w x hx, hit_unit_shift hu w (-x) (by simpa using hx)]
    simp only [atom, Pi.neg_apply, abs_neg]
    linarith
  apply le_trans _ (le_max_right _ _)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans ?_ hn.le
  rw [hit, hit, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hboth : |b + x i| = 1 → |b + -x i| = 1 → False := by
    intro h₁ h₂
    rw [abs_eq zero_le_one] at hu h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      first | exact hb (by linarith) | exact hu (Or.inl (by linarith)) |
        exact hu (Or.inr (by linarith))
  simp only [Pi.neg_apply]
  split_ifs with h₁ h₂ <;> first | exact (hboth h₁ h₂).elim | linarith [hw i]

theorem symmetric_shift_bound (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hx : ∀ i, |x i| ≤ 1) (hs : Symmetric w x) (b : ℝ) :
    hit w x b ≤ max (max (atom w x 1) (atom w x 0)) (1/2) := by
  have he : hit w x b = hit w (-x) b := hs (fun v => if |b + v| = 1 then 1 else 0)
  have h := shift_bound w x hw hn hx b
  rw [success, ← he] at h
  linarith

theorem atom_add_nonzero (w x : ι → ℝ) (hn : ∑ i, w i = 1) :
    atom w x 0 + nonzero w x = 1 := by
  rw [atom, nonzero, ← sum_add_distrib]
  refine Eq.trans ?_ hn
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0 <;> simp [h, abs_eq_zero]

theorem energy_bounds (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hx : ∀ i, |x i| ≤ 1) :
    0 ≤ energy w x ∧ atom w x 1 ≤ energy w x ∧
      energy w x ≤ nonzero w x ∧ nonzero w x ≤ 1 := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)), ?_, ?_, ?_⟩
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    split
    · next h => rw [← sq_abs, h, one_pow]
    · exact sq_nonneg _
  · apply sum_le_sum
    intro i _
    by_cases h : x i = 0
    · simp [h]
    · rw [ite_eq_left h]
      apply mul_le_of_le_one_right (hw i)
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  · refine le_trans ?_ hn.le
    apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact hw i

abbrev Index := Fin 9 × Bool

variable (w x : Index → ι → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (hn : ∀ j, ∑ i, w j i = 1) (hx : ∀ j i, |x j i| ≤ 1)
    {q : Fin 9 → ℝ} (hq : ∀ j, 2 ≤ q j) (hq' : ∀ j, q j ≤ 8)
    (hp : ∀ j : Fin 9, |energy (w (j,true)) (x (j,true)) -
      q j * energy (w (j,false)) (x (j,false))| ≤ 1/100)

include hw hn hx hq hq' hp

/-- If no channel passes both atom tests, the smaller energy on the right
forces large zero mass there and hence also on the left. -/
private theorem select_channel {c : ℝ} (hc : 9/10 ≤ c)
    (hz : ¬ ∀ j, c < atom (w j) (x j) 0) :
    ∃ j, atom (w j) (x j) 1 ≤ c ∧ atom (w j) (x j) 0 ≤ c ∧
      ∀ b, success (w j) (x j) b ≤ c := by
  have hbound (j : Index) := energy_bounds (w j) (x j) (hw j) (hn j) (hx j)
  suffices hex : ∃ j, atom (w j) (x j) 1 ≤ c ∧ atom (w j) (x j) 0 ≤ c by
    obtain ⟨j,hu,hzero⟩ := hex
    refine ⟨j,hu,hzero,fun b => ?_⟩
    exact (shift_bound (w j) (x j) (hw j) (hn j) (hx j) b).trans
      (max_le (max_le hu hzero) (by linarith only [hc]))
  by_contra h
  have hsmall (j : Index) (he : energy (w j) (x j) ≤ c) :
      c < atom (w j) (x j) 0 := by
    exact lt_of_not_ge fun hzero => h ⟨j, (hbound j).2.1.trans he, hzero⟩
  apply hz
  rintro ⟨j,b⟩
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hp j)
  obtain ⟨hr,_,hrn,_⟩ := hbound (j,false)
  have hleft := (hbound (j,true)).2.2.1.trans (hbound (j,true)).2.2.2
  have hrsmall := hsmall (j,false) (by
    linarith only [hc, hleft, hlo, mul_le_mul_of_nonneg_right (hq j) hr])
  cases b
  · exact hrsmall
  · apply hsmall
    linarith only [hc, hhi, mul_le_mul_of_nonneg_right (hq' j) hr, hrn, hrsmall,
      atom_add_nonzero (w (j,false)) (x (j,false)) (hn (j,false))]

/-- Selection using the sum of the eighteen nonzero probabilities. -/
theorem nine_pairs (hcount : 1 ≤ ∑ j, nonzero (w j) (x j)) :
    ∃ j, atom (w j) (x j) 1 ≤ 19/20 ∧ atom (w j) (x j) 0 ≤ 19/20 ∧
      ∀ b, success (w j) (x j) b ≤ 19/20 := by
  apply select_channel w x hw hn hx hq hq' hp (by norm_num)
  intro h
  have hs : (∑ j, nonzero (w j) (x j)) ≤ ∑ _j : Index, (1/20 : ℝ) := by
    apply sum_le_sum
    intro j _
    linarith only [h j, atom_add_nonzero (w j) (x j) (hn j)]
  norm_num [Index, Fintype.card_prod] at hs
  linarith only [hs,hcount]

/-- Selection using only the product of the eighteen zero probabilities. -/
theorem nine_pairs_product (hprod : (∏ j, atom (w j) (x j) 0) ≤ 1/10) :
    ∃ j, atom (w j) (x j) 1 ≤ 9/10 ∧ atom (w j) (x j) 0 ≤ 9/10 ∧
      ∀ b, success (w j) (x j) b ≤ 9/10 := by
  apply select_channel w x hw hn hx hq hq' hp le_rfl
  intro h
  have hs : (∏ _j : Index, (9/10 : ℝ)) ≤ 1/10 :=
    (prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => (h j).le)).trans hprod
  norm_num [Index, Fintype.card_prod] at hs

theorem dichotomy :
    1/10 < (∏ j, atom (w j) (x j) 0) ∨
      ∃ j, ∀ b, success (w j) (x j) b ≤ 9/10 := by
  rcases lt_or_ge (1/10) (∏ j, atom (w j) (x j) 0) with h | h
  · exact Or.inl h
  obtain ⟨j,_,_,hs⟩ := nine_pairs_product w x hw hn hx hq hq' hp h
  exact Or.inr ⟨j,hs⟩

omit hw hn hx hq hq' hp in
private theorem column_total (hnorm : ∀ j, ∑ i, w j i = 1) :
    (∑ u : Index → ι, ∏ j, w j (u j)) = 1 := by
  rw [← Fintype.prod_sum w]
  simp [hnorm]

omit hw hn hx hq hq' hp in
private theorem column_zero :
    (∑ u : Index → ι, if ∀ j, x j (u j) = 0 then ∏ j, w j (u j) else 0) =
      ∏ j, atom (w j) (x j) 0 := by
  simp only [atom, abs_eq_zero, mul_ite, mul_one, mul_zero]
  rw [Fintype.prod_sum]
  simp only [Fintype.prod_ite_zero]

omit hw hn hx hq hq' hp in
private theorem column_slice (hpos : ∀ j i, 0 ≤ w j i) (hnorm : ∀ j, ∑ i, w j i = 1)
    (j : Index) (ok : (Index → ι) → Prop) [DecidablePred ok]
    (b : ({k // k ≠ j} → ι) → ℝ)
    (htest : ∀ u, ok u → |b (fun k => u k.val) + x j (u j)| = 1)
    (hhit : ∀ a, hit (w j) (x j) a ≤ 9/10) :
    (∑ u : Index → ι, if ok u then ∏ k, w k (u k) else 0) ≤ 9/10 := by
  let e := Equiv.piSplitAt j (fun _ => ι)
  let W (z : {k // k ≠ j} → ι) := ∏ k, w k.val (z k)
  have hwz : ∑ z, W z = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun k : {k // k ≠ j} => w k.val)]
    simp [hnorm]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  calc
    _ ≤ ∑ z, W z * (9/10) := by
      apply sum_le_sum
      intro z _
      have hz : 0 ≤ W z := prod_nonneg fun k _ => hpos _ _
      apply le_trans _ (mul_le_mul_of_nonneg_left (hhit (b z)) hz)
      rw [hit, mul_sum]
      apply sum_le_sum
      intro i _
      have hi : e.symm (i,z) j = i := by simp [e, Equiv.piSplitAt_symm_apply]
      have hk (k : {k // k ≠ j}) : e.symm (i,z) k.val = z k := by
        simp [e, Equiv.piSplitAt_symm_apply, k.property]
      have he : (fun k : {k // k ≠ j} => e.symm (i,z) k.val) = z := funext hk
      split
      · next hu =>
        have ht := htest _ hu
        rw [he, hi] at ht
        rw [ite_eq_left ht, mul_one, Fintype.prod_eq_mul_prod_subtype_ne _ j, hi]
        simp only [hk, W, mul_comm, le_refl]
      · apply mul_nonneg hz
        split <;> simp [hpos]
    _ = _ := by rw [← sum_mul, hwz, one_mul]

/-- For independent symmetric channels, every event excluding all-zero amplitudes
and requiring a shifted sign at each channel has probability at most 9/10.
The shift for each channel is allowed to inspect all the other samples. -/
theorem independent_column (hs : ∀ j, Symmetric (w j) (x j))
    (ok : (Index → ι) → Prop) [DecidablePred ok]
    (hzero : ∀ u, ok u → ¬ ∀ j, x j (u j) = 0)
    (htest : ∀ j : Index, ∃ b : ({k // k ≠ j} → ι) → ℝ,
      ∀ u, ok u → |b (fun k => u k.val) + x j (u j)| = 1) :
    (∑ u : Index → ι, if ok u then ∏ j, w j (u j) else 0) ≤ 9/10 := by
  by_cases h : (∏ j, atom (w j) (x j) 0) ≤ 1/10
  · obtain ⟨j,hu,hz,_⟩ := nine_pairs_product w x hw hn hx hq hq' hp h
    obtain ⟨b,hb⟩ := htest j
    refine column_slice w x hw hn j ok b hb fun a => ?_
    exact (symmetric_shift_bound (w j) (x j) (hw j) (hn j) (hx j) (hs j) a).trans
      (max_le (max_le hu hz) (by norm_num))
  · have had :
        (∑ u : Index → ι, if ok u then ∏ j, w j (u j) else 0) +
          (∏ j, atom (w j) (x j) 0) ≤ 1 := by
      rw [← column_zero w x, ← sum_add_distrib]
      refine le_trans ?_ (column_total w hn).le
      apply sum_le_sum
      intro u _
      by_cases hu : ok u
      · rw [ite_eq_left hu, ite_eq_right (hzero u hu), add_zero]
      · simp only [ite_eq_right hu, zero_add]
        split
        · exact le_rfl
        · exact prod_nonneg fun j _ => hw _ _
    linarith only [h,had]

end
end SignChannel

#print axioms SignChannel.dichotomy
#print axioms SignChannel.independent_column
