module

public import Separation.Merge

/-! From the accumulated input information to a sparse level in a sequence of merges. -/

@[expose] public section
noncomputable section
namespace SignDyadic
open Finset
variable {Ω M : Type} [Fintype Ω] [Fintype M] {L : ℕ}

/-- Each row of the table describes the merges at one level. Weights b
average over the nodes. The two identities for H express that the output
marginals of one level are the input marginals of the next, in entropy. -/
theorem cost_telescope
    (b : Fin L → M → ℝ) (w : Fin L → M → Ω → ℝ) (X Y : Fin L → M → Ω → ℤ)
    (hw : ∀ l j i, 0 ≤ w l j i)
    (hs : ∀ l j, FlipInvariant (w l j) (X l j) (Y l j))
    (H : ℕ → ℝ)
    (hin : ∀ l : Fin L, H l =
      ∑ j, b l j * ((entropy (w l j) (X l j) + entropy (w l j) (Y l j)) / 2))
    (hout : ∀ l : Fin L, H (l.val+1) =
      ∑ j, b l j * entropy (w l j) (X l j + Y l j)) :
    (∑ l, ∑ j, b l j * cost (w l j) (X l j) (Y l j)) =
      2 * ((H L - H 0) + ∑ l, ∑ j, b l j * mutualInfo (w l j) (X l j) (Y l j)) := by
  have hsum : (∑ l : Fin L, (H (l.val+1) - H l)) = H L - H 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => H (n+1) - H n), sum_range_sub]
  rw [← hsum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [hout l, hin l, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := merge_identity (hw l j) (hs l j)
  unfold cost
  linarith only [congrArg (fun z => b l j * z) h]

/-- No separate estimate on the output mutual informations is needed. -/
theorem sparse_from_inputs [NeZero L]
    (b : Fin L → M → ℝ) (w : Fin L → M → Ω → ℝ) (X Y : Fin L → M → Ω → ℤ)
    (hb : ∀ l j, 0 ≤ b l j) (hb1 : ∀ l, ∑ j, b l j = 1)
    (hw : ∀ l j i, 0 ≤ w l j i) (hw1 : ∀ l j, ∑ i, w l j i = 1)
    (hs : ∀ l j, FlipInvariant (w l j) (X l j) (Y l j))
    (H : ℕ → ℝ)
    (hin : ∀ l : Fin L, H l =
      ∑ j, b l j * ((entropy (w l j) (X l j) + entropy (w l j) (Y l j)) / 2))
    (hout : ∀ l : Fin L, H (l.val+1) =
      ∑ j, b l j * entropy (w l j) (X l j + Y l j))
    {B C δ : ℝ} (hH : H L - H 0 ≤ B)
    (hC : (∑ l, ∑ j, b l j * mutualInfo (w l j) (X l j) (Y l j)) ≤ C)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∃ l, ∑ j, b l j * density (w l j) (X l j) (Y l j) ≤
      4*δ + (4/δ^2) * (2*(B+C) / L) := by
  have h := cost_telescope b w X Y hw hs H hin hout
  have htotal := h.trans_le (mul_le_mul_of_nonneg_left (add_le_add hH hC) (by norm_num))
  simpa only [Fintype.card_fin] using exists_sparse_level b w X Y hb hb1 hw hw1 hs hd hd' htotal

end SignDyadic
end
