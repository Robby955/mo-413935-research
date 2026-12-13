module

public import Frame

/-! Integer grids of the two order-32 frame images on sign inputs.
The row certificates inspect only the stored frame. -/

@[expose] public section
namespace Frame

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Absolute row sums and congruences for the all-positive input. -/
theorem P_rows : ∀ i : Idx,
    2 ∣ ((List.finRange 32).map (P i)).sum ∧
    ((List.finRange 32).map (fun j => (P i j).natAbs)).sum ≤ 22 := by
  decide +kernel

theorem P_sq_rows : ∀ i : Idx,
    4 ∣ ((List.finRange 32).map (mul P P i)).sum ∧
    ((List.finRange 32).map (fun j => (mul P P i j).natAbs)).sum ≤ 80 ∧
    ∀ j : Idx, 2 ∣ mul P P i j := by
  decide +kernel

/-- Flipping an input changes a row sum by twice the corresponding coefficient. -/
private theorem sign_sum (u x : Vec) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (l : List Idx) :
    2 ∣ (l.map fun i => u i * x i).sum - (l.map u).sum ∧
    ((∀ i, 2 ∣ u i) → 4 ∣ (l.map fun i => u i * x i).sum - (l.map u).sum) ∧
    (l.map fun i => u i * x i).sum.natAbs ≤ (l.map fun i => (u i).natAbs).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨h₂,h₄,habs⟩ := ih
    simp only [List.map_cons, List.sum_cons]
    refine ⟨?_, ?_, Nat.le_trans (Int.natAbs_add_le _ _) ?_⟩
    · rcases hx i with h|h <;> simp only [h, Int.mul_neg, Int.mul_one] <;> omega
    · intro he
      have := he i
      have := h₄ he
      rcases hx i with h|h <;> simp only [h, Int.mul_neg, Int.mul_one] <;> omega
    · rcases hx i with h|h <;> simp only [h, Int.mul_neg, Int.mul_one, Int.natAbs_neg] <;>
        exact Nat.add_le_add_left habs _

private theorem sign_dot (u x : Vec) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    2 ∣ dot u x - ((List.finRange 32).map u).sum ∧
    ((∀ i, 2 ∣ u i) → 4 ∣ dot u x - ((List.finRange 32).map u).sum) ∧
    (dot u x).natAbs ≤ ((List.finRange 32).map fun i => (u i).natAbs).sum := by
  have he : dot u x = ((List.finRange 32).map fun i => u i * x i).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
    rfl
  rw [he]
  exact sign_sum u x hx _

theorem P_grid (x : Vec) (hx : ∀ j, x j = 1 ∨ x j = -1) (i : Idx) :
    2 ∣ dot (P i) x ∧ (dot (P i) x).natAbs ≤ 22 := by
  obtain ⟨hs,ha⟩ := P_rows i
  obtain ⟨hd,_,hb⟩ := sign_dot (P i) x hx
  exact ⟨by omega, Nat.le_trans hb ha⟩

theorem P_sq_grid (x : Vec) (hx : ∀ j, x j = 1 ∨ x j = -1) (i : Idx) :
    4 ∣ dot (mul P P i) x ∧ (dot (mul P P i) x).natAbs ≤ 80 := by
  obtain ⟨hs,ha,he⟩ := P_sq_rows i
  obtain ⟨_,hd,hb⟩ := sign_dot (mul P P i) x hx
  have := hd he
  exact ⟨by omega, Nat.le_trans hb ha⟩

/-- Integer labels for the normalized projections have radii 11 and 20. -/
theorem grid_codes (x : Vec) (hx : ∀ j, x j = 1 ∨ x j = -1) (i : Idx) :
    (∃ z : Int, dot (P i) x = 2*z ∧ z.natAbs ≤ 11) ∧
    (∃ w : Int, dot (mul P P i) x = 4*w ∧ w.natAbs ≤ 20) := by
  obtain ⟨⟨z,hz⟩,ha⟩ := P_grid x hx i
  obtain ⟨⟨w,hw⟩,hb⟩ := P_sq_grid x hx i
  exact ⟨⟨z,hz,by omega⟩,⟨w,hw,by omega⟩⟩

end Frame

#print axioms Frame.grid_codes
