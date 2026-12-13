module

public import Separation.Forest

/-! Scalar parameter choices for the depth and the size of a separating family. -/

@[expose] public section
namespace SignDepth

/-- Choose the depth independently of the coefficient of the error term.
Once that coefficient is known, shrink the error tolerance. -/
theorem choose (K : ℕ) (C ρ : ℝ) (hρ : 0 < ρ) :
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
      ∀ B : ℝ, 0 ≤ B → ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ,
        4*δ*k*n + (8/δ^2) * (2*((C+1)*n) + (n:ℝ)*Real.log (2*(K:ℝ)+1)) +
          B*(a*n) ≤ ρ*k*n := by
  let δ := min (ρ/8) (1/1000)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : 4 * δ ≤ ρ / 2 := by
    linarith only [show δ ≤ ρ/8 from min_le_left _ _]
  let D := (8 / δ^2) * (2*(C+1) + Real.log (2*(K:ℝ)+1))
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 ((D+1) / (ρ/2)))
  have hk₀ : 0 < k := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hk)
  have hk' : D + 1 < (k:ℝ) * (ρ/2) :=
    (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt hk)
  refine ⟨k, hk₀, δ, hd, min_le_right _ _, fun B hB => ⟨1 / (B+1), by positivity, ?_⟩⟩
  intro n
  have ha : B * (1 / (B+1)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have ht : 4*δ*k + D + B * (1 / (B+1)) ≤ ρ*k := by
    linarith only [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) k), hk', ha]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n))
  unfold D
  exact le_of_eq (by ring)

/-- The number of levels is absorbed by the exponential with half the rate,
uniformly in the auxiliary power of twelve. -/
theorem absorb (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ b t : ℕ, t₀ ≤ t →
      (k : ℝ) * Real.exp ((ε/2)*(12^b*2^t : ℕ)) ≤ Real.exp (ε*(12^b*2^t : ℕ)) := by
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt ((k : ℝ) / (ε/2))
  refine ⟨t₀, fun b t ht => ?_⟩
  let n := (12^b*2^t : ℕ)
  have hn : t₀ ≤ n := ht.trans (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_left _ (by positivity)))
  have hk : (k : ℝ) < ε/2 * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (ht₀.trans_le (Nat.cast_le.mpr hn))
  have he : (k : ℝ) ≤ Real.exp (ε/2 * n) := by
    linarith only [hk, Real.add_one_le_exp (ε/2 * n)]
  exact (mul_le_mul_of_nonneg_right he (Real.exp_pos (ε/2 * n)).le).trans
    (le_of_eq (by rw [← Real.exp_add, ← add_mul, add_halves]))

/-- A finite subset of a scalar multiple of the integers admits bounded codes. -/
theorem bounded (E : Finset ℝ) (d : ℝ) (he : ∀ v ∈ E, ∃ z : ℤ, v = d*z) :
    ∃ K : ℕ, ∀ v ∈ E, ∃ z : ℤ, v = d*z ∧ |z| ≤ (K:ℤ) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v E _ ih =>
    obtain ⟨z, hz⟩ := he v (Finset.mem_insert_self _ _)
    obtain ⟨K, hK⟩ := ih (fun w hw => he w (Finset.mem_insert_of_mem hw))
    refine ⟨max z.natAbs K, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact ⟨z, hz, by rw [Int.abs_eq_natAbs]; omega⟩
    · obtain ⟨x, hx, hx'⟩ := hK w h
      exact ⟨x, hx, hx'.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩

end SignDepth
