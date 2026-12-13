module

public import Upper.Asymptotic
public import Upper.Restriction

@[expose] public section

/- A test for proposed improvements on a sparse set of available orders. -/
namespace SignRestriction
open Filter Topology

theorem smaller_ceiling {n N : ℕ} {c : ℝ} (hn : n ≤ N) (hc : c ∈ ceilings N) :
    c ∈ ceilings n := by
  obtain ⟨A, ⟨hs, hd, hsign⟩, h⟩ := hc
  have he (i j) (hij : i ≠ j) : |A i j| = 1 := (abs_eq zero_le_one).mpr (hsign i j hij)
  have hq (x : Fin N → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) : |quadratic A x| ≤ 2 * c := by
    rw [quadratic_eq_twice_score hs hd, abs_mul, abs_two]
    linarith [h x hx]
  have hcard : n ≤ Fintype.card (Fin N) := by simpa using hn
  have ht : 2 * c / 2 = c := by ring
  simpa only [ht, ceilings, Set.mem_ofPred_eq] using restrict_zero_diag A hs hd he hq hcard

theorem optimum_mono : Monotone optimum := by
  intro n N hn
  obtain ⟨A, hA, hx, _⟩ := optimum_attained N
  exact optimum_le (smaller_ceiling hn ⟨A, hA, hx⟩)

/-- Transfer a claimed family to all orders. If the available order N(n) above n
has ratio tending to one, the same limiting score ceiling is retained. -/
theorem limsup_from_orders {N : ℕ → ℕ} {u : ℕ → ℝ} {c R : ℝ}
    (hN : ∀ᶠ n in atTop, n ≤ N n)
    (hr : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 R))
    (hu : Tendsto u atTop (𝓝 c))
    (hw : ∀ᶠ n in atTop, u n * N n * Real.sqrt (N n) ∈ ceilings (N n)) :
    limsup normalized atTop ≤ c * R * Real.sqrt R := by
  have h := (hu.mul hr).mul hr.sqrt
  apply le_trans _ h.limsup_eq.le
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_le _ normalized_nonneg) h.isBoundedUnder_le
  filter_upwards [hN, hw] with n hn hceiling
  change normalized n ≤ u n * ((N n : ℝ) / n) * Real.sqrt ((N n : ℝ) / n)
  rw [normalized, Real.sqrt_div (Nat.cast_nonneg _)]
  apply le_trans (div_le_div_of_nonneg_right (optimum_le (smaller_ceiling hn hceiling))
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
  apply le_of_eq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SignRestriction
