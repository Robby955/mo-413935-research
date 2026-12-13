module

public import Upper.Gap
public import Upper.Density
public import Upper.Symmetric
public import Upper.Transfer

@[expose] public section

/- The upper bound for MathOverflow 413935, using one score per unordered edge.
   The spectral bound is unconditional. Only the strict improvement below
   assumes a uniform separation theorem for a fixed pair of finite alphabets.
   StrictUpper.lean proves that input and the unconditional strict bound. -/

open Filter Matrix SignRestriction SignLift
namespace SignGap

/-- The input from Section 6. Here c is the *square* of the paper's constant.
    In Separates the second alphabet is scaled by √32 to make it integral. -/
def SeparationFamily (c : ℝ) : Prop :=
  ∃ t₀ : ℕ, ∀ b t : ℕ, t₀ ≤ t →
    ∃ U : Small (12 ^ b * 2 ^ t), Uᵀ * U = 1 ∧
      (∀ i j, |U i j| = (Real.sqrt (12 ^ b * 2 ^ t : ℕ))⁻¹) ∧ Separates c U

/-- Unconditional. The normalized optimum counts i < j and takes the absolute score. -/
theorem spectral_bound_all :
    IsBoundedUnder (· ≤ ·) atTop normalized ∧ limsup normalized atTop ≤ 1 / 2 := by
  obtain ⟨b, t, _, hn, hr⟩ := dense_orders 0
  rw [← sub_zero (1 : ℝ)]
  apply limsup_bound 0
  refine ⟨_, hn, hr, ?_⟩
  intro n
  obtain ⟨H, hs, hh, hH⟩ := symmetric_exists (b n) (t n)
  exact spectral_bound hs hh hH (hn n)

theorem spectral_limsup : limsup normalized atTop ≤ 1 / 2 := spectral_bound_all.2

/-- A direct eventual bound, independent of any separation hypothesis. -/
theorem eventually_spectral (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, normalized n < 1 / 2 + ε :=
  eventually_lt_of_limsup_lt (lt_of_le_of_lt spectral_limsup (by linarith)) spectral_bound_all.1

/-- Section 7 with an explicit uniform separation hypothesis. -/
theorem quantitative_limsup {c : ℝ} (hc : c ≤ 1 / 16) (hsep : SeparationFamily c) :
    limsup normalized atTop ≤ 1 / 2 - c / 4096 := by
  obtain ⟨t₀, hU⟩ := hsep
  obtain ⟨b, t, ht, hn, hr⟩ := dense_orders t₀
  rw [show 1 / 2 - c / 4096 = (1 - c / 2048) / 2 by ring]
  refine (limsup_bound (c / 2048) ?_).2
  refine ⟨_, hn, hr, ?_⟩
  intro n
  obtain ⟨H, hs, hh, hH⟩ := symmetric_exists (b n) (t n)
  obtain ⟨U, hu, habs, sep⟩ := hU (b n) (t n) (ht n)
  exact finite_bound hc hu habs sep hs hh hH (hn n)

/-- An arbitrary positive separation suffices. -/
theorem strict_limsup (sep : ∃ c, 0 < c ∧ SeparationFamily c) :
    limsup normalized atTop < 1 / 2 := by
  obtain ⟨c, hc, t₀, hU⟩ := sep
  let d := min c (1 / 16)
  have hd : 0 < d := lt_min hc (by norm_num)
  have hd' : SeparationFamily d := by
    refine ⟨t₀, ?_⟩
    intro b t ht
    obtain ⟨U, hu, habs, h⟩ := hU b t ht
    refine ⟨U, hu, habs, ?_⟩
    intro v w hv hw he
    apply lt_of_le_of_lt _ (h v w hv hw he)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (by norm_num)) (Nat.cast_nonneg _)
  exact lt_of_le_of_lt (quantitative_limsup (min_le_right _ _) hd') (by linarith)

/-- The conditional gap has the same uniform value for all sufficiently large orders. -/
theorem eventually_strict (sep : ∃ c, 0 < c ∧ SeparationFamily c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, normalized n < 1 / 2 - ε := by
  obtain ⟨b, hb, hb'⟩ := exists_between (strict_limsup sep)
  refine ⟨1 / 2 - b, sub_pos.mpr hb', ?_⟩
  rw [sub_sub_cancel]
  exact eventually_lt_of_limsup_lt hb spectral_bound_all.1

#print axioms Frame.support
#print axioms Frame.products
#print axioms Frame.excludes_sign
#print axioms SignRestriction.optimum_attained
#print axioms Frame.real_excludes_sign
#print axioms residual_gap
#print axioms finite_bound
#print axioms SignRestriction.optimum_mono
#print axioms SignRestriction.limsup_from_orders
#print axioms spectral_limsup
#print axioms eventually_spectral
#print axioms quantitative_limsup
#print axioms strict_limsup
#print axioms eventually_strict
end SignGap
