module

public import Separation.Concrete
public import Separation.Construction

/-! A strict asymptotic upper bound for the quadratic sign problem (MO 413935).
The separation input to UpperBound is proved here. No convergence assumption
and no explicit value of the gap are needed. -/

@[expose] public section
open Filter SignRestriction
namespace SignGap

/-- Uniform squared-distance separation for the two alphabets of the sign frame. -/
theorem separation_exists : ∃ c, 0 < c ∧ SeparationFamily c :=
  SignConcrete.family_of_rare
    (SignStage.rare SignConcrete.inputs SignConcrete.inputs_nonempty SignConcrete.inputs_bound)

/-- The normalized minimax score has limsup strictly less than one half. -/
theorem strict_upper : limsup normalized atTop < 1 / 2 :=
  strict_limsup separation_exists

/-- The same positive gap works eventually at every order. -/
theorem uniform_gap : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, normalized n < 1 / 2 - ε :=
  eventually_strict separation_exists

/-- The assertion with the edge signs and vertex signs written out.
Every edge is counted exactly once. -/
theorem eventual_signings :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ a : Fin n → Fin n → ℝ, (∀ i j, i < j → a i j = 1 ∨ a i j = -1) ∧
        ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
          |∑ i, ∑ j, if i < j then a i j * x i * x j else 0| <
            (1/2 - ε) * (n * Real.sqrt n) := by
  obtain ⟨ε, hε, h⟩ := uniform_gap
  obtain ⟨N, hn⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨ε, hε, N, fun n hN => ?_⟩
  obtain ⟨hscore, hpos⟩ := hn n hN
  obtain ⟨A, hA, hupper, _⟩ := optimum_attained n
  refine ⟨fun i j => A i j, fun i j hij => hA.2.2 i j hij.ne, fun x hx => ?_⟩
  exact lt_of_le_of_lt (hupper x hx) ((div_lt_iff₀ (by positivity :
    0 < (n : ℝ) * Real.sqrt n)).mp hscore)

#print axioms SignStage.good
#print axioms SignStage.rare
#print axioms separation_exists
#print axioms strict_upper
#print axioms uniform_gap
#print axioms eventual_signings

end SignGap
