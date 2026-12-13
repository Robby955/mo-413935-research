module

public import Separation.Advance
public import Separation.Rare

/-! The number of merges is fixed before the initial block size increases.
The orders may have an arbitrary power of twelve in their initial block. -/

@[expose] public section
namespace SignStage
open SignMagnitude SignLift SignFamily

/-- The penalty and the order threshold may depend on the fixed depth and
alphabets. They are independent of both exponents indexing the matrices. -/
theorem good (D : Finset ℝ) (k K : ℕ) (d δ r η : ℝ)
    (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (hr : 0 < r) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ t₀ : ℕ, ∀ b t : ℕ, t₀ ≤ t →
      Good D (12^b*2^t) k K d δ r η B := by
  induction k generalizing K d η with
  | zero =>
    refine ⟨0, le_rfl, 0, fun b t _ => ?_⟩
    obtain ⟨U, _, ho, hu⟩ := symmetric_exists b t
    exact base D K d δ r hη U ho hu
  | succ k ih =>
    obtain ⟨B, hB, t₀, H⟩ := ih (2*K) (d/Real.sqrt 2) (η/2) (by positivity) (half_pos hη)
    obtain ⟨β, hβ, n₀, hb⟩ := small_budget (2*K) hη
    refine ⟨B + charge d δ r β, by unfold charge; positivity,
      max t₀ n₀ + 1, fun b t ht => ?_⟩
    cases t with
    | zero => omega
    | succ t =>
      have hn : n₀ ≤ 12^b*2^t := (show n₀ ≤ t by omega).trans
        (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      rw [pow_succ, ← mul_assoc]
      exact advance hd hδ hδ' hr hβ (hb _ hn) (H b t (by omega))

/-- The counting lemma for bounded real inputs and lattice targets, with
one squared-distance tolerance working for every sufficiently large order. -/
theorem rare (D : Finset ℝ) (hD : D.Nonempty) (hmax : ∀ x ∈ D, |x| ≤ 32)
    (E : Finset ℝ) (hE : ∃ d : ℝ, 0 < d ∧ ∀ v ∈ E, ∃ z : ℤ, v = d*z) :
    Rare D E :=
  rare_of_good D hD hmax (good D) E hE

end SignStage
