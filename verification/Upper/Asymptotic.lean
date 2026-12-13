module

public import Upper.Orders
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic.Ring

@[expose] public section

/- Passing from a family of available orders to a bound on the limsup. -/
namespace SignRestriction

open Filter Topology

/-- All ceilings witnessed by an order-n signing. -/
def ceilings (n : ℕ) : Set ℝ :=
  {c | ∃ A : Matrix (Fin n) (Fin n) ℝ, Signing A ∧
      ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |score A x| ≤ c}

noncomputable def optimum (n : ℕ) : ℝ := sInf (ceilings n)

noncomputable def normalized (n : ℕ) : ℝ := optimum n / (n * Real.sqrt n)

theorem ceiling_nonneg {n : ℕ} {c : ℝ} (hc : c ∈ ceilings n) : 0 ≤ c := by
  obtain ⟨A, _, h⟩ := hc
  exact (abs_nonneg _).trans (h (fun _ => 1) (fun _ => Or.inl rfl))

theorem optimum_le {n : ℕ} {c : ℝ} (hc : c ∈ ceilings n) : optimum n ≤ c :=
  csInf_le ⟨0, fun _ h => ceiling_nonneg h⟩ hc

theorem optimum_nonneg (n : ℕ) : 0 ≤ optimum n :=
  Real.sInf_nonneg (fun _ h => ceiling_nonneg h)

theorem normalized_nonneg (n : ℕ) : 0 ≤ normalized n :=
  div_nonneg (optimum_nonneg n) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

/-- The infimum is an actual finite minimax. Both optimizers are attained. -/
theorem optimum_attained (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Signing A ∧
      (∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → |score A x| ≤ optimum n) ∧
      ∃ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) ∧ |score A x| = optimum n := by
  let S := {A : Matrix (Fin n) (Fin n) ℝ | Signing A}
  let X := {x : Fin n → ℝ | ∀ i, x i = 1 ∨ x i = -1}
  have hX : X.Finite := by
    apply Set.Finite.subset
      (Set.Finite.pi (fun _ : Fin n => (Set.finite_singleton (-1 : ℝ)).insert 1))
    intro x hx
    exact Set.mem_pi.mpr fun i _ => hx i
  have hS : S.Finite := by
    have hrow := Set.Finite.pi (fun _ : Fin n =>
      ((Set.finite_singleton (-1 : ℝ)).insert 1).insert 0)
    apply Set.Finite.subset
      ((Set.Finite.pi (fun _ : Fin n => hrow)).image Matrix.of)
    intro A hA
    obtain ⟨_, hd, he⟩ := hA
    refine ⟨Matrix.of.symm A, ?_, Matrix.of.apply_symm_apply _⟩
    apply Set.mem_pi.mpr
    intro i _
    apply Set.mem_pi.mpr
    intro j _
    change A i j = 0 ∨ A i j = 1 ∨ A i j = -1
    by_cases h : i = j
    · exact Or.inl (h ▸ hd j)
    · exact Or.inr (he i j h)
  have hS0 : S.Nonempty := by
    refine ⟨Matrix.of (fun i j : Fin n => if i = j then 0 else (1 : ℝ)), ?_, ?_, ?_⟩
    · apply Matrix.IsSymm.ext
      intro i j
      simp [eq_comm]
    · simp
    · intro i j h
      simp [h]
  have hX0 : X.Nonempty := ⟨fun _ => 1, fun _ => Or.inl rfl⟩
  choose x hx hmax using fun A : Matrix (Fin n) (Fin n) ℝ =>
    Set.exists_max_image X (fun y => |score A y|) hX hX0
  obtain ⟨A, hA, hmin⟩ := Set.exists_min_image S (fun B => |score B (x B)|) hS hS0
  have hleast : IsLeast (ceilings n) |score A (x A)| := by
    refine ⟨⟨A, hA, hmax A⟩, ?_⟩
    rintro c ⟨B, hB, hbound⟩
    exact (hmin B hB).trans (hbound _ (hx B))
  rw [optimum, hleast.csInf_eq]
  exact ⟨A, hA, hmax A, x A, hx A, rfl⟩

/-- The rescaled ceiling tends to half the coefficient on the available orders. -/
theorem ceiling_limit (δ : ℝ) {N : ℕ → ℕ}
    (h : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n => ((1 - δ) * N n * Real.sqrt (N n) / 2 + N n / 2) /
      (n * Real.sqrt n)) atTop (𝓝 ((1 - δ) / 2)) := by
  have hroot : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hcomp := ((h.const_mul ((1 - δ) / 2)).mul h.sqrt).add ((h.mul hroot).div_const 2)
  simp only [Real.sqrt_one, mul_one, mul_zero, zero_div, add_zero] at hcomp
  apply hcomp.congr'
  apply Eventually.of_forall
  intro n
  simp only [Real.sqrt_div (Nat.cast_nonneg (N n))]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- An asymptotically dense family of normalized sign transforms with a
fixed gap gives the corresponding limsup bound at all orders. -/
theorem limsup_bound (δ : ℝ)
    (h : ∃ N : ℕ → ℕ, (∀ n, n ≤ N n) ∧
      Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 1) ∧
      ∀ n, ∃ A : Matrix (Fin n) (Fin n) ℝ, Signing A ∧
        ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
          |score A x| ≤ (1 - δ) * N n * Real.sqrt (N n) / 2 + N n / 2) :
    IsBoundedUnder (· ≤ ·) atTop normalized ∧ limsup normalized atTop ≤ (1 - δ) / 2 := by
  obtain ⟨N, _, hN, hw⟩ := h
  have hu := ceiling_limit δ hN
  have he : normalized ≤ᶠ[atTop] (fun n =>
      ((1 - δ) * N n * Real.sqrt (N n) / 2 + N n / 2) / (n * Real.sqrt n)) :=
    Eventually.of_forall fun n => div_le_div_of_nonneg_right (optimum_le (hw n))
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨hu.isBoundedUnder_le.mono_le he, ?_⟩
  exact (limsup_le_limsup he (isCoboundedUnder_le_of_le _ normalized_nonneg)
    hu.isBoundedUnder_le).trans hu.limsup_eq.le

end SignRestriction
