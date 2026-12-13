module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-! Finite pairing by a uniform permutation and the conditional likelihood of a type. -/

@[expose] public section
namespace SignPairing
noncomputable section

open Finset
variable {ι A B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- All strings with the same symbol counts as the given string. -/
def orbit (y : ι → B) : Finset (ι → B) := univ.image fun σ : Equiv.Perm ι => y ∘ σ

omit [Fintype B] in
private theorem mem_orbit_comp {y z : ι → B} (h : z ∈ orbit y) (σ : Equiv.Perm ι) :
    z ∘ σ ∈ orbit y := by
  obtain ⟨τ, _, rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨τ * σ, mem_univ _, rfl⟩

omit [Fintype B] in
/-- A uniform permutation induces the uniform law on distinct strings in the orbit. -/
theorem orbit_average (y : ι → B) (f : (ι → B) → ℝ) :
    ((orbit y).card : ℝ) * (∑ σ : Equiv.Perm ι, f (y ∘ σ)) =
      (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ z ∈ orbit y, f z := by
  have h₁ (z : ι → B) (hz : z ∈ orbit y) :
      (∑ σ : Equiv.Perm ι, f (z ∘ σ)) = ∑ σ : Equiv.Perm ι, f (y ∘ σ) := by
    obtain ⟨τ, _, rfl⟩ := mem_image.mp hz
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm ι => f (y ∘ σ))
  have h₂ (σ : Equiv.Perm ι) : (∑ z ∈ orbit y, f (z ∘ σ)) = ∑ z ∈ orbit y, f z := by
    refine sum_nbij' (fun z => z ∘ σ) (fun z => z ∘ σ.symm)
      (fun _ h => mem_orbit_comp h _) (fun _ h => mem_orbit_comp h _) ?_ ?_ (fun _ _ => rfl)
    · intro z _; ext i; simp
    · intro z _; ext i; simp
  have he := sum_congr (s₁ := orbit y) rfl h₁
  rw [sum_comm] at he
  simp only [h₂, sum_const, card_univ, nsmul_eq_mul] at he
  exact he.symm

abbrev Table (ι A B : Type) [Fintype ι] := A × B → Fin (Fintype.card ι + 1)

/-- The actual joint histogram, including empty cells. -/
def histogram (x : ι → A) (y : ι → B) : Table ι A B :=
  fun z => ⟨(univ.filter fun i => (x i, y i) = z).card, Nat.lt_succ_of_le (card_le_univ _)⟩

/-- Conditional symbol probabilities. Unused rows are identically zero. -/
def kernel (h : Table ι A B) (a : A) (b : B) : ℝ :=
  ((h (a,b)).val : ℝ) / ∑ c : B, ((h (a,c)).val : ℝ)

omit [DecidableEq ι] [Fintype A] [DecidableEq A] [DecidableEq B] in
private theorem kernel_nonneg (h : Table ι A B) (a : A) (b : B) :
    0 ≤ kernel h a b :=
  div_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)

omit [DecidableEq ι] [Fintype A] [DecidableEq A] [DecidableEq B] in
private theorem kernel_sum (h : Table ι A B) (a : A) : ∑ b, kernel h a b ≤ 1 := by
  unfold kernel
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self_le_one _

def likelihood (x : ι → A) (y : ι → B) :=
  ∏ i, kernel (histogram x y) (x i) (y i)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- A conditional product law has mass at most one on all strings. -/
theorem kernel_mass (x : ι → A) (h : Table ι A B) :
    ∑ y : ι → B, ∏ i, kernel h (x i) (y i) ≤ 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => kernel_nonneg _ _ _)
    (fun _ _ => kernel_sum _ _)

/-- Summing the maximum likelihood over all strings costs at most the number of tables. -/
theorem sum_likelihood (x : ι → A) :
    ∑ y : ι → B, likelihood x y ≤
      ((Fintype.card ι : ℝ) + 1) ^ (Fintype.card A * Fintype.card B) := by
  calc
    _ ≤ ∑ y : ι → B, ∑ h : Table ι A B, ∏ i, kernel h (x i) (y i) := by
      refine sum_le_sum fun y _ => ?_
      exact single_le_sum (f := fun h : Table ι A B => ∏ i, kernel h (x i) (y i))
        (fun _ _ => prod_nonneg fun _ _ => kernel_nonneg _ _ _) (mem_univ (histogram x y))
    _ = ∑ h : Table ι A B, ∑ y : ι → B, ∏ i, kernel h (x i) (y i) := sum_comm
    _ ≤ ∑ _ : Table ι A B, (1 : ℝ) := sum_le_sum fun h _ => kernel_mass x h
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      simp [Table]


def marginal (y : ι → B) (b : B) : ℝ :=
  ((univ.filter fun i => y i = b).card : ℝ) / Fintype.card ι

/-- The sum of the log ratios of empirical conditional to marginal probabilities.
It is the sample size times empirical mutual information. -/
def logRatio (x : ι → A) (y z : ι → B) : ℝ :=
  ∑ i, Real.log (kernel (histogram x z) (x i) (z i) / marginal y (z i))

/-- The probability of seeing the original orbit in independent draws from its marginal. -/
def orbitMass (y : ι → B) : ℝ := (orbit y).card * ∏ i, marginal y (y i)

omit [Fintype A] [DecidableEq ι] in
private theorem kernel_pos (x : ι → A) (z : ι → B) (i : ι) :
    0 < kernel (histogram x z) (x i) (z i) := by
  have hp : 0 < ((histogram x z (x i,z i)).val : ℝ) := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact div_pos hp (sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨z i, mem_univ _, hp⟩)

omit [Fintype B] [DecidableEq ι] in
private theorem marginal_pos (y : ι → B) (i : ι) : 0 < marginal y (y i) := by
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩))
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩))

omit [Fintype A] [DecidableEq ι] in
theorem exp_logRatio (x : ι → A) (y : ι → B) (σ : Equiv.Perm ι) :
    (∏ i, marginal y (y i)) * Real.exp (logRatio x y (y ∘ σ)) = likelihood x (y ∘ σ) := by
  unfold logRatio likelihood
  rw [← Equiv.prod_comp σ (fun i => marginal y (y i)), Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hp : 0 < marginal y ((y ∘ σ) i) := marginal_pos y (σ i)
  rw [Real.exp_log (div_pos (kernel_pos x (y ∘ σ) i) hp)]
  exact mul_div_cancel₀ _ hp.ne'

/-- Exponential moment for a uniform permutation, times the probability of its type. -/
theorem pairing_bound (x : ι → A) (y : ι → B) :
    orbitMass y * (∑ σ : Equiv.Perm ι, Real.exp (logRatio x y (y ∘ σ))) ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) *
        ((Fintype.card ι : ℝ) + 1) ^ (Fintype.card A * Fintype.card B) := by
  unfold orbitMass
  rw [mul_assoc, Finset.mul_sum]
  simp_rw [exp_logRatio]
  rw [orbit_average y (likelihood x)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    prod_nonneg fun _ _ => kernel_nonneg _ _ _)).trans (sum_likelihood x)


def counts (y : ι → B) (b : B) := (univ.filter fun i => y i = b).card

private def stabilizerEquiv (y : ι → B) :
    {σ : Equiv.Perm ι // y ∘ σ = y} ≃ ((b : B) → Equiv.Perm {i // y i = b}) where
  toFun σ b := σ.val.subtypePerm (p := fun i => y i = b)
    (fun i => by rw [show y (σ.val i) = y i from congrFun σ.property i])
  invFun f := ⟨Equiv.ofFiberEquiv (f := y) (g := y) f, funext (Equiv.ofFiberEquiv_map f)⟩
  left_inv σ := by
    apply Subtype.ext
    ext i
    rfl
  right_inv f := by
    funext b
    ext i
    obtain ⟨i,rfl⟩ := i
    rfl

/-- The number of distinct strings times their common multiplicity. -/
theorem orbit_card (y : ι → B) :
    (orbit y).card * (∏ b, (counts y b).factorial) = Fintype.card (Equiv.Perm ι) := by
  have hs := Fintype.card_congr (stabilizerEquiv y)
  rw [Fintype.card_subtype, Fintype.card_pi] at hs
  simp only [Fintype.card_perm, Fintype.card_subtype] at hs
  have hy : y ∈ orbit y := mem_image.mpr ⟨1, mem_univ _, rfl⟩
  have h := orbit_average y (fun z => if z = y then 1 else 0)
  rw [sum_ite_eq', ite_eq_left hy, mul_one, sum_boole, hs] at h
  exact_mod_cast h

private lemma factorial_ratio (n k : ℕ) : n.factorial * n ^ k ≤ k.factorial * n ^ n := by
  rcases le_total n k with h | h
  · calc
      _ = n.factorial * n ^ (k - n) * n ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_mul_pow_sub_le_factorial h)
  · have bound (j : ℕ) (hj : k ≤ j) (hl : j ≤ n) :
        j.factorial * n ^ k ≤ k.factorial * n ^ j := by
      induction hj with
      | refl => exact le_rfl
      | @step m _ ih =>
        rw [Nat.factorial_succ, mul_assoc, pow_succ, ← mul_assoc k.factorial, mul_comm (m + 1)]
        exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hl)) hl
    exact bound n h le_rfl


omit [DecidableEq ι] in
private theorem weight_eq (y z : ι → B) :
    ∏ i, counts y (z i) = ∏ b, counts y b ^ counts z b := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun b _ => ?_
  unfold counts
  rw [← Finset.prod_const]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem orbit_mode (y z : ι → B) :
    (orbit z).card * (∏ i, counts y (z i)) ≤ (orbit y).card * (∏ i, counts y (y i)) := by
  have hp : 0 < ∏ b, (counts y b).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ hp
  rw [weight_eq, weight_eq, mul_left_comm, mul_left_comm _ (orbit y).card,
    ← mul_assoc (orbit y).card, orbit_card y, ← orbit_card z, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod fun b _ => factorial_ratio _ _

def code (z : ι → B) (b : B) : Fin (Fintype.card ι + 1) :=
  ⟨counts z b, Nat.lt_succ_of_le (card_le_univ _)⟩

omit [Fintype B] in
private theorem mem_orbit_of_code (z u : ι → B) (h : code u = code z) : u ∈ orbit z := by
  let f (b : B) : {i // u i = b} ≃ {i // z i = b} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrArg Fin.val (congrFun h b))
  exact mem_image.mpr ⟨Equiv.ofFiberEquiv f, mem_univ _, funext (Equiv.ofFiberEquiv_map f)⟩

private theorem mass_mode (y z : ι → B) :
    (∑ u with code u = code z, ∏ i, counts y (u i)) ≤
      (orbit y).card * (∏ i, counts y (y i)) := by
  apply le_trans _ (orbit_mode y z)
  calc
    _ ≤ ∑ u ∈ orbit z, ∏ i, counts y (u i) :=
      sum_le_sum_of_subset_of_nonneg (fun u hu => mem_orbit_of_code z u (mem_filter.mp hu).2)
        (fun _ _ _ => Nat.zero_le _)
    _ = ∑ _u ∈ orbit z, ∏ i, counts y (z i) := by
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨σ, _, rfl⟩ := mem_image.mp hu
      exact Equiv.prod_comp σ (fun i => counts y (z i))
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem orbit_mass_nat (y : ι → B) :
    Fintype.card ι ^ Fintype.card ι ≤
      (Fintype.card ι + 1) ^ Fintype.card B * ((orbit y).card * (∏ i, counts y (y i))) := by
  have hs : ∑ b, counts y b = Fintype.card ι := by
    simpa [counts] using sum_fiberwise univ y (fun _ => (1 : ℕ))
  have htotal : (∑ u : ι → B, ∏ i, counts y (u i)) = Fintype.card ι ^ Fintype.card ι := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    simp [hs]
  rw [← htotal, ← sum_fiberwise univ code]
  calc
    _ ≤ ∑ _ : B → Fin (Fintype.card ι + 1), (orbit y).card * (∏ i, counts y (y i)) := by
      refine sum_le_sum fun t _ => ?_
      by_cases h : ∃ z : ι → B, code z = t
      · obtain ⟨z, rfl⟩ := h
        exact mass_mode y z
      · push Not at h
        simp [h]
    _ = _ := by simp


/-- Under independent sampling from the empirical marginal, the original string's
orbit has probability at least the reciprocal of the number-of-types bound. -/
theorem orbit_mass_lower (y : ι → B) :
    1 ≤ ((Fintype.card ι : ℝ) + 1) ^ Fintype.card B * orbitMass y := by
  have hnat := orbit_mass_nat y
  have hreal : (Fintype.card ι : ℝ) ^ Fintype.card ι ≤
      ((Fintype.card ι : ℝ) + 1) ^ Fintype.card B *
        ((orbit y).card * ∏ i, (counts y (y i) : ℝ)) := by exact_mod_cast hnat
  have hpos : 0 < (Fintype.card ι : ℝ) ^ Fintype.card ι := by
    by_cases h : Fintype.card ι = 0
    · simp [h]
    exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _
  unfold orbitMass marginal
  rw [prod_div_distrib, prod_const, card_univ, ← mul_div_assoc, ← mul_div_assoc,
    le_div_iff₀ hpos, one_mul]
  exact hreal

/-- Finite exponential moment bound for the information in the pairing.
The exponent on the right counts joint and marginal histogram cells. -/
theorem pairing_moment (x : ι → A) (y : ι → B) :
    (∑ σ : Equiv.Perm ι, Real.exp (logRatio x y (y ∘ σ))) ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) *
        ((Fintype.card ι : ℝ) + 1) ^ (Fintype.card A * Fintype.card B + Fintype.card B) := by
  have h := mul_le_mul_of_nonneg_right (orbit_mass_lower y)
    (sum_nonneg (s := univ) (fun (σ : Equiv.Perm ι) _ => (Real.exp_pos (logRatio x y (y ∘ σ))).le))
  rw [one_mul, mul_assoc] at h
  rw [pow_add, mul_comm (_ ^ _) (_ ^ _), mul_left_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (pairing_bound x y) (by positivity))

end
end SignPairing
