module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Multiplicative density of the orders available for the symmetric lift.
The proof uses a finite pigeonhole argument on logarithmic remainders. -/

namespace SignLift
open Filter Real
open scoped Topology

private noncomputable def weight (b t : ℕ) : ℝ := b * log 12 + t * log 2

private theorem weight_log (b t : ℕ) :
    weight b t = log ((12 : ℝ) ^ b * 2 ^ t) := by
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  rfl

/-- A change in the exponent of 12 cannot be compensated by powers of 2. -/
private theorem weight_ne {b b' : ℕ} (h : b < b') (t t' : ℕ) :
    weight b t ≠ weight b' t' := by
  intro he
  rw [weight_log, weight_log] at he
  have eq : (12 : ℝ) ^ b * 2 ^ t = 12 ^ b' * 2 ^ t' :=
    log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) he
  have eqn : (12 : ℕ) ^ b * 2 ^ t = 12 ^ b' * 2 ^ t' := by exact_mod_cast eq
  have hc : (2 : ℕ) ^ t = 12 ^ (b' - b) * 2 ^ t' := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (12 : ℕ) ^ b by positivity)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le]
    exact eqn
  have hd : 3 ∣ (2 : ℕ) ^ t := by
    rw [hc]
    exact dvd_mul_of_dvd_left (dvd_trans (by decide : 3 ∣ (12 : ℕ))
      (dvd_pow_self 12 (Nat.sub_ne_zero_of_lt h))) _
  exact (by decide : ¬ (3 ∣ (2 : ℕ))) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Two admissible logarithms with arbitrarily small positive difference. -/
private theorem close_weights {ε : ℝ} (he : 0 < ε) :
    ∃ a s b t : ℕ, weight a s < weight b t ∧ weight b t < weight a s + ε := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h12 : 0 < log 12 := log_pos (by norm_num)
  let t (i : ℕ) := ⌊(i : ℝ) * log 12 / log 2⌋₊
  let r (i : ℕ) := (i : ℝ) * log 12 - t i * log 2
  have r0 (i : ℕ) : 0 ≤ r i :=
    sub_nonneg.mpr ((le_div_iff₀ h2).mp (Nat.floor_le (by positivity)))
  have r1 (i : ℕ) : r i < log 2 := by
    have hu : (i : ℝ) * log 12 < (t i + (1 : ℝ)) * log 2 :=
      (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
    unfold r
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (log 2 / ε)
  let f (i : ℕ) := ⌊r i / ε⌋₊
  have f_lt (i : ℕ) : f i < m :=
    (Nat.floor_lt (div_nonneg (r0 i) he.le)).mpr
      ((div_lt_div_of_pos_right (r1 i) he).trans hm)
  let bins (i : Fin (m + 1)) : Fin m := ⟨f i, f_lt i⟩
  obtain ⟨i, j, hij, same⟩ := Fintype.exists_ne_map_eq_of_card_lt bins (by simp)
  have heq : f i = f j := congrArg Fin.val same
  have close (i j : ℕ) (hij : f i = f j) : weight i (t j) < weight j (t i) + ε := by
    have h₁ : r i < (f i + (1 : ℝ)) * ε := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
    have h₂ : (f j : ℝ) * ε ≤ r j := (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg (r0 j) he.le))
    rw [hij] at h₁
    unfold r at h₁ h₂
    unfold weight
    linarith
  have hne : weight i (t j) ≠ weight j (t i) := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with lt | gt
    · exact weight_ne lt _ _
    · exact (weight_ne gt _ _).symm
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact ⟨i, t j, j, t i, lt, close j i heq.symm⟩
  · exact ⟨j, t i, i, t j, gt, close i j heq⟩

/-- Replace copies of a smaller logarithm by a larger one until the
residual gap, first reduced modulo log 2, is covered from above. -/
private theorem weight_cover {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, ∀ x ≥ A, ∃ b t : ℕ, x ≤ weight b t ∧ weight b t < x + ε := by
  obtain ⟨a, s, b, t, hab, he'⟩ := close_weights he
  let d := weight b t - weight a s
  have hd : 0 < d := sub_pos.mpr hab
  have hd' : d < ε := by unfold d; linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let k := ⌈log 2 / d⌉₊
  have hk : log 2 ≤ k * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  refine ⟨k * weight a s, ?_⟩
  intro x hx
  let i := ⌊(x - k * weight a s) / log 2⌋₊
  let r := x - k * weight a s - i * log 2
  have hr : 0 ≤ r := sub_nonneg.mpr
    ((le_div_iff₀ h2).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) h2.le)))
  have hr' : r < log 2 := by
    have h : x - k * weight a s < (i + (1 : ℝ)) * log 2 :=
      (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
    unfold r
    linarith
  let j := ⌈r / d⌉₊
  have hj : j ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr (hr'.le.trans hk))
  have hj₁ : r ≤ j * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hj₂ : (j : ℝ) * d < r + d := by
    have hl := Nat.ceil_lt_add_one (div_nonneg hr hd.le)
    change (j : ℝ) < r / d + 1 at hl
    have h' : (j : ℝ) - 1 < r / d := by linarith
    linarith [(lt_div_iff₀ hd).mp h']
  refine ⟨(k - j) * a + j * b, (k - j) * s + j * t + i, ?_⟩
  have eq : weight ((k - j) * a + j * b) ((k - j) * s + j * t + i) =
      x - r + j * d := by
    unfold r d weight
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub hj]
    ring
  rw [eq]
  constructor <;> linarith

private theorem log_order (t₀ b t : ℕ) :
    log ((32 * (12 ^ b * 2 ^ (t₀ + t)) : ℕ) : ℝ) =
      log 32 + t₀ * log 2 + weight b t := by
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_add]
  unfold weight
  ring

private theorem eventually_near (t₀ : ℕ) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ b t : ℕ, t₀ ≤ t ∧ n ≤ 32 * (12 ^ b * 2 ^ t) ∧
      ((32 * (12 ^ b * 2 ^ t) : ℕ) : ℝ) / n < a := by
  obtain ⟨A, hA⟩ := weight_cover (log_pos ha)
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (A + (log 32 + t₀ * log 2))),
    eventually_gt_atTop 0] with n hn hn'
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn'
  obtain ⟨b, t, hl, hu⟩ := hA (log n - (log 32 + t₀ * log 2)) (by linarith)
  refine ⟨b, t₀ + t, Nat.le_add_right _ _, ?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    apply (log_le_log_iff hn₀ (by positivity)).mp
    rw [log_order]
    linarith
  · apply (log_lt_log_iff (by positivity) (by linarith : 0 < a)).mp
    rw [log_div (by positivity) hn₀.ne', log_order]
    linarith

/-- The least available order above each natural number has asymptotic
ratio one, even after imposing a lower bound on the exponent of 2. -/
theorem dense_orders (t₀ : ℕ) : ∃ b t : ℕ → ℕ, (∀ n, t₀ ≤ t n) ∧
    (∀ n, n ≤ 32 * (12 ^ b n * 2 ^ t n)) ∧
    Tendsto (fun n => ((32 * (12 ^ b n * 2 ^ t n) : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  classical
  have hex (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ ∃ b t : ℕ, t₀ ≤ t ∧ m = 32 * (12 ^ b * 2 ^ t) := by
    refine ⟨32 * (12 ^ 0 * 2 ^ (t₀ + n)), ?_, 0, t₀ + n, Nat.le_add_right _ _, rfl⟩
    rw [pow_zero, one_mul]
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_left n t₀)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)))
  let m (n : ℕ) := Nat.find (hex n)
  have hmin (n : ℕ) : n ≤ m n ∧ ∃ b t : ℕ, t₀ ≤ t ∧ m n = 32 * (12 ^ b * 2 ^ t) :=
    Nat.find_spec (hex n)
  choose b t ht heq using fun n => (hmin n).2
  refine ⟨b, t, ht, fun n => (hmin n).1.trans_eq (heq n), ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine ha.trans_le ((le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr ?_)
    rw [one_mul, ← heq]
    exact Nat.cast_le.mpr (hmin n).1
  · intro a ha
    filter_upwards [eventually_near t₀ ha] with n hn
    obtain ⟨b', t', ht', hn', hratio⟩ := hn
    have hm : m n ≤ 32 * (12 ^ b' * 2 ^ t') :=
      Nat.find_min' (hex n) ⟨hn', b', t', ht', rfl⟩
    rw [← heq]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)) hratio

end SignLift
