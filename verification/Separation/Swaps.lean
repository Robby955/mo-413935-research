module

public import Separation.Trials
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Fin

/-! Simultaneous hits in independent uniform signed permutations. An involution on
the finite experiment replaces conditioning on histories. -/

@[expose] public section

namespace SignSwaps

noncomputable section

abbrev Stream (l : ℕ) := Equiv.Perm (Fin l) × (Fin l → Bool)
abbrev Outcome (m l : ℕ) := Fin m → Stream l
abbrev Test (m l : ℕ) := Fin m → Fin l → Bool → Bool
private abbrev Moves (m l : ℕ) := Fin m → Fin l × Bool

variable {m l : ℕ} {τ : ℝ}

/-- An outcome specifies a permutation of indices and a sign at each output position. -/
def uniform (_ω : Outcome m l) : ℝ := (Fintype.card (Outcome m l) : ℝ)⁻¹

theorem uniform_nonneg (ω : Outcome m l) : 0 ≤ uniform ω := by
  unfold uniform
  positivity

theorem uniform_sum (m l : ℕ) : (∑ ω : Outcome m l, uniform ω) = 1 := by
  have hp : 0 < (Fintype.card (Outcome m l) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [show (uniform : Outcome m l → ℝ) =
      (fun _ => (Fintype.card (Outcome m l) : ℝ)⁻¹) from rfl,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

/-- The prescribed signed input test succeeds in every stream at position t. -/
abbrev success (hit : Test m l) (t : Fin l) (ω : Outcome m l) : Prop :=
  ∀ j, hit j ((ω j).1 t) ((ω j).2 t) = true

/-- Number of successes among positions strictly before n. -/
def count (hit : Test m l) (n : ℕ) (ω : Outcome m l) : ℕ :=
  ∑ s ∈ Finset.range n, if hs : s < l then (if success hit ⟨s, hs⟩ ω then 1 else 0) else 0

theorem count_zero (hit : Test m l) (ω : Outcome m l) : count hit 0 ω = 0 := by
  simp [count]

theorem count_succ (hit : Test m l) (t : Fin l) (ω : Outcome m l) :
    count hit (t.val + 1) ω = count hit t.val ω + if success hit t ω then 1 else 0 := by
  unfold count
  rw [Finset.sum_range_succ, dite_eq_left t.isLt]

/-- Exchange t with the chosen position only when that position lies outside the
prefix, then toggle the sign at t according to the chosen bit. -/
private def move (t : Fin l) (a : Fin l × Bool) (x : Stream l) : Stream l :=
  ((Equiv.swap t (max t a.1)).trans x.1,
    fun u => if u = t then x.2 u ^^ a.2 else x.2 u)

private theorem move_twice (t : Fin l) (a : Fin l × Bool) (x : Stream l) :
    move t a (move t a x) = x := by
  apply Prod.ext
  · apply Equiv.Perm.ext
    intro u
    exact congrArg x.1 (Equiv.swap_apply_self t (max t a.1) u)
  · funext u
    by_cases hu : u = t <;> simp [move, hu]

private def permute (t : Fin l) (a : Moves m l) : Equiv.Perm (Outcome m l) :=
  Function.Involutive.toPerm (fun ω j => move t (a j) (ω j))
    (fun ω => funext fun j => move_twice t (a j) (ω j))

private theorem move_before (t u : Fin l) (hu : u < t) (a : Fin l × Bool) (x : Stream l) :
    (move t a x).1 u = x.1 u ∧ (move t a x).2 u = x.2 u := by
  have hu' := (lt_of_lt_of_le hu (le_max_left t a.1)).ne
  simp [move, Equiv.swap_apply_of_ne_of_ne hu.ne hu', hu.ne]

private theorem count_preserved (hit : Test m l) (t : Fin l) (a : Moves m l)
    (ω : Outcome m l) : count hit t.val (permute t a ω) = count hit t.val ω := by
  unfold count
  apply Finset.sum_congr rfl
  intro s hs
  have hst := Finset.mem_range.mp hs
  have hsl := hst.trans t.isLt
  rw [dite_eq_left hsl, dite_eq_left hsl]
  let u : Fin l := ⟨s, hsl⟩
  have he : success hit u (permute t a ω) ↔ success hit u ω := by
    apply forall_congr'
    intro j
    change hit j ((move t (a j) (ω j)).1 u) ((move t (a j) (ω j)).2 u) = true ↔ _
    obtain ⟨h1,h2⟩ := move_before t u hst (a j) (ω j)
    rw [h1, h2]
  exact if_congr he rfl rfl

/-- The number of hitting inputs in a single stream, counting both signs. -/
def hits (f : Fin l → Bool → Bool) : ℝ :=
  ∑ i : Fin l, ∑ b : Bool, if f i b then (1 : ℝ) else 0

private def indicator (f : Fin l → Bool → Bool) (t : Fin l) (x : Stream l)
    (a : Fin l × Bool) : ℝ := if f ((move t a x).1 t) ((move t a x).2 t) then 1 else 0

private theorem sum_signs (f : Fin l → Bool → Bool) (t : Fin l) (x : Stream l) (i : Fin l) :
    (∑ b : Bool, indicator f t x (i,b)) =
    ∑ b : Bool, if f (x.1 (max t i)) b then (1 : ℝ) else 0 := by
  simp only [indicator, move, Equiv.trans_apply, Equiv.swap_apply_left, ite_true, Fintype.sum_bool]
  cases h : x.2 t <;> simp [add_comm]

/-- Dropping the prefix can lose at most two signed hits per removed position. -/
private theorem move_hits (f : Fin l → Bool → Bool) (t : Fin l) (x : Stream l)
    (h : 2 * τ * l ≤ hits f) (ht : (t.val : ℝ) ≤ τ * l / 2) :
    τ * l ≤ ∑ a, indicator f t x a := by
  let q (i : Fin l) := ∑ b : Bool, if f (x.1 i) b then (1 : ℝ) else 0
  have hq0 (i : Fin l) : 0 ≤ q i := by
    apply Finset.sum_nonneg
    intro b _
    split <;> norm_num
  have hq2 (i : Fin l) : q i ≤ 2 := by
    unfold q
    rw [Fintype.sum_bool]
    split_ifs <;> norm_num
  have he : ∑ i, q i = hits f :=
    Equiv.sum_comp x.1 (fun i => ∑ b : Bool, if f i b then (1 : ℝ) else 0)
  have hb : ∑ i ∈ Finset.Iio t, q i ≤ 2 * (t.val : ℝ) := by
    have h' := Finset.sum_le_sum (s := Finset.Iio t) (fun i _ => hq2 i)
    rwa [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio, mul_comm] at h'
  have hs : ∑ i ∈ (Finset.Iio t)ᶜ, q i ≤ ∑ i, q (max t i) := by
    calc
      _ = ∑ i ∈ (Finset.Iio t)ᶜ, q (max t i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hti : t ≤ i := le_of_not_gt fun hlt =>
          (Finset.mem_compl.mp hi) (Finset.mem_Iio.mpr hlt)
        rw [max_eq_right hti]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => hq0 _)
  rw [Fintype.sum_prod_type]
  simp only [sum_signs]
  change τ * l ≤ ∑ i, q (max t i)
  rw [← Finset.sum_add_sum_compl (Finset.Iio t)] at he
  linarith only [hs, hb, he, h, ht]

private theorem favorable (hit : Test m l) (t : Fin l) (ω : Outcome m l)
    (hτ : 0 ≤ τ) (h : ∀ j, 2 * τ * l ≤ hits (hit j)) (ht : (t.val : ℝ) ≤ τ * l / 2) :
    (τ / 2) ^ m * (Fintype.card (Moves m l) : ℝ) ≤
      ∑ a : Moves m l, if success hit t (permute t a ω) then (1 : ℝ) else 0 := by
  let score (j : Fin m) := indicator (hit j) t (ω j)
  have he (a : Moves m l) :
      (∏ j, score j (a j)) = if success hit t (permute t a ω) then (1 : ℝ) else 0 := by
    simp only [score, indicator, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
      Finset.prod_const_one]
    rfl
  calc
    _ = (τ * l) ^ m := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_pow]
      congr 1
      ring
    _ = ∏ _j : Fin m, τ * l := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j, ∑ a, score j a :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun j _ => move_hits (hit j) t (ω j) (h j) ht)
    _ = _ := by rw [Fintype.prod_sum]; exact Finset.sum_congr rfl (fun a _ => he a)

/-- Double counting on a level set of X. No conditional independence is assumed. -/
private theorem step_of_perms {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (X Y : Ω → ℕ)
    (f : Ω → Prop) [DecidablePred f] (e : A → Equiv.Perm Ω)
    (hy : ∀ i, Y i = X i + if f i then 1 else 0)
    (hx : ∀ a i, X (e a i) = X i) (he : ∀ a i, w (e a i) = w i)
    (p : ℝ) (h : ∀ i, p * (Fintype.card A : ℝ) ≤ ∑ a, if f (e a i) then (1 : ℝ) else 0) :
    SignTrials.Step w p X Y := by
  constructor
  · intro i
    rw [hy]
    split <;> simp
  intro b
  have hb (a : A) :
      (∑ i with X i = b, (if f (e a i) then (1 : ℝ) else 0) * w i) =
      ∑ i with X i = b ∧ Y i = X i + 1, w i := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (e a)
      (fun i => if X i = b ∧ Y i = X i + 1 then w i else 0)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f (e a i) <;> simp [hy, hx, he, hi]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card A : ℝ))
  calc
    _ = ∑ i with X i = b, (p * (Fintype.card A : ℝ)) * w i := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card A : ℝ)]
    _ ≤ ∑ i with X i = b, (∑ a, if f (e a i) then (1 : ℝ) else 0) * w i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (hw i))
    _ = ∑ a, ∑ i with X i = b, (if f (e a i) then (1 : ℝ) else 0) * w i := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A uniform signed permutation in each stream gives a valid trial transition.
The hit counts include both choices of sign for each input index. -/
theorem step (hit : Test m l) (hτ : 0 ≤ τ)
    (h : ∀ j, 2 * τ * l ≤ hits (hit j)) (t : ℕ) (htl : t < l) (ht : (t : ℝ) ≤ τ * l / 2) :
    SignTrials.Step uniform ((τ / 2) ^ m) (count hit t) (count hit (t + 1)) := by
  let u : Fin l := ⟨t, htl⟩
  let _ : Nonempty (Moves m l) := ⟨fun _ => (u, false)⟩
  exact step_of_perms uniform uniform_nonneg _ _ (success hit u) (permute u)
    (count_succ hit u) (count_preserved hit u) (fun _ _ => rfl) _
    (fun ω => favorable hit u ω hτ h ht)

theorem count_full (hit : Test m l) (ω : Outcome m l) :
    count hit l ω = (Finset.univ.filter fun i => success hit i ω).card := by
  have he := Finset.sum_fin_eq_sum_range (fun i => if success hit i ω then (1 : ℕ) else 0)
  simpa only [Finset.sum_boole, Nat.cast_id, count] using he.symm

theorem count_mono (hit : Test m l) (ω : Outcome m l) {a b : ℕ} (hab : a ≤ b) :
    count hit a ω ≤ count hit b ω :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private theorem steps (hit : Test m l) (hτ : 0 ≤ τ)
    (h : ∀ j, 2 * τ * l ≤ hits (hit j)) {r : ℕ} (hr : r ≤ l) (hs : (r : ℝ) ≤ τ * l / 2) :
    ∀ t < r, SignTrials.Step uniform ((τ / 2) ^ m) (count hit t) (count hit (t + 1)) :=
  fun t ht => step hit hτ h t (ht.trans_le hr) ((Nat.cast_le.mpr ht.le).trans hs)

/-- An exponential lower-tail estimate for occurrences in the first r positions. -/
theorem lower_tail (hit : Test m l) (hτ : 0 ≤ τ) (h1 : τ ≤ 1)
    (h : ∀ j, 2 * τ * l ≤ hits (hit j)) {r : ℕ} (hr : r ≤ l) (hs : (r : ℝ) ≤ τ * l / 2) :
    (∑ ω with (count hit r ω : ℝ) ≤ (τ / 2) ^ m * r / 4, uniform ω) ≤
      Real.exp (-((τ / 2) ^ m * r / 4)) := by
  have hp : (τ / 2) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  exact SignTrials.lower_tail uniform (count hit) _ r uniform_nonneg (uniform_sum m l) hp
    (count_zero hit) (steps hit hτ h hr hs)

variable {J : Type} [Fintype J]

/-- One choice of signed permutations works for every test in the family. -/
theorem exists_good (hit : J → Test m l) (hτ : 0 ≤ τ) (h1 : τ ≤ 1)
    (h : ∀ c j, 2 * τ * l ≤ hits (hit c j)) {r : ℕ} (hr : r ≤ l) (hs : (r : ℝ) ≤ τ * l / 2)
    (hsize : (Fintype.card J : ℝ) * Real.exp (-((τ / 2) ^ m * r / 4)) < 1) :
    ∃ ω : Outcome m l, ∀ c, (τ / 2) ^ m * r / 4 < (count (hit c) r ω : ℝ) := by
  have hp : (τ / 2) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  obtain ⟨ω, _, hω⟩ := SignTrials.exists_good uniform (fun c => count (hit c))
    _ r uniform_nonneg (uniform_sum m l) hp (fun c => count_zero (hit c))
    (fun c => steps (hit c) hτ (h c) hr hs) hsize
  exact ⟨ω, hω⟩

/-- For a family of at most exp(m ε l) tests, the constants of the discrete
finite-alphabet argument give simultaneous hits in the full streams. -/
theorem exists_good_exp (hit : J → Test m l) (hτ : 0 < τ) (h1 : τ ≤ 1)
    (h : ∀ c j, 2 * τ * l ≤ hits (hit c j)) (hl : 6 ≤ τ * l)
    {ε : ℝ} (hε : (m : ℝ) * ε < (τ / 2) ^ m * τ / 24)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp ((m : ℝ) * ε * l)) :
    ∃ ω : Outcome m l, ∀ c, (τ / 2) ^ m * τ * l / 12 <
      ((Finset.univ.filter fun i => success (hit c) i ω).card : ℝ) := by
  let r := ⌊τ * l / 2⌋₊
  have hln : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hll : τ * l ≤ l := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hln
  have hlp : (0 : ℝ) < l := by linarith only [hl, hll]
  have hr : (r : ℝ) ≤ τ * l / 2 := Nat.floor_le (by positivity)
  have hrl : r ≤ l := Nat.cast_le.mp (by linarith only [hr, hll, hln] : (r : ℝ) ≤ l)
  have hrf : τ * l / 2 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr3 : τ * l / 3 ≤ (r : ℝ) := by linarith only [hl, hrf]
  have hκ : 0 < (τ / 2) ^ m := by positivity
  have hh : (τ / 2) ^ m * τ * l / 12 ≤ (τ / 2) ^ m * r / 4 := by
    linarith only [mul_le_mul_of_nonneg_left hr3 hκ.le]
  have hs : (Fintype.card J : ℝ) * Real.exp (-((τ / 2) ^ m * r / 4)) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith only [mul_lt_mul_of_pos_right hε hlp, hh, mul_pos (mul_pos hκ hτ) hlp]
  obtain ⟨ω, hω⟩ := exists_good hit hτ.le h1 h hrl hr hs
  refine ⟨ω, fun c => ?_⟩
  rw [← count_full]
  exact (hh.trans_lt (hω c)).trans_le (Nat.cast_le.mpr (count_mono (hit c) ω hrl))

end
end SignSwaps
