module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

/-! Counting encoded inputs by the cost of an integer vector and a Hamming correction. -/

@[expose] public section

namespace SignSparse
noncomputable section

variable {N : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℝ}

def cost (v : Fin N → ℤ) : ℕ := ∑ i, (v i).natAbs

def hamming (x y : Fin N → D) : ℕ := ∑ i, if x i = y i then 0 else 1

/-- The nonnegative and strictly negative integers give two geometric series. -/
theorem hasSum_int (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun z : ℤ => r ^ z.natAbs) ((1 + r) / (1 - r)) := by
  have h := hasSum_geometric_of_lt_one hr hr'
  have hh := h.int_rec (h.mul_left r)
  have he : (fun z : ℤ => r ^ z.natAbs) =
      fun z => Int.rec (fun n => r ^ n) (fun n => r * r ^ n) z := by
    funext z
    cases z with
    | ofNat n => rfl
    | negSucc n => exact pow_succ' r n
  rw [he, div_eq_mul_inv, add_mul, one_mul]
  exact hh

theorem word_weight (r : ℝ) (x : Fin N → D) :
    (∑ y : Fin N → D, r ^ hamming y x) =
      (1 + ((Fintype.card D : ℝ) - 1) * r) ^ N := by
  have hscalar (i : Fin N) :
      (∑ d : D, r ^ (if d = x i then 0 else 1 : ℕ)) =
        1 + ((Fintype.card D : ℝ) - 1) * r := by
    calc
      _ = ∑ d : D, (r + if d = x i then 1 - r else 0) := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d = x i <;> simp [hd]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.sum_ite_eq']
        ring
  simp only [hamming, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N => D)
    (fun i d => r ^ (if d = x i then 0 else 1 : ℕ))]
  simp only [hscalar, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem integer_weight (s : Finset ℤ) (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ v : Fin N → ↥s, r ^ cost (fun i => (v i : ℤ))) ≤
      ((1 + r) / (1 - r)) ^ N := by
  have h := hasSum_int hr hr'
  have hs : (∑ z : ↥s, r ^ (z : ℤ).natAbs) ≤ (1 + r) / (1 - r) := by
    rw [Finset.sum_coe_sort s (fun z => r ^ z.natAbs), ← h.tsum_eq]
    exact h.summable.sum_le_tsum s (fun i _ => pow_nonneg hr _)
  simp only [cost, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N => ↥s) (fun _ z => r ^ (z : ℤ).natAbs)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => pow_nonneg hr _)) hs N

variable {X : Type} [Fintype X]

/-- The Hamming center may be chosen separately for every integer vector.
Only the pair of encodings needs to be injective. -/
theorem encoding_weight (w : X → Fin N → ℤ) (y : X → Fin N → D)
    (center : (Fin N → ℤ) → Fin N → D)
    (hinj : Function.Injective (fun x => (w x, y x)))
    (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ x, r ^ (cost (w x) + hamming (y x) (center (w x)))) ≤
      (((1 + r) / (1 - r)) * (1 + ((Fintype.card D : ℝ) - 1) * r)) ^ N := by
  classical
  let s := Finset.univ.image (fun p : X × Fin N => w p.1 p.2)
  let e : X → ((Fin N → ↥s) × (Fin N → D)) :=
    fun x => (fun i => ⟨w x i, Finset.mem_image_of_mem
      (fun p : X × Fin N => w p.1 p.2) (Finset.mem_univ (x,i))⟩, y x)
  let decode : (Fin N → ↥s) → Fin N → ℤ := fun v i => v i
  have he : Function.Injective e := by
    intro x z hxz
    exact hinj (congrArg (fun p => (decode p.1, p.2)) hxz)
  let wt : ((Fin N → ↥s) × (Fin N → D)) → ℝ :=
    fun p => r ^ cost (decode p.1) * r ^ hamming p.2 (center (decode p.1))
  calc
    _ = ∑ p ∈ Finset.univ.image e, wt p := by
      rw [Finset.sum_image he.injOn]
      simp only [pow_add]
      rfl
    _ ≤ ∑ p, wt p := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
    _ = (∑ v : Fin N → ↥s, r ^ cost (decode v)) *
        (1 + ((Fintype.card D : ℝ) - 1) * r) ^ N := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      simp only [wt, ← Finset.mul_sum, word_weight]
    _ ≤ _ := by
      rw [mul_pow]
      have hnn : 0 ≤ (1 + ((Fintype.card D : ℝ) - 1) * r) ^ N := by
        apply pow_nonneg
        linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card D)) hr, hr']
      exact mul_le_mul_of_nonneg_right (integer_weight s hr hr') hnn

/-- Real bounds on the two costs give a cardinality estimate without rounding
the exponents. -/
theorem sparse_count (w : X → Fin N → ℤ) (y : X → Fin N → D)
    (center : (Fin N → ℤ) → Fin N → D)
    (hinj : Function.Injective (fun x => (w x, y x)))
    {L k : ℝ} (hw : ∀ x, (cost (w x) : ℝ) ≤ L)
    (hy : ∀ x, (hamming (y x) (center (w x)) : ℝ) ≤ k)
    (hr : 0 < r) (hr' : r < 1) :
    (Fintype.card X : ℝ) ≤ r ^ (-(L + k)) *
      (((1 + r) / (1 - r)) * (1 + ((Fintype.card D : ℝ) - 1) * r)) ^ N := by
  rw [Real.rpow_neg hr.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
  refine le_trans ?_ (encoding_weight w y center hinj hr.le hr')
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x _
  rw [← Real.rpow_natCast, Nat.cast_add]
  exact Real.rpow_le_rpow_of_exponent_ge hr hr'.le (add_le_add (hw x) (hy x))

/-- The per-coordinate form of the sparse count. -/
theorem sparse_count_rate (w : X → Fin N → ℤ) (y : X → Fin N → D)
    (center : (Fin N → ℤ) → Fin N → D)
    (hinj : Function.Injective (fun x => (w x, y x)))
    {a b : ℝ} (hw : ∀ x, (cost (w x) : ℝ) ≤ a * N)
    (hy : ∀ x, (hamming (y x) (center (w x)) : ℝ) ≤ b * N)
    (hr : 0 < r) (hr' : r < 1) :
    (Fintype.card X : ℝ) ≤
      (r ^ (-a - b) * ((1 + r) / (1 - r)) * (1 + ((Fintype.card D : ℝ) - 1) * r)) ^ N := by
  rw [mul_assoc, mul_pow, ← Real.rpow_mul_natCast hr.le,
    show (-a - b) * (N : ℝ) = -(a * N + b * N) by ring]
  exact sparse_count w y center hinj hw hy hr hr'

def energy (v : Fin N → ℝ) : ℝ := ∑ i, (v i)^2

def support (v : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => v i ≠ 0

theorem triangle_sq (u v t : Fin N → ℝ) :
    energy (u - v) ≤ 2 * energy (u - t) + 2 * energy (v - t) := by
  simp only [energy, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [sq_nonneg (u i + v i - 2 * t i)]

theorem sparse_l1 (S : Finset (Fin N)) (u : Fin N → ℝ)
    {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hs : (S.card : ℝ) ≤ ρ * N) (hu : energy u ≤ a ^ 2 * N) :
    (∑ i ∈ S, |u i|) ≤ a * Real.sqrt ρ * N := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |u i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  have hs' : (∑ i ∈ S, (u i)^2) ≤ a ^ 2 * N :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans hu
  refine h.trans ((mul_le_mul hs hs' (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)).trans ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hρ]
  exact le_of_eq (by ring)

theorem floor_error (v : Fin N → ℝ) :
    energy ((fun i => (⌊v i⌋ : ℝ)) - v) ≤ ((support v).card : ℝ) := by
  unfold energy
  rw [← Finset.sum_subset (Finset.subset_univ (support v))]
  · calc
      _ ≤ ∑ _i ∈ support v, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Pi.sub_apply]
        have h : |(⌊v i⌋ : ℝ) - v i| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [Int.floor_le (v i), Int.lt_floor_add_one (v i)]
        simpa only [one_pow] using sq_le_sq.mpr (by simpa using h :
          |(⌊v i⌋ : ℝ) - v i| ≤ |(1 : ℝ)|)
      _ = _ := by simp
  · intro i _ hi
    simp [support] at hi
    simp [hi]

theorem rounded_cost (u v : Fin N → ℝ) {ρ M : ℝ}
    (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hs : ((support v).card : ℝ) ≤ ρ * N)
    (hu : energy u ≤ M ^ 2 * N) (he : energy (u - v) ≤ ρ * N) (hρ' : ρ ≤ 1) :
    (cost (fun i => ⌊v i⌋) : ℝ) ≤ (M + 2) * Real.sqrt ρ * N := by
  let z := fun i => (⌊v i⌋ : ℝ)
  have hz : energy (z - u) ≤ 2 ^ 2 * N := by
    apply (triangle_sq z u v).trans
    have h1 : energy (z - v) ≤ ρ * N := (floor_error v).trans hs
    linarith only [he, h1, mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg (α := ℝ) N)]
  have hcast (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  simp only [cost, Nat.cast_sum, hcast]
  rw [← Finset.sum_subset (Finset.subset_univ (support v))]
  · calc
      _ ≤ ∑ i ∈ support v, (|u i| + |(z - u) i|) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Pi.sub_apply, add_sub_cancel, z] using abs_add_le (u i) (z i - u i)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        linarith only [sparse_l1 _ u hM hρ hs hu,
          sparse_l1 _ (z - u) (by norm_num : (0 : ℝ) ≤ 2) hρ hs hz]
  · intro i _ hi
    simp [support] at hi
    simp [hi]

omit [Fintype D] in
theorem hamming_le_energy (eval : D → ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hspace : ∀ d e, d ≠ e → Δ ≤ |eval d - eval e|) (x y : Fin N → D) :
    (hamming x y : ℝ) * Δ^2 ≤ energy ((eval ∘ x) - (eval ∘ y)) := by
  simp only [hamming, Nat.cast_sum, Finset.sum_mul, energy, Pi.sub_apply, Function.comp_apply]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x i = y i
  · simp [hi]
  · simp only [ite_eq_right hi, Nat.cast_one, one_mul]
    exact sq_le_sq.mpr (by simpa only [abs_of_pos hΔ] using hspace (x i) (y i) hi)

/-- An isometric image of a set of distinct words is close to sparse real vectors.
Rounding each witness to its floor preserves zeros, and a single representative
from each fiber is the Hamming center for that entire fiber. -/
theorem near_sparse [Nonempty D] (eval : D → ℝ) (x : X → Fin N → D)
    (hx : Function.Injective x) (u : X → Fin N → ℝ)
    {M Δ ρ : ℝ} (hM : 0 ≤ M) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hspace : ∀ d e, d ≠ e → Δ ≤ |eval d - eval e|)
    (hu : ∀ a, energy (u a) ≤ M^2 * N)
    (hiso : ∀ a b, energy ((eval ∘ x a) - (eval ∘ x b)) = energy (u a - u b))
    (hnear : ∀ a, ∃ v : Fin N → ℝ,
      ((support v).card : ℝ) ≤ ρ * N ∧ energy (u a - v) ≤ ρ * N)
    (hr : 0 < r) (hr' : r < 1) :
    (Fintype.card X : ℝ) ≤
      (r ^ (-((M + 2) * Real.sqrt ρ) - 16 * ρ / Δ^2) *
        ((1 + r) / (1 - r)) * (1 + ((Fintype.card D : ℝ) - 1) * r)) ^ N := by
  classical
  choose v hs he using hnear
  let w := fun a i => ⌊v a i⌋
  let z := fun a i => (w a i : ℝ)
  have hz (a) : energy (u a - z a) ≤ 4 * ρ * N := by
    apply (triangle_sq _ _ (v a)).trans
    have hb : energy (z a - v a) ≤ ρ * N := (floor_error (v a)).trans (hs a)
    linarith only [he a, hb]
  let center (q : Fin N → ℤ) := if h : ∃ a, w a = q then x h.choose
    else (fun _ => Classical.arbitrary D)
  refine sparse_count_rate w x center (fun _ _ eq => hx (congrArg Prod.snd eq))
    (fun a => rounded_cost (u a) (v a) hM hρ (hs a) (hu a) (he a) hρ') ?_ hr hr'
  intro a
  have h : ∃ b, w b = w a := ⟨a, rfl⟩
  have hcenter : center (w a) = x h.choose := by simp only [center, dite_eq_left h]
  have hzeq : z h.choose = z a := by
    funext i
    simp only [z, h.choose_spec]
  rw [hcenter, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hΔ)]
  apply (hamming_le_energy eval hΔ hspace _ _).trans
  rw [hiso]
  refine (triangle_sq (u a) (u h.choose) (z a)).trans ?_
  have hrep := hz h.choose
  rw [hzeq] at hrep
  linarith only [hz a, hrep]

open Matrix Filter Topology

theorem energy_mulVec {V : Matrix (Fin N) (Fin N) ℝ} (hV : Vᵀ * V = 1)
    (x : Fin N → ℝ) : energy (V *ᵥ x) = energy x := by
  have he (y : Fin N → ℝ) : energy y = y ⬝ᵥ y := by simp only [energy, sq, dotProduct]
  rw [he, he, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV, one_mulVec]

/-- Sparse vector count for discrete real alphabets and orthogonal transforms. -/
theorem orthogonal_count [Nonempty D] (eval : D → ℝ) (x : X → Fin N → D)
    (hx : Function.Injective x) (V : Matrix (Fin N) (Fin N) ℝ) (hV : Vᵀ * V = 1)
    {M Δ ρ : ℝ} (hM : 0 ≤ M) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hmax : ∀ d, |eval d| ≤ M)
    (hspace : ∀ d e, d ≠ e → Δ ≤ |eval d - eval e|)
    (hnear : ∀ a, ∃ v : Fin N → ℝ,
      ((support v).card : ℝ) ≤ ρ * N ∧ energy (V *ᵥ (eval ∘ x a) - v) ≤ ρ * N)
    (hr : 0 < r) (hr' : r < 1) :
    (Fintype.card X : ℝ) ≤
      (r ^ (-((M + 2) * Real.sqrt ρ) - 16 * ρ / Δ^2) *
        ((1 + r) / (1 - r)) * (1 + ((Fintype.card D : ℝ) - 1) * r)) ^ N := by
  refine near_sparse eval x hx (fun a => V *ᵥ (eval ∘ x a)) hM hΔ hρ hρ'
    hspace ?_ ?_ hnear hr hr'
  · intro a
    rw [energy_mulVec hV]
    calc
      _ ≤ ∑ _ : Fin N, M ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hmax _)
      _ = _ := by simp [mul_comm]
  · intro a b
    rw [← Matrix.mulVec_sub, energy_mulVec hV]

private theorem small_positive {f : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousAt f 0) (hb : f 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ f r < b := by
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 ∧ f r < b :=
    (eventually_lt_nhds zero_lt_one).and
      (hf.eventually_lt (continuousAt_const (y := b)) hb)
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

/-- First take the generating-function parameter small, then the squared radius.
Both choices are independent of the dimension and the orthogonal matrix. -/
theorem small_parameters (M Δ d : ℝ) (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ρ : ℝ, 0 < r ∧ r < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      r ^ (-((M + 2) * Real.sqrt ρ) - 16 * ρ / Δ^2) *
        ((1 + r) / (1 - r)) * (1 + (d - 1) * r) < Real.exp ε := by
  let f (t : ℝ) := ((1 + t) / (1 - t)) * (1 + (d - 1) * t)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have h0 : f 0 < Real.exp ε := by simpa [f] using Real.one_lt_exp_iff.mpr hε
  obtain ⟨r,hr,hr',hval⟩ := small_positive hf h0
  let g (t : ℝ) := Real.exp (Real.log r * (-((M + 2) * Real.sqrt t) -
    16 * t / Δ^2)) * f r
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := positivity)
  have hg0 : g 0 < Real.exp ε := by simpa [g] using hval
  obtain ⟨ρ,hρ,hρ',h⟩ := small_positive hg hg0
  refine ⟨r,ρ,hr,hr',hρ,hρ',?_⟩
  rw [Real.rpow_def_of_pos hr, mul_assoc]
  exact h

/-- The sparse count is bounded at any prescribed positive exponential rate.
The same squared radius works in all dimensions. -/
theorem sparse_exponential [Nonempty D] (eval : D → ℝ) {M Δ ε : ℝ}
    (hM : 0 ≤ M) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hmax : ∀ d, |eval d| ≤ M)
    (hspace : ∀ d e, d ≠ e → Δ ≤ |eval d - eval e|) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {N : ℕ} {X : Type} [Fintype X] (x : X → Fin N → D), Function.Injective x →
      ∀ (V : Matrix (Fin N) (Fin N) ℝ), Vᵀ * V = 1 →
      (∀ a, ∃ v : Fin N → ℝ,
        ((support v).card : ℝ) ≤ ρ * N ∧ energy (V *ᵥ (eval ∘ x a) - v) ≤ ρ * N) →
      (Fintype.card X : ℝ) ≤ Real.exp (ε * N) := by
  obtain ⟨r,ρ,hr,hr',hρ,hρ',h⟩ := small_parameters M Δ (Fintype.card D) hΔ hε
  refine ⟨ρ,hρ,hρ',?_⟩
  intro N X _ x hx V hV hnear
  refine (orthogonal_count eval x hx V hV hM hΔ hρ.le hρ'.le hmax hspace
    hnear hr hr').trans ?_
  rw [mul_comm ε, Real.exp_nat_mul]
  apply pow_le_pow_left₀ _ h.le N
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hd' := sub_nonneg.mpr hd
  have hr1 := sub_pos.mpr hr'
  positivity

end
end SignSparse
