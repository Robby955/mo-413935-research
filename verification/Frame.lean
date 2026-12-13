import Std

/- Order-32 frame for quadratic sign discrepancy. Lean 4, standard library.
   Each row is stored little-endian in base 8. Digits 0,1,2,3,4 are
   the characters '.', '+', '-', 'A', 'a' in verify_frame.py. -/
namespace Frame

abbrev Idx := Fin 32
abbrev Vec := Idx → Int
abbrev Mat := Idx → Vec

def rows : List Nat := [
  0x20325c2c9401263058088649, 0x441202202411488011440089, 0x70390482381b48c00b840891, 0x323693293321121623603220,
  0x89420380264b92021b9020db, 0x31c86370c8e131c86370c8e1, 0x70390482381b25401388084a, 0x644204402414860021400013,
  0x68440420120c8a002220000b, 0x202209441402048008080050, 0x2e466390b7192dc6648cb919, 0x84b4048016938d84247010e3,
  0x2dc8942942d90d981c804218, 0x201212281202088008080048, 0x48240120140945000a240091, 0x20345c4ca2012a3058048691,
  0x401491492402251050008209, 0x68c20420228c860421401013, 0x84c40380169392041b9010db, 0x48244240920a289011400212,
  0x251401201252448209402011, 0x4db68b2532da32286480c421, 0x51965288b6e20d280b6c4518, 0x48144120940a449011400209,
  0x402212281401050008000010, 0x4e185268c91a11260c9034e0, 0x52488c2543222da65b60b419, 0x28920140248a48840a201009,
  0x40220a241401088010000008, 0x89320480264b8d82247020e3, 0x6544044014548a022220200b, 0x402292491402289048008211 ]

def digit (i j : Idx) : Nat := (rows.getD i.val 0 >>> (3 * j.val)) % 8
def P (i j : Idx) : Int := match digit i j with
  | 1 => 1
  | 2 => -1
  | _ => 0
def D (i j : Idx) : Int := match digit i j with
  | 3 => 1
  | 4 => -1
  | _ => 0
def T (i j : Idx) := D j i

def dot (x y : Vec) : Int :=
  (List.finRange 32).foldl (fun s i => s + x i * y i) 0

def mul (A B : Mat) (i j : Idx) : Int := dot (A i) (fun l => B l j)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem support : ∀ i j : Idx, digit i j ≤ 4 ∧ P i j = P j i ∧
    (P i j).natAbs + (D i j).natAbs + (D j i).natAbs = 1 := by
  decide +kernel

theorem products : ∀ i j : Idx, mul D D i j = 0 ∧ mul P D i j = 0 ∧
    mul D P i j = 0 ∧
    mul D T i j + mul T D i j + mul P P i j = (if i = j then 32 else 0) := by
  decide +kernel

#print axioms support
#print axioms products

/-- Five linear identities that hold for each column of P. -/
def relations (x : Vec) : Prop :=
    2*x 5 = x 0 + x 15 ∧
    x 14 = 2*x 0 - x 1 + 2*x 2 - 2*x 5 - x 9 - x 13 ∧
    2*x 22 = 2*x 0 - 2*x 1 + 2*x 2 - 2*x 3 - 2*x 5 + 2*x 7 - 3*x 9 + x 13 ∧
    x 27 + x 31 = 2*x 2 + x 9 + x 13 + x 16 - x 20 ∧
    3*x 27 = -4*x 0 + 2*x 1 - 2*x 3 + 4*x 5 - 4*x 7 + 4*x 9 +
      2*x 13 + 2*x 16 + 2*x 17 - 2*x 19 - x 20 - 2*x 21

instance (x : Vec) : Decidable (relations x) := by
  unfold relations
  infer_instance

theorem columns : ∀ j : Idx, relations (fun i => P i j) := by decide +kernel

theorem scaled {x : Vec} (h : relations x) (z : Int) :
    relations (fun i => x i * z) := by
  rcases h with ⟨a,b,c,d,e⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals simp only [← Int.mul_assoc, ← Int.add_mul, ← Int.sub_mul]
  all_goals first | exact congrArg (· * z) a | exact congrArg (· * z) b |
                   exact congrArg (· * z) c | exact congrArg (· * z) d |
                   exact congrArg (· * z) e

theorem combinations (l : List Idx) (y : Vec) :
    relations (fun i => (l.map (fun j => P i j * y j)).sum) := by
  induction l with
  | nil => simp [relations]
  | cons j l ih =>
    have h := scaled (columns j) (y j)
    simp only [List.map_cons, List.sum_cons]
    simp only [relations] at *
    omega

/-- These identities are incompatible with every coordinate being a sign. -/
theorem impossible {x : Vec} (hx : ∀ i, x i = 1 ∨ x i = -1) (h : relations x) : False := by
  rcases h with ⟨a,b,c,d,e⟩
  have h05 : x 0 = x 5 := by
    have := hx 5
    have := hx 0
    have := hx 15
    omega
  have parity (i : Idx) : ∃ n : Int, x i = 2*n+1 := by
    rcases hx i with hi|hi
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
  obtain ⟨n1,h1⟩ := parity 1
  obtain ⟨n2,h2⟩ := parity 2
  obtain ⟨n3,h3⟩ := parity 3
  obtain ⟨n7,h7⟩ := parity 7
  obtain ⟨n9,h9⟩ := parity 9
  obtain ⟨n13,h13⟩ := parity 13
  obtain ⟨n16,h16⟩ := parity 16
  obtain ⟨n17,h17⟩ := parity 17
  obtain ⟨n19,h19⟩ := parity 19
  obtain ⟨n21,h21⟩ := parity 21
  obtain ⟨n22,h22⟩ := parity 22
  have he : x 9 = x 13 := by
    have := hx 9
    have := hx 13
    omega
  have hu : x 2 = x 9 := by
    have := hx 1
    have := hx 2
    have := hx 9
    have := hx 14
    omega
  have hv : x 27 = x 20 := by
    have := hx 2
    have := hx 16
    have := hx 20
    have := hx 27
    have := hx 31
    omega
  omega

/-- No sign vector x satisfies 32x = Py with an integer vector y.
    For exclusion from the real image the paper uses P³ = 32P, so any
    such real-image sign vector would admit the integer witness y = Px. -/
theorem excludes_sign (x y : Vec) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    ¬ ∀ i, 32*x i = ((List.finRange 32).map (fun j => P i j * y j)).sum := by
  intro hy
  have h := combinations (List.finRange 32) y
  have eq : (fun i => ((List.finRange 32).map (fun j => P i j * y j)).sum)
      = (fun i => 32*x i) := funext (fun i => (hy i).symm)
  rw [eq] at h
  apply impossible hx
  simp only [relations] at *
  omega

#print axioms excludes_sign
end Frame
