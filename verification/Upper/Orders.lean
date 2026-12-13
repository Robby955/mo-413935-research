module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace SignRestriction

def Signing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ (∀ i, A i i = 0) ∧ ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1

noncomputable def score {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then A i j * x i * x j else 0

end SignRestriction
