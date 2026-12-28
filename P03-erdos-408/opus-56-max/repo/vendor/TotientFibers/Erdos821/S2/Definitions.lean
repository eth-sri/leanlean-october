module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm

/-! Finite data for §2 of Weighted dilation graphs. No placeholder proofs. -/

@[expose] public noncomputable section

open Filter

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

/-- §1 logarithmic scales. -/
def L (x)  := Real.log x

variable {a : ℕ}

section
variable (π : Finset (Finset (Fin a)))

/-- Birth collections are disjoint nonsingleton blocks of potential addresses. -/
def BirthCollection  :=
  (∀ B ∈ π, 2 ≤ B.card) ∧ (π : Set (Finset (Fin a))).Pairwise Disjoint

/-- Equality rank adds |B|-1 separately for each block. -/
def birthRank  := ∑ B ∈ π, (B.card - 1)

def birthMobius  :=
  ∏ B ∈ π, (-1) ^ (B.card - 1) * (Nat.factorial (B.card - 1) : ℤ)

end

def birthEvent (performed) (value : Fin a → ℕ)
    (π : Finset (Finset (Fin a)))  :=
  ∀ B ∈ π, B ⊆ performed ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j
