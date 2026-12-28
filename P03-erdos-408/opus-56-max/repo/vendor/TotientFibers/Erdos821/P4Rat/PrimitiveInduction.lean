module

public import Erdos821.Blueprint.Analytic

@[expose] public section

open scoped Classical

namespace Erdos821.P4Rat

open Blueprint.Analytic

/-- Every character mod r is represented by its primitive inducing character
in the packet of conductors at most Q, at all integers coprime to r. -/
def PrimitiveInductionTask  :=
  ∀ (Q r : ℕ), 1 ≤ r → r ≤ Q → ∀ ψ : DirichletCharacter ℂ r,
    ∃ χ ∈ primitiveCharacters Q, ∀ n : ℕ, Nat.Coprime n r →
      charValue χ n = ψ n

lemma ind_apply_cast_nat_helper {m n } (h : m = n) (χ : DirichletCharacter ℂ n)
    (k : ℕ) : (h ▸ χ) (k : ZMod m) = χ (k : ZMod n) := by
  cases h
  rfl
