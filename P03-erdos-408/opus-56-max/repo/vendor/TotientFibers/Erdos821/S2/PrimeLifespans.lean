module

public import Erdos821.S2.LifespanAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Abel

/-! The active-prime part of the exact lifespan expansion. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

/-- Independent-residue expectation for one prime and prescribed active visits. -/
def onePrimeExpectation (p n) [NeZero p] (eta : Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n))  :=
  (p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i : Fin n,
    if i ∈ active then if r + h i = 0 then 1 else 0
    else 1 - eta i * if r + h i = 0 then 1 else 0
