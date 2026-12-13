module

public import PaperStatements
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ThreeSumApsp

theorem card_leftVar : Fintype.card LeftVar = 7 := by decide
theorem card_rightVar : Fintype.card RightVar = 7 := by decide
theorem card_term : Fintype.card Term = 10 := by decide

theorem Term.contributes_iff (lam : Term) (z : OutVar) :
    lam.Contributes z ↔ z.IsInner ∨ lam = z.privateTerm := by
  decide +revert

end ThreeSumApsp
