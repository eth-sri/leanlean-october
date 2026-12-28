module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeCompensation

def tupleOperation {α } [CommMonoid α] {K }
    (p : Fin K → α) (q : α → ℝ) (η : α → ℂ)
    (F : α → ℝ → ℝ → ℝ → ℂ) (X Y Z)  :=
  ∑ J ∈ (Finset.univ : Finset (Fin K)).powerset,
    (-1) ^ J.card * (q (∏ i ∈ J, p i) ^ (-(3 / 2 : ℝ)) : ℝ) *
      star (η (∏ i ∈ Finset.univ \ J, p i)) *
      F (∏ i ∈ Finset.univ \ J, p i)
        (X / q (∏ i ∈ J, p i)) (Y / q (∏ i ∈ J, p i))
        (Z * q (∏ i ∈ Finset.univ \ J, p i))
