module

public import Erdos821.P4Bridge.Properties
public import Erdos821.P4Bridge.FiniteComparison

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Bridge

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

lemma sum_labels {R } [AddCommMonoid R] (ν : Pattern P J ell m)
    (block) (H : P.BigLabels (J + ell) → R) :
    ∑ a, H a = ∑ s : SharedRows ν, ∑ x : SideTuple ν block false,
      ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell, H (labelJoin ν block s x y t) := by
  calc
    _ = ∑ z, H ((labelSplit ν block).symm z) := by
      apply Fintype.sum_equiv (labelSplit ν block)
      grind
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

def conditionalF
    (f : P.BigLabels (J + ell) → ℂ) (s) (y)  :=
  ∑ x : SideTuple ν block false, ∑ t : P.BigLabels ell,
    (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
      P.idealMass t : ℝ) * f (labelJoin ν block s x y t)

def conditionalG
    (g : P.BigLabels (J + ell) → ℂ) (s) (x)  :=
  ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell,
    (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
      P.idealMass t : ℝ) * g (labelJoin ν block s x y t)
