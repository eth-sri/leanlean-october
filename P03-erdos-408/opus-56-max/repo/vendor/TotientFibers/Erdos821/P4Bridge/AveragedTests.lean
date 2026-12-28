module

public import Erdos821.P4Bridge.ConditionalTests

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Bridge

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

lemma bigAverage_congr_outside (M) (S)
    (f) (a b)
    (hab : ∀ g i, i ∉ S g → a g i = b g i) :
    bigCoordinateAverage P M S f a = bigCoordinateAverage P M S f b := by
  unfold bigCoordinateAverage
  grind

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool) (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) (t : P.BigLabels ell) (g : P.BigGroup)

@[simp] lemma labelJoin_slot (i : Fin J) :
    labelJoin ν block s a b t g (ν.slot i) =
      rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.castAdd ell i) = _
  simp

@[simp] lemma labelJoin_tail (i : Fin ell) :
    labelJoin ν block s a b t g (Fin.natAdd J i) = t g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.natAdd J i) = _
  simp
