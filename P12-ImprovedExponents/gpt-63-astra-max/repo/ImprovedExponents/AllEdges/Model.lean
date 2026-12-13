module

public import ImprovedExponents.AllEdges.Task
public import ThreeSumApsp.Lang.PolyBounded
public import ThreeSumApsp.Lang.Lib.NextPair
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.Common
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.GeomSum
public import ThreeSumApsp.Lang.Lib.Copy
public import ThreeSumApsp.Lang.Lib.Sieve
public import ThreeSumApsp.Lang.Lib.Sqrt
public import Mathlib.Data.List.MinMax
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import ThreeSumApsp.Programs.LightModel

@[expose] public section

/-! # One model for both versions of Exact Triangle

The same program, time and memory bounds work for both tasks. Only the final linear
pass over the output table differs. -/

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp

/-- Upstream's `lightModel`, with "Exact Triangle" read as **both** tasks. -/
noncomputable def lightModelAE : DetTimeModel :=
  { lightModel with exactTriangle T := SolvedIn aeTask T ∧ SolvedIn etTask T }

end ImprovedExponents.AllEdges
