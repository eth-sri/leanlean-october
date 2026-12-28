module

public import Erdos821.P3Edge.BoundedMem
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (z : Multiset α)

def multFact  :=
  ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ)

omit [Fintype α] in
lemma multFact_pos : 0 < multFact z := by
  unfold multFact
  positivity
