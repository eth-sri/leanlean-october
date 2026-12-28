/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SlackCutPasting
public import VaughtConjecture.Knight.WitnessAlgebra

/-! # Mixed-grade interpolation: orbit blocks, not just source order

A grade-two witness can interpolate one grade-one-visible value followed by an arbitrary
finite monotone list of grade-two-visible values. The source template is fixed in advance:
`ω + 1` for the low probe and `ω * (i + 2) + 2` for the high probes. The witness is one orbit
strip and a finite maximum of limit steps. Bottom, top, and repeated high values are allowed.

This does not assemble a controller family or establish bountifulness. In particular, separate
source blocks cannot be used indiscriminately: equal capped targets that are not visible at
the controller grade must come from the same source block. The latter is a necessary law for
every actual maximal-grade controller locality, not just the interpolation template.
-/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd

/-- Finite pointwise suprema preserve witnesses with a common suppressor, provided the empty
supremum has a witness too. This is a construction tool, not composition of transformations. -/
theorem Witness.finset_sup {ι g} {f : ι → ExtOrd → ExtOrd}
    (hbot : Witness g fun _ => ⊥) (s : Finset ι) (hf : ∀ i ∈ s, Witness g (f i)) :
    Witness g fun a => s.sup fun i => f i a := by
  classical
  induction s using Finset.induction_on with
  | empty
  | insert =>
    simp_all [max]

namespace MixedGradeInterpolation

/-- The constant-bottom shifter is a witness at every grade. -/
theorem zero_witness (K) : Witness (gTop K) fun _ => ⊥ where
  anti := (witness_id K).anti
  vis := (witness_id K).vis
  bot := rfl
  mono := monotone_const
  clause5 := by simp

/-! ## A non-vacuous mixed-grade tie regression -/

end MixedGradeInterpolation
end VaughtConjecture.Knight
