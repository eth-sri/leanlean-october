module

public import MIPStarRE.LDT.MakingMeasurementsProjective.Orthonormalization
public import MIPStarRE.LDT.Preliminaries.Triangles.Core
public import MIPStarRE.LDT.Test.StrategyRole.Algebra
public import QPBT.Games.DistanceTheorems.TensorSupport
public import QPBT.Games.StrategyClasses
public import MIPStarRE.LDT.Preliminaries.SwitchSandwichPrep.Core
public import MIPStarRE.LDT.Basic.ParametersBase

/-! # Definitions for sandwiched measurements

This module defines the palindromic operator products and the conditional
collision predicate used by the sandwich and pasting lemmas.

## References

Blueprint `lem:ld-sandwich` and `lem:pasting`; paper
`references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:465-525`.
-/

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum
open DistanceCalculus

/-! ### Tensor placements of measurements

The operator families compared in `lem:pasting` are placed on one factor of a
bipartite space. The two constructions below present such a placed family as a
measurement, so that the consistency calculus applies to it verbatim. -/

/-- An alias of `DistanceCalculus.leftPlacedMeasurement`, whose effects are the
left tensor placements of the effects of `M`. Formalization support for `lem:pasting`, blueprint
`ch12_qpbt_games.tex:960-990`. -/
noncomputable def Measurement.leftPlacement {α ιA ιB : Type*} [Fintype α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (M : Measurement α ιA) : Measurement α (ιA × ιB) :=
  DistanceCalculus.leftPlacedMeasurement M

/-- An alias of `DistanceCalculus.rightPlacedMeasurement`, whose effects are the
right tensor placements of the effects of `M`. Formalization support for `lem:pasting`, blueprint
`ch12_qpbt_games.tex:960-990`. -/
noncomputable def Measurement.rightPlacement {α ιA ιB : Type*} [Fintype α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (M : Measurement α ιB) : Measurement α (ιA × ιB) :=
  DistanceCalculus.rightPlacedMeasurement M

/-- The left placement of a projective measurement is projective.
Formalization support for `lem:pasting`, blueprint
`ch12_qpbt_games.tex:960-990`. -/
theorem Measurement.isProjective_leftPlacement {α ιA ιB : Type*} [Fintype α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (M : Measurement α ιA) (hM : MIPStarRE.QPBT.Measurement.IsProjective M) :
    MIPStarRE.QPBT.Measurement.IsProjective (Measurement.leftPlacement (ιB := ιB) M) := by
  intro a
  constructor
  · show heteroKron (M.effect a) 1 * heteroKron (M.effect a) 1 =
      heteroKron (M.effect a) 1
    rw [heteroKron_mul, (hM a).isIdempotentElem.eq, mul_one]
  · show (heteroKron (M.effect a) (1 : Op ιB))ᴴ = heteroKron (M.effect a) 1
    unfold heteroKron Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, measurement_effect_hermitian,
      Matrix.conjTranspose_one]

/-- The right placement of a projective measurement is projective. This is the
right-factor mirror of the preceding lemma and the second of the four
properties of the placement collected in the formalization-support node
`lem:pasting-tensor-placement`, blueprint `ch12_qpbt_games.tex:1063-1071`. -/
theorem Measurement.isProjective_rightPlacement {α ιA ιB : Type*} [Fintype α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (M : Measurement α ιB) (hM : MIPStarRE.QPBT.Measurement.IsProjective M) :
    MIPStarRE.QPBT.Measurement.IsProjective (Measurement.rightPlacement (ιA := ιA) M) := by
  intro a
  constructor
  · show heteroKron (1 : Op ιA) (M.effect a) * heteroKron 1 (M.effect a) =
      heteroKron 1 (M.effect a)
    rw [heteroKron_mul, (hM a).isIdempotentElem.eq, mul_one]
  · show (heteroKron (1 : Op ιA) (M.effect a))ᴴ = heteroKron 1 (M.effect a)
    unfold heteroKron Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, measurement_effect_hermitian,
      Matrix.conjTranspose_one]

end MIPStarRE.QPBT
