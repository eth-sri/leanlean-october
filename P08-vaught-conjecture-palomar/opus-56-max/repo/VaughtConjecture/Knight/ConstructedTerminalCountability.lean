/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CapReceivingPositive
public import VaughtConjecture.Knight.GrowthRelativeInput
public import VaughtConjecture.Knight.GrowthFilteredRoot
public import VaughtConjecture.DirectedNat
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import VaughtConjecture.Knight.Value
public import VaughtConjecture.Knight.Terminal
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.SuccLimitBandArithmetic
public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Type
public import VaughtConjecture.Knight.Directedness
public import VaughtConjecture.Knight.FiniteOffset
public import VaughtConjecture.Knight.TopGradeDichotomy
public import VaughtConjecture.Knight.ReductModel
public import VaughtConjecture.Knight.BlockStages
public import VaughtConjecture.Knight.Rank
public import VaughtConjecture.Knight.ReceivingTemplate
public import VaughtConjecture.Knight.CappedDonorReceiving
public import VaughtConjecture.Knight.CappedDonorFace
public import VaughtConjecture.Knight.RowReadback
public import VaughtConjecture.Knight.FreeDiagonal
public import VaughtConjecture.Knight.MixedGradeInterpolation
public import VaughtConjecture.Knight.GrowthCarrierEvaluation
public import VaughtConjecture.Knight.ActualLabelling
public import VaughtConjecture.Knight.CofaceSupply
public import VaughtConjecture.Knight.CountedRecoding
public import VaughtConjecture.Knight.Semantics
public import VaughtConjecture.Knight.RowCorrectness
public import VaughtConjecture.Knight.BlockInterpolation
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.SlackCutPasting
public import VaughtConjecture.Knight.HollowGrowthComparison
public import VaughtConjecture.Knight.TopGradeTerminalCounting
public import VaughtConjecture.Knight.BlockSuccessor
public import VaughtConjecture.Knight.ProlongationNormalization

/-! # Constructed terminal countability, before the spectrum applications

Non-hollow growth prolongs; hollow growth models compare. Together with the
top-grade count of `TopGradeTerminalCounting` (rigid cores, eventual top grade,
hollow growth), these give countable terminal fibres. The count consumes the
coinitial top-grade tail directly; it does not pass through characteristic.
Neither cofinal high-stage existence nor an exact-cardinality conclusion is an
input. Both cardinality and expansion-domain thinness consume this producer.

The historical namespace and theorem names are retained. This separates the
producer from the cardinality application, not from all rank-related imports
inside the existing classification infrastructure.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.ConstructedSpectrumEndpoint
open TypeTower KnightRealization
universe w

/-- Every countable-rank terminal fibre has countably many isomorphism classes. -/
theorem countableTerminalFibres : CountableTerminalFibres :=
  TopGradeTerminalCounting.countableTerminalFibres_of_growth_results
    (fun ρ _ W hh hg => (prolongsToIn_isModelClass_iff_on ..).mpr (by
      have key {β } (he : β = (blockStage ρ).nextBlock) (hle : blockStage ρ ≤ β) :
          W.1.ProlongsToOnIn IsModelClass hle := by
        subst he
        exact ⟨_, W.2.1.stableLift hg hh, stableLift_reduct⟩
      grind [blockStage_succ_eq_nextBlock]))
    (by grind [HollowGrowth.nonempty_iso])
end VaughtConjecture.Knight.ConstructedSpectrumEndpoint
