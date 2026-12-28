module

public import OAI.NumberTheory.DirichletL.Moments.FirstReferenceBlock
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalActiveDictionary
public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalLocalWeightSum

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstReferenceSource

open ActualEisensteinCubic HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic CenteredMomentFirstPhysicalSource CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentFirstNonexceptionalWeightSum CenteredMomentFirstNonexceptionalLocalWeightSum CenteredMomentFirstPhysicalActiveDictionary CenteredMomentFirstSourceReduction CenteredMomentFirstInactiveRadicalMass CenteredMomentFirstDiscardedEnergy CenteredMomentSecondRetainedAggregate CenteredMomentActiveSource CenteredMomentSourceMass CenteredMomentCanonicalFirst CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization CenteredMomentLogDyadic CenteredMomentRankinRadical

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

abbrev SourceBlocks (s:Input ι)(R seed)(K Z ξ)(p)
    (E):=
  Blocks (effectiveScale p.val.1 p.val.2 E K) (localRadius s R seed K Z ξ p E)
    (sourceRadius s/p.val.1.absNorm) (sourceRadius s/p.val.2.absNorm)

def originalBlock (s:Input ι)(R seed:Ideal O)(W:𝓢(ℝ,ℂ))(K Z ξ:ℝ)
    (p:Labels s R seed)(E:Finset (CommonIndex p.val.1 p.val.2))
    (n:SourceBlocks s R seed K Z ξ p E):ℂ:=
  block s.η (CenteredMomentSecondHeightFamily.fixedBadMask*idealGenerator R) 1 s.t
    (finiteColumns (Fintype.piFinset s.pools)) (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
    p.val.1 p.val.2
    (commonLabels_supported (activeSource (finiteColumns (Fintype.piFinset s.pools))
      (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)) _ _ p.property).1
    (commonLabels_supported (activeSource (finiteColumns (Fintype.piFinset s.pools))
      (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)) _ _ p.property).2 E
    (retainedRows (localRadius s R seed K Z ξ p E) 1) W (fun _=>logAnnulus)
    K (dyadicScale (n 0)) (dyadicScale (n 1)) (dyadicScale (n 2)) (dyadicScale (n 3))

variable (s : Input ι) (R seed : Ideal O)

section
variable (p : Labels s R seed) (E : Finset (CommonIndex p.val.1 p.val.2))

def radicalWeight :=
  CenteredMomentFirstInactiveRadicalMass.inactiveWeight p.val.1 p.val.2 E 0/
    (commonRadical p.val.1 p.val.2).absNorm

omit [DecidableEq ι] in
lemma radicalWeight_nonneg:0≤radicalWeight s R seed p E:=
  div_nonneg (inactiveWeight_nonneg _ _ _ _) (Nat.cast_nonneg _)

end

lemma physicalMass_eq_sum(W)(K Z ξ):
    physicalMass s R seed (CenteredMomentSecondHeightFamily.fixedBadMask*idealGenerator R) 1 W K Z ξ=
      ∑p:Labels s R seed,∑E∈inactiveSubsets p.val.1 p.val.2,
        ∑n:SourceBlocks s R seed K Z ξ p E,‖originalBlock s R seed W K Z ξ p E n‖ :=by
  rw [physicalMass_full_source]
  rfl
