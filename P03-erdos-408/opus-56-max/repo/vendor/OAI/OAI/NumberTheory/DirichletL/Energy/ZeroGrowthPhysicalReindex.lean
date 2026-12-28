module

public import OAI.NumberTheory.DirichletL.Energy.ZeroBalancedAdmission
public import OAI.NumberTheory.DirichletL.Energy.SourceInputReindexGates

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyZeroGrowthPhysicalReindex

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentSourceInputReindex CenteredMomentOriginalCommonHarmonic CenteredMomentFirstSourceReduction CenteredMomentFirstRetainedNorm CenteredMomentAmplificationChildInput CenteredMomentEnergyState CenteredMomentFiniteProfileExceptional

variable {α β:Type*}[Fintype α][Fintype β]

local instance : DecidableEq (β⊕Fin 2):=Classical.decEq _

lemma physical_mass_map (e:α≃β)(s)(R seed)(m A)
    (Ψ)(K Z ξ):
    physicalMass (reindex e s) R seed m A Ψ K Z ξ=physicalMass s R seed m A Ψ K Z ξ :=by
  have hc:coefficient (reindex e s) R seed=coefficient s R seed:=by
    simpa only [CenteredMomentFirstAmplificationChoice.OriginalData.beta,
      CenteredMomentFirstAmplificationChoice.OriginalData.profile,original,coefficient]
      using show (original (reindex e s) R seed).beta=(original s R seed).beta by
          funext I
          unfold OAI.SevenEighths.CenteredMomentFirstAmplificationChoice.OriginalData.beta OAI.SevenEighths.CenteredMomentSourceMass.finiteColumnCoefficient
          change ∑v∈(Fintype.piFinset (reindex e s).pools).filter (fun v=>OAI.SevenEighths.CenteredMomentAddedZeroUniform.finiteTupleProduct v=I),
            (original (reindex e s) R seed).profile v =_
          rw [←pools_map,Finset.filter_image, Finset.sum_image (fun v _ w _ h => (tupleMap e).injective h)]
          simp only [tupleMap_product,profile_map]
          rfl
  have hs (T:Finset (Ideal O))(C D:Ideal O)
      (hC:CanonicalQuadraticSieve.Supported C)(hD:CanonicalQuadraticSieve.Supported D)
      (t X:ℝ):
      sectorMass (reindex e s) R seed m A t T C D hC hD Ψ K X Z ξ=
      sectorMass s R seed m A t T C D hC hD Ψ K X Z ξ:=by
    unfold sectorMass
    rw [show CenteredMomentOriginalCommonHarmonic.sourceRadius (reindex e s)= CenteredMomentOriginalCommonHarmonic.sourceRadius s by simp only [CenteredMomentOriginalCommonHarmonic.sourceRadius,reindex,e.symm.prod_comp]]
    simp only [hc, show (reindex e s).η=s.η from rfl]
  let sumAt (T:Finset (Ideal O))(t X:ℝ):ℝ:=
    ∑p:CenteredMomentFirstSectors.commonLabels
        (CenteredMomentSourceRow.supportedColumns T) (CenteredMomentSourceRow.supportedColumns T),
      sectorMass s R seed m A t T p.val.1 p.val.2
        (CenteredMomentFirstSectorTransform.commonLabels_supported T p).1
        (CenteredMomentFirstSectorTransform.commonLabels_supported T p).2 Ψ K X Z ξ
  rw [show physicalMass (reindex e s) R seed m A Ψ K Z ξ= sumAt _ s.t _ by
      unfold physicalMass
      dsimp only
      exact Finset.sum_congr rfl (fun p _=>hs _ _ _ _ _ _ _), hc,show CenteredMomentSourceMass.finiteColumns (Fintype.piFinset (reindex e s).pools)= CenteredMomentSourceMass.finiteColumns (Fintype.piFinset s.pools) by
      rw [←pools_map e s,CenteredMomentSourceMass.finiteColumns,Finset.image_image]
      congr 1
      funext v
      exact tupleMap_product e v,show CenteredMomentExceptionalAmplitudePair.volume (reindex e s).toData= CenteredMomentExceptionalAmplitudePair.volume s.toData from volume_map e s]
  rfl

def emptyEquiv (α)[Fintype α]:Fin 0≃(∅:Finset α):=Equiv.equivOfIsEmpty _ _

variable {Z Bmask bΦ a b:ℝ}(s:NaturalState Z Bmask bΦ)(p:Profiles a b)(ha:0<a)

variable (t X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)

def emptyBalanced (α)[Fintype α] :=
  reindex (emptyEquiv α)
    (CenteredMomentEnergyZeroReferencePhysical.balancedInput s p ha t X₁ X₂ hX₁ hX₂)

lemma empty_balanced_volume : volume (emptyBalanced s p ha t X₁ X₂ hX₁ hX₂ α)=X₁*X₂:=by
  rw [emptyBalanced,volume_map,CenteredMomentEnergyZeroReferencePhysical.balanced_volume]
