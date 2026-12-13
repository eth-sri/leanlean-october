module

public import OAI.NumberTheory.DirichletL.Eisenstein.CompactProfiles

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CubicEisenstein
open scoped MatrixGroups Pointwise

lemma complex_norm_mul_add_sq (a b c d : ℂ) :
    ‖a*c+b*d‖^2≤(‖a‖^2+‖b‖^2)*(‖c‖^2+‖d‖^2) := by
  have hs := pow_le_pow_left₀ (norm_nonneg <| a*c+b*d) (by simpa only [norm_mul] using norm_add_le (a*c) <| b*d) 2
  nlinarith only [hs,sq_nonneg (‖a‖*‖d‖-‖b‖*‖c‖)]

lemma matrixFrobenius_nonneg (g : SL(2,ℂ)) : 0≤matrixFrobenius g := by
  unfold matrixFrobenius rowEnergy
  positivity

lemma matrixFrobenius_mul_le (g h : SL(2,ℂ)) :
    matrixFrobenius (g*h)≤matrixFrobenius g*matrixFrobenius h := by
  have hb (i j : Fin 2) := complex_norm_mul_add_sq (g i 0) (g i 1) (h 0 j) <| h 1 j
  simp only [matrixFrobenius,rowEnergy,complexMatrixRow,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply,Fin.sum_univ_two]
  nlinarith only [hb 0 0,hb 0 1,hb 1 0,hb 1 1]

lemma matrixFrobenius_inv (g : SL(2,ℂ)) : matrixFrobenius g⁻¹=matrixFrobenius g := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [matrixFrobenius,rowEnergy,complexMatrixRow]
  simp <;> ring

lemma hyperbolicFrobenius_nonneg (w : HyperbolicSpace) : 0≤hyperbolicFrobenius w := by
  induction w using Quotient.inductionOn with
  | _ g => exact matrixFrobenius_nonneg g

lemma matrixFrobenius_le_displacement (g : SL(2,ℂ)) (w : HyperbolicSpace) :
    matrixFrobenius g≤hyperbolicFrobenius (g • w)*hyperbolicFrobenius w := by
  induction w using Quotient.inductionOn with
  | _ h =>
    change matrixFrobenius g≤matrixFrobenius (g*h)*matrixFrobenius h
    simpa only [mul_inv_cancel_right,matrixFrobenius_inv] using (matrixFrobenius_mul_le (g*h) h⁻¹)

instance integralSubgroupContinuousAction (H : Subgroup (SL(2,Eis))) :
    ContinuousConstSMul H HyperbolicSpace :=
  ⟨fun M => continuous_hyperbolic_action <| integralComplexMatrix (M:SL(2,Eis))⟩

instance integralSubgroupProperlyDiscontinuous (H : Subgroup (SL(2,Eis))) :
    ProperlyDiscontinuousSMul H HyperbolicSpace where
  finite_disjoint_inter_image := by
    intro source target hsource htarget
    obtain ⟨C,hC⟩ := hsource.exists_bound_of_continuousOn hyperbolicFrobenius_continuous.continuousOn
    obtain ⟨D,hD⟩ := htarget.exists_bound_of_continuousOn hyperbolicFrobenius_continuous.continuousOn
    have hfin : Set.Finite {M : H | matrixFrobenius (integralComplexMatrix (M:SL(2,Eis)))≤
        max D 0*max C 0} := by
      have hf := Set.Finite.preimage (f := fun M : H => (M:SL(2,Eis))) Subtype.val_injective.injOn
        <| integral_frobenius_sublevel_finite 1 <| max D 0*max C 0
      simpa only [mul_one,Set.preimage_ofPred_eq] using hf
    apply hfin.subset
    rintro M ⟨u,⟨w,hw,rfl⟩,hu⟩
    have hb := matrixFrobenius_le_displacement (integralComplexMatrix (M:SL(2,Eis))) w
    apply hb.trans
    apply mul_le_mul
    · exact le_abs_self _ |>.trans (hD _ hu) |>.trans <| le_max_left _ _
    · exact le_abs_self _ |>.trans (hC _ hw) |>.trans <| le_max_left _ _
    · exact hyperbolicFrobenius_nonneg _
    · exact le_max_right _ _

end CubicEisenstein
open scoped MatrixGroups Pointwise

namespace CubicEisenstein

section

instance upperCoordinatesLocallyCompact : LocallyCompactSpace UpperCoordinates :=
  (isOpen_lt continuous_const continuous_snd : IsOpen {p : ℂ×ℝ | 0<p.2}).locallyCompactSpace

instance hyperbolicLocallyCompact : LocallyCompactSpace HyperbolicSpace :=
  upperCoordinatesHomeomorph.symm.isOpenEmbedding.locallyCompactSpace

instance hyperbolicSecondCountable : SecondCountableTopology HyperbolicSpace :=
  upperCoordinatesHomeomorph.symm.secondCountableTopology

instance upperCoordinatesPolish : PolishSpace UpperCoordinates :=
  (isOpen_lt continuous_const continuous_snd : IsOpen {p : ℂ×ℝ | 0<p.2}).polishSpace

instance hyperbolicPolish : PolishSpace HyperbolicSpace :=
  upperCoordinatesHomeomorph.symm.isClosedEmbedding.polishSpace

lemma integralOrbitRel_eq (H : Subgroup (SL(2,Eis))) :
    integralOrbitRel H=MulAction.orbitRel H HyperbolicSpace := by
  ext u v
  change (∃M:H,M • u=v) ↔ ∃M:H,M • v=u
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M⁻¹,by rw [←hM,inv_smul_smul]⟩
  · rintro ⟨M,hM⟩
    exact ⟨M⁻¹,by rw [←hM,inv_smul_smul]⟩

instance integralOrbitQuotientT2 (H : Subgroup (SL(2,Eis))) : T2Space <| IntegralOrbitQuotient H := by
  change T2Space <| Quotient <| integralOrbitRel H
  rw [integralOrbitRel_eq]
  infer_instance

section
variable (H : Subgroup (SL(2,Eis)))

lemma integralSubgroupFree (hH : H≤CubicKubota.levelThree) :
    IsCancelSMul H HyperbolicSpace :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr <| subgroup_action_free H hH

lemma integralOrbitProjection_eq_iff (u v : HyperbolicSpace) :
    integralOrbitProjection H u=integralOrbitProjection H v ↔ u∈MulAction.orbit H v := by
  constructor
  · intro he
    obtain ⟨M,hM⟩ := Quotient.exact he.symm
    exact ⟨M,hM⟩
  · rintro ⟨M,hM⟩
    apply Eq.symm
    apply Quotient.sound
    exact ⟨M,hM⟩

variable (hH : H≤CubicKubota.levelThree)
include hH

theorem integralOrbitProjection_quotientCovering : IsQuotientCoveringMap (integralOrbitProjection H) H := by
  let := integralSubgroupFree H hH
  exact isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_properlyDiscontinuousSMul <| integralOrbitProjection_eq_iff H _ _

lemma integralOrbitProjection_covering :
    IsCoveringMap <| integralOrbitProjection H :=
  integralOrbitProjection_quotientCovering H hH |>.isCoveringMap

lemma integralOrbitProjection_openQuotient :
    IsOpenQuotientMap <| integralOrbitProjection H :=
  ⟨Quotient.mk_surjective,continuous_integralOrbitProjection H,
    integralOrbitProjection_covering H hH |>.isOpenMap⟩

end

instance kernelQuotientLocallyCompact : LocallyCompactSpace <| IntegralOrbitQuotient globalKubotaKernel :=
  integralOrbitProjection_openQuotient globalKubotaKernel globalKubotaKernel_le_levelThree |>.locallyCompactSpace

instance kernelQuotientSecondCountable : SecondCountableTopology <| IntegralOrbitQuotient globalKubotaKernel :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    <| integralOrbitProjection_openQuotient globalKubotaKernel globalKubotaKernel_le_levelThree

instance kernelQuotientBorel : BorelSpace <| IntegralOrbitQuotient globalKubotaKernel :=
  Quotient.borelSpace

lemma kernelQuotient_localHomeomorph : IsLocalHomeomorph <| integralOrbitProjection globalKubotaKernel :=
  integralOrbitProjection_covering globalKubotaKernel globalKubotaKernel_le_levelThree |>.isLocalHomeomorph

end
open scoped ENNReal

lemma integralOrbitProjection_preimage_image (H : Subgroup (SL(2,ActualEisensteinCubic.O)))
    (S : Set HyperbolicSpace) :
    integralOrbitProjection H ⁻¹' (integralOrbitProjection H '' S)=⋃M:H,M • S := by
  ext w
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨M,hM⟩ := integralOrbitProjection_eq_iff H w u |>.mp he.symm
    exact Set.mem_iUnion.mpr ⟨M,⟨u,hu,hM⟩⟩
  · intro hw
    obtain ⟨M,u,hu,rfl⟩ := Set.mem_iUnion.mp hw
    exact ⟨u,hu,integralOrbitProjection_eq H M u |>.symm⟩

lemma kernelProjection_translates_disjoint (S : Set HyperbolicSpace)
    (hS : Set.InjOn (integralOrbitProjection globalKubotaKernel) S) :
    Pairwise fun M N : globalKubotaKernel => Disjoint (M • S) <| N • S := by
  let :=
    integralSubgroupFree globalKubotaKernel globalKubotaKernel_le_levelThree
  intro M N hMN
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,hw,rfl⟩ ⟨u,hu,he⟩
  have hwu := hS hw hu <| Eq.trans (integralOrbitProjection_eq _ M w).symm <| Eq.trans (congrArg _ he.symm) <| integralOrbitProjection_eq _ N u
  subst u
  exact hMN <| IsCancelSMul.right_cancel M N w he.symm

theorem kernelProjection_measure_image (S : Set HyperbolicSpace) (hS : MeasurableSet S)
    (hinj : Set.InjOn (integralOrbitProjection globalKubotaKernel) S) :
    integralQuotientVolume globalKubotaKernel (integralOrbitProjection globalKubotaKernel '' S)=
      hyperbolicVolume S := by
  have himg := hS.image_of_continuousOn_injOn
    (continuous_integralOrbitProjection globalKubotaKernel).continuousOn hinj
  rw [integralQuotientVolume,Measure.map_apply (measurable_integralOrbitProjection _) himg,
    Measure.restrict_apply <| measurable_integralOrbitProjection _ himg,
    integralOrbitProjection_preimage_image,Set.iUnion_inter,
    measure_iUnion]
  · exact globalKubotaKernel_isFundamentalDomain.measure_eq_tsum S |>.symm
  · intro M N hMN
    exact kernelProjection_translates_disjoint S hinj hMN |>.mono Set.inter_subset_left Set.inter_subset_left
  · intro M
    exact hS.const_smul M |>.inter <| hyperbolicFundamentalSet_measurable _

theorem kernelProjection_measurePreserving_on (U : Set HyperbolicSpace) (hU : MeasurableSet U)
    (hinj : Set.InjOn (integralOrbitProjection globalKubotaKernel) U) :
    MeasurePreserving (integralOrbitProjection globalKubotaKernel)
      (hyperbolicVolume.restrict U)
      <| integralQuotientVolume globalKubotaKernel |>.restrict (integralOrbitProjection globalKubotaKernel '' U) := by
  refine ⟨measurable_integralOrbitProjection _,?_⟩
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (measurable_integralOrbitProjection _) hB,
    Measure.restrict_apply <| measurable_integralOrbitProjection _ hB,Measure.restrict_apply hB]
  have hset : B∩(integralOrbitProjection globalKubotaKernel '' U)=
      integralOrbitProjection globalKubotaKernel '' (integralOrbitProjection globalKubotaKernel ⁻¹' B∩U) := by
    ext q
    constructor
    · grind
    · grind
  rw [hset,kernelProjection_measure_image _ (measurable_integralOrbitProjection _ hB |>.inter hU)
    <| hinj.mono Set.inter_subset_right]

theorem kernelL2_continuous_compact_approx (f : KernelQuotientL2) (ε : ℝ≥0∞) (hε : ε≠0) :
    ∃g : IntegralOrbitQuotient globalKubotaKernel → ℂ,
      HasCompactSupport g ∧ eLpNorm ((f : _ → ℂ)-g) 2 (integralQuotientVolume globalKubotaKernel)≤ε ∧
      Continuous g ∧ MemLp g 2 (integralQuotientVolume globalKubotaKernel) := Lp.memLp f |>.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε

end CubicEisenstein

end OAI

namespace OAI.InitialMeanSquare
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

abbrev O := ActualEisensteinCubic.O

end OAI.InitialMeanSquare
