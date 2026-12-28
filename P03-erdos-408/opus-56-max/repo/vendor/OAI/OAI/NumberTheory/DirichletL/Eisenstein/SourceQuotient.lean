module

public import OAI.NumberTheory.DirichletL.Eisenstein.SourceProjection

@[expose] public noncomputable section

namespace OAI

open AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal Set

namespace CubicEisenstein

open CubicKubota

open scoped MatrixGroups

abbrev SourceKernelQuotient := IntegralOrbitQuotient globalKubotaKernel

def sourceComplexMatrix : levelTwo→*SL(2,ℂ) :=
  integralComplexMatrix.comp levelTwo.subtype

section
variable (M : levelTwo)

lemma globalKubotaKernel_source_conjugate_mem (N : globalKubotaKernel) :
    (M:SL(2,ActualEisensteinCubic.O))* N *(M:SL(2,ActualEisensteinCubic.O))⁻¹∈globalKubotaKernel :=
  by
      obtain ⟨hk3,hkv⟩ := (globalKubotaKernel_mem N).mp N.property
      let n : levelThree := ⟨N,hk3⟩
      let n2 : levelTwo := ⟨N,levelThree_le_levelTwo hk3⟩
      let cn := levelThreeConjugate M n
      refine (globalKubotaKernel_mem _).mpr ⟨cn.property,?_⟩
      change complexCharacter cn=1
      rw [←levelTwoComplexCharacter_restrict cn, show ⟨cn,levelThree_le_levelTwo cn.property⟩=M*n2*M⁻¹ from Subtype.ext rfl,map_mul,map_mul, (levelTwoComplexCharacter_restrict n).trans hkv,mul_one,←map_mul,mul_inv_cancel,map_one]

def kernelSourceConjugate : globalKubotaKernel ≃* globalKubotaKernel where
  toFun N := ⟨(M:SL(2,ActualEisensteinCubic.O))*(N:SL(2,ActualEisensteinCubic.O))*(M:SL(2,ActualEisensteinCubic.O))⁻¹,globalKubotaKernel_source_conjugate_mem M N⟩
  invFun N := ⟨(M⁻¹:levelTwo)*(N:SL(2,ActualEisensteinCubic.O))*(M⁻¹:levelTwo)⁻¹,globalKubotaKernel_source_conjugate_mem M⁻¹ N⟩
  left_inv N := by apply Subtype.ext; simp [mul_assoc]
  right_inv N := by apply Subtype.ext; simp [mul_assoc]
  map_mul' N P := by simp

lemma source_action_respects_kernel (u v)
    (h : (integralOrbitRel globalKubotaKernel).r u v) :
    (integralOrbitRel globalKubotaKernel).r (sourceComplexMatrix M • u) (sourceComplexMatrix M • v) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨kernelSourceConjugate M N,?_⟩
  change integralComplexMatrix (M*N*(M:SL(2,ActualEisensteinCubic.O))⁻¹) •
    sourceComplexMatrix M • u =sourceComplexMatrix M • v
  rw [map_mul,map_mul,map_inv,mul_smul,mul_smul]
  change sourceComplexMatrix M • integralComplexMatrix N •
    (sourceComplexMatrix M)⁻¹ • sourceComplexMatrix M • u =_
  rw [inv_smul_smul,hN]

def kernelSourceAction : SourceKernelQuotient→SourceKernelQuotient :=
  Quotient.map' (fun w => sourceComplexMatrix M • w) (source_action_respects_kernel M)

lemma kernelSourceAction_mk (w) :
    kernelSourceAction M (integralOrbitProjection globalKubotaKernel w)=
      integralOrbitProjection globalKubotaKernel (sourceComplexMatrix M • w) := rfl

end

lemma kernelSourceAction_one (q) : kernelSourceAction 1 q=q := by
  induction q using Quotient.inductionOn with
  | _ w =>
    change integralOrbitProjection globalKubotaKernel (sourceComplexMatrix 1 • w)=integralOrbitProjection globalKubotaKernel w
    simp

variable (M : levelTwo)

lemma kernelSourceAction_mul (N) (q) :
    kernelSourceAction (M*N) q=kernelSourceAction M (kernelSourceAction N q) := by
  induction q using Quotient.inductionOn with
  | _ w =>
    change integralOrbitProjection globalKubotaKernel (sourceComplexMatrix (M*N) • w)=
      integralOrbitProjection globalKubotaKernel (sourceComplexMatrix M • sourceComplexMatrix N • w)
    rw [map_mul,mul_smul]

lemma kernelSourceAction_continuous : Continuous (kernelSourceAction M) :=
  (continuous_hyperbolic_action (sourceComplexMatrix M)).quotient_map' (source_action_respects_kernel M)

def kernelSourceHomeomorph : SourceKernelQuotient ≃ₜ SourceKernelQuotient where
  toFun := kernelSourceAction M
  invFun := kernelSourceAction M⁻¹
  left_inv q := by rw [←kernelSourceAction_mul,inv_mul_cancel,kernelSourceAction_one]
  right_inv q := by rw [←kernelSourceAction_mul,mul_inv_cancel,kernelSourceAction_one]
  continuous_toFun := kernelSourceAction_continuous M
  continuous_invFun := kernelSourceAction_continuous M⁻¹

lemma kernelSourceAction_measurePreserving :
    MeasurePreserving (kernelSourceAction M) (integralQuotientVolume globalKubotaKernel)
      (integralQuotientVolume globalKubotaKernel) := by
  refine ⟨(kernelSourceAction_continuous M).measurable,?_⟩
  let act : HyperbolicSpace→HyperbolicSpace := fun w => sourceComplexMatrix M • w
  change Measure.map (kernelSourceAction M)
    (Measure.map (integralOrbitProjection globalKubotaKernel)
      (hyperbolicVolume.restrict (hyperbolicFundamentalSet globalKubotaKernel)))=_
  rw [Measure.map_map (kernelSourceAction_continuous M).measurable
    (measurable_integralOrbitProjection _),show kernelSourceAction M ∘ integralOrbitProjection globalKubotaKernel= integralOrbitProjection globalKubotaKernel ∘ act by
        ext w
        rfl,
    ←Measure.map_map (measurable_integralOrbitProjection _) (continuous_hyperbolic_action _).measurable]
  rw [((measurePreserving_smul (sourceComplexMatrix M) hyperbolicVolume).restrict_image_emb
        (measurableEmbedding_const_smul (sourceComplexMatrix M)) (hyperbolicFundamentalSet globalKubotaKernel)).map_eq]
  exact integralQuotientVolume_independent globalKubotaKernel globalKubotaKernel_le_levelThree _
    (by
        apply (hyperbolicFundamentalSet_isFundamentalDomain globalKubotaKernel
          globalKubotaKernel_le_levelThree).image_of_equiv (MulAction.toPerm (sourceComplexMatrix M))
          (by
            exact (measurePreserving_smul (sourceComplexMatrix M)⁻¹ hyperbolicVolume).quasiMeasurePreserving)
          (kernelSourceConjugate M⁻¹).toEquiv
        intro N w
        change sourceComplexMatrix M • integralComplexMatrix
          (M⁻¹*N*M⁻¹⁻¹) • w =
            integralComplexMatrix N • sourceComplexMatrix M • w
        simp only [Subgroup.coe_inv,map_mul,map_inv]
        change sourceComplexMatrix M • ((sourceComplexMatrix M)⁻¹*integralComplexMatrix N*
          (sourceComplexMatrix M)⁻¹ ⁻¹) • w =_
        simp only [inv_inv,mul_smul,smul_inv_smul])

end CubicEisenstein

section

open scoped MatrixGroups

namespace CubicEisenstein

open CubicKubota

section
variable (M : levelTwo)

def kernelSourcePullback : KernelQuotientL2 →ₗᵢ[ℂ] KernelQuotientL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (kernelSourceAction M) (kernelSourceAction_measurePreserving M)

lemma kernelSourcePullback_ae_eq (F) :
    kernelSourcePullback M F=ᵐ[integralQuotientVolume globalKubotaKernel]
      fun q => F (kernelSourceAction M q) :=
  Lp.coeFn_compMeasurePreserving F (kernelSourceAction_measurePreserving M)

end

lemma kernelSourcePullback_one (F) : kernelSourcePullback 1 F=F := by
  apply Lp.ext
  filter_upwards [kernelSourcePullback_ae_eq 1 F] with q hq
  simpa only [kernelSourceAction_one] using hq

lemma kernelSourcePullback_comp (M N) (F) :
    kernelSourcePullback M (kernelSourcePullback N F)=kernelSourcePullback (N*M) F := by
  apply Lp.ext
  filter_upwards [kernelSourcePullback_ae_eq M _, (kernelSourceAction_measurePreserving M).quasiMeasurePreserving.ae_eq_comp
        (kernelSourcePullback_ae_eq N F),
    kernelSourcePullback_ae_eq _ F] with q hp hn hnm
  rw [hp,hnm]
  exact hn.trans (congrArg F (kernelSourceAction_mul N M q).symm)

def kernelSourceProjection : KernelQuotientL2 →L[ℂ] KernelQuotientL2 :=
  (24:ℂ)⁻¹ • ∑q : levelTwo ⧸ levelThreeInTwo,
    (kernelSourcePullback (rationalLift (sourceRationalSection q))).toContinuousLinearMap

variable (F : KernelQuotientL2)

lemma kernelSourceProjection_apply :
    kernelSourceProjection F=(24:ℂ)⁻¹ • ∑q : levelTwo ⧸ levelThreeInTwo,
      kernelSourcePullback (rationalLift (sourceRationalSection q)) F := by
  simp only [kernelSourceProjection,_root_.smul_apply,_root_.sum_apply,
    LinearIsometry.coe_toContinuousLinearMap]

lemma kernelSourceProjection_eq_twentyFour :
    kernelSourceProjection F=(24:ℂ)⁻¹ • ∑i : RationalBruhatIndex,
      kernelSourcePullback (rationalLift (rationalBruhatRep i)) F := by
  rw [kernelSourceProjection_apply]
  congr 1
  rw [←rationalCosetEquiv.sum_comp]
  simp only [sourceRationalSection,Equiv.symm_apply_apply]

end CubicEisenstein

namespace CubicKubota

def sourceLevelInclusion : levelThree→*levelTwo where
  toFun n := ⟨n,levelThree_le_levelTwo n.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma sourceLevelInclusion_character (n) :
    levelTwoComplexCharacter (sourceLevelInclusion n)=complexCharacter n :=
  levelTwoComplexCharacter_restrict n

end CubicKubota

end

namespace CubicEisenstein

open EisensteinSchwartzPoisson Module

def periodVector : (Fin 2 → ℝ) ≃L[ℝ] ℂ := periodBasis.equivFunL.symm

lemma periodVector_apply (x) :
    periodVector x = 3 * (x 0 + x 1 * omega3) := by
  change periodBasis.equivFun.symm x = _
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_two, periodBasis_zero, periodBasis_one]
  simp only [Complex.real_smul]
  ring

def periodTorus (z : ℂ) : UnitAddTorus (Fin 2) :=
  fun i => (periodBasis.equivFunL z i)

lemma periodTorus_periodVector (x) :
    periodTorus (periodVector x) = fun i => (x i : UnitAddCircle) := by
  change (fun i => ((periodBasis.equivFunL (periodBasis.equivFunL.symm x)) i : UnitAddCircle)) = _
  rw [periodBasis.equivFunL.apply_symm_apply]

def periodFrequencyEquiv  :=
  (finTwoArrowEquiv ℤ).trans dualFrequencyEquiv

section
variable (n : Fin 2 → ℤ)

lemma periodFrequencyEquiv_apply :
    periodFrequencyEquiv n = dualFrequencyEquiv (n 0, n 1) := rfl

lemma periodVector_character (x) :
    ShortDraftTrace.breveE (cuspFrequency (periodFrequencyEquiv n) * periodVector x) =
      Complex.exp (2 * Real.pi * Complex.I *
        (n 0 * x 0 + n 1 * x 1)) := by
  have hlam : eisLam ≠ 0 := eisLam_ne_zero
  rw [show cuspFrequency (periodFrequencyEquiv n) * periodVector x = eisEmbedding (dualFrequencyEquiv (n 0,n 1)) * (x 0 + x 1 * omega3) / eisLam by
      rw [cuspFrequency, periodVector_apply, periodFrequencyEquiv_apply]
      field_simp, ←paperE, paperE_eq_exp, dualFrequencyEquiv_coordinates]
  congr 1
  simp only [complexPoint, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, show omega3.re = -(1/2) by norm_num [omega3], omega3_im]
  push_cast
  field_simp
  ring

lemma periodTorus_mFourier (z) :
    UnitAddTorus.mFourier n (periodTorus z) =
      ShortDraftTrace.breveE (cuspFrequency (periodFrequencyEquiv n) * z) := by
  obtain ⟨x, rfl⟩ := periodVector.surjective z
  rw [periodTorus_periodVector, periodVector_character]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [←Complex.exp_add]
  congr 1
  ring

lemma periodFrequencyEquiv_neg :
    periodFrequencyEquiv (-n) = -periodFrequencyEquiv n := by
  apply eisEmbedding_injective
  change eisEmbedding (ActualEisensteinCoordinates.eval (-n 0 + -n 1) (-n 0)) =
    eisEmbedding (-ActualEisensteinCoordinates.eval (n 0 + n 1) (n 0))
  rw [map_neg, eisEmbedding_eval, eisEmbedding_eval]
  push_cast
  ring

end

lemma cuspFrequency_neg (h : ActualEisensteinCubic.O) : cuspFrequency (-h) = -cuspFrequency h := by
  simp only [cuspFrequency, map_neg, neg_div]

lemma periodVector_map_volume :
    Measure.map periodVector volume = ENNReal.ofReal (2/(9*Real.sqrt 3)) • volume := by
  rw [show periodVector = eisensteinLatticeMap 3 (by norm_num) ∘ Complex.measurableEquivPi.symm from funext (by
      intro x
      rw [periodVector_apply]
      simp [eisensteinLatticeMap, Complex.measurableEquivPi_symm_apply, mul_comm]), ←Measure.map_map (eisensteinLatticeMap 3 (by norm_num)).continuous.measurable
    Complex.measurableEquivPi.symm.measurable, Complex.volume_preserving_equiv_pi.symm.map_eq]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (eisensteinLatticeMap 3 (by norm_num)).toLinearEquiv.isUnit_det'.ne_zero
  change Measure.map (eisensteinLatticeMap 3 (by norm_num)) volume =
    ENNReal.ofReal (inverseJacobian (eisensteinLatticeMap 3 (by norm_num))) • volume at hmap
  rw [hmap, eisenstein_inverseJacobian]
  norm_num [mul_comm]

def periodCube : Set (Fin 2 → ℝ) := {x | ∀i, x i ∈ Set.Ico 0 1}

lemma periodVector_preimage_domain : periodVector ⁻¹' periodDomain = periodCube := by
  ext x
  change (∀i, periodBasis.repr (periodBasis.equivFun.symm x) i ∈ Set.Ico 0 1) ↔ _
  simp only [←Basis.equivFun_apply, periodBasis.equivFun.apply_symm_apply]
  rfl

lemma periodDomain_integral_coordinates (f : ℂ → ℂ) :
    (2/(9*Real.sqrt 3):ℝ) • ∫z in periodDomain, f z =
      ∫x in periodCube, f (periodVector x) := by
  have h := periodVector.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map
    f periodDomain («μ» := volume)
  change ∫z in periodDomain, f z ∂Measure.map periodVector volume =
    ∫x in periodVector ⁻¹' periodDomain, f _ at h
  rwa [periodVector_map_volume, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), periodVector_preimage_domain] at h

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

lemma periodCube_ae_Ioc : periodCube =ᵐ[volume]
    {x : Fin 2 → ℝ | ∀i, x i ∈ Set.Ioc 0 1} := by
  rw [volume_pi]
  simpa only [Set.pi, Set.mem_univ, forall_true_left, periodCube] using Measure.ae_eq_set_pi («μ» := fun _ : Fin 2 => (volume : Measure ℝ))
        (I := Set.univ) (s := fun _ => Set.Ico (0:ℝ) 1) (t := fun _ => Set.Ioc (0:ℝ) 1)
        (fun _ _ => Ico_ae_eq_Ioc)

lemma periodTorus_integral (f : UnitAddTorus (Fin 2) → ℂ) :
    ∫t, f t = (2/(9*Real.sqrt 3):ℝ) • ∫z in periodDomain, f (periodTorus z) := by
  rw [periodDomain_integral_coordinates, UnitAddTorus.integral_preimage f (fun _ => 0)]
  simp only [zero_add, periodTorus_periodVector]
  exact setIntegral_congr_set periodCube_ae_Ioc.symm

lemma periodTorus_fourierCoeff (f) (n) :
    UnitAddTorus.mFourierCoeff f n = (2/(9*Real.sqrt 3)) •
      ∫z in periodDomain, f (periodTorus z) *
        ShortDraftTrace.breveE (-cuspFrequency (periodFrequencyEquiv n)*z) := by
  rw [UnitAddTorus.mFourierCoeff, periodTorus_integral]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    dsimp only
    rw [periodTorus_mFourier, periodFrequencyEquiv_neg, cuspFrequency_neg]
    ring)

lemma periodTorus_L2_ext (F G : Lp ℂ 2 volume)
    (h : ∀h : ActualEisensteinCubic.O,
      ∫z in periodDomain, F (periodTorus z)*ShortDraftTrace.breveE (-cuspFrequency h*z) =
      ∫z in periodDomain, G (periodTorus z)*ShortDraftTrace.breveE (-cuspFrequency h*z)) : F=G := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  ext n
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr,
    periodTorus_fourierCoeff, periodTorus_fourierCoeff, h]
