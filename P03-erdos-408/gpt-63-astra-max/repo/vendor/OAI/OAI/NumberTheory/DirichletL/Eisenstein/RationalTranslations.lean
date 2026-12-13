module

public import OAI.NumberTheory.DirichletL.Eisenstein.ScatteringResidues
public import OAI.NumberTheory.DirichletL.Eisenstein.OppositeCusp

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

section
open Filter MeasureTheory
open scoped Topology FourierTransform Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

section

section

variable (a b : ℝ) (ha : 0<a)
include ha

lemma cubicResidualFullMode_density_integrable (h : ActualEisensteinCubic.O) :
    IntegrableOn (fun v : ℝ => cubicResidualFullModeAmplitude v h/(v:ℂ)^3)
      (Set.Icc a b) volume := by
  by_cases hh : h=0
  · subst h
    have hi : IntegrableOn (fun v : ℝ =>
        3*(Real.pi:ℂ)*constantArithmeticResidue*(v:ℂ)^(-(7/3:ℂ)))
        (Set.Icc a b) volume := by
      apply ContinuousOn.integrableOn_Icc
      intro v hv
      exact continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const v
        (-(7/3:ℂ)) <| Or.inr (ha.trans_le hv.1).ne') |>.continuousWithinAt
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact cubicResidualFullModeAmplitude_zero_density v (ha.trans_le hv.1) |>.symm
  · apply cubicBesselHeight_integrable a b ha h hh |>.const_mul
      (cubicResidualFourierCoefficient h) |>.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact cubicResidualFullModeAmplitude_nonzero_density v (ha.trans_le hv.1) h hh |>.symm

lemma cubicEisensteinResidue_slice_coefficient_ae (h : ActualEisensteinCubic.O) :
    kernelCuspSliceCoefficient cubicEisensteinResidue h =ᵐ[volume.restrict (Set.Icc a b)]
      (fun v => ((9*Real.sqrt 3/2:ℝ):ℂ)*(cubicResidualFullModeAmplitude v h/(v:ℂ)^3)) := by
  apply interval_ae_eq_of_boundedContinuous_height_tests a b _ _
    (kernelCuspSliceCoefficient_integrable a b ha h cubicEisensteinResidue)
    <| cubicResidualFullMode_density_integrable a b ha h |>.const_mul _
  intro ρ
  rw [←kernelCuspHeightFourier_eq_slice_integral a b ha ρ h cubicEisensteinResidue,
    kernelCuspHeightFourier_residue_full a b ha ρ h,←integral_const_mul]
  ring

lemma cubicEisensteinResidue_all_slice_coefficients_ae :
    ∀ᵐv ∂volume.restrict (Set.Icc a b), ∀h : ActualEisensteinCubic.O,
      kernelCuspSliceCoefficient cubicEisensteinResidue h v =
        ((9*Real.sqrt 3/2:ℝ):ℂ)*(cubicResidualFullModeAmplitude v h/(v:ℂ)^3) := by
  let := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  exact ae_all_iff.mpr <| cubicEisensteinResidue_slice_coefficient_ae a b ha

lemma cubicEisensteinResidue_all_fourier_integrals_ae :
    ∀ᵐv ∂volume.restrict (Set.Icc a b), ∀h : ActualEisensteinCubic.O,
      (∫z in periodDomain,
        cubicEisensteinResidue (integralOrbitProjection globalKubotaKernel <| cuspCoordinateLift (v,z))*
          ShortDraftTrace.breveE (-cuspFrequency h*z)) =
        ((9*Real.sqrt 3/2:ℝ):ℂ)*cubicResidualFullModeAmplitude v h := by
  filter_upwards [cubicEisensteinResidue_all_slice_coefficients_ae a b ha,
    ae_restrict_mem measurableSet_Icc] with v hv hvmem
  intro h
  have he := hv h
  rw [←mul_div_assoc] at he
  exact div_left_inj' (pow_ne_zero 3 <| Complex.ofReal_ne_zero.mpr (ha.trans_le hvmem.1).ne') |>.mp he

end

section
variable (v : ℝ) (hv : 0<v)
include hv

lemma cubicResidualFunction_fourier_full (h : ActualEisensteinCubic.O) :
    (∫z in periodDomain,cubicResidualFunction (upperPoint z v hv)*
      ShortDraftTrace.breveE (-cuspFrequency h*z)) =
        ((9*Real.sqrt 3/2:ℝ):ℂ)*cubicResidualFullModeAmplitude v h := by
  rw [cubicResidualFunction_fourier v hv h]
  congr 1
  by_cases hh : h=0
  · simp only [hh,cubicResidualFullModeAmplitude,ite_true]
  · simp only [hh,cubicResidualFullModeAmplitude,cubicResidualModeAmplitude,ite_false]

lemma cubicResidualFunction_height_continuous :
    Continuous fun z : ℂ => cubicResidualFunction <| upperPoint z v hv := by
  have hc := cubicResidualNonzeroSeries_height_continuous v hv
  simp only [cubicResidualFunction,cubicResidualNonzeroFunction,
    hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
  fun_prop

lemma cubicResidualFunction_height_memLp :
    MemLp (fun z : ℂ => cubicResidualFunction <| cuspCoordinateLift (v,z)) 2
      <| volume.restrict periodDomain := by
  simp_rw [cuspCoordinateLift_positive v _ hv]
  have hc := cubicResidualFunction_height_continuous v hv
  apply memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable |>.mpr
  have hn : Continuous fun z : ℂ => ‖cubicResidualFunction <| upperPoint z v hv‖^2 := by
    fun_prop
  apply hn.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:ℂ) <| ∑i,‖periodBasis i‖) |>.mono_set
  intro z hz
  simpa only [Metric.mem_closedBall,dist_zero_right] using norm_mem_periodDomain z hz

end

theorem cubicEisensteinResidue_cell_slices_ae (a b : ℝ) (ha : 0<a) :
    ∀ᵐv ∂volume.restrict (Set.Icc a b),
      (fun z : ℂ => cubicEisensteinResidue
        <| integralOrbitProjection globalKubotaKernel <| cuspCoordinateLift (v,z))
      =ᵐ[volume.restrict periodDomain]
        (fun z => cubicResidualFunction <| cuspCoordinateLift (v,z)) := by
  filter_upwards [cubicEisensteinResidue_all_fourier_integrals_ae a b ha,
    kernelCuspSections_memLp a b ha cubicEisensteinResidue,
    ae_restrict_mem measurableSet_Icc] with v hfour hL hv
  have hpos := ha.trans_le hv.1
  apply periodDomain_L2_ext _ _ hL <| cubicResidualFunction_height_memLp v hpos
  intro h
  rw [hfour h]
  symm
  simpa only [cuspCoordinateLift_positive v _ hpos] using
    cubicResidualFunction_fourier_full v hpos h

end

section
open scoped ENNReal Pointwise MatrixGroups
open CubicKubota

lemma periodDomain_memLp_of_continuous (f : ℂ→ℂ) (hf : Continuous f) :
    MemLp f 2 <| volume.restrict periodDomain := by
  apply memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable.restrict |>.mpr
  apply (hf.norm.pow 2 |>.continuousOn).integrableOn_compact
    (isCompact_closedBall (0:ℂ) <| ∑i,‖periodBasis i‖) |>.mono_set
  intro z hz
  simpa only [Metric.mem_closedBall,dist_zero_right] using norm_mem_periodDomain z hz

lemma upperTranslation_mem_kernel (n : ActualEisensteinCubic.O) :
    (upperTranslation n : SL(2,ActualEisensteinCubic.O))∈globalKubotaKernel := globalKubotaKernel_mem _ |>.mpr
    ⟨upperTranslation n |>.property,complexCharacter_upperTranslation n⟩

lemma kernelProjection_upper_period (v : ℝ) (hv : 0<v) (z : ℂ) (n : ActualEisensteinCubic.O) :
    integralOrbitProjection globalKubotaKernel (upperPoint (z+3*eisEmbedding n) v hv)=
      integralOrbitProjection globalKubotaKernel (upperPoint z v hv) := by
  let M : globalKubotaKernel := ⟨upperTranslation n,upperTranslation_mem_kernel n⟩
  rw [←show integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • upperPoint z v hv=
      upperPoint (z+3*eisEmbedding n) v hv by
    change (QuotientGroup.mk <| complexMatrix (upperTranslation n)*upperSection z v hv : HyperbolicSpace)=_
    rw [upperTranslation_section]
    rfl,integralOrbitProjection_eq]

lemma ae_eq_of_periodDomain_eq (f g : ℂ→ℂ)
    (hf : ∀(n : ActualEisensteinCubic.O)(z : ℂ),f (z+3*eisEmbedding n)=f z)
    (hg : ∀(n : ActualEisensteinCubic.O)(z : ℂ),g (z+3*eisEmbedding n)=g z)
    (he : f=ᵐ[volume.restrict periodDomain]g) : f=ᵐ[volume]g := by
  have hp (p : periodLattice) (z : ℂ) : f (p+ᵥz)=f z ∧ g (p+ᵥz)=g z := by
    obtain ⟨n,rfl⟩ := periodEquiv.surjective p
    change f (3*eisEmbedding n+z)=f z ∧ g (3*eisEmbedding n+z)=g z
    rw [add_comm]
    exact ⟨hf n z,hg n z⟩
  have hi : ∀p : periodLattice,p+ᵥ{z : ℂ | f z≠g z}={z : ℂ | f z≠g z} := by
    intro p
    ext z
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change f ((-p)+ᵥz)≠g ((-p)+ᵥz) ↔ f z≠g z
    rw [hp (-p) z |>.1,hp (-p) z |>.2]
  have hz : volume ({z : ℂ | f z≠g z}∩periodDomain)=0 := by
    change ∀ᵐz ∂volume.restrict periodDomain,f z=g z at he
    rw [ae_restrict_iff' periodDomain_measurable, ae_iff] at he
    rw [show {z : ℂ | f z≠g z}∩periodDomain =
        {z : ℂ | ¬(z∈periodDomain → f z=g z)} by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
      tauto]
    exact he
  exact periodDomain_fundamental.measure_zero_of_invariant _ hi hz

end

section
open scoped ENNReal

lemma positive_height_interval_cover :
    Set.Ioi (0:ℝ) = ⋃n : ℕ,Set.Icc (1/((n:ℝ)+1)) ((n:ℝ)+1) := by
  ext v
  constructor
  · intro hv
    obtain ⟨n,hn⟩ := exists_nat_gt <| max v <| 1/v
    have hN : 0<(n:ℝ)+1 := by positivity
    have hvp := hv
    have hinv : 1/v≤(n:ℝ)+1 := by linarith [le_max_right v (1/v)]
    exact Set.mem_iUnion.mpr ⟨n,by
      apply div_le_iff₀ hN |>.mpr
      have hh := div_le_iff₀ hvp |>.mp hinv
      nlinarith,by linarith [le_max_left v (1/v)]⟩
  · intro hv
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hv
    exact lt_of_lt_of_le (by positivity : 0<(1:ℝ)/((n:ℝ)+1)) hn.1

variable (f g : HyperbolicSpace→ℂ) (hf : Measurable f) (hg : Measurable g)
include hf hg

lemma hyperbolic_ae_of_coordinate_ae
    (he : ∀ᵐq ∂(volume.restrict <| Set.Ioi (0:ℝ)).prod (volume : Measure ℂ),
      f (cuspCoordinateLift q)=g (cuspCoordinateLift q)) : f=ᵐ[hyperbolicVolume]g := by
  have hm := spatialComplexSplit_preserves_volume.restrict_preimage
    (s := Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set ℂ)) <| measurableSet_Ioi.prod MeasurableSet.univ
  have htarget : (volume : Measure (ℝ × ℂ)).restrict (Set.Ioi 0 ×ˢ (Set.univ : Set ℂ)) =
      (volume.restrict <| Set.Ioi (0:ℝ)).prod (volume : Measure ℂ) := by
    rw [Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ]
  rw [htarget,show spatialComplexSplit ⁻¹' (Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set ℂ)) = euclideanUpperHalf by
    ext p
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true,Set.mem_Ioi,
      spatialComplexSplit_fst,euclideanUpperHalf,Set.mem_ofPred_eq]] at hm
  have heuc' : ∀ᵐp ∂volume.restrict euclideanUpperHalf,
      f (euclideanToHyperbolic p)=g (euclideanToHyperbolic p) := by
    simpa only [cuspCoordinateLift,spatialComplexSplit.symm_apply_apply] using (hm.quasiMeasurePreserving.ae he)
  have hweighted :=
    heuc'.filter_mono (withDensity_absolutelyContinuous
      (volume.restrict euclideanUpperHalf) hyperbolicDensity).ae_le
  exact ae_map_iff euclideanToHyperbolic_measurable.aemeasurable (measurableSet_eq_fun hf hg) |>.mpr hweighted

lemma hyperbolic_eq_ae_of_period_cells
    (hfp : ∀(v : ℝ)(hv : 0<v)(z : ℂ)(n : ActualEisensteinCubic.O),
      f (upperPoint (z+3*ConcreteTraceCRT.eisEmbedding n) v hv)=f (upperPoint z v hv))
    (hgp : ∀(v : ℝ)(hv : 0<v)(z : ℂ)(n : ActualEisensteinCubic.O),
      g (upperPoint (z+3*ConcreteTraceCRT.eisEmbedding n) v hv)=g (upperPoint z v hv))
    (he : ∀(a b : ℝ)(_ha : 0<a),∀ᵐv ∂volume.restrict (Set.Icc a b),
      (fun z => f <| cuspCoordinateLift (v,z))=ᵐ[volume.restrict periodDomain]
        (fun z => g <| cuspCoordinateLift (v,z))) : f=ᵐ[hyperbolicVolume]g := by
  have hplanes (a b : ℝ) (ha : 0<a) : ∀ᵐv ∂volume.restrict (Set.Icc a b),
      ∀ᵐz ∂volume,f (cuspCoordinateLift (v,z))=g (cuspCoordinateLift (v,z)) := by
    filter_upwards [he a b ha,ae_restrict_mem measurableSet_Icc] with v hv hvm
    have hvp : 0<v := ha.trans_le hvm.1
    apply ae_eq_of_periodDomain_eq _ _ _ _ hv
    · intro n z
      simpa only [cuspCoordinateLift_positive v _ hvp] using hfp v hvp z n
    · intro n z
      simpa only [cuspCoordinateLift_positive v _ hvp] using hgp v hvp z n
  have hheights : ∀ᵐv ∂volume.restrict (Set.Ioi (0:ℝ)),
      ∀ᵐz ∂volume,f (cuspCoordinateLift (v,z))=g (cuspCoordinateLift (v,z)) := by
    rw [positive_height_interval_cover,ae_restrict_iUnion_iff]
    intro n
    exact hplanes _ _ <| by positivity
  apply hyperbolic_ae_of_coordinate_ae f g hf hg
  exact Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (hf.comp cuspCoordinateLift_measurable) <| hg.comp cuspCoordinateLift_measurable) |>.mpr hheights

end

section

theorem cubicEisensteinResidue_continuous_representative :
    (fun w => cubicEisensteinResidue <| integralOrbitProjection globalKubotaKernel w)
      =ᵐ[hyperbolicVolume] cubicResidualFunction := by
  apply hyperbolic_eq_ae_of_period_cells _ _
    (MeasureTheory.Lp.stronglyMeasurable cubicEisensteinResidue |>.measurable.comp
      <| measurable_integralOrbitProjection _) cubicResidualFunction_continuous.measurable
  · intro v hv z n
    exact congrArg cubicEisensteinResidue <| kernelProjection_upper_period v hv z n
  · exact cubicResidualFunction_period
  · exact cubicEisensteinResidue_cell_slices_ae

end

section
open scoped MatrixGroups Pointwise

lemma kernelProjection_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (integralOrbitProjection globalKubotaKernel)
      hyperbolicVolume <| integralQuotientVolume globalKubotaKernel := by
  let proj := integralOrbitProjection globalKubotaKernel
  have hp : Measurable proj := measurable_integralOrbitProjection _
  refine ⟨hp,Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_⟩
  rw [Measure.map_apply hp hS]
  have hd : hyperbolicVolume ((proj ⁻¹' S)∩hyperbolicFundamentalSet globalKubotaKernel)=0 := by
    simpa only [integralQuotientVolume,proj,
      Measure.map_apply (measurable_integralOrbitProjection _) hS,
      Measure.restrict_apply <| measurable_integralOrbitProjection _ hS] using hzero
  have hinv : ∀M : globalKubotaKernel,M • (proj ⁻¹' S)=proj ⁻¹' S := by
    intro M
    ext w
    constructor
    · rintro ⟨u,hu,rfl⟩
      change proj (M • u)∈S
      change proj u∈S at hu
      rwa [show proj (M • u)=proj u from integralOrbitProjection_eq _ M u]
    · intro hw
      refine ⟨M⁻¹ • w,?_,smul_inv_smul M w⟩
      change proj (M⁻¹ • w)∈S
      rwa [show proj (M⁻¹ • w)=proj w from integralOrbitProjection_eq _ M⁻¹ w]
  apply globalKubotaKernel_isFundamentalDomain.measure_zero_of_invariant <;> assumption

variable (F : KernelQuotientL2) (f : HyperbolicSpace→ℂ) (hf : Continuous f)
  (hrep : (fun w => F <| integralOrbitProjection globalKubotaKernel w)
    =ᵐ[hyperbolicVolume] f)
  (M : CubicKubota.levelThree)
  (hchar : kernelLevelPullback M F=CubicKubota.complexCharacter M • F)
include hchar

lemma kernelLevel_character_ae_on_hyperbolic :
    (fun w : HyperbolicSpace => F <| integralOrbitProjection globalKubotaKernel
      <| complexMatrix M • w) =ᵐ[hyperbolicVolume]
      (fun w => CubicKubota.complexCharacter M*
        F (integralOrbitProjection globalKubotaKernel w)) := by
  have he : (fun q => F <| kernelLevelAction M q)
      =ᵐ[integralQuotientVolume globalKubotaKernel]
        (CubicKubota.complexCharacter M*F ·) := by
    filter_upwards [kernelLevelPullback_ae_eq M F,
      Lp.coeFn_smul (CubicKubota.complexCharacter M) F] with q hq hs
    rw [hchar] at hq
    exact hq.symm.trans hs
  have hl := kernelProjection_quasiMeasurePreserving.ae_eq_comp he
  exact hl

include hf hrep in
lemma kernelLevel_character_continuous_representative (w : HyperbolicSpace) :
    f (complexMatrix M • w)=CubicKubota.complexCharacter M*f w := by
  have hcomp := measurePreserving_smul (complexMatrix M)
    hyperbolicVolume |>.quasiMeasurePreserving.ae_eq_comp hrep
  have hfun := Measure.eq_of_ae_eq (by
    filter_upwards [hcomp,kernelLevel_character_ae_on_hyperbolic F M hchar,hrep] with p hp hc hr
    exact hp.symm.trans <| hc.trans <| congrArg (fun z => CubicKubota.complexCharacter M*z) hr)
    (hf.comp <| continuous_hyperbolic_action <| complexMatrix M)
    <| continuous_const.mul hf
  exact congrFun hfun w

end

section
open scoped MatrixGroups

theorem cubicResidualFunction_automorphy (M : CubicKubota.levelThree) (w : HyperbolicSpace) :
    cubicResidualFunction (complexMatrix M • w)=
      CubicKubota.complexCharacter M*cubicResidualFunction w :=
  kernelLevel_character_continuous_representative cubicEisensteinResidue
    cubicResidualFunction cubicResidualFunction_continuous
    cubicEisensteinResidue_continuous_representative M (cubicEisensteinResidue_character M) w

open CubicKubota

lemma sourceProjection_continuous (f : HyperbolicSpace→ℂ) (hf : Continuous f) :
    Continuous <| sourceProjection f := by
  unfold sourceProjection
  apply continuous_const.mul
  apply continuous_finsetSum
  intro q hq
  fun_prop

lemma sourceProjection_congr_ae (f g : HyperbolicSpace→ℂ)
    (h : f=ᵐ[hyperbolicVolume]g) : sourceProjection f=ᵐ[hyperbolicVolume]sourceProjection g := by
  have htrans (q : levelTwo ⧸ levelThreeInTwo) :
      (fun w => f <| integralComplexMatrix (rationalEmbedding <| sourceRationalSection q) • w)
        =ᵐ[hyperbolicVolume]
      (fun w => g <| integralComplexMatrix (rationalEmbedding <| sourceRationalSection q) • w) :=
    measurePreserving_smul _ hyperbolicVolume |>.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [ae_all_iff.mpr htrans] with w hw
  unfold sourceProjection
  congr 1
  exact Finset.sum_congr rfl fun q _ => hw q

lemma kernelSourceProjection_hyperbolic_representative (F : KernelQuotientL2)
    (f : HyperbolicSpace→ℂ)
    (hrep : (fun w => F <| integralOrbitProjection globalKubotaKernel w)
      =ᵐ[hyperbolicVolume] f) :
    (fun w => kernelSourceProjection F <| integralOrbitProjection globalKubotaKernel w)
      =ᵐ[hyperbolicVolume] sourceProjection f := by
  have he := kernelProjection_quasiMeasurePreserving.ae_eq_comp
    <| kernelSourceProjection_ae_eq F
  change (fun w => kernelSourceProjection F <| integralOrbitProjection globalKubotaKernel w)
      =ᵐ[hyperbolicVolume]
      sourceProjection (fun w => F <| integralOrbitProjection globalKubotaKernel w) at he
  exact he.trans <| sourceProjection_congr_ae _ _ hrep

def cubicSourceResidualFunction : HyperbolicSpace→ℂ := sourceProjection cubicResidualFunction

lemma cubicSourceResidualFunction_continuous : Continuous cubicSourceResidualFunction :=
  sourceProjection_continuous cubicResidualFunction cubicResidualFunction_continuous

theorem cubicSourceResidualFunction_automorphy (M : levelTwo) (w : HyperbolicSpace) :
    cubicSourceResidualFunction (integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • w)=
      levelTwoComplexCharacter M*cubicSourceResidualFunction w :=
  sourceProjection_automorphy cubicResidualFunction cubicResidualFunction_automorphy M w

lemma cubicSourceResidualFunction_rational_invariant (M : SL(2,ℤ)) (w : HyperbolicSpace) :
    cubicSourceResidualFunction (integralComplexMatrix (rationalEmbedding M) • w)=
      cubicSourceResidualFunction w := by
  have he := cubicSourceResidualFunction_automorphy (rationalLift M) w
  rw [levelTwoComplexCharacter_rationalLift,one_mul] at he
  exact he

theorem cubicSourceResidualFunction_represents_projection :
    (fun w => kernelSourceProjection cubicEisensteinResidue
      <| integralOrbitProjection globalKubotaKernel w)
      =ᵐ[hyperbolicVolume] cubicSourceResidualFunction :=
  kernelSourceProjection_hyperbolic_representative cubicEisensteinResidue
    cubicResidualFunction cubicEisensteinResidue_continuous_representative

end
open scoped MatrixGroups
open CubicKubota

def rationalUnipotent (t : ℤ) : SL(2,ℤ) :=
  ⟨!![1,t;0,1],by simp [Matrix.det_fin_two]⟩

lemma rationalUnipotent_add (a b : ℤ) :
    rationalUnipotent (a+b)=rationalUnipotent a*rationalUnipotent b := by
  apply Subtype.ext
  change (!![1,a+b;0,1] : Matrix (Fin 2) (Fin 2) ℤ) =
    (!![1,a;0,1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1,b;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

lemma rationalUnipotent_zero : rationalUnipotent 0=1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rationalUnipotent]

lemma rationalUnipotent_one : rationalUnipotent 1=ModularGroup.T := rfl

variable (t : ℤ)

lemma row_unipotent_conjugate (M : levelThree) :
    row (levelThreeConjugate (rationalEmbedding <| rationalUnipotent <| -t) M)=
      Matrix.vecMul (row M) (rationalEmbedding <| rationalUnipotent t:SL(2,ActualEisensteinCubic.O)) := by
  have hmap (u : ℤ) :
      (rationalEmbedding <| rationalUnipotent u : Matrix (Fin 2) (Fin 2) Eis) =
        !![1,(u : Eis);0,1] := by
    apply Matrix.ext
    intro i j
    change Int.castRingHom Eis ((!![1,u;0,1] : Matrix (Fin 2) (Fin 2) ℤ) i j) = _
    fin_cases i <;> fin_cases j <;> simp
  change ((rationalEmbedding (rationalUnipotent <| -t) * (M : SL(2,Eis)) *
      (rationalEmbedding <| rationalUnipotent <| -t)⁻¹ : SL(2,Eis)) : Matrix (Fin 2) (Fin 2) Eis) 1 =
    Matrix.vecMul ((M : SL(2,Eis)) 1)
      (rationalEmbedding <| rationalUnipotent t : Matrix (Fin 2) (Fin 2) Eis)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    hmap, Matrix.adjugate_fin_two]
  funext j
  fin_cases j <;> simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

def cuspUnipotentTranslate : CuspCosets→CuspCosets :=
  Quotient.map (fun M => levelThreeConjugate (rationalEmbedding <| rationalUnipotent <| -t) M) <| by
    intro M N h
    change row (levelThreeConjugate _ M)=row (levelThreeConjugate _ N)
    rw [row_unipotent_conjugate,row_unipotent_conjugate,show row M=row N from h]

lemma cuspUnipotentTranslate_inverse (x : CuspCosets) :
    cuspUnipotentTranslate (-t) (cuspUnipotentTranslate t x)=x := by
  induction x using Quotient.inductionOn with
  | _ M =>
    change cosetOf (levelThreeConjugate (rationalEmbedding <| rationalUnipotent <| - -t)
      <| levelThreeConjugate (rationalEmbedding <| rationalUnipotent <| -t) M)=cosetOf M
    rw [←levelThreeConjugate_mul,←map_mul,←rationalUnipotent_add]
    simp only [neg_neg,add_neg_cancel,rationalUnipotent_zero,map_one,levelThreeConjugate_one]

def cuspUnipotentEquiv : CuspCosets≃CuspCosets where
  toFun := cuspUnipotentTranslate t
  invFun := cuspUnipotentTranslate <| -t
  left_inv := cuspUnipotentTranslate_inverse t
  right_inv x := by simpa only [neg_neg] using cuspUnipotentTranslate_inverse (-t) x

section
variable (x : CuspCosets)

lemma cosetRow_cuspUnipotentEquiv :
    cosetRow (cuspUnipotentEquiv t x)=
      Matrix.vecMul (cosetRow x) (rationalEmbedding <| rationalUnipotent t:SL(2,ActualEisensteinCubic.O)) := by
  induction x using Quotient.inductionOn with
  | _ M => exact row_unipotent_conjugate t M

lemma cosetCharacter_cuspUnipotentEquiv :
    cosetCharacter (cuspUnipotentEquiv t x)=cosetCharacter x := by
  induction x using Quotient.inductionOn with
  | _ M => apply complexCharacter_conjugate_rational

lemma embeddedRow_cuspUnipotentEquiv :
    embeddedRow (cuspUnipotentEquiv t x)=
      Matrix.vecMul (embeddedRow x) (integralComplexMatrix <| rationalEmbedding <| rationalUnipotent t:SL(2,ℂ)) := by
  funext j
  simp only [embeddedRow,Function.comp_def,cosetRow_cuspUnipotentEquiv,
    Matrix.vecMul,dotProduct,map_sum,map_mul,integralComplexMatrix_apply]

end

section
variable (g : SL(2,ℂ)) (s : ℂ)

lemma summand_unipotent (x : CuspCosets) :
    summand (integralComplexMatrix (rationalEmbedding <| rationalUnipotent t)*g) s x=
      summand g s (cuspUnipotentEquiv t x) := by
  rw [summand,summand,cosetCharacter_cuspUnipotentEquiv,
    embeddedRow_cuspUnipotentEquiv,←rowOperator_apply,rowOperator_mul]

theorem eisenstein_unipotent :
    eisenstein (integralComplexMatrix (rationalEmbedding <| rationalUnipotent t)*g) s=eisenstein g s := by
  unfold eisenstein
  simp_rw [summand_unipotent]
  exact cuspUnipotentEquiv t |>.tsum_eq _

end

theorem hyperbolicEisenstein_unipotent (s : ℂ) (w : HyperbolicSpace) :
    hyperbolicEisenstein s (integralComplexMatrix (rationalEmbedding <| rationalUnipotent t) • w)=
      hyperbolicEisenstein s w := by
  induction w using Quotient.inductionOn with
  | _ g => exact eisenstein_unipotent t g s

end
open Filter MeasureTheory
open scoped Topology FourierTransform
open Complex
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

section
open scoped MatrixGroups
open CubicKubota

def rationalComplex : SL(2,ℤ) →* SL(2,ℂ) := integralComplexMatrix.comp rationalEmbedding

lemma rationalUnipotent_nat (n : ℕ) : rationalUnipotent (n:ℤ)=ModularGroup.T^n := by
  induction n with
  | zero => simpa using rationalUnipotent_zero
  | succ n ih => rw [Nat.cast_add,Nat.cast_one,rationalUnipotent_add,ih,rationalUnipotent_one,pow_succ]

lemma rationalComplex_S_sq_row (v : Fin 2→ℂ) :
    rowOperator (rationalComplex <| ModularGroup.S^2) v = -v := by
  have hS : ((ModularGroup.S ^ 2 : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-1,0;0,-1] := by decide
  have hC : (rationalComplex <| ModularGroup.S ^ 2 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-1,0;0,-1] := by
    apply Matrix.ext
    intro i j
    change eisEmbedding (Int.castRingHom Eis <| (ModularGroup.S ^ 2 : SL(2,ℤ)) i j) = _
    rw [congrFun (congrFun hS i) j]
    fin_cases i <;> fin_cases j <;> simp
  rw [rowOperator_apply,hC]
  funext j
  fin_cases j <;> simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two]

variable (s : ℂ)

lemma hyperbolicEisenstein_S_sq (w : HyperbolicSpace) :
    hyperbolicEisenstein s (rationalComplex (ModularGroup.S^2) • w)=hyperbolicEisenstein s w := by
  induction w using Quotient.inductionOn with
  | _ g =>
    change eisenstein (rationalComplex (ModularGroup.S^2)*g) s=eisenstein g s
    apply tsum_congr
    intro x
    unfold summand
    rw [←rowOperator_mul,rationalComplex_S_sq_row,map_neg]
    simp [rowEnergy]

lemma hyperbolicEisenstein_T_pow (n : ℕ) (w : HyperbolicSpace) :
    hyperbolicEisenstein s (rationalComplex (ModularGroup.T^n) • w)=hyperbolicEisenstein s w := by
  simpa only [rationalUnipotent_nat,rationalComplex,MonoidHom.comp_apply] using hyperbolicEisenstein_unipotent (n:ℤ) s w

section
variable (e : Fin 2) (a : Fin 3⊕(Fin 3×Fin 3)) (w : HyperbolicSpace)

lemma hyperbolicEisenstein_S_even :
    hyperbolicEisenstein s (rationalComplex (ModularGroup.S^(2*e.val)) • w)=hyperbolicEisenstein s w := by
  fin_cases e
  · simp
  · exact hyperbolicEisenstein_S_sq s w

lemma hyperbolicEisenstein_bruhat :
    hyperbolicEisenstein s (rationalComplex (rationalBruhatRep (e,a)) • w)=
      match a with
      | Sum.inl _ => hyperbolicEisenstein s w
      | Sum.inr ab => hyperbolicEisenstein s
          (rationalComplex ModularGroup.S • (rationalComplex (ModularGroup.T^ab.2.val) • w)) := by
  simp only [rationalBruhatRep,map_mul,mul_smul,hyperbolicEisenstein_S_even]
  cases a with
  | inl a => exact hyperbolicEisenstein_T_pow s a.val w
  | inr ab => simp only [map_mul,mul_smul,hyperbolicEisenstein_T_pow]

end

theorem sourceEisenstein_four_cusps (w : HyperbolicSpace) :
    sourceEisenstein s w = (4:ℂ)⁻¹ * (hyperbolicEisenstein s w +
      ∑ b : Fin 3, hyperbolicEisenstein s
        (rationalComplex ModularGroup.S • (rationalComplex (ModularGroup.T^b.val) • w))) := by
  rw [sourceEisenstein,sourceProjection_eq_twentyFour]
  change (24:ℂ)⁻¹ * (∑ i : RationalBruhatIndex,
    hyperbolicEisenstein s (rationalComplex (rationalBruhatRep i) • w)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hyperbolicEisenstein_bruhat]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

end

section
open scoped InnerProductSpace MatrixGroups
open CubicKubota

def translatedCuspCompact (M:levelTwo):Set KernelQuotient:=
  kernelSourceAction M '' kernelCuspAverageCompact

lemma translatedCuspCompact_isCompact (M:levelTwo):IsCompact <| translatedCuspCompact M:=
  kernelCuspAverageCompact_isCompact.image <| kernelSourceAction_continuous M

variable (h:Eis) (M:levelTwo)

def translatedCuspFourier :KernelQuotientL2→L[ℂ]ℂ:=
  kernelCuspFourier h |>.comp (kernelSourcePullback M).toContinuousLinearMap

lemma translatedCuspFourier_integral (F:KernelQuotientL2):
    translatedCuspFourier h M F=∫w in cuspPeriodStrip 5 6,
      F (kernelSourceAction M <| integralOrbitProjection globalKubotaKernel w)*
        cuspFourierPhase h w∂hyperbolicVolume:=by
  rw [translatedCuspFourier,ContinuousLinearMap.comp_apply,kernelCuspFourier_integral]
  have he:=kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.quasiMeasurePreserving.ae_eq_comp <| ae_restrict_of_ae
    (kernelSourcePullback_ae_eq M F) (s:=kernelCuspStripSet)
  apply integral_congr_ae
  filter_upwards [he] with w hw
  exact congrArg (·*cuspFourierPhase h w) hw

lemma translatedCuspFourier_restrict (F:KernelQuotientL2):
    translatedCuspFourier h M
      (kernelMassRestrictionCLM (translatedCuspCompact M)
        (translatedCuspCompact_isCompact M).measurableSet F)=translatedCuspFourier h M F:=by
  rw [translatedCuspFourier_integral,translatedCuspFourier_integral]
  have hsource:=kernelSourceAction_measurePreserving M |>.quasiMeasurePreserving.ae_eq_comp
    <| kernelMassRestriction_coe (translatedCuspCompact M)
      (translatedCuspCompact_isCompact M).measurableSet F
  have he:=kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.quasiMeasurePreserving.ae_eq_comp <| ae_restrict_of_ae hsource (s:=kernelCuspStripSet)
  apply integral_congr_ae
  filter_upwards [he,ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  have hmem:kernelSourceAction M (integralOrbitProjection globalKubotaKernel w)∈translatedCuspCompact M:=
    ⟨_,kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩,rfl⟩
  exact congrArg (·*cuspFourierPhase h w)
    <| hw.trans <| Set.indicator_of_mem hmem _

variable (a b:ℝ) (ha:0<a) (hab:a<b)

def translatedCuspFamily (s:ℂ):ℂ:=
  translatedCuspFourier h M
    <| kernelLocalCorrectedSeed (translatedCuspCompact M) (translatedCuspCompact_isCompact M) a b ha hab s

lemma translatedCuspFamily_analyticAt_nonreal (s:ℂ) (hs:s.re≠1) (hi:s.im≠0):
    AnalyticAt ℂ (translatedCuspFamily h M a b ha hab) s:=ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=KernelQuotientL2) (F:=ℂ)
    (translatedCuspFourier h M) _ |>.comp_of_eq
      (kernelLocalCorrectedSeed_analyticAt_nonreal _ (translatedCuspCompact_isCompact M)
        a b ha hab s hs hi) rfl

lemma translatedCuspFamily_residue_limit :
    Tendsto (fun s:ℂ=>(s-4/3)*translatedCuspFamily h M a b ha hab s)
      (𝓝[≠] (4/3:ℂ))
      <| 𝓝 <| translatedCuspFourier h M <| kernelEisensteinResidueVector a b ha hab:=by
  simpa only [Function.comp_def,map_smul,smul_eq_mul,translatedCuspFourier_restrict,
    translatedCuspFamily] using (translatedCuspFourier h M |>.continuous.continuousAt.tendsto.comp
      <| kernelLocalCorrectedSeed_residue_limit _ (translatedCuspCompact_isCompact M) a b ha hab)

lemma translatedCuspFamily_actual_integral (s:ℂ):
    translatedCuspFamily h M a b ha hab s=∫w in cuspPeriodStrip 5 6,
      kernelCorrectedSeed a b ha hab s
        (kernelSourceAction M <| integralOrbitProjection globalKubotaKernel w)*
          cuspFourierPhase h w∂hyperbolicVolume:=by
  rw [translatedCuspFamily,translatedCuspFourier_integral]
  have hsource:=kernelSourceAction_measurePreserving M |>.quasiMeasurePreserving.ae_eq_comp
    <| kernelLocalCorrectedSeed_ae_eq _ (translatedCuspCompact_isCompact M) a b ha hab s
  have he:=kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.quasiMeasurePreserving.ae_eq_comp <| ae_restrict_of_ae hsource (s:=kernelCuspStripSet)
  apply integral_congr_ae
  filter_upwards [he,ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  have hmem:kernelSourceAction M (integralOrbitProjection globalKubotaKernel w)∈translatedCuspCompact M:=
    ⟨_,kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩,rfl⟩
  exact congrArg (·*cuspFourierPhase h w)
    <| hw.trans <| Set.indicator_of_mem hmem _

theorem translatedCuspFamily_initial (ha1:1<a) (s:ℂ) (hs:4<s.re) (hi:0<s.im):
    translatedCuspFamily h M a b ha hab s=∫w in cuspPeriodStrip 5 6,
      hyperbolicEisenstein s (sourceComplexMatrix M • w)*cuspFourierPhase h w∂hyperbolicVolume:=by
  have hcorrected:kernelCorrectedSeed a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
      kernelQuotientEisenstein s (by linarith):=by
    filter_upwards [kernelEisensteinL2Correction_initial_overlap a b ha1 hab s hs hi] with q hq
    change kernelQuotientSeed a b s q+kernelEisensteinL2Correction a b ha hab s q=_
    rw [hq]
    ring
  have hsource:=kernelSourceAction_measurePreserving M |>.quasiMeasurePreserving.ae_eq_comp hcorrected
  have he:=kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.quasiMeasurePreserving.ae_eq_comp <| ae_restrict_of_ae hsource (s:=kernelCuspStripSet)
  rw [translatedCuspFamily_actual_integral]
  apply integral_congr_ae
  filter_upwards [he] with w hw
  exact congrArg (·*cuspFourierPhase h w)
    <| hw.trans <| by dsimp only [Function.comp_def];rw [kernelSourceAction_mk,kernelQuotientEisenstein_mk]

end

section
open scoped MatrixGroups Matrix
open CubicKubota

def oppositeSource:levelTwo:=rationalLift ModularGroup.S

lemma oppositeSource_matrix:sourceComplexMatrix oppositeSource=oppositeMatrix:=by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oppositeSource,sourceComplexMatrix,rationalLift,rationalEmbedding,
      integralComplexMatrix,Matrix.SpecialLinearGroup.map_apply_coe,ModularGroup.coe_S,oppositeMatrix]

lemma hyperbolicEisenstein_opposite_upper (s z:ℂ) (v:ℝ) (hv:0<v):
    hyperbolicEisenstein s (sourceComplexMatrix oppositeSource • upperPoint z v hv)=
      oppositeEisenstein z v hv s:=by
  rw [oppositeSource_matrix]
  rfl

theorem opposite_cusp_fourier_average (s:ℂ) (hs:2<s.re) (h:Eis):
    (∫w in cuspPeriodStrip 5 6,
      hyperbolicEisenstein s (sourceComplexMatrix oppositeSource • w)*
        cuspFourierPhase h w∂hyperbolicVolume)=
      unramifiedCubicGaussSeries s (9*h)*cuspWhittakerHeightFactor s h:=by
  let g :=fun w=>
    hyperbolicEisenstein s (sourceComplexMatrix oppositeSource • w)*cuspFourierPhase h w
  have hg:Continuous g:=hyperbolicEisenstein_continuous s hs |>.comp
    (continuous_hyperbolic_action _) |>.mul <| cuspFourierPhase_continuous h
  rw [cuspPeriodStrip_integral_coordinates g hg.aestronglyMeasurable
    <| cuspCoordinateLift_weighted_integrable g hg]
  have heq:(∫v in Set.Icc (5:ℝ) 6,
      (∫z in periodDomain,g (cuspCoordinateLift (v,z)))/(v:ℂ)^3)=
      ∫v in Set.Icc (5:ℝ) 6,unramifiedCubicGaussSeries s (9*h)*
        ((v:ℂ)^(-s-1)*sourceFourierKernel s (cuspFrequency h*v)):=by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    have hv0:0<v:=by linarith [hv.1]
    have hslice:(∫z in periodDomain,g (cuspCoordinateLift (v,z)))=
        (v:ℂ)^(2-s)*sourceFourierKernel s (cuspFrequency h*v)*
          unramifiedCubicGaussSeries s (9*h):=by
      simp_rw [g,cuspCoordinateLift_positive v _ hv0,hyperbolicEisenstein_opposite_upper,
        cuspFourierPhase,hyperbolicHorizontal_upperPoint]
      exact oppositeEisenstein_fourier v hv0 s hs h
    have hp:(v:ℂ)^(-s-1)=(v:ℂ)^(2-s)/(v:ℂ)^3:=by
      rw [show -s-1=2-s-3 by ring,Complex.cpow_sub _ _ <| Complex.ofReal_ne_zero.mpr hv0.ne']
      congr 1
      exact Complex.cpow_natCast _ 3
    dsimp only
    rw [hslice,hp]
    ring
  rw [heq,integral_const_mul]
  rfl

lemma translatedCuspFamily_opposite_initial (h:Eis) (s:ℂ)
    (hs:4<s.re) (hi:0<s.im):
    translatedCuspFamily (3*h) oppositeSource 2 3 (by norm_num) (by norm_num) s=
      unramifiedCubicGaussSeries s h*cuspWhittakerHeightFactor s (3*h):=by
  rw [translatedCuspFamily_initial (3*h) oppositeSource 2 3
    (by norm_num) (by norm_num) (by norm_num) s hs hi,
    opposite_cusp_fourier_average s <| by linarith,
    show (9:Eis)*(3*h)=27*h by ring,unramifiedCubicGaussSeries_twentySeven]

def unramifiedGaussResidue (h:Eis):ℂ:=
  translatedCuspFourier (3*h) oppositeSource cubicEisensteinResidue/
    cuspWhittakerHeightFactor (4/3:ℂ) (3*h)

end

section
open CubicJacobiGlobal

lemma gaussRep_mk_congr (c d : Eis) :
    c ∣ GaussianShiftedPartition.representative c (Ideal.Quotient.mk ⟮c⟯ d)-d := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp
  exact GaussianShiftedPartition.representative_spec c _

section
variable (a b : Eis)

def cubicUnitCRTMap (r : CubicUnitResidue <| a*b) :
    CubicUnitResidue a × CubicUnitResidue b :=
  let d:=GaussianShiftedPartition.representative (a*b) r.1
  let hd:IsCoprime (a*b) d:=by
    apply isUnit_quotient_span_iff (a*b) d |>.mp
    simpa only [d,GaussianShiftedPartition.representative_spec] using r.2
  (⟨Ideal.Quotient.mk ⟮a⟯ d,
      isUnit_quotient_span_iff a d |>.mpr hd.of_mul_left_left⟩,
   ⟨Ideal.Quotient.mk ⟮b⟯ d,
      isUnit_quotient_span_iff b d |>.mpr hd.of_mul_left_right⟩)

variable (hab : IsCoprime a b)
include hab

lemma cubicUnitCRTMap_injective :
    Function.Injective <| cubicUnitCRTMap a b := by
  intro r t he
  have h1:=congrArg (·.1.1) he
  have h2:=congrArg (·.2.1) he
  change Ideal.Quotient.mk ⟮a⟯ (GaussianShiftedPartition.representative (a*b) r.1)=
    Ideal.Quotient.mk ⟮a⟯ (GaussianShiftedPartition.representative (a*b) t.1) at h1
  change Ideal.Quotient.mk ⟮b⟯ (GaussianShiftedPartition.representative (a*b) r.1)=
    Ideal.Quotient.mk ⟮b⟯ (GaussianShiftedPartition.representative (a*b) t.1) at h2
  have hdiv :=
    hab.mul_dvd
      (Ideal.mem_span_singleton.mp <| Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp h1)
      <| Ideal.mem_span_singleton.mp <| Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp h2
  apply Subtype.ext
  rw [←GaussianShiftedPartition.representative_spec (a*b) r.1,
    ←GaussianShiftedPartition.representative_spec (a*b) t.1]
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr <| Ideal.mem_span_singleton.mpr hdiv

lemma cubicUnitCRTMap_surjective :
    Function.Surjective <| cubicUnitCRTMap a b := by
  rintro ⟨r,t⟩
  obtain ⟨u,v,huv⟩:=hab
  let delta:=GaussianShiftedPartition.representative a r.1
  let xi:=GaussianShiftedPartition.representative b t.1
  let d:=v*b*delta+u*a*xi
  have hda:a∣d-delta:=⟨u*(xi-delta),by grind⟩
  have hdb:b∣d-xi:=⟨v*(delta-xi),by grind⟩
  have had:IsCoprime a delta:=by
    apply isUnit_quotient_span_iff a delta |>.mp
    simpa only [delta,GaussianShiftedPartition.representative_spec] using r.2
  have hbd:IsCoprime b xi:=by
    apply isUnit_quotient_span_iff b xi |>.mp
    simpa only [xi,GaussianShiftedPartition.representative_spec] using t.2
  let q:CubicUnitResidue <| a*b:=⟨Ideal.Quotient.mk ⟮a*b⟯ d,
    isUnit_quotient_span_iff (a*b) d |>.mpr <| isCoprime_right_congr_of_dvd a d delta hda |>.mpr had |>.mul_left
        <| isCoprime_right_congr_of_dvd b d xi hdb |>.mpr hbd⟩
  refine ⟨q,Prod.ext (Subtype.ext ?_) <| Subtype.ext ?_⟩
  · change Ideal.Quotient.mk ⟮a⟯ (GaussianShiftedPartition.representative (a*b) q.1)=r.1
    rw [←GaussianShiftedPartition.representative_spec a r.1]
    apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr
    apply Ideal.mem_span_singleton.mpr
    have hh :=
      dvd_mul_right a b |>.trans <| gaussRep_mk_congr (a*b) d
    simpa using dvd_add hh hda
  · change Ideal.Quotient.mk ⟮b⟯ (GaussianShiftedPartition.representative (a*b) q.1)=t.1
    rw [←GaussianShiftedPartition.representative_spec b t.1]
    apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mpr
    apply Ideal.mem_span_singleton.mpr
    have hh :=
      dvd_mul_left b a |>.trans <| gaussRep_mk_congr (a*b) d
    simpa using dvd_add hh hdb

def cubicUnitCRTEquiv :
    CubicUnitResidue (a*b)≃CubicUnitResidue a×CubicUnitResidue b:=
  Equiv.ofBijective (cubicUnitCRTMap a b)
    ⟨cubicUnitCRTMap_injective a b hab,cubicUnitCRTMap_surjective a b hab⟩

end

lemma residueAdditive_unit_crt (h a b alpha beta d:Eis) (ha:a≠0) (hb:b≠0)
    (hbez:alpha*b+beta*a=1):
    residueAdditive (3*h) (a*b) d=
      residueAdditive (3*(h*alpha)) a d*residueAdditive (3*(h*beta)) b d:=by
  unfold residueAdditive
  rw [←AddChar.map_add_eq_mul]
  congr 1
  have hae:=eisEmbedding_ne_zero ha
  have hbe:=eisEmbedding_ne_zero hb
  have hbeq:=congrArg eisEmbedding hbez
  simp only [map_add,map_mul,map_one] at hbeq
  simp only [cuspFrequency,map_mul,map_ofNat]
  grind

section
variable (h a b alpha beta:Eis) (ha:a≠0) (hb:b≠0) (hbez:alpha*b+beta*a=1)
include ha hb hbez

lemma cubicUnitCRT_summand (r:CubicUnitResidue <| a*b):
    eisEmbedding (symbol (GaussianShiftedPartition.representative (a*b) r.1) <| a*b)*
      residueAdditive (3*h) (a*b) (GaussianShiftedPartition.representative (a*b) r.1)=
    eisEmbedding (symbol (GaussianShiftedPartition.representative a (cubicUnitCRTMap a b r).1.1) a)*
      residueAdditive (3*(h*alpha)) a (GaussianShiftedPartition.representative a (cubicUnitCRTMap a b r).1.1)*
    (eisEmbedding (symbol (GaussianShiftedPartition.representative b (cubicUnitCRTMap a b r).2.1) b)*
      residueAdditive (3*(h*beta)) b (GaussianShiftedPartition.representative b (cubicUnitCRTMap a b r).2.1)):=by
  let d:=GaussianShiftedPartition.representative (a*b) r.1
  let delta:=GaussianShiftedPartition.representative a (cubicUnitCRTMap a b r).1.1
  let xi:=GaussianShiftedPartition.representative b (cubicUnitCRTMap a b r).2.1
  have hdelta:a∣delta-d:=gaussRep_mk_congr a d
  have hxi:b∣xi-d:=gaussRep_mk_congr b d
  change eisEmbedding (symbol d <| a*b)*residueAdditive (3*h) (a*b) d=
    eisEmbedding (symbol delta a)*residueAdditive (3*(h*alpha)) a delta*
    (eisEmbedding (symbol xi b)*residueAdditive (3*(h*beta)) b xi)
  rw [symbol_mul_denominator,map_mul,symbol_congr hdelta,symbol_congr hxi,
    residueAdditive_unit_crt h a b alpha beta d ha hb hbez,
    residueAdditive_three_congr (h*alpha) a delta d ha hdelta,
    residueAdditive_three_congr (h*beta) b xi d hb hxi]
  ring

theorem cubicUnitGaussSum_crt :
    cubicUnitGaussSum h (a*b)=
      cubicUnitGaussSum (h*alpha) a*cubicUnitGaussSum (h*beta) b:=by
  have hab:IsCoprime a b:=⟨beta,alpha,by linear_combination hbez⟩
  let f:CubicUnitResidue a→ℂ:=fun r=>eisEmbedding
    (symbol (GaussianShiftedPartition.representative a r.1) a)*
    residueAdditive (3*(h*alpha)) a (GaussianShiftedPartition.representative a r.1)
  let g:CubicUnitResidue b→ℂ:=fun r=>eisEmbedding
    (symbol (GaussianShiftedPartition.representative b r.1) b)*
    residueAdditive (3*(h*beta)) b (GaussianShiftedPartition.representative b r.1)
  rw [show cubicUnitGaussSum h (a*b)=∑'r:CubicUnitResidue (a*b),
      f (cubicUnitCRTEquiv a b hab r).1*g (cubicUnitCRTEquiv a b hab r).2 by
    unfold cubicUnitGaussSum
    apply tsum_congr
    intro r
    exact cubicUnitCRT_summand h a b alpha beta ha hb hbez r,cubicUnitCRTEquiv a b hab |>.tsum_eq fun r=>f r.1*g r.2]
  let :=finite_quotient_span ha
  let :=finite_quotient_span hb
  let:Fintype <| CubicUnitResidue a:=Fintype.ofFinite _
  let:Fintype <| CubicUnitResidue b:=Fintype.ofFinite _
  change (∑'r:CubicUnitResidue a×CubicUnitResidue b,f r.1*g r.2)=
    (∑'r:CubicUnitResidue a,f r)*(∑'r:CubicUnitResidue b,g r)
  simp only [tsum_fintype,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

end

theorem cubicUnitGaussSum_coprime_product (h a b:Eis) (ha:a≠0) (hb:b≠0)
    (hap:lambda^2∣a-1) (hbp:lambda^2∣b-1) (hab:IsCoprime a b):
    cubicUnitGaussSum h (a*b)=cubicUnitGaussSum h a*cubicUnitGaussSum (h*a) b:=by
  obtain ⟨beta,alpha,hbez⟩:=hab
  have hbez':alpha*b+beta*a=1:=by linear_combination hbez
  have hab':IsCoprime a b:=⟨beta,alpha,hbez⟩
  have hA:=cubicUnitGaussSum_frequency_twist (h*alpha) a b ha hap hab'
  rw [cubicUnitGaussSum_frequency_congr _ h a ha
    <| show a∣(h*alpha)*b-h from ⟨-h*beta,by linear_combination h*hbez'⟩] at hA
  have hB:=cubicUnitGaussSum_frequency_twist (h*beta) b a hb hbp hab'.symm
  rw [cubicUnitGaussSum_frequency_congr _ h b hb
    <| show b∣(h*beta)*a-h from ⟨-h*alpha,by linear_combination h*hbez'⟩] at hB
  rw [cubicUnitGaussSum_crt h a b alpha beta ha hb hbez',←hA,←hB,
    symbol_reciprocity b a hb ha hbp hap]
  have hshift:=cubicUnitGaussSum_frequency_twist h b a hb hbp hab'.symm
  have hc:(eisEmbedding <| symbol a b)^3=1:=by
    rw [←map_pow,symbol_cube_of_isCoprime a b hbp hab',map_one]
  grind

end
open CubicJacobiGlobal CompletedGauss
open PrimaryIdealUnitReindex (GoodIdeal)

lemma ramifiedCongruence_zero (j : Fin 3) (n : ℕ) :
    ramifiedCongruence (0:Eis) j.val n ↔ j=0 ∧ 3∣n := by
  simp only [ramifiedCongruence,show ActualEisensteinCoordinates.coords (0:Eis)=(0,0) by
    have hh:=ShortDraftLatticeCount.coords_eval 0 0
    simpa [ActualEisensteinCoordinates.eval] using hh,add_zero,sub_zero]
  grind

lemma arithmeticResidueSum_zero_ramified (u : Eisˣ) (n : ℕ) :
    arithmeticResidueSum 0 (u.val*lambda^(n+2))=
      if u=1 ∨ u= -1 then if 3∣n+2 then ((3^(n+2):ℕ):ℂ) else 0 else 0 := by
  have hp : residueAdditive (0:Eis) 3 1=1 := by
    simp [residueAdditive,cuspFrequency]
  by_cases hu : u=1 ∨ u= -1
  · rw [ramified_arithmetic_explicit_table 0 0 u (n+2) 0 (by omega) (by
        rcases hu with rfl|rfl <;> simp) <| by simp,
      show ramifiedCongruence (0:Eis) 0 (n+2) ↔ 3∣n+2 by
        simpa using ramifiedCongruence_zero (0:Fin 3) <| n+2,hp,mul_one,ite_eq_left hu]
    ring
  · obtain ⟨j,hj⟩:=unit_eq_sign_omega u
    have hj0 : j≠0 := by
      intro he
      subst j
      apply hu
      rcases hj with hj|hj
      · left; apply Units.ext; simpa using hj
      · right; apply Units.ext; simpa using hj
    rw [ramified_arithmetic_explicit_table 0 0 u (n+2) j.val (by omega) hj <| by simp,
      ramifiedCongruence_zero,ite_eq_right <| by simp [hj0],ite_eq_right hu]

lemma arithmeticDirichletSeries_zero_separate (s : ℂ) (hs : 2<s.re) :
    arithmeticDirichletSeries s 0=
      (∑'u:Eisˣ,∑'n:ℕ,((3^(n+2):ℕ):ℂ)^(-s)*
        arithmeticResidueSum 0 (u.val*lambda^(n+2)))*unramifiedCubicGaussSeries s 0 := by
  rw [arithmeticDirichletSeries_ramified_reindex s hs 0,←tsum_mul_right]
  apply tsum_congr
  intro u
  rw [←tsum_mul_right]
  apply tsum_congr
  intro n
  rw [unramifiedCubicGaussSeries,←tsum_mul_left]
  apply tsum_congr
  intro I
  change (if ramifiedLower u n I=0 then 0 else
    ((‖eisEmbedding <| ramifiedLower u n I‖^2:ℝ):ℂ)^(-s)*
      arithmeticResidueSum 0 (ramifiedLower u n I))=_
  rw [ite_eq_right <| ramifiedLower_ne_zero u n I,eisEmbedding_norm_sq_eq_absNorm_span,
    Complex.ofReal_natCast,ramifiedLower_span,map_mul,map_pow,ramifiedIdeal_absNorm,
    Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  have hp :=primaryGenerator_spec I.1 I.2 |>.2
  rw [show arithmeticResidueSum 0 (ramifiedLower u n I)=
      eisEmbedding (symbol (u.val*lambda^(n+2)) <| primaryGenerator I.1)*
      eisEmbedding (symbol (3*(u.val*lambda^(n+2))) <| primaryGenerator I.1)*
      arithmeticResidueSum 0 (u.val*lambda^(n+2))*cubicUnitGaussSum 0 (primaryGenerator I.1) from
    arithmeticResidueSum_ramified_split 0 u (n+2) (by omega) _ hp]
  have hg:=cubicUnitGaussSum_phase_shift 0 (u.val*lambda^(n+2)) (primaryGenerator I.1)
    I.2 hp <| ramified_primary_coprime u (n+2) _ hp
  grind

def ramifiedCubeExponent : ℕ ≃ {n:ℕ // 3∣n+2} :=
  Equiv.ofBijective (fun k=>⟨3*k+1,by use k+1;omega⟩) ⟨by
    intro a b h
    have hh:=congrArg Subtype.val h
    dsimp at hh
    omega,by
    rintro ⟨n,k,hk⟩
    refine ⟨k-1,Subtype.ext ?_⟩
    dsimp
    omega⟩

variable (s : ℂ)

lemma zero_ramified_geometric (hs : 1<s.re) :
    (∑'n:ℕ,((3^(n+2):ℕ):ℂ)^(-s)*
      (if 3∣n+2 then ((3^(n+2):ℕ):ℂ) else 0))=((3:ℂ)^(3*s-3)-1)⁻¹ := by
  let F := fun n=>((3^(n+2):ℕ):ℂ)^(-s)*
    (if 3∣n+2 then ((3^(n+2):ℕ):ℂ) else 0)
  have hsup:Function.support F⊆{n:ℕ|3∣n+2} := by
    intro n hn
    by_contra h
    change ¬3∣n+2 at h
    exact hn <| by simp [F,h]
  change (∑'n,F n)=_
  rw [←tsum_subtype_eq_of_support_subset hsup]
  change (∑'n : {n:ℕ // 3∣n+2},F n.val)=_
  rw [←ramifiedCubeExponent.tsum_eq]
  have he (k:ℕ) : F (ramifiedCubeExponent k).val=ramifiedRatio s^(k+1) := by
    change ((3^(3*k+1+2):ℕ):ℂ)^(-s)*(if 3∣3*k+1+2 then ((3^(3*k+1+2):ℕ):ℂ) else 0)=_
    rw [ite_eq_left <| by omega,show 3*k+1+2=3*(k+1) by omega]
    simpa using cube_norm_weight_algebra s k 1 <| by decide
  simp_rw [he]
  exact ramified_geometric_sum s hs

lemma zero_ramified_factor (hs : 1<s.re) :
    (∑'u:Eisˣ,∑'n:ℕ,((3^(n+2):ℕ):ℂ)^(-s)*
      arithmeticResidueSum 0 (u.val*lambda^(n+2)))=
      2*((3:ℂ)^(3*s-3)-1)⁻¹ := by
  have hne : (1:Eisˣ)≠ -1 := by
    intro h
    have hh:=congrArg Units.val h
    norm_num at hh
  rw [tsum_eq_sum (s:={1,-1}) fun u hu=>by
    simp [arithmeticResidueSum_zero_ramified,show ¬(u=1 ∨ u= -1) by simpa using hu]]
  simp only [Finset.sum_insert,Finset.mem_singleton,hne,not_false_eq_true,Finset.sum_singleton]
  simp only [arithmeticResidueSum_zero_ramified,true_or,or_true,ite_true]
  rw [zero_ramified_geometric s hs]
  ring

theorem arithmeticDirichletSeries_zero_unramified (hs : 2<s.re) :
    arithmeticDirichletSeries s 0=
      2*((3:ℂ)^(3*s-3)-1)⁻¹*unramifiedCubicGaussSeries s 0 := by
  rw [arithmeticDirichletSeries_zero_separate s hs,zero_ramified_factor s <| by linarith]

end OAI.CubicEisenstein
