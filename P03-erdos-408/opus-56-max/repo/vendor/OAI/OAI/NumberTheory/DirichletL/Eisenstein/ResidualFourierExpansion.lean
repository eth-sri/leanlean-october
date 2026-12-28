module

public import OAI.NumberTheory.DirichletL.Eisenstein.ScatteringResidues
public import OAI.NumberTheory.DirichletL.Eisenstein.OppositeCusp

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter MeasureTheory Real Finset ShortDraftLatticeCount ConcreteTraceCRT Ideal Set

open scoped Classical

section

open scoped Pointwise

lemma periodDomain_memLp_of_continuous (f : ℂ→ℂ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict periodDomain) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable.restrict).mpr
  apply (((hf.norm.pow 2).continuousOn).integrableOn_compact
    (isCompact_closedBall 0 (∑i,‖periodBasis i‖))).mono_set
  intro z hz
  simpa  using norm_mem_periodDomain z hz

lemma kernelProjection_upper_period (v) (hv : 0<v) (z) (n : ActualEisensteinCubic.O) :
    integralOrbitProjection globalKubotaKernel (upperPoint (z+3*eisEmbedding n) v hv)=
      integralOrbitProjection globalKubotaKernel (upperPoint z v hv) := by
  let M : globalKubotaKernel := ⟨upperTranslation n,(globalKubotaKernel_mem _).mpr
      ⟨(upperTranslation n).property,complexCharacter_upperTranslation n⟩⟩
  rw [←show integralComplexMatrix M • upperPoint z v hv= upperPoint (z+3*eisEmbedding n) v hv by
      change QuotientGroup.mk (complexMatrix (upperTranslation n)*upperSection z v hv) =_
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
    grind
  change ∀ᵐz ∂volume,f z=g z
  rw [ae_iff]
  exact periodDomain_fundamental.measure_zero_of_invariant _ (by
      intro p
      ext z
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      grind) (by
      change ∀ᵐz ∂volume.restrict periodDomain,f z=g z at he
      rw [ae_restrict_iff' periodDomain_measurable, ae_iff] at he
      have hs : {z : ℂ | f z≠g z}∩periodDomain =
          {z : ℂ | ¬(z∈periodDomain → f z=g z)} := by
        ext z
        grind
      grind)

end

lemma positive_height_interval_cover :
    Set.Ioi 0 = ⋃n : ℕ,Set.Icc (1/((n:ℝ)+1)) (n +1) := by
  ext v
  constructor
  · intro hv
    obtain ⟨n,hn⟩ := exists_nat_gt (max v (1/v))
    exact Set.mem_iUnion.mpr ⟨n,by
        apply (div_le_iff₀ (by positivity)).mpr
        have hh := (div_le_iff₀ hv).mp (show 1/v≤(n:ℝ)+1 by grind)
        nlinarith,by grind⟩
  · intro hv
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hv
    exact lt_of_lt_of_le (by positivity) hn.1

section
variable (f g : HyperbolicSpace→ℂ) (hf : Measurable f) (hg : Measurable g)
include hf hg

lemma hyperbolic_ae_of_coordinate_ae
    (he : ∀ᵐq ∂(volume.restrict (Set.Ioi 0)).prod volume,
      f (cuspCoordinateLift q)=g (cuspCoordinateLift q)) : f=ᵐ[hyperbolicVolume]g := by
  have hm := spatialComplexSplit_preserves_volume.restrict_preimage
    (s := Set.Ioi 0 ×ˢ Set.univ) (measurableSet_Ioi.prod MeasurableSet.univ)
  rw [show (volume : Measure (ℝ × ℂ)).restrict (Set.Ioi 0 ×ˢ (Set.univ : Set ℂ)) = (volume.restrict (Set.Ioi 0)).prod volume by rw [Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ],show spatialComplexSplit ⁻¹' Set.Ioi 0 ×ˢ Set.univ = euclideanUpperHalf by
      ext p
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true,Set.mem_Ioi,
        spatialComplexSplit_fst,euclideanUpperHalf,Set.mem_ofPred_eq]] at hm
  have heuc := hm.quasiMeasurePreserving.ae he
  exact (ae_map_iff euclideanToHyperbolic_measurable.aemeasurable (measurableSet_eq_fun hf hg)).mpr ((show ∀ᵐp ∂volume.restrict euclideanUpperHalf, f (euclideanToHyperbolic p)=g (euclideanToHyperbolic p) by simpa only [cuspCoordinateLift,spatialComplexSplit.symm_apply_apply] using heuc).filter_mono (withDensity_absolutelyContinuous
        (volume.restrict euclideanUpperHalf) hyperbolicDensity).ae_le)

lemma hyperbolic_eq_ae_of_period_cells
    (hfp : ∀(v : ℝ)(hv : 0<v)(z : ℂ)(n : ActualEisensteinCubic.O),
      f (upperPoint (z+3*ConcreteTraceCRT.eisEmbedding n) v hv)=f (upperPoint z v hv))
    (hgp : ∀(v : ℝ)(hv : 0<v)(z : ℂ)(n : ActualEisensteinCubic.O),
      g (upperPoint (z+3*ConcreteTraceCRT.eisEmbedding n) v hv)=g (upperPoint z v hv))
    (he : ∀(a b : ℝ)(_ha : 0<a),∀ᵐv ∂volume.restrict (Set.Icc a b),
      (fun z => f (cuspCoordinateLift (v,z)))=ᵐ[volume.restrict periodDomain]
        fun z => g (cuspCoordinateLift (v,z))) : f=ᵐ[hyperbolicVolume]g := by
  have hplanes (a b : ℝ) (ha : 0<a) : ∀ᵐv ∂volume.restrict (Set.Icc a b),
      ∀ᵐz ∂volume,f (cuspCoordinateLift (v,z))=g (cuspCoordinateLift (v,z)) := by
    filter_upwards [he a b ha,ae_restrict_mem measurableSet_Icc] with v hv hvm
    have hvp : 0<v := ha.trans_le hvm.1
    apply ae_eq_of_periodDomain_eq _ _ _ _ hv
    · intro n z
      simpa only [cuspCoordinateLift_positive v _ hvp] using hfp v hvp z n
    · intro n z
      simpa only [cuspCoordinateLift_positive v _ hvp] using hgp v hvp z n
  apply hyperbolic_ae_of_coordinate_ae f g hf hg
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (hf.comp cuspCoordinateLift_measurable) (hg.comp cuspCoordinateLift_measurable))).mpr (by
        rw [positive_height_interval_cover,ae_restrict_iUnion_iff]
        intro n
        exact hplanes _ _ (by positivity))

end

theorem cubicEisensteinResidue_continuous_representative :
    (fun w => cubicEisensteinResidue (integralOrbitProjection globalKubotaKernel w))
      =ᵐ[hyperbolicVolume] cubicResidualFunction := by
  apply hyperbolic_eq_ae_of_period_cells _ _
    ((MeasureTheory.Lp.stronglyMeasurable cubicEisensteinResidue).measurable.comp
      (measurable_integralOrbitProjection _)) cubicResidualFunction_continuous.measurable
  · grind [kernelProjection_upper_period]
  · intro v hv z n
    simp only [cubicResidualFunction,cubicResidualNonzeroFunction,
      hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint,cubicResidualNonzeroSeries_period]
  · intro a b ha
    filter_upwards [show ∀ᵐv ∂volume.restrict (Set.Icc a b), ∀h : ActualEisensteinCubic.O, ∫z in periodDomain, cubicEisensteinResidue (integralOrbitProjection globalKubotaKernel (cuspCoordinateLift (v,z)))* ShortDraftTrace.breveE (-cuspFrequency h*z) = ((9*Real.sqrt 3/2:ℝ):ℂ)*cubicResidualFullModeAmplitude v h by
        filter_upwards [by
            let : Countable ActualEisensteinCubic.O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
            exact ae_all_iff.mpr (by
                intro h
                apply interval_ae_eq_of_boundedContinuous_height_tests a b _ _
                  (kernelCuspSliceCoefficient_integrable a b ha h cubicEisensteinResidue)
                  ((show IntegrableOn (fun v : ℝ => cubicResidualFullModeAmplitude v h/(v:ℂ)^3) (Set.Icc a b) volume by
                      by_cases hh : h=0
                      · subst h
                        apply (show IntegrableOn (fun v : ℝ => 3*(Real.pi:ℂ) *constantArithmeticResidue*(v:ℂ)^(-(7/3:ℂ))) (Set.Icc a b) volume by
                            apply ContinuousOn.integrableOn_Icc
                            intro v hv
                            exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const v
                              (-(7/3:ℂ)) (Or.inr (ha.trans_le hv.1).ne'))).continuousWithinAt).congr
                        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
                        exact (cubicResidualFullModeAmplitude_zero_density v (ha.trans_le hv.1)).symm
                      · apply ((cubicBesselHeight_integrable a b ha h hh).const_mul
                          (cubicResidualFourierCoefficient h)).congr
                        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
                        exact (cubicResidualFullModeAmplitude_nonzero_density v (ha.trans_le hv.1) h hh).symm).const_mul _)
                intro ρ
                rw [←kernelCuspHeightFourier_eq_slice_integral a b ha ρ h cubicEisensteinResidue,
                  show kernelCuspHeightFourier a b ha ρ h cubicEisensteinResidue= ((9*Real.sqrt 3/2:ℝ):ℂ)* ∫v in Set.Icc a b,ρ v*(cubicResidualFullModeAmplitude v h/(v:ℂ)^3) by
                      by_cases hh : h=0
                      · subst h
                        rw [kernelCuspHeightFourier_zero_residue_seven_thirds a b ha ρ]
                        have he : ∫v in Set.Icc a b,ρ v*(cubicResidualFullModeAmplitude v 0/(v:ℂ)^3) =
                            3*(Real.pi:ℂ) *constantArithmeticResidue *
                              ∫v in Set.Icc a b,ρ v*(v:ℂ)^(-(7/3:ℂ)) := by
                          rw [←integral_const_mul]
                          apply setIntegral_congr_fun measurableSet_Icc
                          intro v hv
                          dsimp only
                          rw [cubicResidualFullModeAmplitude_zero_density v (ha.trans_le hv.1)]
                          ring
                        grind
                      · rw [kernelCuspHeightFourier_residue_bessel a b ha ρ h hh]
                        have he : ∫v in Set.Icc a b,ρ v*(cubicResidualFullModeAmplitude v h/v^3) =
                            cubicResidualFourierCoefficient h* ∫v in Set.Icc a b,
                              ρ v*(schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)/v^2) := by
                          rw [←integral_const_mul]
                          apply setIntegral_congr_fun measurableSet_Icc
                          intro v hv
                          grind [cubicResidualFullModeAmplitude_nonzero_density]
                        grind,←integral_const_mul]
                ring),
          ae_restrict_mem measurableSet_Icc] with v hv hvmem
        intro h
        have hv0 : (v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hvmem.1).ne'
        have he := hv h
        unfold kernelCuspSliceCoefficient at he
        grind,
      kernelCuspSections_memLp a b ha cubicEisensteinResidue,
      ae_restrict_mem measurableSet_Icc] with v hfour hL hv
    have hpos : 0<v := ha.trans_le hv.1
    apply periodDomain_L2_ext _ _ hL (by
        simp_rw [cuspCoordinateLift_positive v _ hpos]
        have hc := show Continuous (fun z : ℂ => cubicResidualFunction (upperPoint z v hpos)) by
            have hc := cubicResidualNonzeroSeries_height_continuous v hpos
            simp only [cubicResidualFunction,cubicResidualNonzeroFunction,
              hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
            fun_prop
        apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
        apply ((show Continuous (fun z => ‖cubicResidualFunction (upperPoint z v hpos)‖^2) by fun_prop).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (∑i,‖periodBasis i‖))).mono_set
        intro z hz
        simpa  using norm_mem_periodDomain z hz)
    intro h
    rw [hfour h]
    symm
    simpa only [cuspCoordinateLift_positive v _ hpos] using
      by
          rw [cubicResidualFunction_fourier v hpos h]
          congr 1
          by_cases hh : h=0
          · simp only [hh,cubicResidualFullModeAmplitude,ite_true]
          · simp only [hh,cubicResidualFullModeAmplitude,cubicResidualModeAmplitude,ite_false]

section

open scoped Pointwise

lemma kernelProjection_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (integralOrbitProjection globalKubotaKernel)
      hyperbolicVolume (integralQuotientVolume globalKubotaKernel) := by
  let proj := integralOrbitProjection globalKubotaKernel
  have hp : Measurable proj := measurable_integralOrbitProjection _
  refine ⟨hp,Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_⟩
  rw [Measure.map_apply hp hS]
  exact globalKubotaKernel_isFundamentalDomain.measure_zero_of_invariant (proj ⁻¹' S) (by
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
        rwa [show proj (M⁻¹ • w)=proj w from integralOrbitProjection_eq _ M⁻¹ w]) (by
            simpa only [integralQuotientVolume,proj,
              Measure.map_apply (measurable_integralOrbitProjection _) hS,
              Measure.restrict_apply ((measurable_integralOrbitProjection _) hS)] using hzero)

end

section

open CubicKubota

open scoped MatrixGroups

lemma sourceProjection_continuous (f) (hf : Continuous f) :
    Continuous (sourceProjection f) := by
  unfold sourceProjection
  fun_prop

lemma sourceProjection_congr_ae (f g)
    (h : f=ᵐ[hyperbolicVolume]g) : sourceProjection f=ᵐ[hyperbolicVolume]sourceProjection g := by
  have htrans (q : levelTwo ⧸ levelThreeInTwo) :
      (fun w => f _)
        =ᵐ[hyperbolicVolume]
      fun w => g (integralComplexMatrix (rationalEmbedding (sourceRationalSection q)) • w) :=
    (measurePreserving_smul _ hyperbolicVolume).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [ae_all_iff.mpr htrans] with w hw
  unfold sourceProjection
  grind

def cubicSourceResidualFunction  := sourceProjection cubicResidualFunction

lemma cubicSourceResidualFunction_continuous : Continuous cubicSourceResidualFunction :=
  sourceProjection_continuous cubicResidualFunction cubicResidualFunction_continuous

theorem cubicSourceResidualFunction_automorphy (M : levelTwo) (w) :
    cubicSourceResidualFunction (integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • w)=
      levelTwoComplexCharacter M*cubicSourceResidualFunction w :=
  show sourceProjection cubicResidualFunction (integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • w)= levelTwoComplexCharacter M * sourceProjection cubicResidualFunction w by
      unfold sourceProjection
      simp_rw [sourceSection_translate cubicResidualFunction (fun M w => congrFun (Measure.eq_of_ae_eq (by
                  filter_upwards [(measurePreserving_smul (complexMatrix M)
                        hyperbolicVolume).quasiMeasurePreserving.ae_eq_comp cubicEisensteinResidue_continuous_representative, show (fun w : HyperbolicSpace => cubicEisensteinResidue (integralOrbitProjection globalKubotaKernel (complexMatrix M • w))) =ᵐ[hyperbolicVolume] fun w => CubicKubota.complexCharacter M* cubicEisensteinResidue (integralOrbitProjection globalKubotaKernel w) by
                            have he : (fun q => cubicEisensteinResidue (kernelLevelAction M q))
                                =ᵐ[integralQuotientVolume globalKubotaKernel]
                                  fun q => CubicKubota.complexCharacter M*cubicEisensteinResidue q := by
                              filter_upwards [kernelLevelPullback_ae_eq M cubicEisensteinResidue,
                                Lp.coeFn_smul (CubicKubota.complexCharacter M) cubicEisensteinResidue] with q hq hs
                              rw [cubicEisensteinResidue_nonzero_character.2 M] at hq
                              exact hq.symm.trans hs
                            simpa only [Function.comp_def,kernelLevelAction_mk] using kernelProjection_quasiMeasurePreserving.ae_eq_comp he,cubicEisensteinResidue_continuous_representative] with p hp hc hr
                  exact hp.symm.trans (hc.trans (congrArg (fun z => CubicKubota.complexCharacter M*z) hr)))
                (cubicResidualFunction_continuous.comp (continuous_hyperbolic_action (complexMatrix M)))
                (continuous_const.mul cubicResidualFunction_continuous)) w)]
      rw [←Finset.mul_sum, Function.Bijective.sum_comp
        (Group.mulRight_bijective (QuotientGroup.mk' levelThreeInTwo M))
        (fun q => cubicResidualFunction (integralComplexMatrix (rationalEmbedding (sourceRationalSection q)) • w))]
      ring

lemma cubicSourceResidualFunction_rational_invariant (M) (w) :
    cubicSourceResidualFunction (integralComplexMatrix (rationalEmbedding M) • w)=
      cubicSourceResidualFunction w := by
  have he := cubicSourceResidualFunction_automorphy (rationalLift M) w
  rwa [levelTwoComplexCharacter_rationalLift,one_mul] at he

theorem cubicSourceResidualFunction_represents_projection :
    (fun w => kernelSourceProjection cubicEisensteinResidue
      (integralOrbitProjection globalKubotaKernel w))
      =ᵐ[hyperbolicVolume] cubicSourceResidualFunction :=
  by
      have he := kernelProjection_quasiMeasurePreserving.ae_eq_comp
        (show kernelSourceProjection cubicEisensteinResidue=ᵐ[integralQuotientVolume globalKubotaKernel] fun x => (24:ℂ)⁻¹ * ∑q : levelTwo ⧸ levelThreeInTwo, cubicEisensteinResidue (kernelSourceAction (rationalLift (sourceRationalSection q)) x) by
            rw [kernelSourceProjection_apply]
            filter_upwards [(Lp.coeFn_smul (24:ℂ)⁻¹ _).trans (((Lp.coeFn_finsetSum Finset.univ
                  (fun q =>
                    kernelSourcePullback (rationalLift (sourceRationalSection q)) cubicEisensteinResidue)).trans
                  (eventuallyEq_sum (fun q _ =>
                    kernelSourcePullback_ae_eq _ cubicEisensteinResidue))).const_smul (24:ℂ)⁻¹)] with x hx
            simpa  using hx)
      exact he.trans (sourceProjection_congr_ae _ _ cubicEisensteinResidue_continuous_representative)

end

open CubicKubota

open scoped MatrixGroups

local notation "O" => ActualEisensteinCubic.O

def rationalUnipotent (t : ℤ) : SL(2,ℤ) :=
  ⟨!![1,t;0,1],by simp⟩

lemma rationalUnipotent_add (a b) :
    rationalUnipotent (a+b)=rationalUnipotent a*rationalUnipotent b := by
  apply Subtype.ext
  change !![1,a+b;0,1] =
    !![1,a;0,1] * !![1,b;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

lemma rationalUnipotent_zero : rationalUnipotent 0=1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rationalUnipotent]

lemma rationalUnipotent_one : rationalUnipotent 1=ModularGroup.T := rfl

variable (t : ℤ)

lemma row_unipotent_conjugate (M) :
    row (levelThreeConjugate (rationalEmbedding (rationalUnipotent (-t))) M)=
      Matrix.vecMul (row M) (rationalEmbedding (rationalUnipotent t)) := by
  have hmap (u : ℤ) :
      (rationalEmbedding (rationalUnipotent u) : Matrix (Fin 2) (Fin 2) O) =
        !![1,(u : O);0,1] := by
    apply Matrix.ext
    intro i j
    change (Int.castRingHom O) ((!![1,u;0,1]) i j) = _
    fin_cases i <;> fin_cases j <;> simp
  change (rationalEmbedding (rationalUnipotent (-t)) * (M : SL(2,O)) *
      (rationalEmbedding (rationalUnipotent (-t)))⁻¹) 1 =
    Matrix.vecMul ((M : SL(2,O)) 1)
      (rationalEmbedding (rationalUnipotent t) : Matrix (Fin 2) (Fin 2) O)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    hmap, Matrix.adjugate_fin_two]
  funext j
  fin_cases j <;> simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

def cuspUnipotentTranslate : CuspCosets→CuspCosets :=
  Quotient.map (fun M => levelThreeConjugate (rationalEmbedding (rationalUnipotent (-t))) M) (by
    intro M N h
    change row (levelThreeConjugate _ M)=row (levelThreeConjugate _ N)
    rw [row_unipotent_conjugate,row_unipotent_conjugate,show row M=row N from h])

lemma cuspUnipotentTranslate_inverse (x) :
    cuspUnipotentTranslate (-t) (cuspUnipotentTranslate t x)=x := by
  induction x using Quotient.inductionOn with
  | _ M =>
    change cosetOf (levelThreeConjugate (rationalEmbedding (rationalUnipotent (- -t)))
      (levelThreeConjugate (rationalEmbedding (rationalUnipotent (-t))) M))=cosetOf M
    rw [←levelThreeConjugate_mul,←map_mul,←rationalUnipotent_add]
    simp only [neg_neg,add_neg_cancel,rationalUnipotent_zero,map_one,levelThreeConjugate_one]

def cuspUnipotentEquiv : CuspCosets≃CuspCosets where
  toFun := cuspUnipotentTranslate t
  invFun := cuspUnipotentTranslate (-t)
  left_inv := cuspUnipotentTranslate_inverse t
  right_inv x := by simpa only [neg_neg] using cuspUnipotentTranslate_inverse (-t) x

section
variable (x : CuspCosets)

lemma cosetRow_cuspUnipotentEquiv :
    cosetRow (cuspUnipotentEquiv t x)=
      Matrix.vecMul (cosetRow x) (rationalEmbedding (rationalUnipotent t)) := by
  induction x using Quotient.inductionOn with
  | _ M => exact row_unipotent_conjugate t M

lemma cosetCharacter_cuspUnipotentEquiv :
    cosetCharacter (cuspUnipotentEquiv t x)=cosetCharacter x := by
  induction x using Quotient.inductionOn with
  | _ M => exact complexCharacter_conjugate_rational (rationalUnipotent (-t)) M

lemma embeddedRow_cuspUnipotentEquiv :
    embeddedRow (cuspUnipotentEquiv t x)=
      Matrix.vecMul (embeddedRow x) (integralComplexMatrix (rationalEmbedding (rationalUnipotent t))) := by
  funext j
  simp only [embeddedRow,Function.comp_def,cosetRow_cuspUnipotentEquiv,
    Matrix.vecMul,dotProduct,map_sum,map_mul,integralComplexMatrix_apply]

end

variable (g : SL(2,ℂ)) (s : ℂ)

lemma summand_unipotent (x) :
    summand (integralComplexMatrix (rationalEmbedding (rationalUnipotent t))*g) s x=
      summand g s (cuspUnipotentEquiv t x) := by
  rw [summand,summand,cosetCharacter_cuspUnipotentEquiv,
    embeddedRow_cuspUnipotentEquiv,←rowOperator_apply,rowOperator_mul]

theorem eisenstein_unipotent :
    eisenstein (integralComplexMatrix (rationalEmbedding (rationalUnipotent t))*g) s=eisenstein g s := by
  unfold eisenstein
  simp_rw [summand_unipotent]
  exact (cuspUnipotentEquiv t).tsum_eq _
