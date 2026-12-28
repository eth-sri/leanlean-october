module

public import OAI.NumberTheory.DirichletL.Eisenstein.CorrespondenceAdjoint

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter Asymptotics MeasureTheory Real Finset Complex ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField Set

open scoped Classical ContDiff

section

open scoped MatrixGroups ENNReal

section

lemma kernelTestField_comp_contDiffAt (f) (g)
    (p) (hp : 0<p 2) :
    ContDiffAt ℝ ∞ (kernelTestField f ∘ euclideanAction g) p := by
  have hd := ((((f.2.1.comp kernelProjection_contMDiff).comp (hyperbolicAction_contMDiff g))
    (euclideanToHyperbolic p)).comp p (euclideanToHyperbolic_contMDiffAt p hp)).contDiffAt
  simpa only [Function.comp_def,kernelTestField,euclideanAction,euclideanToHyperbolic_coordinates] using hd

lemma coverGradientAt_lift_continuous (F)
    (hF : ∀p,0<p 2→ContDiffAt ℝ ∞ F p) :
    Continuous (fun w =>coverGradientAt F (hyperbolicEuclideanCoordinates w)) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _=>ℂ)).symm.continuous.comp
  apply continuous_pi
  intro j
  apply (Complex.continuous_ofReal.comp hyperbolicHeight_continuous).mul
  rw [continuous_iff_continuousAt]
  intro w
  exact (((hF _ (hyperbolicHeight_pos w)).continuousAt_fderiv (by simp)).clm_apply
    continuousAt_const).comp hyperbolicEuclideanCoordinates_continuous.continuousAt

def kernelCorrespondencePairLift (g) (f h)
    (w)  :=
  coverDirichletPair (kernelTestField f) (kernelTestField h ∘ euclideanAction g)
    (hyperbolicEuclideanCoordinates w)

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

def kernelCorrespondencePair (f h : kernelSmoothTests) : IntegralOrbitQuotient H→ℂ :=
  Quotient.lift (kernelCorrespondencePairLift g f h) (by
    rintro w v ⟨k,rfl⟩
    exact (show kernelCorrespondencePairLift g f h (k•w)=kernelCorrespondencePairLift g f h w by
        let A := integralComplexMatrix (k:SL(2,ActualEisensteinCubic.O))
        let B := integralComplexMatrix (e k:SL(2,ActualEisensteinCubic.O))
        have hfi : kernelTestField f ∘ euclideanAction A=kernelTestField f :=
          funext (kernelTestField_invariant f ⟨(k:SL(2,ActualEisensteinCubic.O)),hHK k.property⟩)
        have hhi : (kernelTestField h ∘ euclideanAction g) ∘ euclideanAction A=
            kernelTestField h ∘ euclideanAction g := by
          rw [Function.comp_assoc,←euclideanAction_mul,he k,euclideanAction_mul,←Function.comp_assoc]
          have hh : kernelTestField h ∘ euclideanAction B=kernelTestField h :=
            funext (kernelTestField_invariant h ⟨(e k:SL(2,ActualEisensteinCubic.O)),hJK (e k).property⟩)
          grind
        have hp := hyperbolicHeight_pos w
        have hh := coverDirichletPair_comp A (kernelTestField f) (kernelTestField h ∘ euclideanAction g)
          (hyperbolicEuclideanCoordinates w) hp
          ((kernelTestField_contDiffAt f _ (euclideanAction_positive A _)).differentiableAt (by simp))
          ((kernelTestField_comp_contDiffAt h g _ (euclideanAction_positive A _)).differentiableAt (by simp))
        rw [hfi,hhi] at hh
        rw [integralSubgroup_smul]
        simpa only [kernelCorrespondencePairLift,A,euclideanAction,euclideanToHyperbolic_coordinates] using hh.symm).symm)

variable (f h : kernelSmoothTests)

omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePair_projection (w) :
    kernelCorrespondencePair hHK hJK e g he f h (integralOrbitProjection H w)=
      kernelCorrespondencePairLift g f h w := rfl

omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePair_measurable :
    Measurable (kernelCorrespondencePair hHK hJK e g he f h) :=
  measurable_from_quotient.mpr ((coverGradientAt_lift_continuous _ (kernelTestField_contDiffAt f)).inner
      (coverGradientAt_lift_continuous _ (kernelTestField_comp_contDiffAt h g))).measurable

end

lemma kernelCorrespondencePairLift_kernel (g) (f h)
    (r : globalKubotaKernel) (w) :
    kernelCorrespondencePairLift g f h (r•w)=
      coverDirichletPair (kernelTestField f)
        (kernelTestField h ∘ euclideanAction (g*integralComplexMatrix (r:SL(2,ActualEisensteinCubic.O))))
        (hyperbolicEuclideanCoordinates w) := by
  have hf := (kernelTestField_contDiffAt f _ (euclideanAction_positive (integralComplexMatrix r) (hyperbolicEuclideanCoordinates w))).differentiableAt (by simp)
  have hp := coverDirichletPair_comp (integralComplexMatrix r) (kernelTestField f)
    (kernelTestField h ∘ euclideanAction g) (hyperbolicEuclideanCoordinates w)
    (hyperbolicHeight_pos w) hf ((kernelTestField_comp_contDiffAt h g _ (euclideanAction_positive (integralComplexMatrix r) (hyperbolicEuclideanCoordinates w))).differentiableAt (by simp))
  have hfi : kernelTestField f ∘ euclideanAction (integralComplexMatrix r)=kernelTestField f :=
    funext (kernelTestField_invariant f r)
  rw [hfi,Function.comp_assoc,←euclideanAction_mul] at hp
  simpa only [kernelCorrespondencePairLift,integralSubgroup_smul,euclideanAction,
    euclideanToHyperbolic_coordinates] using hp.symm

lemma kernelTestField_comp_inverse (f) (g) :
    (kernelTestField f ∘ euclideanAction g⁻¹) ∘ euclideanAction g=kernelTestField f := by
  funext p
  simp only [Function.comp_def,kernelTestField,euclideanAction,euclideanToHyperbolic_coordinates,
    inv_smul_smul]

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

variable (f h : kernelSmoothTests)

lemma kernelCorrespondencePair_trace (q) :
    kernelDirichletPairDensity f (kernelCorrespondenceTest hHK hJK e g he h) q=
      integralCoverTraceFunction H globalKubotaKernel
        (kernelCorrespondencePair hHK hJK e g he f h) q := by
  let : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
  induction q using Quotient.inductionOn with
  | _ w =>
    change kernelDirichletPairDensity f (kernelCorrespondenceTest hHK hJK e g he h)
      (integralOrbitProjection globalKubotaKernel w)=_
    rw [kernelDirichletPairDensity_eq_cover, funext (kernelCorrespondenceTest_field hHK hJK e g he h)]
    have hd (r : IntegralCoverCosets H globalKubotaKernel) :
        DifferentiableAt ℝ (kernelTestField h ∘ euclideanAction (kernelCorrespondenceMatrix g r))
          (hyperbolicEuclideanCoordinates w) :=
      (kernelTestField_comp_contDiffAt h _ _ (hyperbolicHeight_pos w)).differentiableAt (by simp)
    have hsum := coverDirichletPair_sum_right Finset.univ (kernelTestField f)
      (fun r=>kernelTestField h ∘ euclideanAction (kernelCorrespondenceMatrix g r))
      (hyperbolicEuclideanCoordinates w) (fun r _=>hd r)
    simp only [Function.comp_apply] at hsum
    rw [hsum]
    apply Finset.sum_congr rfl
    intro r _
    rw [integralCoverFiberPoint_rep,kernelCorrespondencePair_projection,
      kernelCorrespondencePairLift_kernel]
    rfl

lemma kernelCorrespondenceForm_integral :
    kernelDirichletForm f (kernelCorrespondenceTest hHK hJK e g he h)=
      ∫q,kernelCorrespondencePair hHK hJK e g he f h q∂integralQuotientVolume H := by
  unfold kernelDirichletForm
  simp_rw [kernelCorrespondencePair_trace]
  exact integralCoverTraceFunction_integral hHK globalKubotaKernel_le_levelThree _
    (kernelCorrespondencePair_measurable hHK hJK e g he f h)
    (by
        apply ((((integralCoverMap_measurePreserving hHK globalKubotaKernel_le_levelThree).integrable_comp_of_integrable
              ((kernelQuotientEnergyDensity_integrable f).smul_measure
                (c:=(H.relIndex globalKubotaKernel)) (by simp))).add ((integralConjugateMap_measurePreserving e g he
              (hHK.trans globalKubotaKernel_le_levelThree) (hJK.trans globalKubotaKernel_le_levelThree)).integrable_comp_of_integrable ((integralCoverMap_measurePreserving hJK globalKubotaKernel_le_levelThree).integrable_comp_of_integrable
                    ((kernelQuotientEnergyDensity_integrable h).smul_measure
                      (c:=(J.relIndex globalKubotaKernel)) (by simp))))).div_const 2).mono' (kernelCorrespondencePair_measurable hHK hJK e g he f h).aestronglyMeasurable
        exact Filter.Eventually.of_forall (by
            intro q
            induction q using Quotient.inductionOn with
            | _ w =>
              have hf := (kernelTestField_contDiffAt f (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w)).differentiableAt (by simp)
              have hb := coverDirichletPair_norm_le (kernelTestField f) (kernelTestField h ∘ euclideanAction g)
                (hyperbolicEuclideanCoordinates w) hf ((kernelTestField_comp_contDiffAt h g (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w)).differentiableAt (by simp))
              rw [coverEnergyDensity_comp g _ _ (hyperbolicHeight_pos w)
                ((kernelTestField_contDiffAt h _ (euclideanAction_positive g _)).differentiableAt (by simp))] at hb
              change ‖kernelCorrespondencePairLift g f h w‖≤
                (kernelTestEnergyDensity f w+kernelTestEnergyDensity h (g•w))/2
              simpa only [kernelCorrespondencePairLift,kernelTestEnergyDensity_eq_cover,euclideanAction,
                euclideanToHyperbolic_coordinates] using hb))

omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePair_conjugate (q) :
    kernelCorrespondencePair hHK hJK e g he f h q=
      star (kernelCorrespondencePair hJK hHK e.symm g⁻¹
        (integralCoverIntertwines_inverse e g he) h f (integralConjugateMap e g he q)) := by
  induction q using Quotient.inductionOn with
  | _ w =>
    change kernelCorrespondencePairLift g f h w=
      star (kernelCorrespondencePairLift g⁻¹ h f (g•w))
    have hf := (kernelTestField_contDiffAt h _ (euclideanAction_positive g (hyperbolicEuclideanCoordinates w))).differentiableAt (by simp)
    have hc := coverDirichletPair_comp g (kernelTestField h) (kernelTestField f ∘ euclideanAction g⁻¹)
      (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w) hf ((kernelTestField_comp_contDiffAt f g⁻¹ _ (euclideanAction_positive g (hyperbolicEuclideanCoordinates w))).differentiableAt (by simp))
    rw [kernelTestField_comp_inverse] at hc
    have hs := congrArg star hc
    have hswap : star (inner ℂ
        (coverGradientAt (kernelTestField h ∘ euclideanAction g) (hyperbolicEuclideanCoordinates w))
        (coverGradientAt (kernelTestField f) (hyperbolicEuclideanCoordinates w)))=
        inner ℂ (coverGradientAt (kernelTestField f) (hyperbolicEuclideanCoordinates w))
          (coverGradientAt (kernelTestField h ∘ euclideanAction g) (hyperbolicEuclideanCoordinates w)) :=
      inner_conj_symm _ _
    rw [coverDirichletPair,hswap] at hs
    simpa only [kernelCorrespondencePairLift,coverDirichletPair,euclideanAction,
      euclideanToHyperbolic_coordinates] using hs

theorem kernelCorrespondenceForm_adjoint :
    kernelDirichletForm f (kernelCorrespondenceTest hHK hJK e g he h)=
      kernelDirichletForm (kernelCorrespondenceTest hJK hHK e.symm g⁻¹
        (integralCoverIntertwines_inverse e g he) f) h := by
  let opposite := kernelCorrespondencePair hJK hHK e.symm g⁻¹
    (integralCoverIntertwines_inverse e g he) h f
  have hm := integralConjugateMap_measurePreserving e g he
    (hHK.trans globalKubotaKernel_le_levelThree) (hJK.trans globalKubotaKernel_le_levelThree)
  rw [kernelCorrespondenceForm_integral]
  calc
    _ = ∫q,star (opposite (integralConjugateMap e g he q))∂integralQuotientVolume H := by
      grind [kernelCorrespondencePair_conjugate]
    _ = ∫q,star (opposite q)∂integralQuotientVolume J := by
      have hh := integral_map («μ»:=integralQuotientVolume H) hm.measurable.aemeasurable
        (continuous_star.measurable.comp (kernelCorrespondencePair_measurable hJK hHK e.symm g⁻¹
              (integralCoverIntertwines_inverse e g he) h f)).aestronglyMeasurable
      rw [hm.map_eq] at hh
      exact hh.symm
    _ = star (∫q,opposite q∂integralQuotientVolume J) := by
      exact integral_conj
    _ = _ := by
      rw [←kernelCorrespondenceForm_integral hJK hHK e.symm g⁻¹
        _,kernelDirichletForm_conj]

end

section

open scoped MatrixGroups

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

lemma kernelCorrespondenceEnergy_pairing_left (u v) :
    inner ℂ (kernelCorrespondenceEnergy hHK hJK e g he u) v=
      inner ℂ u (kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹
        (integralCoverIntertwines_inverse e g he) v) := by
  simpa  using congrArg star (show inner ℂ v (kernelCorrespondenceEnergy hHK hJK e g he u)= inner ℂ (kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) v) u by
      apply congrFun (kernelEnergyGraphCore_dense.equalizer
        (continuous_id.inner continuous_const)
        ((kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹
          (integralCoverIntertwines_inverse e g he)).continuous.inner continuous_const) ?_) v
      funext f
      apply congrFun (kernelEnergyGraphCore_dense.equalizer
        (continuous_const.inner (kernelCorrespondenceEnergy hHK hJK e g he).continuous)
        (continuous_const.inner continuous_id) ?_) u
      funext h
      exact show inner ℂ (kernelEnergyGraphCore f) (kernelCorrespondenceEnergy hHK hJK e g he (kernelEnergyGraphCore h))= inner ℂ (kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) (kernelEnergyGraphCore f)) (kernelEnergyGraphCore h) by
          rw [kernelCorrespondenceEnergy_core,kernelCorrespondenceEnergy_core,
            kernelEnergyGraph_inner,kernelEnergyGraph_inner]
          simp only [kernelEnergyMass_core,kernelEnergyGradient_core,kernelGradientToL2_inner]
          rw [kernelCorrespondenceTest_mass,kernelCorrespondenceTest_mass,
            kernelCorrespondenceL2_pairing,kernelCorrespondenceForm_adjoint])

variable (F : KernelQuotientL2)

theorem kernelCorrespondence_variationalSolution :
    kernelCorrespondenceEnergy hHK hJK e g he (kernelVariationalSolution F)=
      kernelVariationalSolution (kernelCorrespondenceL2 hHK hJK e g he F) := by
  apply kernelVariationalSolution_unique
  intro v
  rw [←kernelEnergyGraph_inner,kernelCorrespondenceEnergy_pairing_left,
    kernelEnergyGraph_inner,kernelVariationalSolution_equation,
    kernelCorrespondenceEnergy_mass]
  exact (show inner ℂ (kernelCorrespondenceL2 hHK hJK e g he F) (OAI.CubicEisenstein.kernelEnergyMass v)= inner ℂ F (kernelCorrespondenceL2 hJK hHK e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) (OAI.CubicEisenstein.kernelEnergyMass v)) by simpa  using congrArg star (kernelCorrespondenceL2_pairing hHK hJK e g he (OAI.CubicEisenstein.kernelEnergyMass v) F)).symm

theorem kernelCorrespondence_variationalResolvent :
    kernelVariationalResolvent (kernelCorrespondenceL2 hHK hJK e g he F)=
      kernelCorrespondenceL2 hHK hJK e g he (kernelVariationalResolvent F) := by
  change kernelEnergyMass (kernelVariationalSolution (kernelCorrespondenceL2 hHK hJK e g he F))=_
  rw [←kernelCorrespondence_variationalSolution,kernelCorrespondenceEnergy_mass]
  rfl

theorem kernelCorrespondence_eigenvector (eigenvalue : ℂ)
    (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph) :
    (kernelCorrespondenceL2 hHK hJK e g he F,
      eigenvalue • kernelCorrespondenceL2 hHK hJK e g he F)∈kernelEnergyLaplacian.graph := by
  simpa  using show (kernelCorrespondenceL2 hHK hJK e g he F, kernelCorrespondenceL2 hHK hJK e g he (eigenvalue • F))∈kernelEnergyLaplacian.graph by
      rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph] at hF ⊢
      rw [←map_add,kernelCorrespondence_variationalResolvent,hF]

end

lemma cuspFrequency_mul_right (h c:Eis) : cuspFrequency (h*c)=cuspFrequency h*eisEmbedding c := by
  unfold cuspFrequency
  grind

lemma cusp_character_continuous (h:Eis) :
    Continuous (fun z =>ShortDraftTrace.breveE (-cuspFrequency h*z)) := by
  change Continuous (fun z=>Complex.exp (2*Real.pi*Complex.I*
    (-cuspFrequency h*z +starRingEnd ℂ (-cuspFrequency h*z))))
  fun_prop

lemma cusp_character_fractional_period (c:Eis) (hc:c≠0) (h q:Eis) (z) :
    ShortDraftTrace.breveE (-cuspFrequency (h*c)*(z+3*eisEmbedding q/eisEmbedding c))=
      ShortDraftTrace.breveE (-cuspFrequency (h*c)*z) := by
  rw [mul_add,AddChar.map_add_eq_mul, show -cuspFrequency (h*c)*(3*eisEmbedding q/eisEmbedding c)= -cuspFrequency h*(3*eisEmbedding q) by
      rw [cuspFrequency_mul_right]
      field_simp [eisEmbedding_ne_zero hc]]
  have hz:ShortDraftTrace.breveE (-cuspFrequency h*(3*eisEmbedding q))=1:=by
    simpa  using cuspFrequency_negative_period h q 0
  grind

lemma cube_upperPoint_continuous (v) (hv:0<v) : Continuous (fun z =>upperPoint z v hv) := by
  let c:ℂ→UpperCoordinates:=fun z=>⟨(z,v),hv⟩
  have hc:Continuous c:=by
    fun_prop
  simpa only [Function.comp_def,c] using continuous_upperCoordinates.comp hc

lemma cubeSource_amplitude_of_eigenrelation (p) (hp:p≠0)
    (hU:∀w,cubeAverage p hp cubicSourceResidualFunction w=
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*cubicSourceResidualFunction w)
    (h:Eis) (v) (hv:0<v) :
    sourceResidualFullModeAmplitude (v/‖eisEmbedding p‖^3) (h*p^3)=
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceResidualFullModeAmplitude v h := by
  apply mul_left_cancel₀ (show ((9*Real.sqrt 3/2:ℝ):ℂ)≠0 by simp)
  calc
    _=_:=(show ∫z in periodDomain,cubeAverage p hp cubicSourceResidualFunction (upperPoint z v hv)* ShortDraftTrace.breveE (-cuspFrequency h*z) = ((9*Real.sqrt 3/2:ℝ):ℂ)*sourceResidualFullModeAmplitude (v/‖eisEmbedding p‖^3) (h*p^3) by
        rw [show ∫z in periodDomain,cubeAverage p hp cubicSourceResidualFunction (upperPoint z v hv)*ShortDraftTrace.breveE (-cuspFrequency h*z) = ∫z in periodDomain,cubicSourceResidualFunction (upperPoint z (v/‖eisEmbedding p‖^3) (div_pos hv (pow_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hp)) 3)))* ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z) by
            have hF := cubicSourceResidualFunction_continuous
            have hperiod := cubicSource_period_three
            let V:=v/‖eisEmbedding p‖^3
            have hV:0<V:=div_pos hv (pow_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hp)) 3)
            let f:ℂ→ℂ:=fun z=>cubicSourceResidualFunction (upperPoint z V hV)
            let H:ℂ→ℂ:=fun z=>cubeAverage p hp cubicSourceResidualFunction (upperPoint z v hv)*ShortDraftTrace.breveE (-cuspFrequency h*z)
            have hf:Continuous f:=hF.comp (cube_upperPoint_continuous V hV)
            have hfperiod (n:Eis) (z:ℂ):f (z+3*eisEmbedding n)=f z:=by
              dsimp [f]
              rw [←complexTranslation_action]
              grind
            have hH:Continuous H:=
              ((cubeAverage_continuous p hp cubicSourceResidualFunction hF).comp (cube_upperPoint_continuous v hv)).mul (cusp_character_continuous h)
            have hHperiod (n:Eis) (z:ℂ):H (z+3*eisEmbedding n)=H z:=by
              dsimp [H]
              rw [←complexTranslation_action,cubeAverage_period_three p hp cubicSourceResidualFunction hperiod,cuspFrequency_negative_period]
            let term (r:Eis⧸Ideal.span {p^3}) (z:ℂ):=
              f (z+3*eisEmbedding (GaussianShiftedPartition.representative (p^3) r)/eisEmbedding (p^3))*
                ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z)
            have hpoint (z:ℂ):H (eisEmbedding (p^3)*z)=
                (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3* ∑' r:Eis⧸Ideal.span {p^3},term r z :=by
              have hphase:ShortDraftTrace.breveE (-cuspFrequency h*(eisEmbedding (p^3)*z))=
                  ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z):=by
                rw [cuspFrequency_mul_right]
                congr 1
                ring
              dsimp only [H,cubeAverage]
              rw [hphase, mul_assoc,←tsum_mul_right]
              congr 1
              apply tsum_congr
              intro r
              rw [cubeAverageMatrix_action]
              congr 2
              apply upperPoint_congr
              · rw [map_pow]
                field_simp [eisEmbedding_ne_zero hp]
              · rfl
            let:Finite (Eis⧸Ideal.span {p^3}):=finite_quotient_span (pow_ne_zero 3 hp)
            let:Fintype (Eis⧸Ideal.span {p^3}):=Fintype.ofFinite _
            have hi (r:Eis⧸Ideal.span {p^3}):IntegrableOn (term r) periodDomain:=by
              apply periodDomain_integrable_of_continuous
              exact (hf.comp (continuous_id.add continuous_const)).mul (cusp_character_continuous _)
            have hterm (r:Eis⧸Ideal.span {p^3}):
                ∫z in periodDomain,term r z =∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z):=
              by
                  have hc := (pow_ne_zero 3 hp)
                  let g:ℂ→ℂ:=fun z=>f z*ShortDraftTrace.breveE (-cuspFrequency (h* p ^ 3)*z)
                  have hg (n:Eis) (z:ℂ):g (z+3*eisEmbedding n)=g z:=by
                    dsimp [g]
                    rw [hfperiod,cuspFrequency_negative_period]
                  have hi:=period_integral_translation g hg (3*eisEmbedding (OAI.GaussianShiftedPartition.representative (p ^ 3) r)/eisEmbedding (p ^ 3))
                  grind [cusp_character_fractional_period]
            have hq: Ideal.absNorm (Ideal.span {p}) ≠0:=by exact_mod_cast (Ideal.absNorm_ne_zero_iff _).mpr (finite_quotient_span hp)
            change ∫z in periodDomain,H z =∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z)
            calc
              _=_:=
                (period_integral_eisenstein_mul H hH.measurable hHperiod (p^3) (pow_ne_zero 3 hp)).symm
              _=_:=by
                simp_rw [hpoint]
                rw [integral_const_mul,show ∫z in periodDomain,∑' r:Eis⧸Ideal.span {p^3},term r z = ∑' r:Eis⧸Ideal.span {p^3},∫z in periodDomain,term r z by
                    simp only [tsum_fintype]
                    exact integral_finsetSum _ (fun r _=>hi r)]
              _=(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3*
                  ∑' (_:Eis⧸Ideal.span {p^3}),∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z) :=by
                congr 1
                exact tsum_congr hterm
              _=_:=by rw [tsum_const,nsmul_eq_mul,show (Nat.card (Eis⧸Ideal.span {p^3}):ℂ)=(Ideal.absNorm (Ideal.span {p}):ℂ)^3 by
                  change (Ideal.absNorm (Ideal.span {p^3}):ℂ)=_
                  simp];field_simp]
        simp_rw [cubicSourceResidualFunction_eq_bessel]
        exact sourceBesselFunction_fourier _ (div_pos hv (pow_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hp)) 3)) _).symm
    _=_:=by
      simp_rw [hU,mul_assoc]
      exact integral_const_mul _ _
    _=_:=by
      simp_rw [cubicSourceResidualFunction_eq_bessel]
      rw [sourceBesselFunction_fourier]
    _=_:=by ring

lemma schlafliBesselK_cubic_ne_zero (x) (hx:0<x) : schlafliBesselK (1/3) x≠0 := by
  have hp:0<(schlafliBesselK (1/3:ℂ) x).re:=
    lt_of_lt_of_le (mul_pos cubicBesselLowerConstant_pos (Real.exp_pos _)) (schlafliBesselK_cubic_lower x hx)
  intro he
  rw [he,Complex.zero_re] at hp
  grind
