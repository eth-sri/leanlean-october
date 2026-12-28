module

public import OAI.NumberTheory.DirichletL.Eisenstein.SeedHeight

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ShortDraftLatticeCount Ideal Set

open scoped Topology Classical

section

open scoped MatrixGroups

lemma periodDomain_unique_translate (z w t) (hz : z∈periodDomain) (hw : w∈periodDomain)
    (ht : t∈periodLattice) (he : z=w+t) : z=w := by
  have hf := ZSpan.fract_add_ZSpan periodBasis w ht
  rwa [←he,(ZSpan.fract_eq_self (b := periodBasis)).mpr hz,
    (ZSpan.fract_eq_self (b := periodBasis)).mpr hw] at hf

def cuspPeriodRegion  :=
  {w | hyperbolicHorizontal w∈periodDomain ∧ 1<hyperbolicHeight w}

lemma kernelProjection_cuspPeriodRegion_injective :
    Set.InjOn (integralOrbitProjection globalKubotaKernel) cuspPeriodRegion := by
  intro u hu v hv he
  obtain ⟨M,hM⟩ := (integralOrbitProjection_eq_iff globalKubotaKernel u v).mp he
  have hMu : integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • v=u := hM
  let N : CubicKubota.levelThree := ⟨M,globalKubotaKernel_le_levelThree M.2⟩
  obtain ⟨z,t,htpos,hvrep⟩ := upperPoint_surjective v
  have hua : u=upperPoint (z+ConcreteTraceCRT.eisEmbedding ((M:SL(2,ActualEisensteinCubic.O)) 0 1)) t htpos := by
    rw [←hMu,←hvrep, show integralComplexMatrix N.1=complexTranslation (ConcreteTraceCRT.eisEmbedding ((N : SL(2,ActualEisensteinCubic.O)) 0 1)) by
        have hc : (N : SL(2,ActualEisensteinCubic.O)) 1 0=0 := (by
              by_contra hn
              have hb := integral_hyperbolicHeight_mul_le_one (M:SL(2,ActualEisensteinCubic.O)) hn v
              rw [hMu] at hb
              nlinarith [hu.2, hv.2])
        have hd : (N : SL(2,ActualEisensteinCubic.O)) 1 1=1 := by
          simpa [row,Matrix.one_apply] using congrFun (row_eq_one_of_lower_left_zero N hc) 1
        have ha : (N : SL(2,ActualEisensteinCubic.O)) 0 0=1 := by
          have hh : (N : SL(2,ActualEisensteinCubic.O)) 0 0 * (N : SL(2,ActualEisensteinCubic.O)) 1 1-
            (N : SL(2,ActualEisensteinCubic.O)) 0 1 * (N : SL(2,ActualEisensteinCubic.O)) 1 0=1 := by
            simpa only [Matrix.det_fin_two] using (N : SL(2,ActualEisensteinCubic.O)).property
          grind
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [complexTranslation,ha,hc,hd],complexTranslation_action]
  have hvl : hyperbolicHorizontal v=z := by rw [←hvrep,hyperbolicHorizontal_upperPoint]
  have hul : hyperbolicHorizontal u=z+ConcreteTraceCRT.eisEmbedding ((M:SL(2,ActualEisensteinCubic.O)) 0 1) := by
    rw [hua,hyperbolicHorizontal_upperPoint]
  obtain ⟨k,hk⟩ := CubicKubota.levelThree_upper N
  have hper : ConcreteTraceCRT.eisEmbedding ((M:SL(2,ActualEisensteinCubic.O)) 0 1)∈periodLattice := by
    change ConcreteTraceCRT.eisEmbedding (N.1 0 1)∈periodLattice
    rw [hk,map_mul,map_ofNat]
    exact three_embedding_mem k
  have hehor : hyperbolicHorizontal u=hyperbolicHorizontal v :=
    periodDomain_unique_translate _ _ _ hu.1 hv.1 hper (by grind)
  grind

variable (a b : ℝ)

def cuspPeriodStrip  :=
  {w | hyperbolicHorizontal w∈periodDomain ∧ hyperbolicHeight w∈Set.Icc a b}

lemma cuspPeriodStrip_measurable : MeasurableSet (cuspPeriodStrip a b) :=
  (periodDomain_measurable.preimage hyperbolicHorizontal_continuous.measurable).inter
    (measurableSet_Icc.preimage hyperbolicHeight_continuous.measurable)

variable (ha : 1<a)
include ha

lemma kernelProjection_cuspPeriodStrip_injective :
    Set.InjOn (integralOrbitProjection globalKubotaKernel) (cuspPeriodStrip a b) := by
  apply kernelProjection_cuspPeriodRegion_injective.mono
  intro w hw
  exact ⟨hw.1,ha.trans_le hw.2.1⟩

lemma kernelProjection_cuspPeriodStrip_measurePreserving :
    MeasurePreserving (integralOrbitProjection globalKubotaKernel)
      (hyperbolicVolume.restrict (cuspPeriodStrip a b))
      ((integralQuotientVolume globalKubotaKernel).restrict
        (integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip a b)) :=
  kernelProjection_measurePreserving_on _ (cuspPeriodStrip_measurable a b)
    (kernelProjection_cuspPeriodStrip_injective a b ha)

end

def kernelCuspStripSet : Set KernelQuotient :=
  integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip 5 6

lemma kernelCuspStripSet_measurable : MeasurableSet kernelCuspStripSet :=
  (cuspPeriodStrip_measurable 5 6).image_of_continuousOn_injOn
    (continuous_integralOrbitProjection globalKubotaKernel).continuousOn
    (kernelProjection_cuspPeriodStrip_injective 5 6 (by norm_num))

def kernelCuspStripAverage : KernelQuotientL2→L[ℂ]ℂ :=
  innerSL ℂ (indicatorConstLp 2 kernelCuspStripSet_measurable
    (measure_ne_top (integralQuotientVolume globalKubotaKernel) _) 1)

section
variable (F : KernelQuotientL2)

lemma kernelCuspStripAverage_apply :
    kernelCuspStripAverage F=∫q in kernelCuspStripSet,F q∂integralQuotientVolume globalKubotaKernel :=
  L2.inner_indicatorConstLp_one kernelCuspStripSet_measurable
    (measure_ne_top (integralQuotientVolume globalKubotaKernel) _) F

lemma kernelCuspStripAverage_hyperbolic :
    kernelCuspStripAverage F=∫w in cuspPeriodStrip 5 6,
      F (integralOrbitProjection globalKubotaKernel w)∂hyperbolicVolume := by
  rw [kernelCuspStripAverage_apply]
  have hm := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)
  have hh := (Lp.aestronglyMeasurable F).mono_measure (Measure.restrict_le_self (s := kernelCuspStripSet))
  change AEStronglyMeasurable F ((integralQuotientVolume globalKubotaKernel).restrict
    (integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip 5 6)) at hh
  change ∫q in integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip 5 6,
    F q∂integralQuotientVolume globalKubotaKernel =_
  rw [←hm.map_eq] at hh ⊢
  exact integral_map hm.measurable.aemeasurable hh

end

def kernelCuspAverageCompact  :=
  {q | kernelQuotientBarrier 2 3 q≤6}

lemma kernelCuspAverageCompact_isCompact : IsCompact kernelCuspAverageCompact :=
  kernelBarrier_sublevel_isCompact 6

lemma kernelCuspStripSet_subset_compact : kernelCuspStripSet⊆kernelCuspAverageCompact := by
  rintro q ⟨w,hw,rfl⟩
  obtain ⟨z,v,hv,rfl⟩ := upperPoint_surjective w
  have hfive : 5≤v := by simpa only [hyperbolicHeight_upperPoint] using hw.2.1
  change cuspBarrier 2 3 (upperPoint z v hv)≤6
  simpa  using (cuspBarrier_high 2 3 (by norm_num) (by norm_num) 1 z v hv (by linarith)).le.trans (by simpa only [hyperbolicHeight_upperPoint] using hw.2.2)

lemma kernelCuspStripAverage_restrict (F) :
    kernelCuspStripAverage (kernelMassRestrictionCLM kernelCuspAverageCompact
      kernelCuspAverageCompact_isCompact.measurableSet F)=kernelCuspStripAverage F := by
  rw [kernelCuspStripAverage_apply,kernelCuspStripAverage_apply]
  apply setIntegral_congr_ae kernelCuspStripSet_measurable
  filter_upwards [kernelMassRestriction_coe kernelCuspAverageCompact
    kernelCuspAverageCompact_isCompact.measurableSet F] with q hq
  intro hmem
  exact hq.trans (Set.indicator_of_mem (kernelCuspStripSet_subset_compact hmem) F)

section
variable (a b : ℝ) (ha : 0<a) (hab : a<b)

def kernelCuspAverageFamily (s)  :=
  kernelCuspStripAverage
    (kernelLocalCorrectedSeed kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab s)

lemma kernelCuspAverageFamily_residue_limit :
    Tendsto (fun s => (s-4/3)*kernelCuspAverageFamily a b ha hab s)
      (𝓝[≠] (4/3)) (𝓝 (kernelCuspStripAverage (kernelEisensteinResidueVector a b ha hab))) := by
  have hh := kernelCuspStripAverage.continuous.continuousAt.tendsto.comp
    (kernelLocalCorrectedSeed_residue_limit kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab)
  simpa only [Function.comp_def,map_smul,smul_eq_mul,kernelCuspStripAverage_restrict,kernelCuspAverageFamily] using hh

lemma kernelCuspAverageFamily_actual_integral (s) :
    kernelCuspAverageFamily a b ha hab s=∫w in cuspPeriodStrip 5 6,
      kernelCorrectedSeed a b ha hab s (integralOrbitProjection globalKubotaKernel w)∂hyperbolicVolume := by
  rw [kernelCuspAverageFamily,kernelCuspStripAverage_hyperbolic]
  apply integral_congr_ae
  filter_upwards [(kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)).quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (kernelLocalCorrectedSeed_ae_eq kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab s) (s := kernelCuspStripSet)),ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  exact hw.trans (Set.indicator_of_mem (kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩) _)

end

def spatialComplexSplit  :=
  spatialHeightSplit.trans ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi.symm)

lemma spatialComplexSplit_fst (p) : (spatialComplexSplit p).1=p 2 := rfl

lemma spatialComplexSplit_preserves_volume : MeasurePreserving spatialComplexSplit volume volume :=
  ((MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi.symm).comp
    spatialHeightSplit_preserves_volume

lemma spatialComplexSplit_coordinates (w) :
    spatialComplexSplit (hyperbolicEuclideanCoordinates w)=
      (hyperbolicHeight w,hyperbolicHorizontal w) := by
  apply Prod.ext
  · rfl
  · exact Complex.re_add_im _

def cuspCoordinateLift (q)  :=
  euclideanToHyperbolic (spatialComplexSplit.symm q)

lemma cuspCoordinateLift_positive (v) (z) (hv : 0<v) :
    cuspCoordinateLift (v,z)=upperPoint z v hv := by
  have he' := congrArg spatialComplexSplit.symm (show spatialComplexSplit (hyperbolicEuclideanCoordinates (upperPoint z v hv))=(v,z) by simp only [spatialComplexSplit_coordinates,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint])
  rw [spatialComplexSplit.symm_apply_apply] at he'
  rw [cuspCoordinateLift,←he',euclideanToHyperbolic_coordinates]

def cuspEuclideanStrip  :=
  spatialComplexSplit ⁻¹' Set.Icc 5 6 ×ˢ periodDomain

lemma cuspEuclideanStrip_measurable : MeasurableSet cuspEuclideanStrip :=
  spatialComplexSplit.measurable (measurableSet_Icc.prod periodDomain_measurable)

lemma cuspEuclideanStrip_positive : cuspEuclideanStrip⊆euclideanUpperHalf := by
  intro p hp
  have hh : 5≤p 2 := hp.1.1
  change 0<p 2
  linarith

lemma cuspEuclideanStrip_preimage :
    hyperbolicEuclideanCoordinates ⁻¹' cuspEuclideanStrip=cuspPeriodStrip 5 6 := by
  ext w
  change spatialComplexSplit (hyperbolicEuclideanCoordinates w)∈ Set.Icc 5 6 ×ˢ periodDomain ↔ _
  rw [spatialComplexSplit_coordinates]
  exact and_comm

lemma cuspPeriodStrip_integral_coordinates (g : HyperbolicSpace→ℂ)
    (hg : AEStronglyMeasurable g hyperbolicVolume)
    (hint : IntegrableOn (fun q => g (cuspCoordinateLift q)/ q.1 ^3)
      (Set.Icc 5 6 ×ˢ periodDomain) volume) :
    ∫w in cuspPeriodStrip 5 6,g w∂hyperbolicVolume =
      ∫v in Set.Icc 5 6,(∫z in periodDomain,g (cuspCoordinateLift (v,z)))/ v ^3 := by
  have hm := euclideanToHyperbolic_measurePreserving_on cuspEuclideanStrip
    cuspEuclideanStrip_measurable cuspEuclideanStrip_positive
  rw [cuspEuclideanStrip_preimage] at hm
  have hh := hg.mono_measure (Measure.restrict_le_self (s := cuspPeriodStrip 5 6))
  rw [show ∫w in cuspPeriodStrip 5 6,g w∂hyperbolicVolume = ∫p in cuspEuclideanStrip,g _∂hyperbolicEuclideanVolume by
      rw [←hm.map_eq] at hh ⊢
      exact integral_map hm.measurable.aemeasurable hh,hyperbolicEuclidean_setIntegral_complex cuspEuclideanStrip
    cuspEuclideanStrip_measurable cuspEuclideanStrip_positive]
  have hsplit := spatialComplexSplit.measurableEmbedding.setIntegral_map
    (fun q => g (cuspCoordinateLift q)/q.1^3)
    (Set.Icc (5:ℝ) 6 ×ˢ periodDomain) («μ» := volume)
  rw [spatialComplexSplit_preserves_volume.map_eq] at hsplit
  rw [show ∫p in cuspEuclideanStrip,g _/ p 2 ^3 = ∫q in Set.Icc (5:ℝ) 6 ×ˢ periodDomain,g (cuspCoordinateLift q)/q.1^3 by
      rw [hsplit]
      simp only [cuspEuclideanStrip,cuspCoordinateLift,spatialComplexSplit.symm_apply_apply,
        spatialComplexSplit_fst]]
  change ∫q in Set.Icc (5:ℝ) 6 ×ˢ periodDomain,
    g _/q.1^3 ∂ volume.prod volume =_
  rw [setIntegral_prod _ hint]
  congr 1
  ext v
  exact integral_div ((v:ℂ)^3) (fun z => g _)

lemma hyperbolicEisenstein_continuous (s) (hs : 2<s.re) :
    Continuous (hyperbolicEisenstein s) := by
  convert (show Continuous (fun p : UpperCoordinates => upperEisenstein p.1.1 p.1.2 p.2 s) by
      apply continuous_iff_continuousAt.mpr
      intro p
      exact ContinuousAt.comp (f := fun q => (q,s))
        (upperEisenstein_joint_continuousAt (p,s) hs) (continuousAt_id.prodMk continuousAt_const)).comp hyperbolicCoordinates_continuous using 1
  ext w
  obtain ⟨z,v,hv,rfl⟩ := upperPoint_surjective w
  simp only [Function.comp_def,hyperbolicEisenstein_upperPoint,hyperbolicCoordinates,
    hyperbolicHorizontal_upperPoint,hyperbolicHeight_upperPoint]

lemma spatialComplexSplit_symm_eq (q) :
    spatialComplexSplit.symm q=WithLp.toLp 2 ![q.2.re,q.2.im,q.1] := by
  apply spatialComplexSplit.injective
  rw [spatialComplexSplit.apply_symm_apply]
  apply Prod.ext
  · rfl
  · exact (Complex.re_add_im q.2).symm

lemma spatialComplexSplit_symm_continuous : Continuous spatialComplexSplit.symm := by
  change Continuous (fun q => spatialComplexSplit.symm q)
  simp_rw [spatialComplexSplit_symm_eq]
  fun_prop

lemma cuspCoordinateLift_continuousAt (q) (hq : 0<q.1) :
    ContinuousAt cuspCoordinateLift q := (euclideanToHyperbolic_contMDiffAt _ (by positivity)).continuousAt.comp
    spatialComplexSplit_symm_continuous.continuousAt

lemma cuspCoordinateLift_weighted_integrable (g : HyperbolicSpace→ℂ) (hg : Continuous g) :
    IntegrableOn (fun q => g (cuspCoordinateLift q)/ q.1 ^3)
      (Set.Icc 5 6 ×ˢ periodDomain) volume := by
  let radiusBound : ℝ := ∑i,‖periodBasis i‖
  apply ((show ContinuousOn (fun q : ℝ × ℂ => g (cuspCoordinateLift q)/(q.1:ℂ)^3) (Set.Icc 5 6 ×ˢ Metric.closedBall 0 radiusBound) by
      intro q hq
      have hpos : 0<q.1 := by grind
      exact ((hg.continuousAt.comp (cuspCoordinateLift_continuousAt q hpos)).div
        ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.pow 3)
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne'))).continuousWithinAt).integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
  intro q hq
  refine ⟨hq.1,?_⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using norm_mem_periodDomain q.2 hq.2

section
variable (s : ℂ)

def cuspMainHeightFactor  :=
  (6 ^(s-2)- 5 ^(s-2))/(s-2)

def cuspScatterHeightFactor  :=
  (5 ^(-s)- 6 ^(-s))/s

lemma cuspHeightPower_integrable :
    IntegrableOn (fun v : ℝ => (v:ℂ)^s) (Set.Icc 5 6) volume := by
  apply ContinuousOn.integrableOn_Icc
  intro v hv
  exact (Complex.continuousAt_ofReal_cpow_const v s (Or.inr (by grind))).continuousWithinAt

lemma cuspScatterHeightFactor_integral (hs : s≠0) :
    ∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(-s-1) =cuspScatterHeightFactor s := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num), integral_cpow (Or.inr ⟨by grind,by norm_num⟩)]
  change (6^(-s-1+1)-5^(-s-1+1))/(-s-1+1)=_
  rw [show -s-1+1=-s by ring,cuspScatterHeightFactor]
  ring

lemma cuspMainHeightFactor_differentiableAt (hs : s≠2) :
    DifferentiableAt ℂ cuspMainHeightFactor s := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => z-2) s := differentiableAt_id.sub_const 2
  exact ((hd.const_cpow (Or.inl (by norm_num))).sub
    (hd.const_cpow (Or.inl (by norm_num)))).div hd (sub_ne_zero.mpr hs)

lemma cuspScatterHeightFactor_differentiableAt (hs : s≠0) :
    DifferentiableAt ℂ cuspScatterHeightFactor s := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => -z) s := differentiableAt_id.neg
  exact ((hd.const_cpow (Or.inl (by norm_num))).sub
    (hd.const_cpow (Or.inl (by norm_num)))).div differentiableAt_id hs

def cuspConstantAverage  :=
  (9*Real.sqrt 3/2:ℝ) *(cuspMainHeightFactor s+
    Real.pi /(s-1) *scatteringCoefficient s 0*cuspScatterHeightFactor s)

lemma hyperbolicEisenstein_cusp_average_eq (hs : 2<s.re) :
    ∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume =
      cuspConstantAverage s := by
  rw [show ∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume = ∫v in Set.Icc (5:ℝ) 6, ((v:ℂ)^s+(v:ℂ)^(2-s)*((Real.pi:ℂ)/(s-1))*scatteringCoefficient s 0)* ((9*Real.sqrt 3/2:ℝ):ℂ) /(v:ℂ)^3 by
      rw [cuspPeriodStrip_integral_coordinates _
        (hyperbolicEisenstein_continuous s hs).aestronglyMeasurable
        (cuspCoordinateLift_weighted_integrable _ (hyperbolicEisenstein_continuous s hs))]
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      have hpos : 0<v := by grind
      dsimp only
      rw [show ∫z in periodDomain,hyperbolicEisenstein s (cuspCoordinateLift (v,z)) = eisensteinFourierCoefficient v hpos s 0*(9*Real.sqrt 3/2:ℝ) by
          simp_rw [cuspCoordinateLift_positive v _ hpos,hyperbolicEisenstein_upperPoint]
          rw [eisensteinFourierCoefficient]
          simp only [cuspFrequency,map_zero,zero_div,neg_zero,zero_mul,
            AddChar.map_zero_eq_one,mul_one]
          simp,eisensteinConstantCoefficient_formula v hpos s hs], show ∫v in Set.Icc (5:ℝ) 6, ((v:ℂ)^s+(v:ℂ)^(2-s)*((Real.pi:ℂ)/(s-1))*scatteringCoefficient s 0)* ((9*Real.sqrt 3/2:ℝ):ℂ) /(v:ℂ)^3 = ∫v in Set.Icc (5:ℝ) 6,((9*Real.sqrt 3/2:ℝ):ℂ)* ((v:ℂ)^(s-3)+ (Real.pi:ℂ)/(s-1) *scatteringCoefficient s 0 *(v:ℂ)^(-s-1)) by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      have hv0 : (v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by grind)
      have h1 : (v:ℂ)^(s-3)=(v:ℂ)^s/(v:ℂ)^3 := by
        rw [Complex.cpow_sub _ _ hv0]
        simp
      have h2 : (v:ℂ)^(-s-1)=(v:ℂ)^(2-s)/(v:ℂ)^3 := by
        rw [show -s-1= 2-s -3 by ring,Complex.cpow_sub _ _ hv0]
        simp
      grind,integral_const_mul,integral_add (cuspHeightPower_integrable _)
    ((cuspHeightPower_integrable _).const_mul _),integral_const_mul,
    show ∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(s-3) =cuspMainHeightFactor s by
        have hs : s≠2 := (by
              intro he
              subst s
              norm_num at hs)
        rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num), integral_cpow (Or.inr ⟨by grind,by norm_num⟩)]
        rw [show s-3+1=s-2 by ring]
        rfl,cuspScatterHeightFactor_integral s (by
        intro he
        subst s
        norm_num at hs)]
  rfl

lemma cuspConstantAverage_differentiableAt (hs : 4/3<s.re) (hs2 : s≠2) :
    DifferentiableAt ℂ cuspConstantAverage s := by
  have hs1 : s≠1 := by intro he; subst s; norm_num at hs
  exact ((cuspMainHeightFactor_differentiableAt s hs2).add
    ((((differentiableAt_const (Real.pi:ℂ)).div (differentiableAt_id.sub_const 1)
      (sub_ne_zero.mpr hs1)).mul ((show DifferentiableAt ℂ (fun z => arithmeticDirichletSeries z 0) s by
          let a : ℝ := (4/3+s.re)/2
          have has : a<s.re := by grind
          have hopen : IsOpen {z : ℂ | a<z.re} := isOpen_lt continuous_const Complex.continuous_re
          exact ((show DifferentiableOn ℂ (fun z => arithmeticDirichletSeries z 0) {z : ℂ | a<z.re} by
              apply Complex.differentiableOn_tsum_of_summable_norm (constantDirichlet_summable_norm a (by simpa using by grind))
                (fun c => (show Differentiable ℂ (fun s : ℂ => arithmeticDirichletTerm s 0 c) by
                    by_cases hc : c.1=0
                    · simp only [arithmeticDirichletTerm,ite_eq_left hc]
                      exact differentiable_const _
                    · simp only [arithmeticDirichletTerm,ite_eq_right hc]
                      exact (differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (OAI.ConcreteTraceCRT.eisEmbedding_ne_zero hc)))))).mul_const _).differentiableOn) hopen
              intro c z hz
              exact constantDirichletTerm_norm_mono a z hz.le c) s has).differentiableAt (hopen.mem_nhds has)).div_const _)).mul
      (cuspScatterHeightFactor_differentiableAt s (by
          intro he
          subst s
          norm_num at hs)))).const_mul _

end

lemma cuspScatterHeightFactor_center_re_pos :
    0<(cuspScatterHeightFactor (4/3)).re := by
  have h5 := Complex.ofReal_cpow (by norm_num : (0:ℝ)≤5) (-(4/3:ℝ))
  have h6 := Complex.ofReal_cpow (by norm_num : (0:ℝ)≤6) (-(4/3))
  norm_num only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat] at h5 h6
  rw [show cuspScatterHeightFactor (4/3)= ((5^(-(4/3:ℝ))-6^(-(4/3:ℝ)))/(4/3:ℝ):ℝ) by
      rw [cuspScatterHeightFactor,←h5,←h6]
      push_cast
      rfl,Complex.ofReal_re]
  apply div_pos
  · exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))
  · norm_num

def cuspConstantAverageResidue  :=
  (9*Real.sqrt 3/2:ℝ) *(3* Real.pi)*constantArithmeticResidue*
    cuspScatterHeightFactor (4/3)

lemma cuspConstantAverageResidue_ne_zero : cuspConstantAverageResidue≠0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero cusp_volume_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      constantArithmeticResidue_ne_zero
  · intro he
    have hh := cuspScatterHeightFactor_center_re_pos
    rw [he,Complex.zero_re] at hh
    grind

section
variable (a b : ℝ) (ha : 0<a) (hab : a<b) (s : ℂ)

lemma kernelCuspAverageFamily_analyticAt_of_isUnit (hs : IsUnit (kernelSpectralFormOperator (kernelEisensteinSpectralParameter s))) :
    AnalyticAt ℂ (kernelCuspAverageFamily a b ha hab) s := (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := ℂ)
    kernelCuspStripAverage _).comp_of_eq (((kernelLocalSeedL2_entire kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha).analyticAt s).add
          ((ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := KernelQuotientL2)
            (kernelMassRestrictionCLM kernelCuspAverageCompact kernelCuspAverageCompact_isCompact.measurableSet)
            (kernelEisensteinL2Correction a b ha hab s)).comp_of_eq (((ContinuousLinearMap.apply ℂ KernelQuotientL2).analyticAt_bilinear
                  (kernelL2Defect a b ha hab s,kernelEisensteinResolvent s)).comp₂
                  ((kernelL2Defect_entire a b ha hab).analyticAt s)
                  ((show AnalyticAt ℂ kernelSpectralResolvent (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) by
                          exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ)
                            (E := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
                            (F := KernelQuotientL2→L[ℂ]KernelQuotientL2) kernelL2SandwichCLM
                              (Ring.inverse (kernelSpectralFormOperator (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s)))).comp_of_eq
                            (kernelSpectralFormInverse_analyticAt_of_isUnit (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) hs) rfl).comp_of_eq
                      (by unfold kernelEisensteinSpectralParameter; fun_prop) rfl)) rfl)) rfl

lemma kernelCuspAverageFamily_analyticAt_nonreal (hs : s.re≠1) (hi : s.im≠0) :
    AnalyticAt ℂ (kernelCuspAverageFamily a b ha hab) s :=
  kernelCuspAverageFamily_analyticAt_of_isUnit a b ha hab s
    (kernelSpectralFormOperator_isUnit_nonreal _ (kernelEisensteinSpectralParameter_nonreal s hs hi))

end

def cuspUpperParameterRegion : Set ℂ := {s | 4/3 <s.re ∧ 0<s.im}

lemma cuspUpperParameterRegion_convex : Convex ℝ cuspUpperParameterRegion :=
  ((convex_Ioi (4/3)).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioi 0).linear_preimage Complex.imCLM.toLinearMap)

lemma kernelCuspAverageFamily_eq_real_of_upper (a b) (ha : 0<a) (hab : a<b)
    (hupper : Set.EqOn (kernelCuspAverageFamily a b ha hab) cuspConstantAverage cuspUpperParameterRegion)
    (x) (hx : (4/3:ℝ)<x) (hx2 : x≠2)
    (hunit : IsUnit (kernelSpectralFormOperator (kernelEisensteinSpectralParameter x))) :
    kernelCuspAverageFamily a b ha hab x =cuspConstantAverage x := by
  have hpath : Tendsto (fun t : ℝ => (x:ℂ)+(t:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 x) := by
    simpa  using ((show Continuous (fun t : ℝ => (x:ℂ)+(t:ℂ)*Complex.I) by fun_prop).tendsto 0).mono_left (show 𝓝[>] 0≤𝓝 0 from nhdsWithin_le_nhds)
  have hright := (cuspConstantAverage_differentiableAt _ hx (by exact_mod_cast hx2)).continuousAt.tendsto.comp hpath
  exact tendsto_nhds_unique_of_eventuallyEq ((kernelCuspAverageFamily_analyticAt_of_isUnit a b ha hab _ hunit).continuousAt.tendsto.comp hpath) hright (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0<t at ht
      apply hupper
      simpa only [cuspUpperParameterRegion,Set.mem_ofPred_eq,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_im,
        Complex.mul_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one] using And.intro hx ht)

lemma realAbove_tendsto_complex_punctured :
    Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (4/3)) (𝓝[≠] (4/3)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · convert Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1 ; norm_num
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro he
    have hh := congrArg Complex.re he
    norm_num at hh
    grind

variable (a b : ℝ) (ha : 0<a) (hab : a<b) (hoverlap : ∀s : ℂ,4<s.re → 0<s.im → kernelCuspAverageFamily a b ha hab s= ∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume)
include hoverlap

lemma kernelEisensteinResidueVector_average_of_overlap :
    kernelCuspStripAverage (kernelEisensteinResidueVector a b ha hab)=cuspConstantAverageResidue := by
  have hupper := by
      have hleft : AnalyticOnNhd ℂ (kernelCuspAverageFamily a b ha hab) cuspUpperParameterRegion := by
        intro s hs
        exact kernelCuspAverageFamily_analyticAt_nonreal a b ha hab s (by linarith [hs.1]) hs.2.ne'
      have hV : IsOpen {s : ℂ | 4<s.re ∧ 0<s.im} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_const Complex.continuous_im)
      exact hleft.eqOn_of_preconnected_of_eventuallyEq (by
          apply (Complex.analyticOnNhd_iff_differentiableOn ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt continuous_const Complex.continuous_im))).mpr
          intro s hs
          apply (cuspConstantAverage_differentiableAt s hs.1 _).differentiableWithinAt
          intro he
          subst s
          norm_num [cuspUpperParameterRegion] at hs)
        cuspUpperParameterRegion_convex.isPreconnected (show 5+Complex.I ∈cuspUpperParameterRegion by norm_num [cuspUpperParameterRegion]) (show kernelCuspAverageFamily a b ha hab =ᶠ[𝓝 (5+Complex.I)] cuspConstantAverage by
            filter_upwards [hV.mem_nhds (by norm_num)] with s hs
            grind [hyperbolicEisenstein_cusp_average_eq])
  have hunit := realAbove_tendsto_complex_punctured.eventually (by
      filter_upwards [(show ∀ᶠ s : ℂ in 𝓝 (4/3), IsUnit (kernelRegularPencil (kernelEisensteinSpectralParameter s)) by
          exact (show ContinuousAt kernelEisensteinSpectralParameter (4/3) by
              unfold kernelEisensteinSpectralParameter
              fun_prop).eventually (by
              rw [kernelEisensteinSpectralParameter_center]
              exact kernelRegularPencil_eventually_isUnit)).filter_mono nhdsWithin_le_nhds,
        eventually_ne_nhdsWithin (show 4/3 ≠2/3 by norm_num),self_mem_nhdsWithin] with s hs htwo hfour
      apply kernelSpectralFormOperator_isUnit_near _ _ hs
      intro he
      rcases mul_eq_zero.mp (by
          rw [show (s-4/3)*(s-2/3)= 8/9 -kernelEisensteinSpectralParameter s by
              unfold kernelEisensteinSpectralParameter
              ring,he,sub_self]) with h | h
      · exact hfour (sub_eq_zero.mp h)
      · exact htwo (sub_eq_zero.mp h))
  have hlt : ∀ᶠx : ℝ in 𝓝[>] (4/3),x<2 := by
    have hh : ∀ᶠx : ℝ in 𝓝 (4/3),x<2 := Iio_mem_nhds (by norm_num)
    exact hh.filter_mono nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq ((kernelCuspAverageFamily_residue_limit a b ha hab).comp realAbove_tendsto_complex_punctured) (by
      have harg : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (4/3:ℝ)) (𝓝 (4/3:ℂ)) := by
        convert Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1 ; norm_num
      have hlinear := harg.sub_const (4/3:ℂ)
      norm_num only [sub_self] at hlinear
      have hall := ((hlinear.mul ((cuspMainHeightFactor_differentiableAt (4/3:ℂ) (by norm_num)).continuousAt.tendsto.comp harg)).add
        (((show Tendsto (fun x : ℝ => Real.pi/((x:ℂ)-1)) (𝓝[>] (4/3:ℝ)) (𝓝 (3*Real.pi)) by
            convert tendsto_const_nhds.div (harg.sub_const 1) (by norm_num) using 1
            ring_nf).mul scatteringCoefficient_zero_oneSidedResidue).mul ((cuspScatterHeightFactor_differentiableAt (4/3:ℂ) (by norm_num)).continuousAt.tendsto.comp harg))).const_mul
          ((9*Real.sqrt 3/2:ℝ):ℂ)
      convert hall using 1
      · ext x
        dsimp only [cuspConstantAverage,Function.comp_def]
        ring
      · simp only [zero_mul,zero_add,cuspConstantAverageResidue]
        ring_nf) (show (fun x : ℝ => ((x:ℂ)-4/3)*kernelCuspAverageFamily a b ha hab (x:ℂ)) =ᶠ[𝓝[>] (4/3)] fun x => (x-4/3)*cuspConstantAverage (x:ℂ) by
      filter_upwards [self_mem_nhdsWithin,hunit,hlt] with x hx hux hxx
      rw [kernelCuspAverageFamily_eq_real_of_upper a b ha hab hupper x hx hxx.ne hux])

lemma kernelEisensteinResidueVector_ne_zero_of_overlap :
    kernelEisensteinResidueVector a b ha hab≠0 := by
  intro he
  have hh := kernelEisensteinResidueVector_average_of_overlap a b ha hab hoverlap
  rw [he,map_zero] at hh
  exact cuspConstantAverageResidue_ne_zero hh.symm
