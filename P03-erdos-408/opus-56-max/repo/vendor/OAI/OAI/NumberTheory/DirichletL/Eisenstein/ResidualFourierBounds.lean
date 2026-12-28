module

public import OAI.NumberTheory.DirichletL.Eisenstein.GaussFactorization
public import OAI.NumberTheory.DirichletL.Reciprocity.KubotaCharacter

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex Ideal Set

open scoped Topology Classical

section
variable (a b : ℝ)

lemma cuspHeightFourierTest_memLp (ha : 0<a)
    (ρ) (h : ActualEisensteinCubic.O) :
    MemLp (fun w => star (cuspWeightedFourierPhase ρ h w)) 2
      (hyperbolicVolume.restrict (cuspPeriodStrip a b)) := by
  let := cuspPeriodStripFiniteVolume a b ha
  apply MemLp.of_bound (cuspWeightedFourierPhase_continuous ρ h).star.aestronglyMeasurable ‖ρ‖
  exact Eventually.of_forall (fun w => by rw [norm_star]; exact cuspWeightedFourierPhase_bound ρ h w)

section
variable (ha : 0<a) (ρ : BoundedContinuousFunction ℝ ℂ) (h : ActualEisensteinCubic.O)

def cuspHeightFourierTestL2 : CuspHeightStripL2 a b :=
  (cuspHeightFourierTest_memLp a b ha ρ h).toLp (fun w => star (cuspWeightedFourierPhase ρ h w))

def kernelCuspHeightFourier : KernelQuotientL2→L[ℂ]ℂ :=
  (innerSL ℂ (cuspHeightFourierTestL2 a b ha ρ h)).comp (kernelCuspHeightPullback a b ha)

section
variable (F : KernelQuotientL2)

lemma kernelCuspHeightFourier_integral :
    kernelCuspHeightFourier a b ha ρ h F=∫w in cuspPeriodStrip a b,
      F (integralOrbitProjection globalKubotaKernel w)*cuspWeightedFourierPhase ρ h w∂hyperbolicVolume := by
  change inner ℂ (cuspHeightFourierTestL2 a b ha ρ h) (kernelCuspHeightPullback a b ha F)=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (cuspHeightFourierTest_memLp a b ha ρ h),
    kernelCuspHeightPullback_ae a b ha F] with w hw hp
  rw [RCLike.inner_apply,cuspHeightFourierTestL2,hw,hp]
  simp

lemma kernelCuspHeightFourier_restrict :
    kernelCuspHeightFourier a b ha ρ h (kernelMassRestrictionCLM (cuspHeightQuotientCompact a b)
      (cuspHeightQuotientCompact_isCompact a b ha).measurableSet F)=kernelCuspHeightFourier a b ha ρ h F := by
  rw [kernelCuspHeightFourier_integral,kernelCuspHeightFourier_integral]
  apply integral_congr_ae
  filter_upwards [(kernelCuspHeight_quasiMeasurePreserving a b ha).ae_eq_comp
        (kernelMassRestriction_coe (cuspHeightQuotientCompact a b) (cuspHeightQuotientCompact_isCompact a b ha).measurableSet F),ae_restrict_mem (cuspPeriodStrip_measurable a b)] with w hw hwm
  exact congrArg (fun z => z*cuspWeightedFourierPhase ρ h w)
    (hw.trans (Set.indicator_of_mem (cuspPeriodStrip_image_subset a b ha ⟨w,hwm,rfl⟩) _))

end

section
variable (s : ℂ)

def kernelCuspHeightFourierFamily : ℂ :=
  kernelCuspHeightFourier a b ha ρ h
    (kernelLocalCorrectedSeed (cuspHeightQuotientCompact a b) (cuspHeightQuotientCompact_isCompact a b ha)
      2 3 (by norm_num) (by norm_num) s)

lemma kernelCuspHeightFourierFamily_analyticAt_nonreal (hs : s.re≠1) (hi : s.im≠0) :
    AnalyticAt ℂ (kernelCuspHeightFourierFamily a b ha ρ h) s := (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := ℂ)
    (kernelCuspHeightFourier a b ha ρ h) _).comp_of_eq
      (kernelLocalCorrectedSeed_analyticAt_nonreal (cuspHeightQuotientCompact a b)
        (cuspHeightQuotientCompact_isCompact a b ha) 2 3 (by norm_num) (by norm_num) s hs hi) rfl

end

lemma kernelCuspHeightFourierFamily_residue_limit :
    Tendsto (fun s => (s-4/3)*kernelCuspHeightFourierFamily a b ha ρ h s)
      (𝓝[≠] (4/3)) (𝓝 (kernelCuspHeightFourier a b ha ρ h cubicEisensteinResidue)) := by
  have hh := (kernelCuspHeightFourier a b ha ρ h).continuous.continuousAt.tendsto.comp
    (cubicEisensteinResidue_local_limit (cuspHeightQuotientCompact a b) (cuspHeightQuotientCompact_isCompact a b ha))
  simpa only [Function.comp_def,map_smul,smul_eq_mul,kernelCuspHeightFourier_restrict,
    kernelCuspHeightFourierFamily] using hh

lemma kernelCuspHeightFourierFamily_initial (s) (hs : 4<s.re) (hi : 0<s.im) :
    kernelCuspHeightFourierFamily a b ha ρ h s=∫w in cuspPeriodStrip a b,
      hyperbolicEisenstein s w*cuspWeightedFourierPhase ρ h w∂hyperbolicVolume := by
  rw [kernelCuspHeightFourierFamily,kernelCuspHeightFourier_integral]
  apply integral_congr_ae
  filter_upwards [(kernelCuspHeight_quasiMeasurePreserving a b ha).ae_eq_comp
        (cubicEisensteinLocalFamily_initial_ae (cuspHeightQuotientCompact a b)
          (cuspHeightQuotientCompact_isCompact a b ha) s hs hi),ae_restrict_mem (cuspPeriodStrip_measurable a b)] with w hw hwm
  dsimp only [Function.comp_def] at hw
  rw [hw,Set.indicator_of_mem (cuspPeriodStrip_image_subset a b ha ⟨w,hwm,rfl⟩),
    kernelQuotientEisenstein_mk]

end

def cuspIntervalWhittakerHeightFactor
    (ρ : BoundedContinuousFunction ℝ ℂ) (s) (h : ActualEisensteinCubic.O)  :=
  ∫v in Set.Icc a b,ρ v*(v ^(-s-1)*sourceFourierKernel s (cuspFrequency h*v))

section
variable (ha : 0<a) (ρ : BoundedContinuousFunction ℝ ℂ)
include ha

lemma hyperbolicEisenstein_cusp_height_fourier_nonzero (s) (hs : 2<s.re) (h : ActualEisensteinCubic.O) (hh : h≠0) :
    ∫w in cuspPeriodStrip a b,hyperbolicEisenstein s w*cuspWeightedFourierPhase ρ h w∂hyperbolicVolume =
      (9*Real.sqrt 3/2:ℝ) *scatteringCoefficient s h*cuspIntervalWhittakerHeightFactor a b ρ s h := by
  let g : HyperbolicSpace→ℂ := fun w => hyperbolicEisenstein s w*cuspWeightedFourierPhase ρ h w
  have hg := (hyperbolicEisenstein_continuous s hs).mul (cuspWeightedFourierPhase_continuous ρ h)
  rw [cuspPeriodStrip_integral_coordinates_of_pos a b ha g hg.aestronglyMeasurable
    (cuspCoordinateLift_weighted_integrable_of_pos a b ha g hg)]
  calc
    _ = _ :=
      setIntegral_congr_fun measurableSet_Icc (show ∀v∈Set.Icc a b, (∫z in periodDomain,g (cuspCoordinateLift (v,z)))/(v:ℂ)^3 = ((9*Real.sqrt 3/2:ℝ):ℂ)*scatteringCoefficient s h * (ρ v*((v:ℂ)^(-s-1)*sourceFourierKernel s (cuspFrequency h*v))) by
          intro v hv
          have hpos : 0<v := ha.trans_le hv.1
          have hinner : ∫z in periodDomain,g (cuspCoordinateLift (v,z)) =
              ρ v*(eisensteinFourierCoefficient v hpos s h*((9*Real.sqrt 3/2:ℝ):ℂ)) := by
            simp_rw [g,cuspCoordinateLift_positive v _ hpos,hyperbolicEisenstein_upperPoint,
              cuspWeightedFourierPhase,hyperbolicHeight_upperPoint,cuspFourierPhase,hyperbolicHorizontal_upperPoint]
            have hrearr : ∫z in periodDomain,upperEisenstein z v hpos s*
                (ρ v*ShortDraftTrace.breveE (-cuspFrequency h*z)) =
                ρ v* ∫z in periodDomain,upperEisenstein z v hpos s*ShortDraftTrace.breveE (-cuspFrequency h*z) := by
              rw [←integral_const_mul]
              grind
            rw [hrearr,eisensteinFourierCoefficient]
            congr 1
            exact (div_mul_cancel₀ _ cusp_volume_ne_zero).symm
          rw [hinner,eisensteinFourierCoefficient_formula v hpos s hs h,ite_eq_right hh,zero_add]
          have hv0 : (v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
          have hp : (v:ℂ)^(-s-1)=(v:ℂ)^(2-s)/(v:ℂ)^3 := by
            rw [show -s-1= 2-s -3 by ring,Complex.cpow_sub _ _ hv0]
            simp
          grind)
    _ = _ := integral_const_mul _ _

section
variable (h : ActualEisensteinCubic.O)

lemma kernelCuspHeightFourierFamily_initial_factor (hh : h≠0) (s) (hs : 4<s.re) (hi : 0<s.im) :
    kernelCuspHeightFourierFamily a b ha ρ h s=
      (9*Real.sqrt 3/2:ℝ) *scatteringCoefficient s h*cuspIntervalWhittakerHeightFactor a b ρ s h := by
  grind [kernelCuspHeightFourierFamily_initial, hyperbolicEisenstein_cusp_height_fourier_nonzero]

lemma cuspIntervalWhittakerHeightFactor_analyticAt (s) (hs : 1<s.re) :
    AnalyticAt ℂ (fun w => cuspIntervalWhittakerHeightFactor a b ρ w h) s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  rw [show (fun s => cuspIntervalWhittakerHeightFactor a b ρ s h)= fun s => ∫v in Set.Icc a b,ρ v*v^(-s-1)*sourceFourierKernel s (cuspFrequency h*v) by
      funext s
      apply integral_congr_ae
      exact Eventually.of_forall (fun v => (mul_assoc _ _ _).symm)]
  exact cuspWeightedWhittakerInterval_differentiableAt ρ a b ha (cuspFrequency h) w hw

end

end

end

lemma kernelCuspHeightFourierFamily_cross_identity (a b : ℝ) (ha : 0<a)
    (ρ : BoundedContinuousFunction ℝ ℂ) (h : ActualEisensteinCubic.O) (hh : h≠0) :
    Set.EqOn (fun s => kernelCuspHeightFourierFamily a b ha ρ h s*cuspWhittakerHeightFactor s h)
      (fun s => kernelCuspFourierFamily h 2 3 (by norm_num) (by norm_num) s*
        cuspIntervalWhittakerHeightFactor a b ρ s h) {s : ℂ | 1<s.re ∧ 0<s.im} := by
  let domain : Set ℂ := {s | 1<s.re ∧ 0<s.im}
  have hopen : IsOpen {s : ℂ | 4<s.re ∧ 0<s.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  exact (show AnalyticOnNhd ℂ (fun s => kernelCuspHeightFourierFamily a b ha ρ h s*cuspWhittakerHeightFactor s h) domain by
      intro s hs
      exact (kernelCuspHeightFourierFamily_analyticAt_nonreal a b ha ρ h s hs.1.ne' hs.2.ne').mul
        (cuspWhittakerHeightFactor_analyticAt h s hs.1)).eqOn_of_preconnected_of_eventuallyEq (by
      intro s hs
      exact (kernelCuspFourierFamily_analyticAt_nonreal h 2 3 (by norm_num) (by norm_num)
        s hs.1.ne' hs.2.ne').mul (cuspIntervalWhittakerHeightFactor_analyticAt a b ha ρ h s hs.1)) (((convex_Ioi 1).linear_preimage Complex.reCLM.toLinearMap).inter
              ((convex_Ioi 0).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected (show (5+Complex.I)∈domain by norm_num [domain]) (show (fun s => kernelCuspHeightFourierFamily a b ha ρ h s*cuspWhittakerHeightFactor s h) =ᶠ[𝓝 (5+Complex.I)] (fun s => kernelCuspFourierFamily h 2 3 (by norm_num) (by norm_num) s* cuspIntervalWhittakerHeightFactor a b ρ s h) by
      filter_upwards [hopen.mem_nhds (by norm_num)] with s hs
      rw [kernelCuspHeightFourierFamily_initial_factor a b ha ρ h hh s hs.1 hs.2,
        kernelCuspFourierFamily_eq_upper h hh ⟨by linarith,hs.2⟩]
      ring)

section
variable (a b : ℝ) (ha : 0<a) (ρ : BoundedContinuousFunction ℝ ℂ) (h : ActualEisensteinCubic.O) (hh : h≠0)
include ha hh

lemma kernelCuspHeightFourier_residue_factor :
    kernelCuspHeightFourier a b ha ρ h cubicEisensteinResidue=
      (9*Real.sqrt 3/2:ℝ) *nonzeroScatteringResidue h*
        cuspIntervalWhittakerHeightFactor a b ρ (4/3) h := by
  have hH := cuspWhittakerHeightFactor_center_ne_zero h
  calc
    _ = _ := (eq_div_iff hH).mpr (show kernelCuspHeightFourier a b ha ρ h cubicEisensteinResidue*cuspWhittakerHeightFactor (4/3) h= kernelCuspFourier h cubicEisensteinResidue*cuspIntervalWhittakerHeightFactor a b ρ (4/3) h from tendsto_nhds_unique_of_eventuallyEq (((kernelCuspHeightFourierFamily_residue_limit a b ha ρ h).mul ((cuspWhittakerHeightFactor_analyticAt h (4/3) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).comp
          upperVertical_tendsto_cubic_punctured) (((kernelCuspFourierFamily_residue_limit h 2 3 (by norm_num) (by norm_num)).mul ((cuspIntervalWhittakerHeightFactor_analyticAt a b ha ρ h _ (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).comp
                upperVertical_tendsto_cubic_punctured) (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            change 0<t at ht
            have he := kernelCuspHeightFourierFamily_cross_identity a b ha ρ h hh (show 4/3 +t*Complex.I∈{s : ℂ | 1<s.re ∧ 0<s.im} by
                constructor
                · norm_num
                · simpa using ht)
            grind))
    _ = _ := by
      unfold nonzeroScatteringResidue
      field_simp [cusp_volume_ne_zero,hH]

lemma cuspIntervalWhittakerHeightFactor_center_bessel :
    cuspIntervalWhittakerHeightFactor a b ρ (4/3) h=
      cubicBesselNormalizer h* ∫v in Set.Icc a b,
        ρ v*(schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)/ v ^2) := by
  rw [cuspIntervalWhittakerHeightFactor,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  dsimp only
  rw [sourceFourierKernel_cubic_height h hh v (ha.trans_le hv.1)]
  ring

lemma kernelCuspHeightFourier_residue_bessel :
    kernelCuspHeightFourier a b ha ρ h cubicEisensteinResidue=
      (9*Real.sqrt 3/2:ℝ) *cubicResidualFourierCoefficient h*
        ∫v in Set.Icc a b,ρ v*
          (schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)/ v ^2) := by
  rw [kernelCuspHeightFourier_residue_factor a b ha ρ h hh,
    cuspIntervalWhittakerHeightFactor_center_bessel a b ha ρ h hh,cubicResidualFourierCoefficient]
  ring

end

section

open scoped ENNReal

variable (a b : ℝ) (ha : 0<a)
include ha

lemma kernelCuspHeightFourier_uniform_bound :
    ∃C,0≤C ∧ ∀ ρ h F,
      ‖kernelCuspHeightFourier a b ha ρ h F‖≤C*‖ρ‖*‖F‖ := by
  let := cuspPeriodStripFiniteVolume a b ha
  let mass : ℝ := measureUnivNNReal (hyperbolicVolume.restrict (cuspPeriodStrip a b)) ^ (2:ℝ≥0∞).toReal ⁻¹
  have hmass : 0≤mass := by positivity
  refine ⟨mass*‖kernelCuspHeightPullback a b ha‖,mul_nonneg hmass (norm_nonneg _),?_⟩
  intro ρ h F
  calc
    _ ≤ _ := norm_inner_le_norm _ _
    _ ≤ _ :=
      mul_le_mul (by
          apply Lp.norm_le_of_ae_bound (norm_nonneg ρ)
          filter_upwards [MemLp.coeFn_toLp (cuspHeightFourierTest_memLp a b ha ρ h)] with w hw
          rw [cuspHeightFourierTestL2,hw,norm_star]
          exact cuspWeightedFourierPhase_bound ρ h w) ((kernelCuspHeightPullback a b ha).le_opNorm F) (norm_nonneg _)
        (mul_nonneg hmass (norm_nonneg _))
    _ = _ := by ring

lemma cubicResidualFourierCoefficient_interval_bound :
    ∃C,0≤C ∧ ∀h,h≠0 →
      ‖cubicResidualFourierCoefficient h‖*
        ‖∫v in Set.Icc a b,schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)/ v ^2‖≤C := by
  obtain ⟨C,hC,hbound⟩ := kernelCuspHeightFourier_uniform_bound a b ha
  let area : ℂ := ((9*Real.sqrt 3/2:ℝ):ℂ)
  have harea : 0<‖area‖ := norm_pos_iff.mpr cusp_volume_ne_zero
  refine ⟨C*‖cubicEisensteinResidue‖/‖area‖,div_nonneg (mul_nonneg hC (norm_nonneg _)) harea.le,?_⟩
  intro h hh
  have heq := kernelCuspHeightFourier_residue_bessel a b ha (BoundedContinuousFunction.const ℝ (1:ℂ)) h hh
  have hhbound := hbound (BoundedContinuousFunction.const ℝ 1) h cubicEisensteinResidue
  rw [heq] at hhbound
  simp only [BoundedContinuousFunction.const_apply,one_mul,BoundedContinuousFunction.norm_const_eq,
    norm_one,mul_one,norm_mul,mul_assoc] at hhbound
  apply (le_div_iff₀ harea).mpr
  simpa only [area,mul_assoc,mul_comm,mul_left_comm] using hhbound

end

section
variable (x : ℝ)

def cubicBesselDensity (t)  :=
  t^(-(2:ℝ)/3)*Real.exp (-t-x^2/(4*t))

lemma cubicBesselDensity_integrable :
    IntegrableOn (cubicBesselDensity x) (Set.Ioi 0) := by
  apply ((schlafliIntegral_integrable (1/3:ℂ) x (by norm_num)).re).congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [show (1/3:ℂ)=((1/3:ℝ):ℂ) by norm_num,
    schlafliIntegrand_real (1/3) x t ht]
  change t^((1/3:ℝ)-1)*Real.exp (-t-x^2/(4*t))=cubicBesselDensity x t
  norm_num [cubicBesselDensity]

lemma cubicBesselDensity_nonneg (t) (ht : 0≤t) : 0≤cubicBesselDensity x t :=
  mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le

lemma schlafliIntegral_cubic_real :
    schlafliIntegral (1/3) x= ∫t in Set.Ioi 0,cubicBesselDensity x t := by
  unfold schlafliIntegral
  calc
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [show (1/3:ℂ)=(1/3:ℝ) by norm_num,
        schlafliIntegrand_real (1/3) x t ht]
      norm_num [cubicBesselDensity]
    _ = _ := integral_ofReal

section
variable (hx : 0<x)
include hx

lemma schlafliBesselK_cubic_real :
    schlafliBesselK (1/3) x=
      (1/2 *(x/2)^(-(1:ℝ)/3)* ∫t in Set.Ioi 0,cubicBesselDensity x t :ℝ) := by
  rw [schlafliBesselK,schlafliIntegral_cubic_real]
  have hp := Complex.ofReal_cpow (show 0≤x/2 by positivity) (-(1:ℝ)/3)
  norm_num only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_ofNat,neg_div] at hp
  rw [←hp]
  push_cast
  ring_nf

lemma schlafliBesselK_cubic_norm_re :
    ‖schlafliBesselK (1/3) x‖=(schlafliBesselK (1/3) x).re := by
  rw [schlafliBesselK_cubic_real x hx,Complex.ofReal_re]
  apply Complex.norm_of_nonneg
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact cubicBesselDensity_nonneg x t ht.le

end

lemma cubicBesselDensity_upper (t) (ht : 0<t) :
    cubicBesselDensity x t≤Real.exp (-x/2)*(t^(-(2:ℝ)/3)*Real.exp (-t/2)) := by
  have he := Real.exp_le_exp.mpr (show -t-x^2/(4*t)≤-x/2-t/2 by
      have hf : x/2-t/2≤x^2/(4*t) :=
        (le_div_iff₀ (by positivity)).mpr (by
          nlinarith [sq_nonneg t])
      linarith)
  unfold cubicBesselDensity
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht.le _)
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring_nf

lemma cubicBesselIntegral_upper :
    ∫t in Set.Ioi 0,cubicBesselDensity x t ≤
      Real.exp (-x/2)*(2 ^(1/3:ℝ)*Real.Gamma (1/3)) := by
  have hi : IntegrableOn (fun t : ℝ => t^(-(2:ℝ)/3)*Real.exp (-t/2)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one,show ∀t : ℝ,-(1/2)*t=-t/2 by grind] using integrableOn_rpow_mul_exp_neg_mul_rpow
          (s := -(2:ℝ)/3) (p := (1:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hb := setIntegral_mono_on (cubicBesselDensity_integrable x)
    (hi.const_mul (Real.exp (-x/2))) measurableSet_Ioi (fun t ht => cubicBesselDensity_upper x t ht)
  rw [integral_const_mul] at hb
  have he : ∫t in Set.Ioi 0,t^(-(2:ℝ)/3)*Real.exp (-t/2) =
      (2:ℝ)^(1/3:ℝ)*Real.Gamma (1/3) := by
    convert Real.integral_rpow_mul_exp_neg_mul_Ioi
          (a := (1/3:ℝ)) (r := (1/2)) (by norm_num) (by norm_num) using 1 <;> norm_num ; ring
  grind

lemma cubicBesselDensity_lower (t) (hx : 0<x) (ht : t∈Set.Icc x (2*x)) :
    (2*x)^(-(2:ℝ)/3)*Real.exp (-9*x/4)≤cubicBesselDensity x t := by
  have htp := hx.trans_le ht.1
  have hfrac : x^2/(4*t)≤x/4 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [ht.1])
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos htp ht.2 (by norm_num)) (Real.exp_le_exp.mpr (by grind)) (Real.exp_pos _).le (Real.rpow_nonneg htp.le _)

lemma cubicBesselIntegral_lower (hx : 0<x) :
    x*((2*x)^(-(2:ℝ)/3)*Real.exp (-9*x/4))≤
      ∫t in Set.Ioi 0,cubicBesselDensity x t := by
  have hsub : Set.Icc x (2*x)⊆Set.Ioi 0 := by grind
  have hi := cubicBesselDensity_integrable x
  have hmono := setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_ne_top)) (hi.mono_set hsub) measurableSet_Icc
    (fun t ht => cubicBesselDensity_lower x t hx ht)
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,
    show 2*x-x=x by ring] at hmono
  exact hmono.trans (by
      apply setIntegral_mono_set hi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact cubicBesselDensity_nonneg x t ht.le
      · exact Eventually.of_forall hsub)

end

def cubicBesselLowerConstant  :=
  1/2 *(1/2)^(-(1:ℝ)/3)*(2:ℝ)^(-(2:ℝ)/3)

lemma cubicBesselLowerConstant_pos : 0<cubicBesselLowerConstant := by
  unfold cubicBesselLowerConstant
  positivity

theorem schlafliBesselK_cubic_lower (x) (hx : 0<x) :
    cubicBesselLowerConstant*Real.exp (-9*x/4)≤(schlafliBesselK (1/3) x).re := by
  rw [schlafliBesselK_cubic_real x hx,Complex.ofReal_re]
  have hp := mul_le_mul_of_nonneg_left (cubicBesselIntegral_lower x hx)
    (show 0≤(1/2:ℝ)*(x/2)^(-(1:ℝ)/3) by positivity)
  have hnorm : (x/2)^(-(1:ℝ)/3)=(1/2:ℝ)^(-(1:ℝ)/3)*x^(-(1:ℝ)/3) := by
    rw [show x/2=(1/2:ℝ)*x by ring,Real.mul_rpow (by norm_num) hx.le]
  have htwo : (2*x)^(-(2:ℝ)/3)=(2:ℝ)^(-(2:ℝ)/3)*x^(-(2:ℝ)/3) :=
    Real.mul_rpow (by norm_num) hx.le
  have hxp : x^(-(1:ℝ)/3)*x*x^(-(2:ℝ)/3)=1 := by
    calc
      _ = x^(-(1:ℝ)/3)*x^(1:ℝ)*x^(-(2:ℝ)/3) := by simp
      _ = x^(-(1:ℝ)/3+1 + -(2:ℝ)/3) := by rw [←Real.rpow_add hx,←Real.rpow_add hx]
      _ = 1 := by norm_num
  have he : (1/2:ℝ)*(x/2)^(-(1:ℝ)/3)*(x*((2*x)^(-(2:ℝ)/3)*Real.exp (-9*x/4)))=
      cubicBesselLowerConstant*Real.exp (-9*x/4) := by
    rw [hnorm,htwo]
    calc
      _ = cubicBesselLowerConstant*(x^(-(1:ℝ)/3)*x*x^(-(2:ℝ)/3))*Real.exp (-9*x/4) := by
        unfold cubicBesselLowerConstant
        ring
      _ = _ := by grind
  grind

lemma exp_neg_mul_le_inverse_cube (ε r) (hε : 0<ε) (hr : 0<r) :
    Real.exp (-ε*r)≤ 6/ε^3 *r^(-3:ℝ) := by
  have hp := Real.pow_div_factorial_le_exp (ε*r) (le_of_lt (mul_pos hε hr)) 3
  norm_num only [Nat.factorial] at hp
  have hi := one_div_le_one_div_of_le (by positivity) hp
  rw [one_div,←Real.exp_neg] at hi
  rw [Real.rpow_neg hr.le]
  norm_num only [Real.rpow_ofNat]
  have halg : 6/ε^3 *(r^3)⁻¹=((ε*r)^3/6)⁻¹ := by
    field_simp
  grind

section
variable (ε : ℝ) (hε : 0<ε)
include hε

lemma summable_exp_neg_embedding_norm :
    Summable (fun h : ActualEisensteinCubic.O => Real.exp (-ε*‖ConcreteTraceCRT.eisEmbedding h‖)) := by
  apply Summable.of_nonneg_of_le (fun h => (Real.exp_pos _).le) _ (((hasSum_ite_eq 0 1).summable).add ((summable_embedding_rpow (-3) (by norm_num)).mul_left (6/ε^3)))
  intro h
  by_cases hh : h=0
  · subst h
    simp
  · have hp : 0<‖ConcreteTraceCRT.eisEmbedding h‖ :=
      norm_pos_iff.mpr (ConcreteTraceCRT.eisEmbedding_ne_zero hh)
    grind [exp_neg_mul_le_inverse_cube]

lemma summable_exp_neg_cuspFrequency_norm :
    Summable (fun h : ActualEisensteinCubic.O => Real.exp (-ε*‖cuspFrequency h‖)) := by
  have hs := summable_exp_neg_embedding_norm _ (div_pos hε (show 0<‖(3:ℂ)*ConcreteTraceCRT.eisLam‖ by
      apply norm_pos_iff.mpr
      exact mul_ne_zero (by norm_num) ConcreteTraceCRT.eisLam_ne_zero))
  apply hs.congr
  intro h
  congr 1
  rw [cuspFrequency,norm_div]
  ring

end

lemma cubicBesselNormalizer_ne_zero (h : ActualEisensteinCubic.O) (hh : h≠0) : cubicBesselNormalizer h≠0 := by
  unfold cubicBesselNormalizer
  apply mul_ne_zero
  · exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
  · apply Complex.cpow_ne_zero_iff.mpr
    left
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (cuspFrequency_ne_zero h hh)))

section
variable (a b : ℝ) (ha : 0<a)
include ha

lemma cubicBesselHeight_integrable (h : ActualEisensteinCubic.O) (hh : h≠0) :
    IntegrableOn (fun v => schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)/ v ^2)
      (Set.Icc a b) volume := by
  apply ((show IntegrableOn (fun v : ℝ => (v:ℂ)^(-(4/3:ℂ)-1)* sourceFourierKernel (4/3) (cuspFrequency h*v)) (Set.Icc a b) volume by
      apply ContinuousOn.integrableOn_Icc
      intro v hv
      have hpos := ha.trans_le hv.1
      exact ((Complex.continuousAt_ofReal_cpow_const v (-(4/3)-1) (Or.inr hpos.ne')).mul
        ((sourceFourierKernel_continuous_freq (4/3) (by norm_num)).continuousAt.comp
          ((Complex.continuous_ofReal.const_mul (cuspFrequency h)).continuousAt))).continuousWithinAt).div_const (cubicBesselNormalizer h)).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  apply (div_eq_iff (cubicBesselNormalizer_ne_zero h hh)).mpr
  simpa only [mul_comm] using sourceFourierKernel_cubic_height h hh v (ha.trans_le hv.1)

lemma cubicBesselHeight_average_lower (hab : a<b) (h : ActualEisensteinCubic.O) (hh : h≠0) :
    (b-a)*cubicBesselLowerConstant/b^2 *Real.exp (-9*Real.pi*b*‖cuspFrequency h‖)≤
      ‖∫v in Set.Icc a b,schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)/ v ^2‖ := by
  have hb : 0<b := ha.trans hab
  have hr : 0<‖cuspFrequency h‖ := norm_pos_iff.mpr (cuspFrequency_ne_zero h hh)
  let lower : ℝ := cubicBesselLowerConstant/b^2 *Real.exp (-9*Real.pi*b*‖cuspFrequency h‖)
  have hi := cubicBesselHeight_integrable a b ha h hh
  have hpoint (v : ℝ) (hv : v∈Set.Icc a b) : lower≤
      RCLike.re (schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)/v^2) := by
    have hvp := ha.trans_le hv.1
    change lower≤Complex.re (_/v^2)
    rw [←Complex.ofReal_pow,Complex.div_ofReal_re]
    calc
      lower = _ := by ring
      _ ≤ _ :=
        div_le_div_of_nonneg_left (mul_nonneg cubicBesselLowerConstant_pos.le (Real.exp_pos _).le)
          (sq_pos_of_pos hvp) (sq_le_sq₀ hvp.le hb.le |>.mpr hv.2)
      _ ≤ _ := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (by
              apply Real.exp_le_exp.mpr
              nlinarith [mul_le_mul_of_nonneg_left hv.2 (show 0≤9*Real.pi*‖cuspFrequency h‖ by positivity)]) cubicBesselLowerConstant_pos.le).trans (schlafliBesselK_cubic_lower _ (show 0<4*Real.pi*‖cuspFrequency h‖*v by positivity))) (sq_nonneg v)
  have hmono := setIntegral_mono_on
    (integrableOn_const (hs := isCompact_Icc.measure_ne_top))
    hi.re measurableSet_Icc hpoint
  rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul, integral_re hi] at hmono
  have hfinal := hmono.trans (Complex.re_le_norm _)
  grind

end

lemma cubicResidualFourierCoefficient_subexponential (ε) (hε : 0<ε) :
    ∃C,0≤C ∧ ∀h,h≠0 →
      ‖cubicResidualFourierCoefficient h‖≤C*Real.exp (ε*‖cuspFrequency h‖) := by
  let b : ℝ := ε/(9*Real.pi)
  let a : ℝ := b/2
  have hb : 0<b := by positivity
  have ha := half_pos hb
  have hab : a<b := by grind
  obtain ⟨C,hC,hbound⟩ := cubicResidualFourierCoefficient_interval_bound a b ha
  let D : ℝ := (b-a)*cubicBesselLowerConstant/b^2
  have hD := div_pos (mul_pos (sub_pos.mpr hab) cubicBesselLowerConstant_pos) (sq_pos_of_pos hb)
  refine ⟨C/D,div_nonneg hC hD.le,?_⟩
  intro h hh
  have hlow := cubicBesselHeight_average_lower a b ha hab h hh
  rw [show -9*Real.pi*b*‖cuspFrequency h‖=-(ε*‖cuspFrequency h‖) by grind] at hlow
  have hmul := (mul_le_mul_of_nonneg_left hlow (norm_nonneg (cubicResidualFourierCoefficient h))).trans
    (hbound h hh)
  apply (le_div_iff₀ (mul_pos hD (Real.exp_pos _))).mpr at hmul
  calc
    _ ≤ C/(D*Real.exp (-(ε*‖cuspFrequency h‖))) := hmul
    _ = C/D *Real.exp (ε*‖cuspFrequency h‖) := by rw [Real.exp_neg]; field_simp
