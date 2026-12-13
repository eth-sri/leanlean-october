module

public import OAI.NumberTheory.DirichletL.Eisenstein.RamifiedSixBranches

@[expose] public noncomputable section

namespace OAI.CubicEisenstein
open Filter MeasureTheory
open scoped Topology FourierTransform Classical
open ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

section
open scoped MatrixGroups InnerProductSpace

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}

section
variable (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)
  (hH : H≤CubicKubota.levelThree) (hJ : J≤CubicKubota.levelThree) (F : IntegralQuotientL2 H)

lemma integralConjugatePullback_inverse_left :
    integralConjugatePullback e g he hH hJ
      (integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F)=F := by
  apply Lp.ext
  have hc := integralConjugateMap_measurePreserving e g he hH hJ |>.quasiMeasurePreserving.ae_eq_comp <| integralConjugatePullback_ae e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F
  filter_upwards [integralConjugatePullback_ae e g he hH hJ
    (integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F),hc]
    with q hq hqi
  dsimp only [Function.comp_def] at hqi
  rw [hq,hqi,integralConjugateMap_inverse]

lemma integralConjugatePullback_pairing (G : IntegralQuotientL2 J) :
    ⟪F,integralConjugatePullback e g he hH hJ G⟫_ℂ=
      ⟪integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F,G⟫_ℂ := Eq.trans (by
        rw [integralConjugatePullback_inverse_left])
    <| LinearIsometry.inner_map_map _ _ _

end

theorem kernelCorrespondenceL2_pairing
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)
    (F G : KernelQuotientL2) :
    ⟪F,kernelCorrespondenceL2 hHK hJK e g he G⟫_ℂ=
      ⟪kernelCorrespondenceL2 hJK hHK e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) F,G⟫_ℂ := by
  change ⟪F,integralCoverTrace hHK globalKubotaKernel_le_levelThree
    (integralConjugatePullback e g he (hHK.trans globalKubotaKernel_le_levelThree)
      (hJK.trans globalKubotaKernel_le_levelThree)
      <| integralCoverPullback hJK globalKubotaKernel_le_levelThree G)⟫_ℂ=_
  rw [integralCoverTrace_pairing,integralConjugatePullback_pairing]
  exact ContinuousLinearMap.adjoint_inner_left
    (integralCoverPullback hJK globalKubotaKernel_le_levelThree) G _ |>.symm

end

section
open scoped MatrixGroups

section

lemma continuous_period_integral {X:Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    (f:X→ℂ→ℂ) (hf:Continuous f.uncurry) :
    Continuous (∫z in periodDomain,f · z) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨U,hUc,hUn⟩:=exists_compact_mem_nhds x0
  let radius :=∑i,‖periodBasis i‖
  obtain ⟨C,hC⟩:=hUc.prod (isCompact_closedBall (0:ℂ) radius) |>.bddAbove_image hf.norm.continuousOn
  apply continuousAt_of_dominated
  · filter_upwards with x using (show Continuous (f x) from hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hUn] with x hx
    filter_upwards [ae_restrict_mem periodDomain_measurable] with z hz
    apply hC
    exact ⟨(x,z),⟨hx,by simpa only [Metric.mem_closedBall,dist_zero_right,radius] using norm_mem_periodDomain z hz⟩,rfl⟩
  · let:=periodDomain_finiteMeasure
    exact integrable_const C
  · filter_upwards with z using (show Continuous (f · z) from hf.comp (continuous_id.prodMk continuous_const)).continuousAt

section
variable (f:HyperbolicSpace→ℂ)

def continuousCuspSlice (freq:ℂ) (v:ℝ) :ℂ:=
  (∫z in periodDomain,f (cuspCoordinateLift (v,z))*ShortDraftTrace.breveE (-freq*z))/(v:ℂ)^3

variable (hf:Continuous f) (freq:ℂ)
include hf

section
variable (a b:ℝ) (ha:0<a)
include ha

lemma continuousCuspSlice_integrable :
    IntegrableOn (continuousCuspSlice f freq) (Set.Icc a b) volume := by
  let g :=fun w=>f w*arbitraryCuspWeightedPhase 1 freq w
  have hi:=cuspCoordinateLift_weighted_integrable_of_pos a b ha g <| hf.mul <| arbitraryCuspWeightedPhase_continuous 1 freq
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
  apply hi.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hp :=ha.trans_le hv.1
  rw [integral_div,continuousCuspSlice]
  apply congrArg (·/(v:ℂ)^3)
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    dsimp only [g]
    rw [arbitraryCuspWeightedPhase,cuspCoordinateLift_positive v z hp,
      hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
    simp

lemma continuousCuspSlice_continuousOn :
    ContinuousOn (continuousCuspSlice f freq) <| Set.Icc a b := by
  let coord:ℝ × ℂ→UpperCoordinates:=fun q=>⟨(q.2,max a q.1),ha.trans_le <| le_max_left _ _⟩
  have hc:Continuous coord:=by
    apply Continuous.subtype_mk
    exact continuous_snd.prodMk <| continuous_const.max continuous_fst
  have hup :=
    hf.comp <| continuous_upperCoordinates.comp hc
  have hi:=continuous_period_integral (fun v z=>f (upperPoint z (max a v) <| ha.trans_le <| le_max_left _ _)*
      ShortDraftTrace.breveE (-freq*z)) <| hup.mul <| by
        change Continuous fun q:ℝ × ℂ=>Complex.exp <| 2*Real.pi*Complex.I*(-freq*q.2+starRingEnd ℂ (-freq*q.2))
        fun_prop
  have hnum:ContinuousOn (fun v:ℝ=>∫z in periodDomain,f (cuspCoordinateLift (v,z))*
      ShortDraftTrace.breveE (-freq*z)) <| Set.Icc a b:=by
    apply hi.continuousOn.congr
    intro v hv
    simp only [max_eq_right hv.1,cuspCoordinateLift_positive v _ <| ha.trans_le hv.1]
  exact hnum.div (Complex.continuous_ofReal.pow 3).continuousOn
    fun v hv=>pow_ne_zero 3 <| Complex.ofReal_ne_zero.mpr (ha.trans_le hv.1).ne'

lemma continuousCuspSlice_test (ρ:BoundedContinuousFunction ℝ ℂ) :
    (∫w in cuspPeriodStrip a b,f w*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume)=
      ∫v in Set.Icc a b,ρ v*continuousCuspSlice f freq v := by
  have hg:Continuous fun w=>f w*arbitraryCuspWeightedPhase ρ freq w:=
    hf.mul <| arbitraryCuspWeightedPhase_continuous ρ freq
  rw [cuspPeriodStrip_integral_coordinates_of_pos a b ha _ hg.aestronglyMeasurable
    <| cuspCoordinateLift_weighted_integrable_of_pos a b ha _ hg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  have hp:0<v:=ha.trans_le hv.1
  dsimp only
  rw [continuousCuspSlice,←mul_div_assoc]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    dsimp only
    rw [arbitraryCuspWeightedPhase,cuspCoordinateLift_positive v z hp,
      hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
    ring

end

theorem continuousCuspSlice_eq_of_tests (g:ℝ→ℂ)
    (hg:∀a b:ℝ,0<a→ContinuousOn g (Set.Icc a b))
    (ht:∀a b:ℝ,∀_ha:0<a,∀ρ:BoundedContinuousFunction ℝ ℂ,
      (∫w in cuspPeriodStrip a b,f w*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume)=
        ∫v in Set.Icc a b,ρ v*g v) (v:ℝ) (hv:0<v) :
    continuousCuspSlice f freq v=g v := by
  have ha :=half_pos hv
  have hab:v/2≠2*v:=by linarith
  exact Measure.eqOn_Icc_of_ae_eq volume hab (by
    apply interval_ae_eq_of_boundedContinuous_height_tests (v/2) (2*v) _ _
      (continuousCuspSlice_integrable f hf freq _ _ ha) ((hg _ _ ha).integrableOn_Icc)
    intro ρ
    rw [←continuousCuspSlice_test f hf freq _ _ ha ρ]
    exact ht _ _ ha ρ)
    (continuousCuspSlice_continuousOn f hf freq _ _ ha) (hg _ _ ha)
      <| by constructor <;>linarith

end

theorem ramifiedSource_fourier_all_heights (side:Bool) (h:Eis)
    (hf:(3:Eis)∣h-onceCuspScale (ramifiedCuspScaleUnit side))
    (v:ℝ) (hv:0<v) :
    (∫z in periodDomain,ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint z v hv)*
      ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
      ramifiedArithmeticResidue side h hf*(v:ℂ)^(2/3:ℂ)*
        sourceFourierKernel (4/3) (ninthCuspFrequency h*v) := by
  let R:=ramifiedArithmeticResidue side h hf
  let g:ℝ→ℂ:=fun v=>R*(v:ℂ)^(-(4/3:ℂ)-1)*
    sourceFourierKernel (4/3) (ninthCuspFrequency h*v)
  have hg:∀a b:ℝ,0<a→ContinuousOn g (Set.Icc a b):=by
    intro a b ha x hx
    exact ((continuousAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const x (-(4/3:ℂ)-1) <| Or.inr (ha.trans_le hx.1).ne')).mul
        ((sourceFourierKernel_continuous_freq (4/3) (by norm_num)).continuousAt.comp
          ((Complex.continuous_ofReal.const_mul (ninthCuspFrequency h)).continuousAt))).continuousWithinAt
  have ht:∀a b:ℝ,∀ha:0<a,∀ρ:BoundedContinuousFunction ℝ ℂ,
      (∫w in cuspPeriodStrip a b,ramifiedSourceFunction (ramifiedCuspRoot side:Eis) w*
        arbitraryCuspWeightedPhase ρ (ninthCuspFrequency h) w∂hyperbolicVolume)=
          ∫x in Set.Icc a b,ρ x*g x:=by
    intro a b ha ρ
    rw [ramifiedSource_height_residue_integral side h hf a b ha ρ,
      arbitraryIntervalWhittaker,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by ring
  have he:=continuousCuspSlice_eq_of_tests
    (ramifiedSourceFunction (ramifiedCuspRoot side:Eis)) (ramifiedSourceFunction_continuous _)
    (ninthCuspFrequency h) g hg ht v hv
  have hvn :=Complex.ofReal_ne_zero.mpr hv.ne'
  have hp:(v:ℂ)^(-(4/3:ℂ)-1)=(v:ℂ)^(2/3:ℂ)/(v:ℂ)^3:=by
    rw [show -(4/3:ℂ)-1=(2/3:ℂ)-3 by ring,Complex.cpow_sub _ _ hvn]
    congr 1
    exact Complex.cpow_natCast _ 3
  dsimp only [continuousCuspSlice,g,R] at he
  simp only [cuspCoordinateLift_positive v _ hv,hp] at he
  apply (div_left_inj' (pow_ne_zero 3 hvn)).mp
  convert he using 1 ;ring

end

section

lemma continuous_period_fourier_bound (f:ℂ→ℂ) (hf:Continuous f) :
    ∃C:ℝ,0≤C∧∀freq:ℂ,‖∫z in periodDomain,f z*ShortDraftTrace.breveE (-freq*z)‖≤C := by
  let radius :=∑i,‖periodBasis i‖
  obtain ⟨B,hB⟩:=isCompact_closedBall (0:ℂ) radius |>.bddAbove_image hf.norm.continuousOn
  refine ⟨max 0 B*(volume.restrict periodDomain).real Set.univ,mul_nonneg (le_max_left _ _) measureReal_nonneg,?_⟩
  intro freq
  let:=periodDomain_finiteMeasure
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem periodDomain_measurable] with z hz
  rw [norm_mul,breveE_norm,mul_one]
  apply le_trans _ <| le_max_right _ _
  apply hB
  exact ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right,radius] using norm_mem_periodDomain z hz,rfl⟩

theorem continuous_fourier_bessel_subexponential (f:ℝ→ℂ→ℂ) (c:Eis→ℂ)
    (hf:∀v:ℝ,0<v→Continuous (f v))
    (hfour:∀v:ℝ,∀_hv:0<v,∀h:Eis,h≠0→
      (∫z in periodDomain,f v z*ShortDraftTrace.breveE (-cuspFrequency h*z))=
        ((9*Real.sqrt 3/2:ℝ):ℂ)*c h*(v:ℂ)*
          schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v))
    (ε:ℝ) (hε:0<ε) :
    ∃C:ℝ,0≤C∧∀h:Eis,h≠0→‖c h‖≤C*Real.exp (ε*‖cuspFrequency h‖) := by
  let v :=ε/(9*Real.pi)
  have hv:0<v:=div_pos hε <| by positivity
  let area :=((9*Real.sqrt 3/2:ℝ):ℂ)
  obtain ⟨B,hB,hbound⟩:=continuous_period_fourier_bound (f v) <| hf v hv
  let D :=‖area‖*v*cubicBesselLowerConstant
  have hD :=mul_pos (mul_pos (norm_pos_iff.mpr cusp_volume_ne_zero) hv) cubicBesselLowerConstant_pos
  refine ⟨B/D,div_nonneg hB hD.le,?_⟩
  intro h hh
  have hl: cubicBesselLowerConstant*Real.exp (-(ε*‖cuspFrequency h‖))≤
      ‖schlafliBesselK (1/3) <| 4*Real.pi*‖cuspFrequency h‖*v‖:=by
    have hb:=schlafliBesselK_cubic_lower (4*Real.pi*‖cuspFrequency h‖*v) (by
      have hr:=norm_pos_iff.mpr <| cuspFrequency_ne_zero h hh
      positivity) |>.trans <| Complex.re_le_norm _
    convert hb using 1
    congr 2
    dsimp [v]
    field_simp

  have hb:=hbound <| cuspFrequency h
  rw [hfour v hv h hh,norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg hv.le] at hb
  have hm:‖c h‖*(D*Real.exp (-(ε*‖cuspFrequency h‖)))≤B:=le_of_eq_of_le (by ring) <| le_trans (mul_le_mul_of_nonneg_left hl <| by positivity) hb
  apply (le_div_iff₀ <| mul_pos hD <| Real.exp_pos _).mpr at hm
  calc
    _ ≤ B/(D*Real.exp (-(ε*‖cuspFrequency h‖))) := hm
    _ = B/D*Real.exp (ε*‖cuspFrequency h‖) := by rw [Real.exp_neg];field_simp

theorem continuous_periodic_eq_bessel (c:SubexponentialBesselCoefficients)
    (f:ℂ→ℂ) (hf:Continuous f) (v:ℝ) (hv:0<v)
    (hp:∀n:Eis,∀z:ℂ,f (z+3*ConcreteTraceCRT.eisEmbedding n)=f z)
    (hfour:∀h:Eis,(∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency h*z))=
      ((9*Real.sqrt 3/2:ℝ):ℂ)*c.amplitude v h) :
    ∀z:ℂ,f z=c.fullFunction 0 (upperPoint z v hv) := by
  have hc:=c.fullFunction_height_continuous 0 v hv
  have hall:=ae_eq_of_periodDomain_eq f _ hp (fun n z=>c.fullFunction_period 0 v hv z n) (by
    apply periodDomain_L2_ext _ _ (periodDomain_memLp_of_continuous f hf)
      <| periodDomain_memLp_of_continuous _ hc
    intro h
    rw [hfour,c.fullFunction_fourier]
    by_cases hh:h=0
    · simp [hh,SubexponentialBesselCoefficients.amplitude]
    · simp [hh])
  exact congrFun <| Measure.eq_of_ae_eq hall hf hc

end

section

variable (h:Eis)

lemma ninthCuspFrequency_three :
    3*ninthCuspFrequency h=cuspFrequency h := by
  unfold ninthCuspFrequency cuspFrequency
  ring

variable (hh:h≠0) (v:ℝ) (hv:0<v)
include hh hv

lemma sourceFourierKernel_cubic_amplitude :
    (v:ℂ)^(2/3:ℂ)*sourceFourierKernel (4/3) (cuspFrequency h*v)=
      cubicBesselNormalizer h*(v:ℂ)*schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v) := by
  have hvn :=Complex.ofReal_ne_zero.mpr hv.ne'
  have hp:(v:ℂ)^(-(4/3:ℂ)-1)=(v:ℂ)^(2/3:ℂ)/(v:ℂ)^3:=by
    rw [show -(4/3:ℂ)-1=(2/3:ℂ)-3 by ring,Complex.cpow_sub _ _ hvn]
    congr 1
    exact Complex.cpow_natCast _ 3
  have he:=sourceFourierKernel_cubic_height h hh v hv
  grind

lemma ramified_kernel_scaled_bessel :
    ((3*v:ℝ):ℂ)^(2/3:ℂ)*sourceFourierKernel (4/3) (ninthCuspFrequency h*(3*v:ℝ))=
      (3:ℂ)^(2/3:ℂ)*cubicBesselNormalizer h*(v:ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v) := by
  have hfreq:ninthCuspFrequency h*((3*v:ℝ):ℂ)=cuspFrequency h*v:=by
    push_cast
    rw [←ninthCuspFrequency_three]
    ring
  have hp:((3*v:ℝ):ℂ)^(2/3:ℂ)=(3:ℂ)^(2/3:ℂ)*(v:ℂ)^(2/3:ℂ):=by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      Complex.mul_cpow_ofReal_nonneg (a:=3) (b:=v) (by norm_num) hv.le (2/3:ℂ)
  rw [hfreq,hp,mul_assoc,sourceFourierKernel_cubic_amplitude h hh v hv]
  ring

end

section

variable (side:Bool)

def ramifiedScaledRow (v:ℝ) (z:ℂ) :ℂ:=
  ramifiedSourceFunction (ramifiedCuspRoot side:Eis) <| cuspCoordinateLift (3*v,3*z)

def ramifiedBesselValue (h:Eis) :ℂ:=
  if hf:(3:Eis)∣h-onceCuspScale (ramifiedCuspScaleUnit side) then
    (3:ℂ)^(2/3:ℂ)*cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf/
      ((9*Real.sqrt 3/2:ℝ):ℂ)
  else 0

section
variable (v:ℝ) (hv:0<v)
include hv

lemma ramifiedScaledRow_continuous :
    Continuous <| ramifiedScaledRow side v := by
  have hp:0<3*v:=by positivity
  rw [show ramifiedScaledRow side v=(fun z=>ramifiedSourceFunction (ramifiedCuspRoot side:Eis)
      <| upperPoint (3*z) (3*v) hp) by
    funext z
    exact congrArg (ramifiedSourceFunction (ramifiedCuspRoot side:Eis)) <| cuspCoordinateLift_positive (3*v) (3*z) hp]
  exact ramifiedSource_height_continuous side (3*v) hp |>.comp <| continuous_const.mul continuous_id

lemma ramifiedScaledRow_periodic (n:Eis) (z:ℂ) :
    ramifiedScaledRow side v (z+3*eisEmbedding n)=ramifiedScaledRow side v z := by
  have hp:0<3*v:=by positivity
  simpa only [ramifiedScaledMode,cuspFrequency,map_zero,zero_div,neg_zero,zero_mul,
    AddChar.map_zero_eq_one,mul_one,ramifiedScaledRow,cuspCoordinateLift_positive (3*v) _ hp] using (ramifiedScaledMode_periodic side 0 (3*v) hp n z)

lemma ramifiedScaledRow_zero :
    (∫z in periodDomain,ramifiedScaledRow side v z)=0 := by
  have hp:0<3*v:=by positivity
  simp only [ramifiedScaledRow,cuspCoordinateLift_positive (3*v) _ hp]
  cases side
  · exact ramifiedSource_zero_mode10 (3*v) hp
  · exact ramifiedSource_zero_mode19 (3*v) hp

lemma ramifiedScaledRow_fourier (h:Eis) :
    (∫z in periodDomain,ramifiedScaledRow side v z*ShortDraftTrace.breveE (-cuspFrequency h*z))=
      ((9*Real.sqrt 3/2:ℝ):ℂ)*(if h=0 then 0 else ramifiedBesselValue side h*(v:ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)) := by
  by_cases hh:h=0
  · subst h
    simp only [cuspFrequency,map_zero,zero_div,neg_zero,zero_mul,AddChar.map_zero_eq_one,
      mul_one]
    simpa using ramifiedScaledRow_zero side v hv
  have hp:0<3*v:=by positivity
  rw [ite_eq_right hh]
  simp only [ramifiedScaledRow,cuspCoordinateLift_positive (3*v) _ hp]
  by_cases hf:(3:Eis)∣h-onceCuspScale (ramifiedCuspScaleUnit side)
  · rw [ramifiedSource_scaled_fourier_active side h hf (3*v) hp,
      ramifiedSource_fourier_all_heights side h hf (3*v) hp,
      ramifiedBesselValue,dite_eq_left hf,mul_assoc,ramified_kernel_scaled_bessel h hh v hv]
    field_simp [cusp_volume_ne_zero]

  · rw [ramifiedSource_scaled_fourier_off_support side h hf (3*v) hp,
      ramifiedBesselValue,dite_eq_right hf]
    ring

end

lemma ramifiedBesselValue_subexponential (ε:ℝ) (hε:0<ε) :
    ∃C:ℝ,0≤C∧∀h:Eis,h≠0→‖ramifiedBesselValue side h‖≤C*Real.exp (ε*‖cuspFrequency h‖) := by
  apply continuous_fourier_bessel_subexponential (ramifiedScaledRow side) (ramifiedBesselValue side)
    (ramifiedScaledRow_continuous side) _ ε hε
  intro v hv h hh
  simpa only [ite_eq_right hh,mul_assoc] using ramifiedScaledRow_fourier side v hv h

def ramifiedBesselCoefficients :SubexponentialBesselCoefficients where
  value:=ramifiedBesselValue side
  growth:=ramifiedBesselValue_subexponential side

theorem ramifiedScaledRow_eq_bessel (v:ℝ) (hv:0<v) (z:ℂ) :
    ramifiedScaledRow side v z=(ramifiedBesselCoefficients side).fullFunction 0 (upperPoint z v hv) := by
  apply continuous_periodic_eq_bessel (ramifiedBesselCoefficients side) (ramifiedScaledRow side v)
    (ramifiedScaledRow_continuous side v hv) v hv (ramifiedScaledRow_periodic side v hv) _ z
  intro h
  exact ramifiedScaledRow_fourier side v hv h

theorem ramifiedSource_cubic_decay (a:ℝ) (ha:0<a) :
    ∃C:ℝ,0≤C∧∀v:ℝ,∀hv:0<v,∀z:ℂ,a≤v→
      ‖ramifiedSourceFunction (ramifiedCuspRoot side:Eis) <| upperPoint z v hv‖≤C/v^3 := by
  obtain ⟨C,hC,hbound⟩:=ramifiedBesselCoefficients side |>.fullFunction_zero_cubic_decay
    (a/3) <| by positivity
  refine ⟨27*C,by positivity,?_⟩
  intro v hv z hav
  have hp:0<v/3:=by positivity
  have he:=ramifiedScaledRow_eq_bessel side (v/3) hp <| z/3
  have hb:=hbound (v/3) hp (z/3) <| by linarith
  rw [←he] at hb
  have hv3:3*(v/3)=v:=by ring
  simp only [ramifiedScaledRow,hv3,show (3:ℂ)*(z/3)=z by ring,cuspCoordinateLift_positive v z hv] at hb
  exact le_of_le_of_eq hb <| by field_simp;ring

end

lemma ramifiedSource_eq_series (side:Bool) (v:ℝ) (hv:0<v) (z:ℂ) :
    ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint z v hv)=
      (ramifiedBesselCoefficients side).series (v/3,z/3) := by
  have he:=ramifiedScaledRow_eq_bessel side (v/3) (by positivity) <| z/3
  have hv3:3*(v/3)=v:=by ring
  simpa only [ramifiedScaledRow,hv3,show (3:ℂ)*(z/3)=z by ring,cuspCoordinateLift_positive v z hv,
    SubexponentialBesselCoefficients.fullFunction,zero_mul,zero_add,
    SubexponentialBesselCoefficients.function,hyperbolicHeight_upperPoint,
    hyperbolicHorizontal_upperPoint] using he

end
open scoped MatrixGroups Pointwise Manifold ENNReal InnerProductSpace

section
variable (F G : EuclideanSpatial→ℂ) (p : EuclideanSpatial) (hF : DifferentiableAt ℝ F p)
  (hG : DifferentiableAt ℝ G p)
include hF hG

lemma coverGradientAt_add :
    coverGradientAt (F+G) p=coverGradientAt F p+coverGradientAt G p := by
  apply WithLp.equiv 2 (Fin 3→ℂ) |>.injective
  funext j
  simp only [coverGradientAt,fderiv_add hF hG,WithLp.equiv_apply,WithLp.ofLp_add,
    Pi.add_apply,_root_.add_apply,mul_add]

lemma coverGradientAt_sub :
    coverGradientAt (F-G) p=coverGradientAt F p-coverGradientAt G p := by
  apply WithLp.equiv 2 (Fin 3→ℂ) |>.injective
  funext j
  simp only [coverGradientAt,fderiv_sub hF hG,WithLp.equiv_apply,WithLp.ofLp_sub,
    Pi.sub_apply,_root_.sub_apply,mul_sub]

end

lemma coverGradientAt_smul (c : ℂ) (F : EuclideanSpatial→ℂ) (p : EuclideanSpatial)
    (hF : DifferentiableAt ℝ F p) :
    coverGradientAt (c•F) p=c•coverGradientAt F p := by
  apply WithLp.equiv 2 (Fin 3→ℂ) |>.injective
  funext j
  simp only [coverGradientAt,fderiv_const_smul hF,WithLp.equiv_apply,WithLp.ofLp_smul,
    Pi.smul_apply,_root_.smul_apply,smul_eq_mul,mul_left_comm]

section
variable (F G : EuclideanSpatial→ℂ) (p : EuclideanSpatial)

def coverDirichletPair : ℂ :=
  inner ℂ (coverGradientAt F p) <| coverGradientAt G p

lemma coverDirichletPair_polarization
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    coverDirichletPair F G p=
      ((coverEnergyDensity (F+G) p:ℂ)-(coverEnergyDensity (F-G) p:ℂ)+
        ((coverEnergyDensity (F-Complex.I•G) p:ℂ)-
          (coverEnergyDensity (F+Complex.I•G) p:ℂ))*Complex.I)/4 := by
  unfold coverDirichletPair
  rw [inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex]
  rw [←coverGradientAt_add F G p hF hG,←coverGradientAt_sub F G p hF hG,
    ←coverGradientAt_smul Complex.I G p hG,
    ←coverGradientAt_sub F (Complex.I•G) p hF <| hG.const_smul _,
    ←coverGradientAt_add F (Complex.I•G) p hF <| hG.const_smul _]
  simp only [RCLike.ofReal_eq_complex_ofReal,←Complex.ofReal_pow,
    coverGradientAt_norm_sq _ _ <| hF.add hG,coverGradientAt_norm_sq _ _ <| hF.sub hG,
    coverGradientAt_norm_sq _ _ <| hF.sub <| hG.const_smul _,
    coverGradientAt_norm_sq _ _ <| hF.add <| hG.const_smul _]

end

lemma coverDirichletPair_comp (g : SL(2,ℂ)) (F G : EuclideanSpatial→ℂ)
    (p : EuclideanSpatial) (hp : 0<p 2)
    (hF : DifferentiableAt ℝ F <| euclideanAction g p)
    (hG : DifferentiableAt ℝ G <| euclideanAction g p) :
    coverDirichletPair (F ∘ euclideanAction g) (G ∘ euclideanAction g) p=
      coverDirichletPair F G (euclideanAction g p) := by
  obtain ⟨der,hder,_⟩ := hyperbolicDifferentialIsometry g p hp
  rw [coverDirichletPair_polarization _ _ p (hF.comp p hder.differentiableAt)
    <| hG.comp p hder.differentiableAt,coverDirichletPair_polarization F G _ hF hG]
  have ha : F ∘ euclideanAction g+G ∘ euclideanAction g=(F+G) ∘ euclideanAction g := rfl
  have hs : F ∘ euclideanAction g-G ∘ euclideanAction g=(F-G) ∘ euclideanAction g := rfl
  have hai : F ∘ euclideanAction g+Complex.I•G ∘ euclideanAction g=
      (F+Complex.I•G) ∘ euclideanAction g := rfl
  have hsi : F ∘ euclideanAction g-Complex.I•G ∘ euclideanAction g=
      (F-Complex.I•G) ∘ euclideanAction g := rfl
  rw [ha,hs,hai,hsi,coverEnergyDensity_comp g _ p hp <| hF.add hG,
    coverEnergyDensity_comp g _ p hp <| hF.sub hG,
    coverEnergyDensity_comp g _ p hp <| hF.add <| hG.const_smul _,
    coverEnergyDensity_comp g _ p hp <| hF.sub <| hG.const_smul _]

lemma coverDirichletPair_sum_right {ι : Type*} (s : Finset ι)
    (F : EuclideanSpatial→ℂ) (G : ι→EuclideanSpatial→ℂ) (p : EuclideanSpatial)
    (hG : ∀i∈s,DifferentiableAt ℝ (G i) p) :
    coverDirichletPair F (∑i∈s,G i ·) p=∑i∈s,coverDirichletPair F (G i) p := by
  simp only [coverDirichletPair,coverGradientAt_sum s G p hG,inner_sum]

lemma coverDirichletPair_norm_le (F G : EuclideanSpatial→ℂ) (p : EuclideanSpatial)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    ‖coverDirichletPair F G p‖≤(coverEnergyDensity F p+coverEnergyDensity G p)/2 := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (coverGradientAt F p) <| coverGradientAt G p
  have hs := sq_nonneg <| ‖coverGradientAt F p‖-‖coverGradientAt G p‖
  rw [←coverGradientAt_norm_sq F p hF,←coverGradientAt_norm_sq G p hG]
  exact le_trans hh <| by nlinarith

lemma kernelDirichletPairDensity_eq_cover (f h : kernelSmoothTests) (w : HyperbolicSpace) :
    kernelDirichletPairDensity f h (integralOrbitProjection globalKubotaKernel w)=
      coverDirichletPair (kernelTestField f) (kernelTestField h) (hyperbolicEuclideanCoordinates w) := by
  rw [kernelDirichletPairDensity_coordinate]
  rfl

open Complex ActualEisensteinCubic

section

section

lemma kernelTestField_comp_contDiffAt (f : kernelSmoothTests) (g : SL(2,ℂ))
    (p : EuclideanSpatial) (hp : 0<p 2) :
    ContDiffAt ℝ ∞ (kernelTestField f ∘ euclideanAction g) p := by
  simpa only [Function.comp_def,kernelTestField,euclideanAction,euclideanToHyperbolic_coordinates] using ((((f.2.1.comp kernelProjection_contMDiff).comp <| hyperbolicAction_contMDiff g)
    (euclideanToHyperbolic p)).comp p (euclideanToHyperbolic_contMDiffAt p hp)).contDiffAt

lemma coverGradientAt_lift_continuous (F : EuclideanSpatial→ℂ)
    (hF : ∀p,0<p 2→ContDiffAt ℝ ∞ F p) :
    Continuous fun w : HyperbolicSpace=>coverGradientAt F <| hyperbolicEuclideanCoordinates w := by
  apply PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3=>ℂ) |>.symm.continuous.comp
  apply continuous_pi
  intro j
  apply Complex.continuous_ofReal.comp hyperbolicHeight_continuous |>.mul
  rw [continuous_iff_continuousAt]
  intro w
  exact hF _ (hyperbolicHeight_pos w) |>.continuousAt_fderiv (by simp) |>.clm_apply
    continuousAt_const |>.comp hyperbolicEuclideanCoordinates_continuous.continuousAt

section
variable (g : SL(2,ℂ)) (f h : kernelSmoothTests)

def kernelCorrespondencePairLift (w : HyperbolicSpace) : ℂ :=
  coverDirichletPair (kernelTestField f) (kernelTestField h ∘ euclideanAction g)
    <| hyperbolicEuclideanCoordinates w

lemma kernelCorrespondencePairLift_continuous :
    Continuous <| kernelCorrespondencePairLift g f h :=
  coverGradientAt_lift_continuous _ (kernelTestField_contDiffAt f) |>.inner
    <| coverGradientAt_lift_continuous _ <| kernelTestField_comp_contDiffAt h g

end
variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

variable (f h : kernelSmoothTests)

include hHK hJK he in
omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePairLift_invariant (k : H) (w : HyperbolicSpace) :
    kernelCorrespondencePairLift g f h (k•w)=kernelCorrespondencePairLift g f h w := by
  let A := integralComplexMatrix (k:SL(2,ActualEisensteinCubic.O))
  let B := integralComplexMatrix (e k:SL(2,ActualEisensteinCubic.O))
  have hfi : kernelTestField f ∘ euclideanAction A=kernelTestField f :=
    funext <| kernelTestField_invariant f ⟨(k:SL(2,ActualEisensteinCubic.O)),hHK k.property⟩
  have hhi : (kernelTestField h ∘ euclideanAction g) ∘ euclideanAction A=
      kernelTestField h ∘ euclideanAction g := by
    rw [Function.comp_assoc,←euclideanAction_mul,he k,euclideanAction_mul,←Function.comp_assoc]
    have hh : kernelTestField h ∘ euclideanAction B=kernelTestField h :=
      funext <| kernelTestField_invariant h ⟨(e k:SL(2,ActualEisensteinCubic.O)),hJK (e k).property⟩
    rw [hh]
  have hp := hyperbolicHeight_pos w
  have hh := coverDirichletPair_comp A (kernelTestField f) (kernelTestField h ∘ euclideanAction g)
    (hyperbolicEuclideanCoordinates w) hp
    (kernelTestField_contDiffAt f _ (euclideanAction_positive A _) |>.differentiableAt <| by simp)
    <| kernelTestField_comp_contDiffAt h g _ (euclideanAction_positive A _) |>.differentiableAt <| by simp
  rw [hfi,hhi] at hh
  change _=coverDirichletPair (kernelTestField f) (kernelTestField h ∘ euclideanAction g)
    (hyperbolicEuclideanCoordinates w)
  rw [integralSubgroup_smul]
  simpa only [kernelCorrespondencePairLift,A,euclideanAction,euclideanToHyperbolic_coordinates] using hh.symm

def kernelCorrespondencePair : IntegralOrbitQuotient H→ℂ :=
  Quotient.lift (kernelCorrespondencePairLift g f h) <| by
    rintro w v ⟨k,rfl⟩
    exact kernelCorrespondencePairLift_invariant hHK hJK e g he f h k w |>.symm

omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePair_projection (w : HyperbolicSpace) :
    kernelCorrespondencePair hHK hJK e g he f h (integralOrbitProjection H w)=
      kernelCorrespondencePairLift g f h w := rfl

omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePair_measurable :
    Measurable <| kernelCorrespondencePair hHK hJK e g he f h :=
  measurable_from_quotient.mpr (kernelCorrespondencePairLift_continuous g f h).measurable

omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePair_norm_le (q : IntegralOrbitQuotient H) :
    ‖kernelCorrespondencePair hHK hJK e g he f h q‖≤
      (kernelQuotientEnergyDensity f (integralCoverMap hHK q)+
        kernelQuotientEnergyDensity h (integralCoverMap hJK <| integralConjugateMap e g he q))/2 := by
  induction q using Quotient.inductionOn with
  | _ w =>
    have hf := kernelTestField_contDiffAt f (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w) |>.differentiableAt <| by simp
    have hb := coverDirichletPair_norm_le (kernelTestField f) (kernelTestField h ∘ euclideanAction g)
      (hyperbolicEuclideanCoordinates w) hf <| kernelTestField_comp_contDiffAt h g (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w) |>.differentiableAt <| by simp
    rw [coverEnergyDensity_comp g _ _ (hyperbolicHeight_pos w)
      <| kernelTestField_contDiffAt h _ (euclideanAction_positive g _) |>.differentiableAt <| by simp] at hb
    change ‖kernelCorrespondencePairLift g f h w‖≤
      (kernelTestEnergyDensity f w+kernelTestEnergyDensity h (g•w))/2
    simpa only [kernelCorrespondencePairLift,kernelTestEnergyDensity_eq_cover,euclideanAction,
      euclideanToHyperbolic_coordinates] using hb

lemma kernelCorrespondencePair_integrable :
    Integrable (kernelCorrespondencePair hHK hJK e g he f h) <| integralQuotientVolume H := by
  have hf := integralCoverMap_measurePreserving hHK globalKubotaKernel_le_levelThree |>.integrable_comp_of_integrable
    <| kernelQuotientEnergyDensity_integrable f |>.smul_measure
      (c:=(H.relIndex globalKubotaKernel:ℝ≥0∞)) <| by simp
  have hhh := integralConjugateMap_measurePreserving e g he
    (hHK.trans globalKubotaKernel_le_levelThree) (hJK.trans globalKubotaKernel_le_levelThree) |>.integrable_comp_of_integrable <| integralCoverMap_measurePreserving hJK globalKubotaKernel_le_levelThree |>.integrable_comp_of_integrable
      <| kernelQuotientEnergyDensity_integrable h |>.smul_measure
        (c:=(J.relIndex globalKubotaKernel:ℝ≥0∞)) <| by simp
  apply hf.add hhh |>.div_const 2 |>.mono' (kernelCorrespondencePair_measurable hHK hJK e g he f h).aestronglyMeasurable
  exact Filter.Eventually.of_forall <| kernelCorrespondencePair_norm_le hHK hJK e g he f h

end

lemma kernelCorrespondencePairLift_kernel (g : SL(2,ℂ)) (f h : kernelSmoothTests)
    (r : globalKubotaKernel) (w : HyperbolicSpace) :
    kernelCorrespondencePairLift g f h (r•w)=
      coverDirichletPair (kernelTestField f)
        (kernelTestField h ∘ euclideanAction (g*integralComplexMatrix (r:SL(2,ActualEisensteinCubic.O))))
        (hyperbolicEuclideanCoordinates w) := by
  have hf := kernelTestField_contDiffAt f _ (euclideanAction_positive (integralComplexMatrix r) <| hyperbolicEuclideanCoordinates w) |>.differentiableAt <| by simp
  have hh := kernelTestField_comp_contDiffAt h g _ (euclideanAction_positive (integralComplexMatrix r) <| hyperbolicEuclideanCoordinates w) |>.differentiableAt <| by simp
  have hp := coverDirichletPair_comp (integralComplexMatrix r) (kernelTestField f)
    (kernelTestField h ∘ euclideanAction g) (hyperbolicEuclideanCoordinates w)
    (hyperbolicHeight_pos w) hf hh
  have hfi : kernelTestField f ∘ euclideanAction (integralComplexMatrix r)=kernelTestField f :=
    funext <| kernelTestField_invariant f r
  rw [hfi,Function.comp_assoc,←euclideanAction_mul] at hp
  simpa only [kernelCorrespondencePairLift,integralSubgroup_smul,euclideanAction,
    euclideanToHyperbolic_coordinates] using hp.symm

lemma kernelTestField_comp_inverse (f : kernelSmoothTests) (g : SL(2,ℂ)) :
    (kernelTestField f ∘ euclideanAction g⁻¹) ∘ euclideanAction g=kernelTestField f := by
  funext p
  simp only [Function.comp_def,kernelTestField,euclideanAction,euclideanToHyperbolic_coordinates,
    inv_smul_smul]

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

variable (f h : kernelSmoothTests)

lemma kernelCorrespondencePair_trace (q : KernelQuotient) :
    kernelDirichletPairDensity f (kernelCorrespondenceTest hHK hJK e g he h) q=
      integralCoverTraceFunction H globalKubotaKernel
        (kernelCorrespondencePair hHK hJK e g he f h) q := by
  let : Fintype <| IntegralCoverCosets H globalKubotaKernel := Fintype.ofFinite _
  induction q using Quotient.inductionOn with
  | _ w =>
    change kernelDirichletPairDensity f (kernelCorrespondenceTest hHK hJK e g he h)
      (integralOrbitProjection globalKubotaKernel w)=_
    rw [kernelDirichletPairDensity_eq_cover]
    rw [funext <| kernelCorrespondenceTest_field hHK hJK e g he h]
    have hd (r : IntegralCoverCosets H globalKubotaKernel) :
        DifferentiableAt ℝ (kernelTestField h ∘ euclideanAction (kernelCorrespondenceMatrix g r))
          <| hyperbolicEuclideanCoordinates w :=
      kernelTestField_comp_contDiffAt h _ _ (hyperbolicHeight_pos w) |>.differentiableAt <| by simp
    have hsum := coverDirichletPair_sum_right Finset.univ (kernelTestField f)
      (fun r=>kernelTestField h ∘ euclideanAction (kernelCorrespondenceMatrix g r))
      (hyperbolicEuclideanCoordinates w) fun r _=>hd r
    simp only [Function.comp_apply] at hsum
    rw [hsum]
    change (∑r : IntegralCoverCosets H globalKubotaKernel,_)=
      ∑r : IntegralCoverCosets H globalKubotaKernel,
        kernelCorrespondencePair hHK hJK e g he f h (integralCoverFiberPoint H globalKubotaKernel r w)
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
    <| kernelCorrespondencePair_integrable hHK hJK e g he f h

omit [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondencePair_conjugate (q : IntegralOrbitQuotient H) :
    kernelCorrespondencePair hHK hJK e g he f h q=
      star (kernelCorrespondencePair hJK hHK e.symm g⁻¹
        (integralCoverIntertwines_inverse e g he) h f <| integralConjugateMap e g he q) := by
  induction q using Quotient.inductionOn with
  | _ w =>
    change kernelCorrespondencePairLift g f h w=
      star (kernelCorrespondencePairLift g⁻¹ h f <| g•w)
    have hf := kernelTestField_contDiffAt h _ (euclideanAction_positive g <| hyperbolicEuclideanCoordinates w) |>.differentiableAt <| by simp
    have hc := coverDirichletPair_comp g (kernelTestField h) (kernelTestField f ∘ euclideanAction g⁻¹)
      (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w) hf <| kernelTestField_comp_contDiffAt f g⁻¹ _ (euclideanAction_positive g <| hyperbolicEuclideanCoordinates w) |>.differentiableAt <| by simp
    rw [kernelTestField_comp_inverse] at hc
    have hs := congrArg star hc
    have hswap : star (inner ℂ
        (coverGradientAt (kernelTestField h ∘ euclideanAction g) <| hyperbolicEuclideanCoordinates w)
        <| coverGradientAt (kernelTestField f) <| hyperbolicEuclideanCoordinates w)=
        inner ℂ (coverGradientAt (kernelTestField f) <| hyperbolicEuclideanCoordinates w)
          (coverGradientAt (kernelTestField h ∘ euclideanAction g) <| hyperbolicEuclideanCoordinates w) :=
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
  have hom := kernelCorrespondencePair_measurable hJK hHK e.symm g⁻¹
    (integralCoverIntertwines_inverse e g he) h f
  have hm := integralConjugateMap_measurePreserving e g he
    (hHK.trans globalKubotaKernel_le_levelThree) <| hJK.trans globalKubotaKernel_le_levelThree
  rw [kernelCorrespondenceForm_integral]
  calc
    _ = ∫q,star (opposite <| integralConjugateMap e g he q)∂integralQuotientVolume H := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall <| kernelCorrespondencePair_conjugate hHK hJK e g he f h
    _ = ∫q,star (opposite q)∂integralQuotientVolume J := by
      have hh := integral_map («μ»:=integralQuotientVolume H) hm.measurable.aemeasurable
        (continuous_star.measurable.comp hom).aestronglyMeasurable
      rw [hm.map_eq] at hh
      exact hh.symm
    _ = star (∫q,opposite q∂integralQuotientVolume J) := by
      exact integral_conj
    _ = _ := by
      rw [←kernelCorrespondenceForm_integral hJK hHK e.symm g⁻¹
        <| integralCoverIntertwines_inverse e g he,kernelDirichletForm_conj]

end

section
variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

lemma kernelCorrespondenceEnergy_pairing_core (f h : kernelSmoothTests) :
    inner ℂ (kernelEnergyGraphCore f)
      (kernelCorrespondenceEnergy hHK hJK e g he <| kernelEnergyGraphCore h)=
    inner ℂ (kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹
      (integralCoverIntertwines_inverse e g he) <| kernelEnergyGraphCore f) (kernelEnergyGraphCore h) := by
  rw [kernelCorrespondenceEnergy_core,kernelCorrespondenceEnergy_core,
    kernelEnergyGraph_inner,kernelEnergyGraph_inner]
  simp only [kernelEnergyMass_core,kernelEnergyGradient_core,kernelGradientToL2_inner]
  rw [kernelCorrespondenceTest_mass,kernelCorrespondenceTest_mass,
    kernelCorrespondenceL2_pairing,kernelCorrespondenceForm_adjoint]

theorem kernelCorrespondenceEnergy_pairing (u v : KernelEnergyGraph) :
    inner ℂ u (kernelCorrespondenceEnergy hHK hJK e g he v)=
      inner ℂ (kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹
        (integralCoverIntertwines_inverse e g he) u) v := by
  apply congrFun (kernelEnergyGraphCore_dense.equalizer
    (continuous_id.inner continuous_const)
    (kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹
      (integralCoverIntertwines_inverse e g he) |>.continuous.inner continuous_const) ?_) u
  funext f
  apply congrFun (kernelEnergyGraphCore_dense.equalizer
    (continuous_const.inner (kernelCorrespondenceEnergy hHK hJK e g he).continuous)
    (continuous_const.inner continuous_id) ?_) v
  funext h
  apply kernelCorrespondenceEnergy_pairing_core

lemma kernelCorrespondenceEnergy_pairing_left (u v : KernelEnergyGraph) :
    inner ℂ (kernelCorrespondenceEnergy hHK hJK e g he u) v=
      inner ℂ u (kernelCorrespondenceEnergy hJK hHK e.symm g⁻¹
        (integralCoverIntertwines_inverse e g he) v) := by
  simpa only [←starRingEnd_apply,inner_conj_symm] using (congrArg star <| kernelCorrespondenceEnergy_pairing hHK hJK e g he v u)

lemma kernelCorrespondenceL2_pairing_left (F G : KernelQuotientL2) :
    inner ℂ (kernelCorrespondenceL2 hHK hJK e g he F) G=
      inner ℂ F (kernelCorrespondenceL2 hJK hHK e.symm g⁻¹
        (integralCoverIntertwines_inverse e g he) G) := by
  have hh := congrArg star <| kernelCorrespondenceL2_pairing hHK hJK e g he G F
  simpa using hh

theorem kernelCorrespondence_variationalSolution (F : KernelQuotientL2) :
    kernelCorrespondenceEnergy hHK hJK e g he (kernelVariationalSolution F)=
      kernelVariationalSolution (kernelCorrespondenceL2 hHK hJK e g he F) := by
  apply kernelVariationalSolution_unique
  intro v
  rw [←kernelEnergyGraph_inner,kernelCorrespondenceEnergy_pairing_left,
    kernelEnergyGraph_inner,kernelVariationalSolution_equation,
    kernelCorrespondenceEnergy_mass]
  exact kernelCorrespondenceL2_pairing_left hHK hJK e g he F (kernelEnergyMass v) |>.symm

theorem kernelCorrespondence_variationalResolvent (F : KernelQuotientL2) :
    kernelVariationalResolvent (kernelCorrespondenceL2 hHK hJK e g he F)=
      kernelCorrespondenceL2 hHK hJK e g he (kernelVariationalResolvent F) := by
  change kernelEnergyMass (kernelVariationalSolution <| kernelCorrespondenceL2 hHK hJK e g he F)=_
  rw [←kernelCorrespondence_variationalSolution,kernelCorrespondenceEnergy_mass]
  rfl

theorem kernelCorrespondence_operatorGraph (F G : KernelQuotientL2)
    (hFG : (F,G)∈kernelEnergyLaplacian.graph) :
    (kernelCorrespondenceL2 hHK hJK e g he F,
      kernelCorrespondenceL2 hHK hJK e g he G)∈kernelEnergyLaplacian.graph := by
  rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph] at hFG ⊢
  rw [←map_add,kernelCorrespondence_variationalResolvent,hFG]

theorem kernelCorrespondence_eigenvector (F : KernelQuotientL2) (eigenvalue : ℂ)
    (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph) :
    (kernelCorrespondenceL2 hHK hJK e g he F,
      eigenvalue • kernelCorrespondenceL2 hHK hJK e g he F)∈kernelEnergyLaplacian.graph := by
  simpa only [map_smul] using kernelCorrespondence_operatorGraph hHK hJK e g he F (eigenvalue • F) hF

end

section

section

lemma cuspFrequency_mul_right (h c:Eis) : cuspFrequency (h*c)=cuspFrequency h*eisEmbedding c := by
  unfold cuspFrequency
  rw [map_mul]
  ring

lemma cusp_character_continuous (h:Eis) :
    Continuous fun z:ℂ=>ShortDraftTrace.breveE <| -cuspFrequency h*z := by
  change Continuous fun z =>Complex.exp <| 2*Real.pi*Complex.I*
    (-cuspFrequency h*z+starRingEnd ℂ (-cuspFrequency h*z))
  fun_prop

lemma cusp_character_fractional_period (c:Eis) (hc:c≠0) (h q:Eis) (z:ℂ) :
    ShortDraftTrace.breveE (-cuspFrequency (h*c)*(z+3*eisEmbedding q/eisEmbedding c))=
      ShortDraftTrace.breveE (-cuspFrequency (h*c)*z) := by
  rw [mul_add,AddChar.map_add_eq_mul]
  rw [show -cuspFrequency (h*c)*(3*eisEmbedding q/eisEmbedding c)=
      -cuspFrequency h*(3*eisEmbedding q) by
    rw [cuspFrequency_mul_right]
    field_simp [eisEmbedding_ne_zero hc]]
  rw [show ShortDraftTrace.breveE (-cuspFrequency h*(3*eisEmbedding q))=1 by
    simpa only [zero_add,mul_zero,AddChar.map_zero_eq_one] using cuspFrequency_negative_period h q 0,mul_one]

lemma period_fourier_fractional_translation (f:ℂ→ℂ)
    (hf:∀n:Eis,∀z:ℂ,f (z+3*eisEmbedding n)=f z)
    (c:Eis) (hc:c≠0) (h q:Eis) :
    (∫z in periodDomain,f (z+3*eisEmbedding q/eisEmbedding c)*
      ShortDraftTrace.breveE (-cuspFrequency (h*c)*z))=
    ∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency (h*c)*z) := by
  let g :=fun z=>f z*ShortDraftTrace.breveE (-cuspFrequency (h*c)*z)
  have hg (n:Eis) (z:ℂ):g (z+3*eisEmbedding n)=g z:=by
    dsimp [g]
    rw [hf,cuspFrequency_negative_period]
  have hi:=period_integral_translation g hg <| 3*eisEmbedding q/eisEmbedding c
  have hp (z:ℂ):g (3*eisEmbedding q/eisEmbedding c+z)=
      f (z+3*eisEmbedding q/eisEmbedding c)*ShortDraftTrace.breveE (-cuspFrequency (h*c)*z):=by
    dsimp [g]
    rw [add_comm (3*eisEmbedding q/eisEmbedding c) z,cusp_character_fractional_period c hc]
  simpa only [hp,g] using hi

end

lemma cube_upperPoint_continuous (v:ℝ) (hv:0<v) : Continuous (upperPoint · v hv) := by
  let c:ℂ→UpperCoordinates:=fun z=>⟨(z,v),hv⟩
  have hc:Continuous c:=by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk continuous_const
  exact continuous_upperCoordinates.comp hc

theorem cubeAverage_fourier (p:Eis) (hp:p≠0) (F:HyperbolicSpace→ℂ) (hF:Continuous F)
    (hperiod:∀n:Eis,∀w:HyperbolicSpace,F (complexTranslation (3*eisEmbedding n) • w)=F w)
    (h:Eis) (v:ℝ) (hv:0<v) :
    (∫z in periodDomain,cubeAverage p hp F (upperPoint z v hv)*ShortDraftTrace.breveE (-cuspFrequency h*z))=
      ∫z in periodDomain,F (upperPoint z (v/‖eisEmbedding p‖^3)
        <| div_pos hv <| pow_pos (norm_pos_iff.mpr <| eisEmbedding_ne_zero hp) 3)*
        ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z) := by
  let V:=v/‖eisEmbedding p‖^3
  have hV :=div_pos hv <| pow_pos (norm_pos_iff.mpr <| eisEmbedding_ne_zero hp) 3
  let f :=fun z=>F <| upperPoint z V hV
  let H :=fun z=>cubeAverage p hp F (upperPoint z v hv)*ShortDraftTrace.breveE (-cuspFrequency h*z)
  have hf :=hF.comp <| cube_upperPoint_continuous V hV
  have hfperiod (n:Eis) (z:ℂ):f (z+3*eisEmbedding n)=f z:=by
    dsimp [f]
    rw [←complexTranslation_action]
    exact hperiod n _
  have hH :=
    cubeAverage_continuous p hp F hF |>.comp (cube_upperPoint_continuous v hv) |>.mul <| cusp_character_continuous h
  have hHperiod (n:Eis) (z:ℂ):H (z+3*eisEmbedding n)=H z:=by
    dsimp [H]
    rw [←complexTranslation_action,cubeAverage_period_three p hp F hperiod,cuspFrequency_negative_period]
  let term (r:Eis⧸⟮p^3⟯) (z:ℂ):=
    f (z+3*eisEmbedding (GaussianShiftedPartition.representative (p^3) r)/eisEmbedding (p^3))*
      ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z)
  have hpoint (z:ℂ):H (eisEmbedding (p^3)*z)=
      (Ideal.absNorm ⟮p⟯:ℂ)⁻¹^3*(∑' r:Eis⧸⟮p^3⟯,term r z):=by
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
    dsimp only [term,f]
    rw [cubeAverageMatrix_action]
    congr 2
    apply upperPoint_congr
    · rw [map_pow]
      field_simp [eisEmbedding_ne_zero hp]
    · rfl
  let :=finite_quotient_span <| pow_ne_zero 3 hp
  let:Fintype <| Eis⧸⟮p^3⟯:=Fintype.ofFinite _
  have hi (r:Eis⧸⟮p^3⟯):IntegrableOn (term r) periodDomain:=by
    apply periodDomain_integrable_of_continuous
    exact hf.comp (continuous_id.add continuous_const) |>.mul <| cusp_character_continuous <| h*p^3
  have hint:(∫z in periodDomain,∑' r:Eis⧸⟮p^3⟯,term r z)=
      ∑' r:Eis⧸⟮p^3⟯,∫z in periodDomain,term r z:=by
    simp only [tsum_fintype]
    exact integral_finsetSum _ fun r _=>hi r
  have hterm (r:Eis⧸⟮p^3⟯):
      (∫z in periodDomain,term r z)=∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z):=
    period_fourier_fractional_translation f hfperiod (p^3) (pow_ne_zero 3 hp) h _
  have hcard:(Nat.card <| Eis⧸⟮p^3⟯:ℂ)=(Ideal.absNorm ⟮p⟯:ℂ)^3:=by
    change (Ideal.absNorm ⟮p^3⟯:ℂ)=_
    rw [←Ideal.span_singleton_pow,map_pow,Nat.cast_pow]
  have hq:(Ideal.absNorm ⟮p⟯:ℂ)≠0:=by exact_mod_cast (Ideal.absNorm_ne_zero_iff _ |>.mpr <| finite_quotient_span hp)
  change (∫z in periodDomain,H z)=∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z)
  calc
    _ = (Ideal.absNorm ⟮p⟯:ℂ)⁻¹^3*
        (∑' r:Eis⧸⟮p^3⟯,∫z in periodDomain,term r z) :=
      Eq.trans (period_integral_eisenstein_mul H hH.measurable hHperiod (p^3) <| pow_ne_zero 3 hp).symm <| by
      simp_rw [hpoint]
      rw [integral_const_mul,hint]
    _=(Ideal.absNorm ⟮p⟯:ℂ)⁻¹^3*
        (∑' (_:Eis⧸⟮p^3⟯),∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency (h*p^3)*z)):=by
      congr 1
      exact tsum_congr hterm
  rw [tsum_const,nsmul_eq_mul,hcard];field_simp

end

section
variable (p:Eis) (hp:p≠0)
  (hU:∀w:HyperbolicSpace,cubeAverage p hp cubicSourceResidualFunction w=
    (Ideal.absNorm ⟮p⟯:ℂ)⁻¹*cubicSourceResidualFunction w)
  (h:Eis) (v:ℝ) (hv:0<v)
include hv

theorem cubeSource_fourier :
    (∫z in periodDomain,cubeAverage p hp cubicSourceResidualFunction (upperPoint z v hv)*
      ShortDraftTrace.breveE (-cuspFrequency h*z))=
    ((9*Real.sqrt 3/2:ℝ):ℂ)*sourceResidualFullModeAmplitude (v/‖eisEmbedding p‖^3) (h*p^3) := by
  rw [cubeAverage_fourier p hp cubicSourceResidualFunction cubicSourceResidualFunction_continuous
    cubicSource_period_three h v hv]
  simp_rw [cubicSourceResidualFunction_eq_bessel]
  apply sourceBesselFunction_fourier

include hU in
lemma cubeSource_amplitude_of_eigenrelation :
    sourceResidualFullModeAmplitude (v/‖eisEmbedding p‖^3) (h*p^3)=
      (Ideal.absNorm ⟮p⟯:ℂ)⁻¹*sourceResidualFullModeAmplitude v h := by
  have hc:((9*Real.sqrt 3/2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr <| by positivity
  apply mul_left_cancel₀ hc
  calc
    _=∫z in periodDomain,cubeAverage p hp cubicSourceResidualFunction (upperPoint z v hv)*
      ShortDraftTrace.breveE (-cuspFrequency h*z):=cubeSource_fourier p hp h v hv |>.symm
    _=(Ideal.absNorm ⟮p⟯:ℂ)⁻¹*
      (∫z in periodDomain,cubicSourceResidualFunction (upperPoint z v hv)*
        ShortDraftTrace.breveE (-cuspFrequency h*z)):=by
      simp_rw [hU,mul_assoc]
      exact integral_const_mul _ _
    _=(Ideal.absNorm ⟮p⟯:ℂ)⁻¹*
      (((9*Real.sqrt 3/2:ℝ):ℂ)*sourceResidualFullModeAmplitude v h):=by
      simp_rw [cubicSourceResidualFunction_eq_bessel]
      rw [sourceBesselFunction_fourier]
    _=_:=by ring

end

lemma schlafliBesselK_cubic_ne_zero (x:ℝ) (hx:0<x) : schlafliBesselK (1/3:ℂ) x≠0 := by
  have hp :=
    lt_of_lt_of_le (mul_pos cubicBesselLowerConstant_pos <| Real.exp_pos _) <| schlafliBesselK_cubic_lower x hx
  intro he
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl 0 hp

theorem sourceResidualFourierCoefficient_cube_of_eigenrelation (p:Eis) (hp:p≠0)
    (hU:∀w:HyperbolicSpace,cubeAverage p hp cubicSourceResidualFunction w=
      (Ideal.absNorm ⟮p⟯:ℂ)⁻¹*cubicSourceResidualFunction w)
    (h:Eis) (hh:h≠0) :
    sourceResidualFourierCoefficient (h*p^3)=(‖eisEmbedding p‖:ℂ)*sourceResidualFourierCoefficient h := by
  have hhp :=mul_ne_zero hh <| pow_ne_zero 3 hp
  have hr :=norm_pos_iff.mpr <| eisEmbedding_ne_zero hp
  have hrC :=Complex.ofReal_ne_zero.mpr hr.ne'
  have hf:‖cuspFrequency <| h*p^3‖=‖cuspFrequency h‖*‖eisEmbedding p‖^3:=by
    rw [cuspFrequency_mul_right,norm_mul,map_pow,norm_pow]
  have hx:0<4*Real.pi*‖cuspFrequency h‖:=mul_pos (mul_pos (by norm_num) Real.pi_pos) <| norm_pos_iff.mpr <| cuspFrequency_ne_zero h hh
  have hK:=schlafliBesselK_cubic_ne_zero _ hx
  have he:=cubeSource_amplitude_of_eigenrelation p hp hU h 1 <| by norm_num
  simp only [sourceResidualFullModeAmplitude,ite_eq_right hhp,ite_eq_right hh,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_pow,mul_one,hf] at he
  have harg:4*Real.pi*(‖cuspFrequency h‖*‖eisEmbedding p‖^3)*(1/‖eisEmbedding p‖^3)=
      4*Real.pi*‖cuspFrequency h‖:=by field_simp
  rw [harg] at he
  have he':sourceResidualFourierCoefficient (h*p^3)/(‖eisEmbedding p‖:ℂ)^3=
      (Ideal.absNorm ⟮p⟯:ℂ)⁻¹*sourceResidualFourierCoefficient h:=by
    apply mul_right_cancel₀ hK
    simpa only [div_eq_mul_inv,one_mul,mul_assoc] using he
  have hn:(Ideal.absNorm ⟮p⟯:ℂ)=(‖eisEmbedding p‖:ℂ)^2:=by
    exact_mod_cast eisEmbedding_norm_sq_eq_absNorm_span p |>.symm
  grind

end OAI.CubicEisenstein
