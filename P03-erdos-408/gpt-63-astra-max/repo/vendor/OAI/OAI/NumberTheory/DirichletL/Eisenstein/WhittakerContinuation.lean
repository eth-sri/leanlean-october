module

public import OAI.NumberTheory.DirichletL.Eisenstein.CutoffApproximation
public import OAI.NumberTheory.DirichletL.Eisenstein.ConjugateLevelAction

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

section
open Filter MeasureTheory
open scoped Topology FourierTransform
open Complex
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff
open Set

section
open scoped MatrixGroups

def cubicEisensteinResidue : KernelQuotientL2 :=
  kernelEisensteinResidueVector 2 3 (by norm_num) <| by norm_num

lemma cubicEisensteinResidue_nonzero_character :
    cubicEisensteinResidue≠0 ∧
      ∀M : CubicKubota.levelThree,kernelLevelPullback M cubicEisensteinResidue=
        CubicKubota.complexCharacter M • cubicEisensteinResidue := by
  apply kernelEisensteinResidueVector_nonzero_character_of_initial_overlap 2 3 (by norm_num) <| by norm_num
  intro s hs hi
  exact kernelEisensteinL2Correction_initial_overlap 2 3 (by norm_num) (by norm_num) s hs hi

lemma cubicEisensteinResidue_character (M : CubicKubota.levelThree) :
    kernelLevelPullback M cubicEisensteinResidue=
      CubicKubota.complexCharacter M • cubicEisensteinResidue :=
  cubicEisensteinResidue_nonzero_character.2 M

lemma cubicEisensteinResidue_eigenvector :
    (cubicEisensteinResidue,(8/9:ℂ) • cubicEisensteinResidue)∈kernelEnergyLaplacian.graph :=
  kernelEisensteinResidueVector_graph 2 3 (by norm_num) <| by norm_num

lemma cubicEisensteinResidue_cusp_average :
    kernelCuspStripAverage cubicEisensteinResidue=cuspConstantAverageResidue := by
  apply kernelEisensteinResidueVector_average_of_overlap 2 3 (by norm_num) <| by norm_num
  intro s hs hi
  apply kernelCuspAverageFamily_eq_of_initial_overlap 2 3 (by norm_num) (by norm_num) s <| by linarith
  exact kernelEisensteinL2Correction_initial_overlap 2 3 (by norm_num) (by norm_num) s hs hi

variable (S : Set KernelQuotient) (hS : IsCompact S)

lemma cubicEisensteinResidue_local_limit :
    Tendsto (fun s : ℂ => (s-4/3) •
      kernelLocalCorrectedSeed S hS 2 3 (by norm_num) (by norm_num) s)
      (𝓝[≠] (4/3:ℂ))
      <| 𝓝 <| kernelMassRestrictionCLM S hS.measurableSet cubicEisensteinResidue :=
  kernelLocalCorrectedSeed_residue_limit S hS 2 3 (by norm_num) <| by norm_num

lemma cubicEisensteinLocalFamily_initial_ae
    (s : ℂ) (hs : 4<s.re) (hi : 0<s.im) :
    (kernelLocalCorrectedSeed S hS 2 3 (by norm_num) (by norm_num) s : KernelQuotient→ℂ)
      =ᵐ[integralQuotientVolume globalKubotaKernel]
        S.indicator (kernelQuotientEisenstein s <| by linarith) := by
  have hlocal := kernelLocalCorrectedSeed_ae_eq S hS 2 3 (by norm_num) (by norm_num) s
  filter_upwards [hlocal,(kernelEisensteinL2Correction_initial_overlap 2 3 (by norm_num) (by norm_num) s hs hi)] with q hq hc
  rw [hq]
  by_cases hmem : q∈S
  · rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem]
    change kernelQuotientSeed 2 3 s q+kernelEisensteinL2Correction 2 3 (by norm_num) (by norm_num) s q=_
    rw [hc]
    ring
  · rw [Set.indicator_of_notMem hmem,Set.indicator_of_notMem hmem]

end

section

def whittakerHeight (v : ℝ) : ℝ := max 5 v
def whittakerBase (p : ℝ × ℂ) : ℝ := whittakerHeight p.1*(1+‖p.2‖^2)

section
variable (freq s : ℂ) (p : ℝ × ℂ)

def whittakerIntegrand : ℂ :=
  (whittakerHeight p.1:ℂ)⁻¹*(whittakerBase p:ℂ)^(-s)*
    ShortDraftTrace.breveE (-(freq*whittakerHeight p.1)*p.2)

def whittakerIntegrandDeriv : ℂ :=
  -(Real.log <| whittakerBase p:ℂ)*whittakerIntegrand freq s p

end

def whittakerProductVolume : Measure (ℝ × ℂ) :=
  volume.restrict (Set.Icc (5:ℝ) 6) |>.prod volume

lemma whittakerHeight_ge_one (v : ℝ) : 1≤whittakerHeight v := (by norm_num : (1:ℝ)≤5).trans <| le_max_left _ _

section
variable (p : ℝ × ℂ)

lemma whittakerBase_ge : 1+‖p.2‖^2≤whittakerBase p := le_mul_of_one_le_left (by positivity) <| whittakerHeight_ge_one p.1

lemma whittakerBase_ge_one : 1≤whittakerBase p :=
  (by nlinarith [sq_nonneg ‖p.2‖] : 1≤1+‖p.2‖^2).trans <| whittakerBase_ge p

lemma whittakerBase_pos : 0<whittakerBase p :=
  zero_lt_one.trans_le <| whittakerBase_ge_one p

end

section
variable (freq s : ℂ)

lemma whittakerIntegrand_continuous : Continuous <| whittakerIntegrand freq s := by
  have hv : Continuous fun p : ℝ × ℂ => whittakerHeight p.1 := by
    unfold whittakerHeight
    fun_prop
  have hp : Continuous fun p : ℝ × ℂ => (whittakerBase p:ℂ)^(-s) :=
    Complex.continuous_ofReal.comp (by unfold whittakerBase; fun_prop) |>.cpow continuous_const
      fun p => Complex.ofReal_mem_slitPlane.mpr <| whittakerBase_pos p
  have hi :=
    Complex.continuous_ofReal.comp hv |>.inv₀ fun p => by
      change (whittakerHeight p.1:ℂ)≠0
      exact_mod_cast zero_lt_one.trans_le (whittakerHeight_ge_one p.1) |>.ne'
  exact hi.mul hp |>.mul <| by
    change Continuous fun p : ℝ × ℂ => Complex.exp <| 2*Real.pi*Complex.I*
      (-(freq*whittakerHeight p.1)*p.2+starRingEnd ℂ (-(freq*whittakerHeight p.1)*p.2))
    fun_prop

lemma whittakerIntegrandDeriv_continuous : Continuous <| whittakerIntegrandDeriv freq s := by
  have hb : Continuous whittakerBase := by unfold whittakerBase whittakerHeight; fun_prop
  exact Complex.continuous_ofReal.comp (hb.log fun p => whittakerBase_pos p |>.ne') |>.neg.mul <| whittakerIntegrand_continuous freq s

variable (p : ℝ × ℂ)

lemma whittakerIntegrand_hasDerivAt :
    HasDerivAt (whittakerIntegrand freq · p) (whittakerIntegrandDeriv freq s p) s := by
  have hn : (whittakerBase p:ℂ)≠0 := by exact_mod_cast whittakerBase_pos p |>.ne'
  convert (hasDerivAt_id s |>.neg.const_cpow (Or.inl hn) |>.const_mul
    ((whittakerHeight p.1:ℂ)⁻¹) |>.mul_const
      <| ShortDraftTrace.breveE <| -(freq*whittakerHeight p.1)*p.2) using 1
  · rfl
  · rw [←Complex.ofReal_log (whittakerBase_pos p).le]
    unfold whittakerIntegrandDeriv whittakerIntegrand
    simp only [Pi.neg_apply,id_eq]
    ring

lemma whittakerIntegrand_norm :
    ‖whittakerIntegrand freq s p‖=(whittakerHeight p.1)⁻¹*whittakerBase p^(-s.re) := by
  unfold whittakerIntegrand
  rw [norm_mul,norm_mul,breveE_norm,mul_one,norm_inv,
    Complex.norm_of_nonneg (zero_lt_one.trans_le <| whittakerHeight_ge_one p.1).le,
    Complex.norm_cpow_eq_rpow_re_of_pos <| whittakerBase_pos p]
  rfl

lemma whittakerIntegrand_norm_bound (b : ℝ) (hb : 0≤b) (hs : b≤s.re) :
    ‖whittakerIntegrand freq s p‖≤(1+‖p.2‖^2)^(-b) := by
  rw [whittakerIntegrand_norm]
  calc
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg (whittakerBase_pos p).le _)
        <| inv_le_one_of_one_le₀ <| whittakerHeight_ge_one p.1
    _ ≤ _ :=
      Real.rpow_le_rpow_of_exponent_le (whittakerBase_ge_one p) <| by linarith
    _ ≤ _ :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (whittakerBase_ge p) <| by linarith

lemma whittakerIntegrandDeriv_norm_bound
    (b ε : ℝ) (hb : 0≤b) (hε : 0<ε) (hs : b+ε≤s.re) :
    ‖whittakerIntegrandDeriv freq s p‖≤ε⁻¹*(1+‖p.2‖^2)^(-b) := by
  have hlog := Real.log_nonneg <| whittakerBase_ge_one p
  unfold whittakerIntegrandDeriv
  rw [norm_mul,norm_neg,Complex.norm_of_nonneg hlog,whittakerIntegrand_norm]
  calc
    _ ≤ Real.log (whittakerBase p)*whittakerBase p^(-s.re) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Real.rpow_nonneg (whittakerBase_pos p).le _)
          <| inv_le_one_of_one_le₀ <| whittakerHeight_ge_one p.1) hlog
    _ ≤ whittakerBase p^ε/ε*whittakerBase p^(-s.re) := mul_le_mul_of_nonneg_right (Real.log_le_rpow_div (whittakerBase_pos p).le hε)
        <| Real.rpow_nonneg (whittakerBase_pos p).le _
    _ = ε⁻¹*whittakerBase p^(ε-s.re) := by
      rw [Real.rpow_sub <| whittakerBase_pos p,Real.rpow_neg (whittakerBase_pos p).le]
      ring
    _ ≤ ε⁻¹*whittakerBase p^(-b) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (whittakerBase_ge_one p) <| by linarith) <| by positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (whittakerBase_ge p) <| by linarith) <| by positivity

end

lemma whittaker_bound_integrable (b : ℝ) (hb : 1<b) :
    Integrable (fun p : ℝ × ℂ => (1+‖p.2‖^2)^(-b)) whittakerProductVolume := by
  have hk : Integrable fun z : ℂ => (1+‖z‖^2)^(-b) := by
    convert hyperbolicKernel_integrable (b:ℂ) hb |>.norm using 1
    funext z
    simp only [hyperbolicKernel,Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : 0<1+‖z‖^2),Complex.neg_re,Complex.ofReal_re]
  have hv : Integrable (fun _ : ℝ => (1:ℝ)) <| volume.restrict <| Set.Icc (5:ℝ) 6 := integrable_const _
  unfold whittakerProductVolume
  simpa using hv.mul_prod hk

variable (freq s : ℂ)

lemma whittakerIntegrand_integrable (hs : 1<s.re) :
    Integrable (whittakerIntegrand freq s) whittakerProductVolume := whittaker_bound_integrable s.re hs |>.mono'
    (whittakerIntegrand_continuous freq s).aestronglyMeasurable
    (Eventually.of_forall (whittakerIntegrand_norm_bound freq s · s.re (by linarith) le_rfl))

lemma whittakerProduct_differentiableAt (hs : 1<s.re) :
    DifferentiableAt ℂ (∫p,whittakerIntegrand freq · p∂whittakerProductVolume) s := by
  let b := (s.re+1)/2
  let ε := (s.re-1)/4
  have hb : 1<b := by dsimp [b]; linarith
  have hε : 0<ε := by dsimp [ε]; linarith
  have hsb : b+ε<s.re := by dsimp [b,ε]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    («μ» := whittakerProductVolume) (F := whittakerIntegrand freq)
    (F' := whittakerIntegrandDeriv freq)
    (bound := fun p => ε⁻¹*(1+‖p.2‖^2)^(-b)) (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hsb)
    (Eventually.of_forall fun w => whittakerIntegrand_continuous freq w |>.aestronglyMeasurable)
    (whittakerIntegrand_integrable freq s hs)
    (whittakerIntegrandDeriv_continuous freq s).aestronglyMeasurable
    (Eventually.of_forall fun p w hw => whittakerIntegrandDeriv_norm_bound freq w p b ε (by linarith) hε hw.le)
    (whittaker_bound_integrable b hb |>.const_mul ε⁻¹)
    <| Eventually.of_forall fun p w _ => whittakerIntegrand_hasDerivAt freq w p
  exact h.2.differentiableAt

lemma whittakerIntegrand_eq (v : ℝ) (hv : 5≤v) (z : ℂ) :
    whittakerIntegrand freq s (v,z)=
      (v:ℂ)^(-s-1)*(hyperbolicKernel s z*ShortDraftTrace.breveE (-(freq*v)*z)) := by
  have hvp : 0<v := by linarith
  have hp : (v:ℂ)^(-s-1)=(v:ℂ)^(-s)*(v:ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ <| by exact_mod_cast hvp.ne',Complex.cpow_one,div_eq_mul_inv]
  unfold whittakerIntegrand whittakerBase whittakerHeight hyperbolicKernel
  simp only [max_eq_right hv,Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg hvp.le <| by positivity,hp]
  ring

lemma whittakerProduct_eq_average (hs : 1<s.re) :
    (∫p,whittakerIntegrand freq s p∂whittakerProductVolume)=
      ∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(-s-1)*sourceFourierKernel s (freq*v) := by
  have hi := whittakerIntegrand_integrable freq s hs
  unfold whittakerProductVolume at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  exact Eq.trans (by
      apply integral_congr_ae
      exact Eventually.of_forall <| whittakerIntegrand_eq freq s v hv.1)
    <| integral_const_mul _ _

theorem cuspWhittakerAverage_differentiableAt (hs : 1<s.re) :
    DifferentiableAt ℂ
      (fun w => ∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(-w-1)*sourceFourierKernel w (freq*v)) s := by
  exact whittakerProduct_differentiableAt freq s hs |>.congr_of_eventuallyEq <| by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    exact whittakerProduct_eq_average freq w hw |>.symm

end

section

variable (h : ActualEisensteinCubic.O)

lemma arithmeticDirichletTerm_differentiable (c : LevelLower) :
    Differentiable ℂ (arithmeticDirichletTerm · h c) := by
  by_cases hc : c.1=0
  · simp only [arithmeticDirichletTerm,ite_eq_left hc]
    exact differentiable_const _
  · have hq :=
      Complex.ofReal_ne_zero.mpr <| pow_ne_zero 2 <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hc
    simp only [arithmeticDirichletTerm,ite_eq_right hc]
    exact differentiable_id.neg.const_cpow (Or.inl hq) |>.mul_const _

lemma arithmeticDirichletTerm_norm_mono
    (a : ℝ) (s : ℂ) (ha : a≤s.re) (c : LevelLower) :
    ‖arithmeticDirichletTerm s h c‖≤‖arithmeticDirichletTerm (a:ℂ) h c‖ := by
  by_cases hc : c.1=0
  · simp only [arithmeticDirichletTerm,ite_eq_left hc,norm_zero,le_refl]
  · have hpos := sq_pos_of_pos
      <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hc
    have hq : 1≤‖eisEmbedding c.1‖^2 := by
      rw [eisEmbedding_norm_sq_eq_absNorm_span]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hc
    simp only [arithmeticDirichletTerm,ite_eq_right hc,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos,Complex.neg_re,Complex.ofReal_re]
    gcongr

section
variable (s : ℂ) (hs : 2<s.re)
include hs

theorem arithmeticDirichletSeries_differentiableAt :
    DifferentiableAt ℂ (arithmeticDirichletSeries · h) s := by
  let a := (2+s.re)/2
  have ha : 2<a := by dsimp [a]; linarith
  have has : a<s.re := by dsimp [a]; linarith
  have hsum := arithmeticDirichletTerm_summable_norm (a:ℂ) (by simpa using ha) h
  have hopen : IsOpen {z : ℂ | a<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (arithmeticDirichletSeries · h) {z : ℂ | a<z.re} := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun c => arithmeticDirichletTerm_differentiable h c |>.differentiableOn) hopen
    intro c z hz
    exact arithmeticDirichletTerm_norm_mono h a z hz.le c
  exact hd s has |>.differentiableAt <| hopen.mem_nhds has

theorem scatteringCoefficient_differentiableAt :
    DifferentiableAt ℂ (scatteringCoefficient · h) s :=
  arithmeticDirichletSeries_differentiableAt h s hs |>.div_const _

end

theorem scatteringCoefficient_analyticOnNhd :
    AnalyticOnNhd ℂ (scatteringCoefficient · h) {z : ℂ | 2<z.re} := by
  apply DifferentiableOn.analyticOnNhd
  · intro z hz
    exact scatteringCoefficient_differentiableAt h z hz |>.differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re

end

section
open scoped InnerProductSpace ComplexConjugate MatrixGroups ENNReal

lemma cuspPeriodStrip_measure_ne_top : hyperbolicVolume (cuspPeriodStrip 5 6)≠(⊤:ℝ≥0∞) := by
  have hh := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  simp_all

instance cuspStripFiniteVolume : IsFiniteMeasure <| hyperbolicVolume.restrict <| cuspPeriodStrip 5 6 :=
  isFiniteMeasure_restrict.mpr cuspPeriodStrip_measure_ne_top

abbrev CuspStripL2 := Lp ℂ 2 <| hyperbolicVolume.restrict <| cuspPeriodStrip 5 6

def kernelCuspPullback : KernelQuotientL2→L[ℂ]CuspStripL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (integralOrbitProjection globalKubotaKernel)
    (kernelProjection_cuspPeriodStrip_measurePreserving 5 6 <| by norm_num) |>.toContinuousLinearMap.comp
    <| LpToLpRestrictCLM KernelQuotient ℂ ℂ (integralQuotientVolume globalKubotaKernel) 2 kernelCuspStripSet

lemma kernelCuspPullback_ae_eq (F : KernelQuotientL2) :
    kernelCuspPullback F=ᵐ[hyperbolicVolume.restrict (cuspPeriodStrip 5 6)]
      fun w => F <| integralOrbitProjection globalKubotaKernel w := by
  have hm := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 <| by norm_num
  have hc := hm.quasiMeasurePreserving.ae_eq_comp <| LpToLpRestrictCLM_coeFn ℂ kernelCuspStripSet F
  filter_upwards [(Lp.coeFn_compMeasurePreserving
    (LpToLpRestrictCLM KernelQuotient ℂ ℂ (integralQuotientVolume globalKubotaKernel) 2 kernelCuspStripSet F) hm),hc] with w hw hc
  exact hw.trans hc

variable (h : ActualEisensteinCubic.O)

def cuspFourierPhase (w : HyperbolicSpace) : ℂ :=
  ShortDraftTrace.breveE <| -cuspFrequency h*hyperbolicHorizontal w

lemma cuspFourierPhase_continuous : Continuous <| cuspFourierPhase h := by
  have hc : Continuous fun z : ℂ => ShortDraftTrace.breveE <| -cuspFrequency h*z := by
    change Continuous fun z => Complex.exp <| 2*Real.pi*Complex.I*
      (-cuspFrequency h*z+starRingEnd ℂ (-cuspFrequency h*z))
    fun_prop
  exact hc.comp hyperbolicHorizontal_continuous

lemma cuspFourierPhase_norm (w : HyperbolicSpace) : ‖cuspFourierPhase h w‖=1 :=
  breveE_norm _

lemma cuspFourierTest_memLp :
    MemLp (fun w => star <| cuspFourierPhase h w) 2
      <| hyperbolicVolume.restrict <| cuspPeriodStrip 5 6 := by
  apply MemLp.of_bound (cuspFourierPhase_continuous h).star.aestronglyMeasurable 1
  exact Eventually.of_forall fun w => by rw [norm_star,cuspFourierPhase_norm]

def cuspFourierTestL2 : CuspStripL2 :=
  cuspFourierTest_memLp h |>.toLp fun w => star <| cuspFourierPhase h w

def kernelCuspFourier : KernelQuotientL2→L[ℂ]ℂ :=
  innerSL ℂ (cuspFourierTestL2 h) |>.comp kernelCuspPullback

lemma kernelCuspFourier_integral (F : KernelQuotientL2) :
    kernelCuspFourier h F=∫w in cuspPeriodStrip 5 6,
      F (integralOrbitProjection globalKubotaKernel w)*cuspFourierPhase h w∂hyperbolicVolume := by
  change inner ℂ (cuspFourierTestL2 h) (kernelCuspPullback F)=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (cuspFourierTest_memLp h),kernelCuspPullback_ae_eq F] with w hw hp
  rw [RCLike.inner_apply,cuspFourierTestL2,hw,hp]
  simp

lemma kernelCuspFourier_restrict (F : KernelQuotientL2) :
    kernelCuspFourier h (kernelMassRestrictionCLM kernelCuspAverageCompact
      kernelCuspAverageCompact_isCompact.measurableSet F)=kernelCuspFourier h F := by
  rw [kernelCuspFourier_integral,kernelCuspFourier_integral]
  have he := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.quasiMeasurePreserving.ae_eq_comp <| ae_restrict_of_ae
    (kernelMassRestriction_coe kernelCuspAverageCompact kernelCuspAverageCompact_isCompact.measurableSet F)
    (s := kernelCuspStripSet)
  apply integral_congr_ae
  filter_upwards [he,ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  exact congrArg (·*cuspFourierPhase h w)
    <| hw.trans <| Set.indicator_of_mem (kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩) _

variable (a b : ℝ) (ha : 0<a) (hab : a<b)

def kernelCuspFourierFamily (s : ℂ) : ℂ :=
  kernelCuspFourier h
    <| kernelLocalCorrectedSeed kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab s

lemma kernelCuspFourierFamily_residue_limit :
    Tendsto (fun s : ℂ => (s-4/3)*kernelCuspFourierFamily h a b ha hab s)
      (𝓝[≠] (4/3:ℂ)) <| 𝓝 <| kernelCuspFourier h <| kernelEisensteinResidueVector a b ha hab := by
  simpa only [Function.comp_def,map_smul,smul_eq_mul,kernelCuspFourier_restrict,kernelCuspFourierFamily] using (kernelCuspFourier h |>.continuous.continuousAt.tendsto.comp
    <| kernelLocalCorrectedSeed_residue_limit kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab)

lemma kernelCuspFourierFamily_actual_integral (s : ℂ) :
    kernelCuspFourierFamily h a b ha hab s=∫w in cuspPeriodStrip 5 6,
      kernelCorrectedSeed a b ha hab s (integralOrbitProjection globalKubotaKernel w)*
        cuspFourierPhase h w∂hyperbolicVolume := by
  rw [kernelCuspFourierFamily,kernelCuspFourier_integral]
  have he := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.quasiMeasurePreserving.ae_eq_comp <| ae_restrict_of_ae
    (kernelLocalCorrectedSeed_ae_eq kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab s)
    (s := kernelCuspStripSet)
  apply integral_congr_ae
  filter_upwards [he,ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  exact congrArg (·*cuspFourierPhase h w)
    <| hw.trans <| Set.indicator_of_mem (kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩) _

lemma kernelCuspFourierFamily_of_initial_overlap (s : ℂ) (hs : 2<s.re)
    (hoverlap : kernelEisensteinL2Correction a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
      fun q => kernelQuotientEisenstein s hs q-kernelQuotientSeed a b s q) :
    kernelCuspFourierFamily h a b ha hab s=∫w in cuspPeriodStrip 5 6,
      hyperbolicEisenstein s w*cuspFourierPhase h w∂hyperbolicVolume := by
  have hcorrected : kernelCorrectedSeed a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
      kernelQuotientEisenstein s hs := by
    filter_upwards [hoverlap] with q hq
    change kernelQuotientSeed a b s q+kernelEisensteinL2Correction a b ha hab s q=_
    rw [hq]
    ring
  have hp := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num) |>.quasiMeasurePreserving.ae_eq_comp <| ae_restrict_of_ae hcorrected (s := kernelCuspStripSet)
  rw [kernelCuspFourierFamily_actual_integral]
  apply integral_congr_ae
  filter_upwards [hp] with w hw
  exact congrArg (·*cuspFourierPhase h w)
    <| hw.trans <| kernelQuotientEisenstein_mk s hs w

end

section
open scoped MatrixGroups

section
variable (s : ℂ)

lemma hyperbolicEisenstein_cusp_fourier_average (hs : 2<s.re) (h : ActualEisensteinCubic.O) :
    (∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w*cuspFourierPhase h w∂hyperbolicVolume)=
      ∫v in Set.Icc (5:ℝ) 6,
        ((if h=0 then (v:ℂ)^s else 0)+
          (v:ℂ)^(2-s)*sourceFourierKernel s (cuspFrequency h*v)*scatteringCoefficient s h)*
          ((9*Real.sqrt 3/2:ℝ):ℂ)/(v:ℂ)^3 := by
  let g := fun w => hyperbolicEisenstein s w*cuspFourierPhase h w
  have hg := hyperbolicEisenstein_continuous s hs |>.mul <| cuspFourierPhase_continuous h
  rw [cuspPeriodStrip_integral_coordinates g hg.aestronglyMeasurable <| cuspCoordinateLift_weighted_integrable g hg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  have hpos : 0<v := lt_of_lt_of_le (by norm_num) hv.1
  have hh : (∫z in periodDomain,g (cuspCoordinateLift (v,z)))=
      eisensteinFourierCoefficient v hpos s h*((9*Real.sqrt 3/2:ℝ):ℂ) := by
    simp_rw [g,cuspCoordinateLift_positive v _ hpos,hyperbolicEisenstein_upperPoint,
      cuspFourierPhase,hyperbolicHorizontal_upperPoint]
    rw [eisensteinFourierCoefficient]
    exact div_mul_cancel₀ _ cusp_volume_ne_zero |>.symm
  dsimp only
  rw [hh,eisensteinFourierCoefficient_formula v hpos s hs h]

def cuspWhittakerHeightFactor (h : ActualEisensteinCubic.O) : ℂ :=
  ∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(-s-1)*sourceFourierKernel s (cuspFrequency h*v)

lemma hyperbolicEisenstein_cusp_fourier_nonzero (hs : 2<s.re) (h : ActualEisensteinCubic.O) (hh : h≠0) :
    (∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w*cuspFourierPhase h w∂hyperbolicVolume)=
      ((9*Real.sqrt 3/2:ℝ):ℂ)*scatteringCoefficient s h*cuspWhittakerHeightFactor s h := by
  rw [hyperbolicEisenstein_cusp_fourier_average s hs h]
  simp only [ite_eq_right hh,zero_add]
  have heq : (∫v in Set.Icc (5:ℝ) 6,
      (v:ℂ)^(2-s)*sourceFourierKernel s (cuspFrequency h*v)*scatteringCoefficient s h*
        ((9*Real.sqrt 3/2:ℝ):ℂ)/(v:ℂ)^3)=
      ∫v in Set.Icc (5:ℝ) 6,
        ((9*Real.sqrt 3/2:ℝ):ℂ)*scatteringCoefficient s h*
          ((v:ℂ)^(-s-1)*sourceFourierKernel s (cuspFrequency h*v)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    have hp : (v:ℂ)^(-s-1)=(v:ℂ)^(2-s)/(v:ℂ)^3 := by
      rw [show -s-1=2-s-3 by ring,Complex.cpow_sub _ _ <| Complex.ofReal_ne_zero.mpr <| by linarith [hv.1]]
      congr 1
      exact Complex.cpow_natCast _ 3
    dsimp only
    rw [hp]
    ring
  rw [heq,integral_const_mul]
  rfl

end

lemma kernelCuspFourierFamily_nonzero_of_initial_overlap (h : ActualEisensteinCubic.O) (hh : h≠0)
    (a b : ℝ) (ha : 0<a) (hab : a<b) (s : ℂ) (hs : 2<s.re)
    (hoverlap : kernelEisensteinL2Correction a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
      fun q => kernelQuotientEisenstein s hs q-kernelQuotientSeed a b s q) :
    kernelCuspFourierFamily h a b ha hab s=
      ((9*Real.sqrt 3/2:ℝ):ℂ)*scatteringCoefficient s h*cuspWhittakerHeightFactor s h := by
  rw [kernelCuspFourierFamily_of_initial_overlap h a b ha hab s hs hoverlap,
    hyperbolicEisenstein_cusp_fourier_nonzero s hs h hh]

end

lemma sourceFourierKernel_continuous_freq (s : ℂ) (hs : 1<s.re) :
    Continuous <| sourceFourierKernel s := by
  change Continuous fun freq => ∫z : ℂ,hyperbolicKernel s z*ShortDraftTrace.breveE (-freq*z)
  apply continuous_of_dominated (bound := fun z => ‖hyperbolicKernel s z‖)
  · exact fun freq => sourceFourierKernel_integrable s freq hs |>.aestronglyMeasurable
  · exact fun freq => Eventually.of_forall fun z => by rw [norm_mul,breveE_norm,mul_one]
  · exact hyperbolicKernel_integrable s hs |>.norm
  · filter_upwards with z
    change Continuous fun freq => hyperbolicKernel s z*
      Complex.exp (2*Real.pi*Complex.I*(-freq*z+starRingEnd ℂ (-freq*z)))
    fun_prop

lemma schlafliIntegrand_real (nu x t : ℝ) (ht : 0<t) :
    (t:ℂ)^((nu:ℂ)-1)*Complex.exp (-(t:ℂ)-(x:ℂ)^2/(4*t))=
      ((t^(nu-1)*Real.exp (-t-x^2/(4*t)):ℝ):ℂ) := by
  have hp := Complex.ofReal_cpow ht.le <| nu-1
  simp only [Complex.ofReal_sub,Complex.ofReal_one] at hp
  rw [Complex.ofReal_mul,hp,Complex.ofReal_exp]
  congr 2
  push_cast
  rfl

lemma schlafliIntegral_real_re_pos (nu x : ℝ) (hnu : 0<nu) :
    0<(schlafliIntegral (nu:ℂ) x).re := by
  let f : ℝ→ℂ := fun t => (t:ℂ)^((nu:ℂ)-1)*Complex.exp (-(t:ℂ)-(x:ℂ)^2/(4*t))
  have hi := schlafliIntegral_integrable (nu:ℂ) x hnu
  have hp (t : ℝ) (ht : 0<t) : 0<(f t).re := by
    rw [show f t=((t^(nu-1)*Real.exp (-t-x^2/(4*t)):ℝ):ℂ) from schlafliIntegrand_real nu x t ht,
      Complex.ofReal_re]
    exact mul_pos (Real.rpow_pos_of_pos ht _) <| Real.exp_pos _
  change 0<RCLike.re (∫t in Set.Ioi (0:ℝ),f t)
  rw [←integral_re hi]
  apply integral_pos_iff_support_of_nonneg_ae ?_ hi.re |>.mpr
  · have heq : Function.support (fun t => RCLike.re <| f t)=ᵐ[volume.restrict (Set.Ioi (0:ℝ))] Set.univ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply propext
      simp only [Function.mem_support,Set.mem_univ,iff_true]
      exact hp t ht |>.ne'
    rw [measure_congr heq,Measure.restrict_apply_univ]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hp t ht |>.le

lemma sourceFourierKernel_real_re_pos (sigma : ℝ) (hsigma : 1<sigma) (freq : ℂ) :
    0<(sourceFourierKernel (sigma:ℂ) freq).re := by
  have hre := congrArg Complex.re <| sourceFourierKernel_gamma_schlafli (sigma:ℂ) freq hsigma
  have hsch : 0<(schlafliIntegral ((sigma:ℂ)-1) <| 4*Real.pi*‖freq‖).re := by
    convert schlafliIntegral_real_re_pos (sigma-1) (4*Real.pi*‖freq‖) <| by linarith using 1 ; push_cast ; rfl
  rw [Complex.Gamma_ofReal] at hre
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at hre
  have hg := Real.Gamma_pos_of_pos <| show 0<sigma by linarith
  have hp := mul_pos Real.pi_pos hsch
  nlinarith

lemma cuspWhittakerHeightFactor_integrable (s : ℂ) (hs : 1<s.re) (h : ActualEisensteinCubic.O) :
    IntegrableOn (fun v : ℝ => (v:ℂ)^(-s-1)*sourceFourierKernel s (cuspFrequency h*v))
      (Set.Icc (5:ℝ) 6) volume := by
  apply ContinuousOn.integrableOn_Icc
  intro v hv
  exact ((Complex.continuousAt_ofReal_cpow_const v (-s-1) (Or.inr (lt_of_lt_of_le (by norm_num) hv.1).ne')).mul
    ((sourceFourierKernel_continuous_freq s hs).continuousAt.comp
      ((Complex.continuous_ofReal.const_mul (cuspFrequency h)).continuousAt))).continuousWithinAt

lemma cuspWhittakerHeightFactor_real_re_pos (sigma : ℝ) (hsigma : 1<sigma) (h : ActualEisensteinCubic.O) :
    0<(cuspWhittakerHeightFactor (sigma:ℂ) h).re := by
  let f : ℝ→ℂ := fun v => (v:ℂ)^(-(sigma:ℂ)-1)*sourceFourierKernel (sigma:ℂ) (cuspFrequency h*v)
  have hi :=
    cuspWhittakerHeightFactor_integrable (sigma:ℂ) hsigma h
  have hp (v : ℝ) (hv : v∈Set.Icc (5:ℝ) 6) : 0<(f v).re := by
    have hpos : 0<v := lt_of_lt_of_le (by norm_num) hv.1
    have he := Complex.ofReal_cpow hpos.le <| -sigma-1
    simp only [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one] at he
    change 0<((v:ℂ)^(-(sigma:ℂ)-1)*sourceFourierKernel (sigma:ℂ) (cuspFrequency h*v)).re
    rw [←he,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos (Real.rpow_pos_of_pos hpos _) <| sourceFourierKernel_real_re_pos sigma hsigma _
  change 0<RCLike.re (∫v in Set.Icc (5:ℝ) 6,f v)
  rw [←integral_re hi]
  apply integral_pos_iff_support_of_nonneg_ae ?_ hi.re |>.mpr
  · have heq : Function.support (fun v => RCLike.re <| f v)=ᵐ[volume.restrict (Set.Icc (5:ℝ) 6)] Set.univ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      apply propext
      simp only [Function.mem_support,Set.mem_univ,iff_true]
      exact hp v hv |>.ne'
    rw [measure_congr heq,Measure.restrict_apply_univ]
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact hp v hv |>.le

lemma cuspWhittakerHeightFactor_center_ne_zero (h : ActualEisensteinCubic.O) :
    cuspWhittakerHeightFactor (4/3:ℂ) h≠0 := by
  intro he
  have hh := cuspWhittakerHeightFactor_real_re_pos (4/3:ℝ) (by norm_num) h
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at hh
  rw [he,Complex.zero_re] at hh
  exact lt_irrefl 0 hh

end
open Filter MeasureTheory
open scoped Topology
open Finset Complex
open scoped Classical LSeries.notation ArithmeticFunction.Moebius ContDiff

section

variable (h : ActualEisensteinCubic.O)

lemma cuspWhittakerHeightFactor_analyticAt (s : ℂ) (hs : 1<s.re) :
    AnalyticAt ℂ (cuspWhittakerHeightFactor · h) s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  apply cuspWhittakerAverage_differentiableAt <;> assumption

lemma kernelCuspFourierFamily_analyticAt_nonreal (a b : ℝ)
    (ha : 0<a) (hab : a<b) (s : ℂ) (hs : s.re≠1) (hi : s.im≠0) :
    AnalyticAt ℂ (kernelCuspFourierFamily h a b ha hab) s := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := ℂ)
    (kernelCuspFourier h) _ |>.comp_of_eq
      (kernelLocalCorrectedSeed_analyticAt_nonreal kernelCuspAverageCompact
        kernelCuspAverageCompact_isCompact a b ha hab s hs hi) rfl

def nonzeroScatteringResidue : ℂ :=
  kernelCuspFourier h cubicEisensteinResidue /
    (((9*Real.sqrt 3/2:ℝ):ℂ)*cuspWhittakerHeightFactor (4/3:ℂ) h)

lemma kernelCuspFourierFamily_eq_upper (hh : h≠0) :
    Set.EqOn (kernelCuspFourierFamily h 2 3 (by norm_num) <| by norm_num)
      (fun s => ((9*Real.sqrt 3/2:ℝ):ℂ)*scatteringCoefficient s h*cuspWhittakerHeightFactor s h)
      {s : ℂ | 2<s.re ∧ 0<s.im} := by
  let domain : Set ℂ := {s | 2<s.re ∧ 0<s.im}
  have hconvex :=
    convex_Ioi (2:ℝ) |>.linear_preimage Complex.reCLM.toLinearMap |>.inter
      <| convex_Ioi (0:ℝ) |>.linear_preimage Complex.imCLM.toLinearMap
  have hleft : AnalyticOnNhd ℂ (kernelCuspFourierFamily h 2 3 (by norm_num) <| by norm_num) domain := fun s hs => kernelCuspFourierFamily_analyticAt_nonreal h 2 3 (by norm_num) (by norm_num)
      s (by linarith [hs.1]) hs.2.ne'
  have hright : AnalyticOnNhd ℂ
      (fun s => ((9*Real.sqrt 3/2:ℝ):ℂ)*scatteringCoefficient s h*cuspWhittakerHeightFactor s h) domain := fun s hs => analyticAt_const.mul (scatteringCoefficient_analyticOnNhd h s hs.1) |>.mul
      <| cuspWhittakerHeightFactor_analyticAt h s <| by linarith [hs.1]
  have hstart : (5+Complex.I:ℂ)∈domain := by norm_num [domain]
  have hopen : IsOpen {s : ℂ | 4<s.re ∧ 0<s.im} :=
    isOpen_lt continuous_const Complex.continuous_re |>.inter
      <| isOpen_lt continuous_const Complex.continuous_im
  exact hleft.eqOn_of_preconnected_of_eventuallyEq hright hconvex.isPreconnected hstart <| by
    filter_upwards [hopen.mem_nhds (by norm_num)] with s hs
    exact kernelCuspFourierFamily_nonzero_of_initial_overlap h hh 2 3
      (by norm_num) (by norm_num) s (by linarith [hs.1])
      <| kernelEisensteinL2Correction_initial_overlap 2 3 (by norm_num) (by norm_num) s hs.1 hs.2

end

section
open scoped ENNReal

theorem kernelCompact_projection_measure_bound (K : Set HyperbolicSpace) (hK : IsCompact K) :
    ∃N : ℕ,Measure.map (integralOrbitProjection globalKubotaKernel) (hyperbolicVolume.restrict K)≤
      (N:ℝ≥0∞) • integralQuotientVolume globalKubotaKernel := by
  choose e he heq using kernelQuotient_localHomeomorph
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun w => e w |>.source) (fun w => e w |>.open_source) <| by
    intro w _
    exact Set.mem_iUnion.mpr ⟨w,he w⟩
  have hinj (w : HyperbolicSpace) :
      Set.InjOn (integralOrbitProjection globalKubotaKernel) (e w).source := by
    rw [heq w]
    exact e w |>.injOn
  refine ⟨t.card,Measure.le_iff.mpr ?_⟩
  intro B hB
  rw [Measure.map_apply (measurable_integralOrbitProjection _) hB,
    Measure.restrict_apply <| measurable_integralOrbitProjection _ hB,Measure.smul_apply]
  change hyperbolicVolume ((integralOrbitProjection globalKubotaKernel) ⁻¹' B ∩ K)≤
    (t.card:ℝ≥0∞)*integralQuotientVolume globalKubotaKernel B
  calc
    _ ≤ hyperbolicVolume (⋃w∈t,(integralOrbitProjection globalKubotaKernel) ⁻¹' B ∩ (e w).source) := by
      apply measure_mono
      rintro w ⟨hw,hK⟩
      obtain ⟨v,hv,hwv⟩ := Set.mem_iUnion₂.mp <| ht hK
      exact Set.mem_iUnion₂.mpr ⟨v,hv,hw,hwv⟩
    _ ≤ ∑_w∈t,integralQuotientVolume globalKubotaKernel B :=
      le_trans (measure_biUnion_finset_le _ _) <| by
      apply Finset.sum_le_sum
      intro w hw
      rw [←Measure.restrict_apply <| measurable_integralOrbitProjection _ hB,
        ←Measure.map_apply (measurable_integralOrbitProjection _) hB,kernelProjection_measurePreserving_on (e w).source (e w).open_source.measurableSet (hinj w) |>.map_eq]
      exact Measure.restrict_le_self B
    _ = _ := by simp

section DominatedComplexL2
variable {α : Type*} [MeasurableSpace α] {«μ» ν : Measure α} {c : ℝ≥0∞}

variable (hc : c≠⊤) (h : ν≤c•«μ»)

def dominatedComplexL2 : Lp ℂ 2 «μ»→L[ℂ]Lp ℂ 2 ν where
  toFun := Lp.LpToLpOfMeasureLeSMul hc h
  map_add' := map_add <| Lp.LpToLpOfMeasureLeSMul hc h
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc h (z•f),
      Lp.coeFn_LpToLpOfMeasureLeSMul hc h f,
      Lp.coeFn_smul z (Lp.LpToLpOfMeasureLeSMul hc h f),
      (Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul z f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply,Pi.smul_apply] at *
    rw [h1,h3,h2,h4]
  cont := Lp.LpToLpOfMeasureLeSMul hc h |>.continuous

variable (f : Lp ℂ 2 «μ»)

lemma dominatedComplexL2_ae :
    dominatedComplexL2 hc h f=ᵐ[ν]f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul hc h f

lemma dominatedComplexL2_norm_le :
    ‖dominatedComplexL2 hc h f‖≤c.toReal^((1:ℝ)/2)*‖f‖ := by
  have hb := (Lp.LpToLpOfMeasureLeSMul hc h : Lp ℂ 2 «μ»→L[ℝ]Lp ℂ 2 ν).le_opNorm f
  have hn := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2) hc h
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ <| norm_nonneg _
  simpa using hn

end DominatedComplexL2

section
variable (K : Set HyperbolicSpace) (hK : IsCompact K)

def kernelCompactMultiplicity : ℕ :=
  kernelCompact_projection_measure_bound K hK |>.choose

lemma kernelCompactMultiplicity_spec :
    Measure.map (integralOrbitProjection globalKubotaKernel) (hyperbolicVolume.restrict K)≤
      (kernelCompactMultiplicity K hK:ℝ≥0∞) • integralQuotientVolume globalKubotaKernel :=
  kernelCompact_projection_measure_bound K hK |>.choose_spec

def kernelCompactPullbackCLM :
    KernelQuotientL2→L[ℂ]Lp ℂ 2 (hyperbolicVolume.restrict K) :=
  Lp.compMeasurePreservingₗᵢ ℂ (integralOrbitProjection globalKubotaKernel)
    ⟨measurable_integralOrbitProjection _,rfl⟩ |>.toContinuousLinearMap.comp
      <| dominatedComplexL2 (by simp : (kernelCompactMultiplicity K hK:ℝ≥0∞)≠⊤)
        <| kernelCompactMultiplicity_spec K hK

theorem kernelCompactPullbackCLM_ae (F : KernelQuotientL2) :
    kernelCompactPullbackCLM K hK F=ᵐ[hyperbolicVolume.restrict K]
      fun w => F <| integralOrbitProjection globalKubotaKernel w := by
  have hm : MeasurePreserving (integralOrbitProjection globalKubotaKernel)
      (hyperbolicVolume.restrict K)
      <| Measure.map (integralOrbitProjection globalKubotaKernel) <| hyperbolicVolume.restrict K :=
    ⟨measurable_integralOrbitProjection _,rfl⟩
  exact Lp.coeFn_compMeasurePreserving _ hm |>.trans <| hm.quasiMeasurePreserving.ae_eq_comp <| dominatedComplexL2_ae
    (by simp : (kernelCompactMultiplicity K hK:ℝ≥0∞)≠⊤) (kernelCompactMultiplicity_spec K hK) F

end

section
variable («μ» : Measure ℝ) [IsFiniteMeasure «μ»]

lemma whittaker_bound_integrable_finite (b : ℝ) (hb : 1<b) :
    Integrable (fun p : ℝ × ℂ => (1+‖p.2‖^2)^(-b)) <| «μ».prod volume := by
  have hk : Integrable fun z : ℂ => (1+‖z‖^2)^(-b) := by
    convert hyperbolicKernel_integrable (b:ℂ) hb |>.norm using 1
    funext z
    simp only [hyperbolicKernel,Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : 0<1+‖z‖^2),Complex.neg_re,Complex.ofReal_re]
  have hv : Integrable (fun _ : ℝ => (1:ℝ)) «μ» := integrable_const _
  simpa using hv.mul_prod hk

variable (ρ : BoundedContinuousFunction ℝ ℂ) (c : ℝ) (freq s : ℂ) (hs : 1<s.re)
include hs

lemma scaledWhittakerIntegrand_integrable :
    Integrable (fun p : ℝ × ℂ => ρ p.1*whittakerIntegrand freq s (c*p.1,p.2)) <| «μ».prod volume := by
  apply whittaker_bound_integrable_finite «μ» s.re hs |>.const_mul ‖ρ‖ |>.mono'
  · exact ρ.continuous.comp continuous_fst |>.mul
      (whittakerIntegrand_continuous freq s |>.comp <| by fun_prop) |>.aestronglyMeasurable
  · exact Eventually.of_forall fun p => by
      rw [norm_mul]
      exact mul_le_mul (ρ.norm_coe_le_norm p.1)
        (whittakerIntegrand_norm_bound freq s (c*p.1,p.2) s.re (by linarith) le_rfl)
        (norm_nonneg _) <| norm_nonneg _

lemma scaledWhittakerProduct_differentiableAt :
    DifferentiableAt ℂ
      (fun w => ∫p : ℝ × ℂ,ρ p.1*whittakerIntegrand freq w (c*p.1,p.2)∂«μ».prod volume) s := by
  let b := (s.re+1)/2
  let ε := (s.re-1)/4
  have hb : 1<b := by dsimp [b]; linarith
  have hε : 0<ε := by dsimp [ε]; linarith
  have hsb : b+ε<s.re := by dsimp [b,ε]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    («μ» := «μ».prod volume)
    (F := fun w (p : ℝ × ℂ) => ρ p.1*whittakerIntegrand freq w (c*p.1,p.2))
    (F' := fun w (p : ℝ × ℂ) => ρ p.1*whittakerIntegrandDeriv freq w (c*p.1,p.2))
    (bound := fun p => ‖ρ‖*(ε⁻¹*(1+‖p.2‖^2)^(-b))) (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hsb)
    (Eventually.of_forall fun w =>
      ρ.continuous.comp continuous_fst |>.mul
        (whittakerIntegrand_continuous freq w |>.comp <| by fun_prop) |>.aestronglyMeasurable)
    (scaledWhittakerIntegrand_integrable «μ» ρ c freq s hs)
    (ρ.continuous.comp continuous_fst |>.mul
      <| whittakerIntegrandDeriv_continuous freq s |>.comp <| by fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun p w hw => by
      rw [norm_mul]
      exact mul_le_mul (ρ.norm_coe_le_norm p.1)
        (whittakerIntegrandDeriv_norm_bound freq w (c*p.1,p.2) b ε (by linarith) hε hw.le)
        (norm_nonneg _) <| norm_nonneg _)
    (whittaker_bound_integrable_finite «μ» b hb |>.const_mul ε⁻¹ |>.const_mul ‖ρ‖)
    <| Eventually.of_forall fun p w _ =>
      whittakerIntegrand_hasDerivAt freq w (c*p.1,p.2) |>.const_mul <| ρ p.1
  exact h.2.differentiableAt

end

lemma whittakerIntegrand_scale (c v : ℝ) (hc : 0<c) (hv : 0<v) (hcv : 5≤c*v)
    (freq s z : ℂ) :
    (c:ℂ)^(s+1)*whittakerIntegrand (freq/c) s (c*v,z)=
      (v:ℂ)^(-s-1)*(hyperbolicKernel s z*ShortDraftTrace.breveE (-(freq*v)*z)) := by
  have hcn : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  rw [whittakerIntegrand_eq (freq/c) s (c*v) hcv z,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hc.le hv.le]
  rw [show -(freq/(c:ℂ)*((c:ℂ)*v))*z=-(freq*v)*z by field_simp]
  have hp : (c:ℂ)^(s+1)*(c:ℂ)^(-s-1)=1 := by
    rw [←Complex.cpow_add _ _ hcn,show s+1+(-s-1)=0 by ring,Complex.cpow_zero]
  grind

variable (ρ : BoundedContinuousFunction ℝ ℂ) (a b : ℝ) (ha : 0<a) (freq s : ℂ) (hs : 1<s.re)
include ha hs

lemma scaledWhittakerProduct_eq_average :
    ((5/a:ℝ):ℂ)^(s+1)*
      (∫p : ℝ × ℂ,ρ p.1*whittakerIntegrand (freq/(5/a:ℝ)) s (5/a*p.1,p.2)
        ∂(volume.restrict <| Set.Icc a b).prod volume)=
      ∫v in Set.Icc a b,ρ v*(v:ℂ)^(-s-1)*sourceFourierKernel s (freq*v) := by
  rw [integral_prod _ <| scaledWhittakerIntegrand_integrable (volume.restrict <| Set.Icc a b) ρ (5/a) (freq/(5/a:ℝ)) s hs,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hvp := ha.trans_le hv.1
  have hcv : 5≤5/a*v := le_of_eq_of_le (by field_simp) <| mul_le_mul_of_nonneg_left hv.1 <| by positivity
  rw [←integral_const_mul]
  exact Eq.trans (by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        dsimp only
        trans ρ v*(((5/a:ℝ):ℂ)^(s+1)*whittakerIntegrand (freq/(5/a:ℝ)) s (5/a*v,z))
        · ring
        · rw [whittakerIntegrand_scale (5/a) v (by positivity) hvp hcv freq s z]; ring))
    <| integral_const_mul _ _

theorem cuspWeightedWhittakerInterval_differentiableAt :
    DifferentiableAt ℂ
      (fun w => ∫v in Set.Icc a b,ρ v*(v:ℂ)^(-w-1)*sourceFourierKernel w (freq*v)) s := by
  have hc : ((5/a:ℝ):ℂ)≠0 := by exact_mod_cast (show (5/a:ℝ)≠0 by positivity)
  have hd := differentiableAt_id.add_const (1:ℂ) |>.const_cpow (Or.inl hc) |>.mul
    <| scaledWhittakerProduct_differentiableAt (volume.restrict <| Set.Icc a b) ρ (5/a) (freq/(5/a:ℝ)) s hs
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  exact scaledWhittakerProduct_eq_average ρ a b ha freq w hw |>.symm

end
open scoped InnerProductSpace ComplexConjugate MatrixGroups ENNReal

variable (ρ : BoundedContinuousFunction ℝ ℂ) (h : ActualEisensteinCubic.O)

def cuspWeightedFourierPhase (w : HyperbolicSpace) : ℂ :=
  ρ (hyperbolicHeight w)*cuspFourierPhase h w

lemma cuspWeightedFourierPhase_continuous :
    Continuous <| cuspWeightedFourierPhase ρ h :=
  ρ.continuous.comp hyperbolicHeight_continuous |>.mul <| cuspFourierPhase_continuous h

lemma cuspWeightedFourierPhase_bound (w : HyperbolicSpace) :
    ‖cuspWeightedFourierPhase ρ h w‖≤‖ρ‖ := by
  rw [cuspWeightedFourierPhase,norm_mul,cuspFourierPhase_norm,mul_one]
  exact ρ.norm_coe_le_norm _

end OAI.CubicEisenstein
