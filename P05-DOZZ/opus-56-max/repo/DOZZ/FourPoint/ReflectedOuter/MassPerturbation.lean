module

public import DOZZ.FourPoint.Reflected.AnnularLower
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.FourPoint.Reflected.DecorrelationError
import Mathlib.Tactic
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Dual.SourceParetoIncrement
public import DOZZ.FourPoint.Dual.LeadingRadialMoment
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Statements.FourPoint.FourPointT
import DOZZ.FourPoint.ReflectedOuter.ZeroMass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.FourPoint.DualCrossingL

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Λ : Type*} [MeasurableSpace Ω] {Ξ : Type*} {X : Ω → Distr} {P : Measure Ω}
  (hX : IsEquatorGFF P X) [MeasurableSpace Λ] [MeasurableSpace Ξ] {R : Measure Λ} (γ : ℝ)
  (hγ : 0 < γ) {M : Ω → Measure ℂ} {S : Measure Ξ} (α₁ : ℝ) (hM : IsGMCOf P X γ M) (hγ₂ : γ < 2)
  [IsProbabilityMeasure P] {Xc : Ω → ℂ → ℝ → ℝ} (α₂ : ℝ) [IsProbabilityMeasure R]
  (hc : IsCircleAverage P X Xc) [IsProbabilityMeasure S] (α₃ : ℝ) {A : Ω → TwoSidedPath} {ξ : ℝ}
  {A' : Λ → TwoSidedPath} {O : Ω → ℝ≥0∞} {O' : Λ → ℝ≥0∞} {Z : Ξ → Measure ℝ} (hα₁ : α₁ < Q γ)
  (hA : AEMeasurable A P) (hreflect : Q γ-α₁ < γ/2) (hα₂ : α₂ < Q γ) (hA' : AEMeasurable A' R)
  (h : ℝ) (hα₃ : α₃ < Q γ) (hO : AEMeasurable O P) (hh : 0 ≤ h) (hO' : AEMeasurable O' R)
  (hs : 2*Q γ+2/γ < α₁+α₂+α₃) (z : ℂ) (hZ : AEMeasurable Z S) (hshifted : 2*Q γ-α₁-2/γ < Q γ)
  (hfin : ∀ᵐ ω ∂S, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2)
  (hlaw : P.map (fun ω => (A ω,O ω)) = R.map (fun ω => (A' ω,O' ω))) (hξ : 0 < ξ) (hξ1 : ξ < 1)
  {ν : ℝ} {B : Ω → BrownianPath × BrownianPath} (T : ℝ≥0)

include hA hA' hO hO' hZ hfin hlaw

/-- Transport a restarted polar increment with its full radial path and exterior mass.
Local finiteness discharges the measurable polar-code identification on both source spaces. -/
theorem dual_path_outer_polar_integral_transport (p : ℝ) :
     ∫ ω ,
      ((O ω.1).toReal + dualPathRadialScale γ ν h z (A ω.1)*
        (∫⁻ t,  if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath T (radialPositiveHalf (A ω.1)) (Real.toNNReal t)-ν*t))) else 0 
          ∂Z ω.2).toReal)^(-p)-(O ω.1).toReal^(-p) ∂P.prod S  =
    ∫ ω ,
      ((O' ω.1).toReal + dualPathRadialScale γ ν h z (A' ω.1)*
        (∫⁻ t,  if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath T (radialPositiveHalf (A' ω.1)) (Real.toNNReal t)-ν*t))) else 0 
          ∂Z ω.2).toReal)^(-p)-(O' ω.1).toReal^(-p) ∂R.prod S := by
  let D (a : TwoSidedPath) := brownianShiftPath T (radialPositiveHalf a)
  let H (v : (TwoSidedPath × ℝ≥0∞) × Measure ℝ) := (v.1.2.toReal + dualPathRadialScale γ ν h z v.1.1*
                                                     (reflectedInwardPolarMassCode γ ν (D v.1.1,v.2)).toReal)^(-p)-v.1.2.toReal^(-p)
  have he := dual_joint_law_independent_inner_integral (hA.prodMk hO) hZ (hA'.prodMk hO') hlaw H (by
      have hm : Measurable  fun v : (TwoSidedPath × ℝ≥0∞) × _ =>
          reflectedInwardPolarMassCode γ ν (D v.1.1,v.2)  := (reflected_measurable_inwardPolarMassCode ..).comp
        (((continuous_brownianShiftPath.measurable.comp
(measurable_const.prodMk continuous_radialPositiveHalf.measurable)).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
      fun_prop [dualPathRadialScale])
  have hidP :  ∫ ω , H ((A ω.1,O ω.1),Z ω.2) ∂P.prod S  =
      ∫ ω ,
        ((O ω.1).toReal + dualPathRadialScale γ ν h z (A ω.1)*
          (∫⁻ t,  if 0 < t then ENNReal.ofReal (Real.exp (γ*
            (brownianShiftPath T (radialPositiveHalf (A ω.1)) (Real.toNNReal t)-ν*t))) else 0 
            ∂Z ω.2).toReal)^(-p)-(O ω.1).toReal^(-p) ∂P.prod S := by
    apply integral_congr_ae
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω
    grind [reflected_inwardPolarMassCode_eq]
  have hidR :  ∫ ω , H ((A' ω.1,O' ω.1),Z ω.2) ∂R.prod S  =
      ∫ ω ,
        ((O' ω.1).toReal + dualPathRadialScale γ ν h z (A' ω.1)*
          (∫⁻ t,  if 0 < t then ENNReal.ofReal (Real.exp (γ*
            (brownianShiftPath T (radialPositiveHalf (A' ω.1)) (Real.toNNReal t)-ν*t))) else 0 
            ∂Z ω.2).toReal)^(-p)-(O' ω.1).toReal^(-p) ∂R.prod S := by
    apply integral_congr_ae
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω
    grind [reflected_inwardPolarMassCode_eq]
  grind

/-- Finiteness of the actual polar mass transfers under the full-path/exterior law,
using the locally finite measurable polar code before taking real values. -/
theorem dual_path_outer_polar_finite_transport :
    (∀ᵐ ω  ∂P.prod S,  ∫⁻ t,
       if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf (A ω.1)) (Real.toNNReal t)-ν*t))) else 0 
        ∂Z ω.2  ≠ ⊤) ↔
    ∀ᵐ ω  ∂R.prod S,  ∫⁻ t,
       if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf (A' ω.1)) (Real.toNNReal t)-ν*t))) else 0 
        ∂Z ω.2  ≠ ⊤ := by
  let D (a : TwoSidedPath) := brownianShiftPath T (radialPositiveHalf a)
  let K (v : (TwoSidedPath × ℝ≥0∞) × Measure ℝ) := reflectedInwardPolarMassCode γ ν (D v.1.1,v.2)
  have he := dual_joint_law_independent_inner_ae (P := P) (Q := R) (R := S) (Z := Z) (E := fun v => K v ≠ ⊤) (hA.prodMk hO) hZ (hA'.prodMk hO') hlaw ((reflected_measurable_inwardPolarMassCode ..).comp
(((continuous_brownianShiftPath.measurable.comp
(measurable_const.prodMk continuous_radialPositiveHalf.measurable)).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd) (measurableSet_singleton ⊤)).compl
  constructor
  · intro hf
    filter_upwards [he.mp (by
        filter_upwards [hf, measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
        grind [reflected_inwardPolarMassCode_eq]), measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
    grind [reflected_inwardPolarMassCode_eq]
  · intro hf
    filter_upwards [he.mpr (by
        filter_upwards [hf, measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
        grind [reflected_inwardPolarMassCode_eq]), measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
    grind [reflected_inwardPolarMassCode_eq]

omit hA hA' hO hO' hZ hfin hlaw

include hX hγ hM hγ₂ hc hα₁ hreflect hα₂ hα₃ hh hs hshifted hslack hξ hξ1

omit [IsProbabilityMeasure P] in
/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_pareto_increment_tendsto {Z : Ω → Measure ℝ} (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z  => ∫ v ,  ∫ w,
       ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P
    Tendsto (fun z => D z/‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let κ :=  4/γ *ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let S := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal
  let L z := (∫⁻ ω, ENNReal.ofReal
( dual_radial_scale γ ν h Xc z ω ^a)*
dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  let F z := (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω)*
dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  have hp : 0 < p := div_pos (by linarith) hγ
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hsmall : ∀ᶠ z  in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    grind
  have ht := (show Tendsto (fun z  => ((fun z  => ∫ v ,  ∫ w,
                             ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
                              dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
                              (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P) z-c*L z*S)/‖z‖^κ) _ (𝓝 0) by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_ (by simpa using (show Tendsto (fun z : ℂ => F z/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
                                                                          apply (dual_radial_first_order_littleO γ hX hγ hγ₂ α₁ hM α₂ h α₃ hh (p+1) hξ (by positivity) hc hξ1 hslack).congr'
                                                                          filter_upwards [self_mem_nhdsWithin] with z hz
                                                                          grind [dual_radial_scale_eq_restart]).const_mul ( a*p/(1-a) *(∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal))
      filter_upwards [ by
          filter_upwards [hsmall] with z hz
          exact (dual_source_pareto_increment_error hX hγ₂ hM hc hγ hα₁ hα₂ hα₃ hh hp hξ hξ1 hz.1 hz.2.1 hz.2.2 hreflect hData).2 ] with z hz
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      have hh := div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ)
      grind).add (((show Tendsto (fun z  => L z/‖z‖^κ) _ (𝓝 Λ) by
      simpa only [show α₁+2*ν-2/γ = 2*Q γ-α₁-2/γ by ring] using dual_leading_radial_moment_toReal_tendsto γ ν Xc h hX hγ hγ₂ hM hc α₁ hh hξ hξ1 (by positivity) (by linarith) hα₂ hα₃).const_mul c).mul_const S)
  grind

omit [IsProbabilityMeasure P] in
/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_full_maximum_increment_tendsto {Z : Ω → Measure ℝ} (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z  => ∫ v ,
       ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(Real.exp (γ*v.2.1)*(twoSidedReflectionMass γ B Z v.2.2).toReal))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p) 
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => D z/‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  have hp : 0 <  (α₁+α₂+α₃-2/γ-2*Q γ)/γ  := div_pos (by linarith) hγ
  obtain ⟨A, _, hA, _, hB, _, _, _, _, _⟩ :=
    equatorGFF_lateral_GMC_decomposition hX hγ hγ₂ hM
  apply (dual_source_pareto_increment_tendsto hX γ hγ α₁ hM hγ₂ α₂ hc α₃ hα₁ hreflect hα₂ h hα₃ hh hs hshifted hslack hξ hξ1 hData).congr'
  filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
    with z hz0 hz
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have he := dual_source_fixed_maximum_increment_eq_pareto hX hγ₂ hM hc hγ hα₁ hα₂ hα₃ hh (radialPositiveHalf_map_isBrownian hA hB) hp hξ hξ1 hz0 hz1 hz.le (twoSidedReflectionMass_aemeasurable_of_lateral γ (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1).ennreal_toReal (by simp) (dual_source_pareto_increment_error hX hγ₂ hM hc hγ hα₁ hα₂ hα₃ hh hp hξ hξ1 hz0 hz1 hz.le hreflect hData).1
  grind

omit hX hM hc hα₁ hreflect hα₂ hα₃ hh hs hshifted hslack hξ hξ1

/-- The literal moving and zero masses have two additive comparisons and a common quarter
lower bound. The radius is exactly the outer cutoff. -/
theorem reflected_outerMass_relative_comparison {μ : Measure ℂ} (hr : 0 < ‖z‖ ^ (1 - ξ)) (hz : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2) (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    ENNReal.ofReal (1 / 4) * reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ≤
        gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ ∧
    gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ ≤
      reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ +
        ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) *
          reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ∧
    reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ≤
      gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ +
        ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) *
          reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ := by
  let r : ℝ := ‖z‖ ^ (1 - ξ)
  let d  := 4 * (‖z‖ / r)
  let D : Set ℂ := {x | r ≤ ‖x‖}
  let K (x : ℂ) := ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  let K₀ (x : ℂ) := ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)
  have hd : 0 ≤ d := by positivity
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  have hK : Measurable K := ENNReal.measurable_ofReal.comp (gammaHalfKernel_measurable ..)
  have hK₀ : Measurable K₀ := ENNReal.measurable_ofReal.comp (gammaHalfKernel_measurable ..)
  rw [reflected_retainedZero_kernel_integral γ α₁ α₂ α₃ r μ h0 h1,
    reflected_outerMass_eq_kernel_integral  γ α₁ α₂ α₃ h0 h1 ξ (by linarith)]
  have hp x (hx : x ∈ D) :
      ENNReal.ofReal (1 / 4) * K₀ x ≤ K x ∧
        K x ≤ K₀ x + ENNReal.ofReal d * K₀ x ∧
          K₀ x ≤ K x + ENNReal.ofReal d * K₀ x := by
    have hn  := hr.trans_le hx
    have hsep  := hz.trans (div_le_div_of_nonneg_right hx (by norm_num))
    have hbase : 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ 0 x := by unfold gammaHalfKernel normPlus; positivity
    have herr : |gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x| ≤
        d * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
      apply (reflected_kernel_relative_difference γ α₁ α₂ α₃ z hn hγ hγ₂ hsep).trans
      bound
    have hl : gammaHalfKernel γ α₁ α₂ α₃ 0 x / 4 ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := by
        have hb : 0 ≤ γ ^ 2 / 2 := by positivity
        have hb₂ : γ ^ 2 / 2 ≤ 2 := by nlinarith only [hγ, hγ₂]
        have hd : 1 / 2 ≤ ‖x - z‖ / ‖x‖ := by
          apply (le_div_iff₀ hn).mpr
          grind [norm_sub_norm_le]
        have hl :  1 / 4  ≤ (_ / ‖x‖) ^ (γ ^ 2 / 2) := Eq.trans_le (by norm_num) ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb₂).trans (Real.rpow_le_rpow (by norm_num) hd hb))
        grind [reflected_kernel_distance_ratio, mul_comm, mul_le_mul_of_nonneg_right]
    have hu := le_abs_self (gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x)
    have hv := neg_le_abs (gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x)
    refine ⟨?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_mul (by positivity)]
      bound
    · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hbase (by positivity)]
      bound
    · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add (by unfold gammaHalfKernel normPlus; positivity) (by positivity)]
      bound
  refine ⟨?_, (setLIntegral_mono' hD fun x hx => (hp x hx).2.1).trans_eq (by grind [lintegral_add_left, lintegral_const_mul', ENNReal.ofReal_ne_top]), (setLIntegral_mono' hD fun x hx => (hp x hx).2.2).trans_eq (by grind [lintegral_add_left, lintegral_const_mul', ENNReal.ofReal_ne_top])⟩
  grind [lintegral_const_mul', ENNReal.ofReal_ne_top, setLIntegral_mono']

end DOZZ.Proofs
