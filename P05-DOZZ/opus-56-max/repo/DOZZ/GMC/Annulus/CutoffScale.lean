module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Annulus.PositiveRoot
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import DOZZ.GMC.Construction.GMCRootedIdentity
import DOZZ.GMC.FieldGaussianCommonScalar
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  (γ : ℝ) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {a : ℂ} {c R : ℝ} (hc : 0 < c)
  {r : ℝ} (hc1 : c ≤ 1) (hR : 0 < R) (p : ℝ) (hp : 1 ≤ p) (hRsmall : R < 1)
  (hTsmall : ‖a‖ + c * R < 1)

include hX hXc hR hRsmall hTsmall hc hc1

/-- For actual circle cutoff measures, affine scaling preserves the full ball-mass law,
including the independent scalar Gaussian and the corresponding change of cutoff. -/
theorem regularizedGMC_affine_openBall_mass_law_CutoffScale (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖x.1‖ + Real.exp (-r) ≤ 1) (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) :
    Measure.map (fun ω : Ω => fun _ : Fin 1 =>
      (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal) P =
    Measure.map (fun p : Ω × ℝ => fun _ : Fin 1 =>
      c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 *  -Real.log c ) *
        (regularizedGMC P Xc γ r p.1 (Metric.ball 0 R)).toReal)
      (P.prod (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
  classical
  let  := hX.1
  let σ  := -Real.log c
  let G  := gaussianReal 0 ⟨σ,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  have hG : IsProbabilityMeasure G := by
    grind [ProbabilityTheory.instIsProbabilityMeasureGaussianReal]
  let  := hG
  let f  := (openBallAffineApprox a c R)
  let g  := (openBallApprox 0 R)
  have hfSupport n : tsupport (f n : _) ⊆ Metric.closedBall a _ :=
    openBallAffineApprox_tsupport_subset _ n hc
  have hgSupport n : tsupport (g n : _) ⊆ _ :=
    openBallApprox_tsupport_subset ..
  have hfzero n x hx  :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset (hfSupport n) x hx
  have hgzero n x hx  :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset (hgSupport n) x hx
  have htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1 := by
    intro x hx
    have hx' : ‖x - a‖ ≤ c * R := by
      simp_all [dist_eq_norm]
    calc
      ‖x‖ = ‖(x - a) + a‖ := by simp
      _ ≤ c * R + ‖a‖ := (norm_add_le _ _).trans (by nlinarith)
      _ ≤ 1 := by linarith
  have hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1 := by
    intro x hx
    have hx' : ‖x‖ ≤ R := by
      simp_all
    linarith
  have hfNonneg n : ∀ x, 0 ≤ f n x := by
    intro x
    change 0 ≤ openBallApprox 0 R n ((c : ℂ)⁻¹ • _)
    exact (openBallApproxFun_bounds ..).1
  let scaleFactor (w : ℝ) := c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
  have hscaleFactor : Measurable scaleFactor := by
    fun_prop
  let targetCutoff : ℕ → Ω → Fin 1 → ℝ := fun n ω _ => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω
  let sourceCutoff : ℕ → Ω × ℝ → Fin 1 → ℝ := fun n p _ =>
    scaleFactor p.2 * ∫ x, g n x ∂regularizedGMC P Xc γ r p.1
  let targetLimit : Ω → Fin 1 → ℝ := fun ω _ =>
    (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal
  let sourceLimit : Ω × ℝ → Fin 1 → ℝ := fun p _ =>
    scaleFactor p.2 * (regularizedGMC P Xc γ r p.1 (Metric.ball 0 R)).toReal
  have htargetIntMeas n  := regularizedGMC_test_integral_aemeasurable hX hXc γ (r - Real.log c) Metric.isClosed_closedBall.measurableSet (by fun_prop) htargetUnit (hfzero n)
  have hsourceIntMeas n  := regularizedGMC_test_integral_aemeasurable hX hXc γ r Metric.isClosed_closedBall.measurableSet (by fun_prop) hsourceUnit (hgzero n)
  have htargetCutoffMeas n : AEMeasurable (targetCutoff n) P := by
    apply aemeasurable_pi_iff.2
    intro j
    exact htargetIntMeas n
  have hsourceCutoffMeas n : AEMeasurable (sourceCutoff n) (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hbase : AEMeasurable (fun p : Ω × ℝ => ∫ x, g n x ∂regularizedGMC P Xc γ r p.1) (P.prod G) := by
      change AEMeasurable
        ((fun ω => ∫ x, g n x ∂_) ∘ (fun p : Ω × ℝ => p.1)) _
      exact (show AEMeasurable _
          _ by
          rw [(measurePreserving_fst.map_eq : Measure.map .. = P)]
          fun_prop).comp_aemeasurable measurable_fst.aemeasurable
    fun_prop
  have htargetLimitMeas : AEMeasurable targetLimit P := by
    apply aemeasurable_pi_iff.2
    intro j
    have hmass : AEMeasurable
        (fun ω => regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))) P :=
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable γ _ hX hXc)).aemeasurable
    fun_prop
  have hsourceLimitMeas : AEMeasurable sourceLimit (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hmass : AEMeasurable
        (fun ω => regularizedGMC P Xc γ r ω (Metric.ball 0 R)) P :=
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable γ r hX hXc)).aemeasurable
    fun_prop
  have htargetCoordConv j :
      TendstoInMeasure P (fun n ω => targetCutoff n ω j) atTop
        (fun ω => targetLimit ω j) := by
    have hpoint ω (hfin : IsFiniteMeasure (regularizedGMC P Xc γ (r - Real.log c) ω)) : Tendsto (fun n  => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω) atTop
        (𝓝 ((regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal)) := by
      let := hfin
      apply openBallAffineApprox_integral_tendsto <;> assumption
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (htargetIntMeas n).aestronglyMeasurable)
      ((regularizedGMC_finite_ae P X hX Xc hXc ..).mono hpoint)
  have hsourceConv :
      TendstoInMeasure P (fun n ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal) := by
    have hpoint ω (hfin : IsFiniteMeasure (regularizedGMC P Xc γ r ω)) : Tendsto (fun n  => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) atTop
        (𝓝 ((regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal)) := by
      let := hfin
      apply openBallApprox_integral_tendsto <;> assumption
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (hsourceIntMeas n).aestronglyMeasurable)
      ((regularizedGMC_finite_ae P X hX Xc hXc ..).mono hpoint)
  have hsourceProductCoordConv j :
      TendstoInMeasure (P.prod G) (fun n p => sourceCutoff n p j) atTop
      (fun p => sourceLimit p j) := tendstoInMeasure_mul_snd_of_tendstoInMeasure
                                (fun n ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω)
                                (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal) scaleFactor hscaleFactor hsourceConv
  have hcutoffLaw n : Measure.map (targetCutoff n) P =
      Measure.map (sourceCutoff n) (P.prod G) := by
    let fvec : Fin 1 → BoundedContinuousFunction ℂ ℝ := fun _ => f n
    have h := regularizedGMC_affine_cutoff_test_vector_law hX hXc γ hR _ hc hc1 hsourceCut htargetCut hsourceUnit htargetUnit fvec (fun _ => hfNonneg n) fun _ => hfSupport n
    grind [openBallAffineApprox_comp_affine, integral_congr_ae]
  apply gmc_limit_test_vector_law <;> assumption

/-- Exact moment scaling at the actual finite cutoff, for every real order. -/
theorem regularizedGMC_affine_openBall_moment_scale_CutoffScale (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖x.1‖ + Real.exp (-r) ≤ 1) (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) :
    gmcMassMoment P (regularizedGMC P Xc γ (r - Real.log c)) (Metric.ball a (c * R)) p =
    ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
      gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) p := by
  classical
  let G  := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  have hG : IsProbabilityMeasure G := by
    grind [ProbabilityTheory.instIsProbabilityMeasureGaussianReal]
  let  := hG
  let scaleFactor (w : ℝ) := c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  let t : Ω → Fin 1 → ℝ := fun ω _ => (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal
  let s : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
    scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal
  have hLaw := regularizedGMC_affine_openBall_mass_law_CutoffScale (a := a) (c := c) (R := R) hX γ hXc hc hc1 hR hRsmall hTsmall hsourceCut htargetCut
  change Measure.map t P = Measure.map s (P.prod G) at hLaw
  have htCoord : AEMeasurable
      (fun ω => (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal) P := ENNReal.measurable_toReal.comp_aemeasurable
                                                                                            ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                                                                                              (regularizedGMC_measurable γ _ hX hXc)).aemeasurable
  have hsCoord : AEMeasurable
      (fun q : Ω × ℝ => scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal)
      (P.prod G) := by
    have hbase : AEMeasurable (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal) P := ENNReal.measurable_toReal.comp_aemeasurable
                                                                                               ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                                                                                                 (regularizedGMC_measurable γ r hX hXc)).aemeasurable
    have hbase' : AEMeasurable
        (fun q : Ω × ℝ => (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal) (P.prod G) := by
      change AEMeasurable
        ((fun ω => (regularizedGMC P Xc γ r ω _).toReal) ∘ (fun q : Ω × ℝ => q.1))
        _
      exact (show AEMeasurable _
          _ by
          rw [(measurePreserving_fst.map_eq : Measure.map .. = P)]
          assumption).comp_aemeasurable measurable_fst.aemeasurable
    fun_prop
  let ψ (v : Fin 1 → ℝ) := ENNReal.rpow (ENNReal.ofReal (v 0)) p
  have hψ : Measurable ψ := by
    dsimp [ψ]
    fun_prop
  have hfactorMom : AEMeasurable
      (fun w => ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p) G := by
    measurability
  have hbaseMom : AEMeasurable
      (fun ω => ENNReal.rpow (regularizedGMC P Xc γ r ω (Metric.ball 0 R)) p) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                                                                                                                                                 (regularizedGMC_measurable γ r hX hXc)).aemeasurable
  have hprod :
      (∫⁻ q, ENNReal.rpow
          (ENNReal.ofReal (scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal)) p
          ∂P.prod G) =
        gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) p *
          ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p ∂G := by
    calc
      _ = ∫⁻ q , ENNReal.rpow (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)) p *
          ENNReal.rpow (ENNReal.ofReal (scaleFactor q.2)) p ∂P.prod G := by
        apply lintegral_congr_ae
        filter_upwards [(measurePreserving_fst.quasiMeasurePreserving.ae
                           (regularizedGMC_finite_ae P X hX Xc hXc γ r))] with q hfin
        let _ := hfin
        have hmassTop : regularizedGMC P Xc γ r q.1 (Metric.ball 0 R) ≠ ∞ :=
          measure_ne_top _ _
        rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hmassTop]
        simpa [mul_comm] using
          (ENNReal.mul_rpow_of_ne_top 
             ENNReal.ofReal_ne_top hmassTop p)
      _ = _ := by
        grind [gmcMassMoment, lintegral_prod_mul]
  exact ((show gmcMassMoment .. =
∫⁻ v, ψ v ∂Measure.map t P by
rw [gmcMassMoment, lintegral_map' hψ.aemeasurable (by fun_prop)]
apply lintegral_congr_ae
filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c)] with ω hfin
simp [ψ, t]).trans (by grind)).trans (((show (∫⁻ v, ψ v ∂Measure.map s (P.prod G)) =
        ∫⁻ q, ENNReal.rpow
          ..
          ∂P.prod G by rw [lintegral_map' hψ.aemeasurable (by fun_prop)]).trans hprod).trans (by
     rw [gaussianScaleFactor_rpow_integral γ hc p hc1]
     ac_rfl))

omit hRsmall hTsmall hc hc1

/-- Radius-form finite-cutoff scaling. The reference cutoff is shifted by `log(s/R)`;
its circle radius is consequently the original circle radius multiplied by `R/s`.
The two explicit radius guards ensure all averaging circles stay in the exact chart. -/
theorem regularizedGMC_local_ball_moment_scale (z : ℂ) {s t : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hR1 : R < 1) (hz : ‖z‖ + s < 1) (hbase : R + Real.exp (-t) * (R / s) ≤ 1) (htarget : ‖z‖ + s + Real.exp (-t) ≤ 1) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) p =
      ENNReal.ofReal ((s / R) ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        gmcMassMoment P (regularizedGMC P Xc γ (t + Real.log (s / R)))
          (Metric.ball 0 R) p := by
  have hc  := div_pos hs hR
  have he : Real.exp (-(t + Real.log (s / R))) = Real.exp (-t) * (R / s) := by
    grind [Real.exp_add, Real.exp_neg, Real.exp_log]
  have hsEq  := div_mul_cancel₀ s hR.ne'
  have h := regularizedGMC_affine_openBall_moment_scale_CutoffScale hX γ hXc hc ((div_le_one hR).mpr hsR) hR p hR1 (by linarith) (by
      intro x
      have hx : ‖x.1‖ ≤ R := by grind [Metric.mem_closedBall, dist_zero_right]
      linarith) (by
      intro x
      have hn : ‖z + (s / R) • x.1‖ ≤ ‖z‖ + s := by
        calc
          _ ≤ ‖z‖ +  s / R  * R := (norm_add_le _ _).trans (Eq.trans_le (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]) (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by grind [Metric.mem_closedBall, dist_zero_right]) hc.le)))
          _ = _ := by field_simp
      grind)
  grind

omit hR

include hp

omit hX hXc in
/-- Spatial Hölder in the extended positive reals, including zero and infinite integrals. -/
theorem ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow {S : Type*} [MeasurableSpace S] {ν : Measure S} {f : S → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ x, f x ∂ν) ^ p ≤  ν univ  ^ (p - 1) * ∫⁻ x,  f x  ^ p ∂ν := by
  rcases hp.eq_or_lt with hp | hp
  · bound
  · let q := p / (p - 1)
    have hc : p.HolderConjugate q := by
      apply Real.holderConjugate_iff.mpr
      grind
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc hf
      (aemeasurable_const : AEMeasurable (fun _ : S => (1 : ℝ≥0∞)) ν)
    simp only [Pi.mul_apply, ENNReal.one_rpow, mul_one, lintegral_one] at h
    have hpne : p ≠ 0 := by linarith
    have hpow := ENNReal.rpow_le_rpow h (by linarith)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hpne, ENNReal.rpow_one, show  1 / q  * p = p - 1 by grind, mul_comm] at hpow
    assumption

/-- The actual mass at a coarse cutoff has a uniform higher-moment estimate on every bounded
Borel chart. The reference measure and covariance remainder both appear explicitly. -/
theorem regularizedGMC_coarse_chart_moment_upper (T : ℝ) (hR : 0 ≤ R) {O : Set ℂ} (hO : MeasurableSet O) (hchart : ∀ x ∈ O, ‖x‖ ≤ R) (hr : 0 ≤ r) (hrT : r ≤ T) :
    gmcMassMoment P (regularizedGMC P Xc γ r) O p ≤
       gmcReferenceMeasure O  ^ p * ENNReal.ofReal
        (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hW := measurable_gmcCircleWickDensity hXc γ r
  have hWp : Measurable  fun q : Ω × ℂ =>  _  ^ p  :=
    ENNReal.continuous_rpow_const.measurable.comp hW
  have hf ω : AEMeasurable (gmcCircleWickDensity P Xc γ r ω)
      (gmcReferenceMeasure.restrict O) :=
    (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable
  calc
    _ ≤ ∫⁻ ω,  gmcReferenceMeasure O  ^ (p - 1) *
        ∫⁻ x in O,  gmcCircleWickDensity P Xc γ r ω x  ^ p ∂gmcReferenceMeasure ∂P := by
      apply lintegral_mono
      intro ω
      change  _  ^ p ≤  _ *
        ∫⁻ x in O,  _ ∂gmcReferenceMeasure
      rw [regularizedGMC_mass_eq_wick_lintegral hXc γ r hO ω]
      have h := ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow p hp (hf ω)
      simp_all
    _ =  gmcReferenceMeasure O  ^ (p - 1) *
        ∫⁻ x in O, ∫⁻ ω,  gmcCircleWickDensity P Xc γ r ω x  ^ p ∂P ∂gmcReferenceMeasure := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        (by simp)), lintegral_lintegral_swap hWp.aemeasurable]
    _ ≤  gmcReferenceMeasure O  ^ (p - 1) * (gmcReferenceMeasure O *
        ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R)))) := by
      apply mul_le_mul' le_rfl
      calc
        _ ≤ ∫⁻ _x in O, ENNReal.ofReal (Real.exp
            (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))) ∂gmcReferenceMeasure := by
          apply setLIntegral_mono' hO
          intro x hx
          have hp : p ≤ 0 ∨ _ :=  Or.inr hp 
          rw [gmcCircleWickDensity_moment hX hXc ..]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left
              (gmcCircle_variance_le_coarse_chart hX hXc hR r hr x (hchart x hx) hrT) (by
              have hs : 0 ≤ p ^ 2 - p := by rcases hp with hp | hp <;> nlinarith [sq_nonneg p]
              positivity)))
        _ = _ := by simp [mul_comm]
    _ = _ := by
      rw [← mul_assoc, show  gmcReferenceMeasure O  ^ (p - 1) * gmcReferenceMeasure O =
           gmcReferenceMeasure O  ^ p by
          calc
            _ =  gmcReferenceMeasure O  ^ ( p - 1  + 1) := Eq.trans (by simp) (ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)).symm
            _ = _ := by simp]

end DOZZ.Proofs
