module

public import DOZZ.GMC.Moments.ExactScaleBallMass
import DOZZ.GMC.FieldChaosConstantTrick
import DOZZ.GMC.Moments.ExactScaleLimit
import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable (γ : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ) (hc1 : c ≤ 1)

/-- The `p`th moment of the independent Gaussian scaling factor is exactly the power `c^ξ(p)`. -/
theorem gaussianScaleFactor_rpow_integral :
    ∫⁻ w, ENNReal.rpow
      (ENNReal.ofReal (c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 *  -Real.log c ))) p
      ∂gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩ =
      ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
  let σ  := -Real.log c
  let v : ℝ≥0 := ⟨σ, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let G  := gaussianReal 0 v
  let d  := c ^ (2 * p) * Real.exp (-γ ^ 2 / 2 * p * σ)
  let t  := γ * p
  let scale (w : ℝ) := c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
  have hscale w : 0 < scale w := by positivity
  have hpoint w : ENNReal.rpow (ENNReal.ofReal (scale w)) p =
      ENNReal.ofReal (d * Real.exp (t * w)) := by
    rw [show ENNReal.rpow .. = ENNReal.ofReal ((scale w) ^ p) by
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
        exact ((ENNReal.toReal_rpow ..).symm.trans (by rw [ENNReal.toReal_ofReal (hscale w).le])).trans (by grind [ENNReal.toReal_ofReal, Real.rpow_nonneg])]
    have hpow : scale w ^ p = d * Real.exp (t * w) := by
      dsimp [scale, d, t, σ]
      rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
        ← Real.rpow_natCast_mul hc.le ..,
        ← Real.exp_mul ..,
        show (γ * w - γ ^ 2 / 2 * (-Real.log c)) * p =
          (-γ ^ 2 / 2 * p * (-Real.log c)) + (γ * p) * w by ring,
        Real.exp_add]
      ring_nf
    grind
  have hExpInt : Integrable (fun w  => Real.exp (t * w)) G := by
    simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal
        t
  have hExp : ∫ w, Real.exp (t * w) ∂G = Real.exp (v * t ^ 2 / 2) := by
    simpa [ProbabilityTheory.mgf] using (congrFun
                                           (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := v)) t)
  have hconst : d * Real.exp (v * t ^ 2 / 2) =
      c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos hc, show v = -Real.log c by rfl]
    dsimp [d, t, σ]
    rw [Real.rpow_def_of_pos hc _, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc
    _ = ∫⁻ w, ENNReal.ofReal (d * Real.exp (t * w)) ∂G := by
      grind
    _ = ENNReal.ofReal (∫ w, d * Real.exp (t * w) ∂G) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal (by fun_prop) (ae_of_all G fun w => mul_nonneg (by positivity) (Real.exp_nonneg _))
    _ = ENNReal.ofReal (d * ∫ w, Real.exp (t * w) ∂G) := by
      rw [integral_const_mul]
    _ = ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
      grind
    _ = _ := by rfl

include hc hc1

/-- Exact scaling of an open-ball moment for every `IsGMCOf` version and every real order. At zero
mass the extended-power convention is retained, in particular zero to a negative power is
infinite. -/
theorem gmc_affine_openBall_moment_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {a : ℂ} {R : ℝ} (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1) :
    gmcMassMoment P M (Metric.ball a (c * R)) p =
    ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
      gmcMassMoment P M (Metric.ball 0 R) p := by
  classical
  let G  := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  have hG : IsProbabilityMeasure G := (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
                            _)
  let  := hG
  let scaleFactor (w : ℝ) := c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  let t : Ω → Fin 1 → ℝ := fun ω _ => (M ω (Metric.ball a (c * R))).toReal
  let s : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
    scaleFactor q.2 * (M q.1 (Metric.ball 0 R)).toReal
  have hLaw : Measure.map (fun ω : Ω => fun _ : Fin 1 => (M ω (Metric.ball a (c * R))).toReal) P = Measure.map (fun p : Ω × ℝ => fun _ : Fin 1 => c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) * (M p.1 (Metric.ball 0 R)).toReal) (P.prod (gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
      classical
      let  := hX.1
      let σ  := -Real.log c
      let G  := gaussianReal 0 ⟨σ,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
      let  := ((ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
     _) : IsProbabilityMeasure G)
      let f  := (openBallAffineApprox a c R)
      let g  := (openBallApprox 0 R)
      have hfSupport n : tsupport (f n : _) ⊆ _ :=
        openBallAffineApprox_tsupport_subset _ n hc
      have hgSupport n  :=
        openBallApprox_tsupport_subset 0 R n
      have hfzero n x hx  :=
        boundedContinuousFunction_eq_zero_off_tsupport_subset (hfSupport n) x hx
      have hgzero n x hx  :=
        boundedContinuousFunction_eq_zero_off_tsupport_subset (hgSupport n) x hx
      have hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1 := by
        intro x hx
        have hx' : ‖x‖ ≤ R := by
          simp_all
        linarith
      have hfNonneg n : ∀ x, 0 ≤ f n x := by
        intro x
        change 0 ≤ openBallApprox 0 R n ((c : ℂ)⁻¹ • _)
        exact (openBallApproxFun_bounds 0 R n _).1
      let scaleFactor (w : ℝ) := c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
      have hscaleFactor : Measurable scaleFactor := by
        fun_prop
      let targetCutoff : ℕ → Ω → Fin 1 → ℝ := fun n ω _ => ∫ x, f n x ∂M ω
      let sourceCutoff : ℕ → Ω × ℝ → Fin 1 → ℝ := fun n p _ =>
        scaleFactor p.2 * ∫ x, g n x ∂M p.1
      let targetLimit : Ω → Fin 1 → ℝ := fun ω _ =>
        (M ω (Metric.ball a (c * R))).toReal
      let sourceLimit : Ω × ℝ → Fin 1 → ℝ := fun p _ =>
        scaleFactor p.2 * (M p.1 (Metric.ball 0 R)).toReal
      have htargetIntMeas n  := gmc_test_integral_aemeasurable_of_support hX hM Metric.isClosed_closedBall.measurableSet (by
          intro x hx
          have hx' : ‖x - a‖ ≤ c * R := by
            simpa [dist_eq_norm] using hx
          calc
            ‖x‖ = ‖(x - a) + a‖ := by simp
            _ ≤ c * R + ‖a‖ := (norm_add_le _ _).trans (by nlinarith)
            _ ≤ 1 := by linarith) (hfzero n)
      have hsourceIntMeas n  := gmc_test_integral_aemeasurable_of_support hX hM Metric.isClosed_closedBall.measurableSet hsourceUnit (hgzero n)
      have htargetCutoffMeas n : AEMeasurable (targetCutoff n) P := by
        fun_prop
      have hsourceCutoffMeas n : AEMeasurable (sourceCutoff n) (P.prod G) := by
        apply aemeasurable_pi_iff.2
        intro j
        have hbase : AEMeasurable (fun p  => ∫ x, g n x ∂_) (P.prod G) := (show AEMeasurable (fun ω => ∫ x, g n x ∂M ω)
                                                                            _ by
                                                                            rw [(measurePreserving_fst.map_eq : Measure.map _ _ = P)]
                                                                            fun_prop).comp_aemeasurable measurable_fst.aemeasurable
        fun_prop
      have htargetLimitMeas : AEMeasurable targetLimit P := by
        apply aemeasurable_pi_iff.2
        intro j
        have hmass := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2
          M hM (Metric.ball a (c * R)) Metric.isOpen_ball.measurableSet
        fun_prop
      have hsourceLimitMeas : AEMeasurable sourceLimit (P.prod G) := by
        apply aemeasurable_pi_iff.2
        intro j
        have hmass := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2
          M hM (Metric.ball 0 R) Metric.isOpen_ball.measurableSet
        fun_prop
      have htargetCoordConv j :
          TendstoInMeasure P (fun n ω => targetCutoff n ω j) atTop
            (fun ω => targetLimit ω j) := by
        have hpoint ω : Tendsto (fun n  => ∫ x, f n x ∂M ω) atTop
            (𝓝 ((M ω (Metric.ball a (c * R))).toReal)) := by
          let  := hM.1 ω
          exact openBallAffineApprox_integral_tendsto _ _ hc
        exact tendstoInMeasure_of_tendsto_ae
          (fun n => (htargetIntMeas n).aestronglyMeasurable)
          (ae_of_all P hpoint)
      have hsourceConv :
          TendstoInMeasure P (fun n ω => ∫ x, g n x ∂M ω) atTop
            (fun ω => (M ω (Metric.ball 0 R)).toReal) := by
        have hpoint ω : Tendsto (fun n  => ∫ x, g n x ∂M ω) atTop
            (𝓝 ((M ω (Metric.ball 0 R)).toReal)) := by
          let  := hM.1 ω
          exact openBallApprox_integral_tendsto 0 R _
        exact tendstoInMeasure_of_tendsto_ae
          (fun n => (hsourceIntMeas n).aestronglyMeasurable)
          (ae_of_all P hpoint)
      have hsourceProductCoordConv j :
          TendstoInMeasure (P.prod G) _ atTop
          (fun p => sourceLimit p j) := tendstoInMeasure_mul_snd_of_tendstoInMeasure
                                    _
                                    (fun ω => (M ω (Metric.ball 0 R)).toReal) scaleFactor hscaleFactor hsourceConv
      have hcutoffLaw n : Measure.map (targetCutoff n) P =
          Measure.map (sourceCutoff n) (P.prod G) := by
        have h := gmc_affine_test_vector_law hX hM hc hc1 hR hRsmall hTsmall (fun _ => f n : Fin 1 → BoundedContinuousFunction ℂ ℝ) (fun _ => hfNonneg n) fun _ => hfSupport n
        grind [openBallAffineApprox_comp_affine, integral_congr_ae]
      apply gmc_limit_test_vector_law <;> assumption
  change Measure.map t P = Measure.map s (P.prod G) at hLaw
  have htCoord : AEMeasurable
      (fun ω => (M ω (Metric.ball a (c * R))).toReal) P := ENNReal.measurable_toReal.comp_aemeasurable
                                                       (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
                                                         _ Metric.isOpen_ball.measurableSet)
  have hsCoord : AEMeasurable
      (fun q : Ω × ℝ => scaleFactor q.2 * (M q.1 (Metric.ball 0 R)).toReal)
      (P.prod G) := by
    have hbase : AEMeasurable (fun ω => (M ω (Metric.ball 0 R)).toReal) P := ENNReal.measurable_toReal.comp_aemeasurable
                                                                         (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
                                                                           _ Metric.isOpen_ball.measurableSet)
    have hbase' : AEMeasurable
        (fun q : Ω × ℝ => (M q.1 (Metric.ball 0 R)).toReal) (P.prod G) := by
      change AEMeasurable
        ((fun ω => (M ω _).toReal) ∘ (fun q : Ω × ℝ => q.1))
        _
      exact (show AEMeasurable _
          _ by
          rw [(measurePreserving_fst.map_eq : Measure.map _ _ = P)]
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
      (fun ω => ENNReal.rpow (M ω (Metric.ball 0 R)) p) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
                                                                                                             _ Metric.isOpen_ball.measurableSet)
  have hprod :
      (∫⁻ q, ENNReal.rpow
          (ENNReal.ofReal (scaleFactor q.2 * (M q.1 (Metric.ball 0 R)).toReal)) p
          ∂P.prod G) =
        gmcMassMoment P M (Metric.ball 0 R) p *
          ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p ∂G := by
    rw [show (fun q  =>
        ENNReal.rpow
          _ p) =
        (fun q => ENNReal.rpow (M q.1 (Metric.ball 0 R)) p *
          ENNReal.rpow _ p) by
      funext q
      let  := hM.1 q.1
      have hmassTop : M q.1 (Metric.ball 0 R) ≠ ∞ := measure_ne_top _ _
      rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hmassTop]
      simpa [mul_comm] using
        (ENNReal.mul_rpow_of_ne_top 
           ENNReal.ofReal_ne_top hmassTop p), lintegral_prod_mul hbaseMom hfactorMom, gmcMassMoment]
  exact ((show gmcMassMoment P M _ p =
 ∫⁻ v, ψ v ∂Measure.map t P by
 rw [gmcMassMoment, lintegral_map' hψ.aemeasurable (by fun_prop)]
 apply lintegral_congr_ae
 filter_upwards with ω
 let  := hM.1 ω
 simp [ψ, t]).trans (by grind)).trans (((show (∫⁻ v, ψ v ∂Measure.map s (P.prod G)) =
        ∫⁻ q, ENNReal.rpow
          _ p
          ∂P.prod G by rw [lintegral_map' hψ.aemeasurable (by fun_prop)]).trans hprod).trans (by
     rw [gaussianScaleFactor_rpow_integral γ hc p hc1]
     ac_rfl))

end DOZZ.Proofs
