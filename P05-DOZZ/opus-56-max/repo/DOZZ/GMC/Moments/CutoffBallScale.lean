module

public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

/-- A finite-cutoff ball mass at scales no finer than its cutoff has the exact subunit scaling
bound obtained from the reference half-disk intensity. -/
theorem regularizedGMC_openBall_subunit_scale_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (γ : ℝ) (z : ℂ) {s δ p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2) (hδ : 0 < δ) (hδs : δ ≤ s) (hchart : ‖z‖ + 2 * s ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ ω, ENNReal.rpow
      (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z s)) p ∂P ≤
      ENNReal.ofReal ((2 * s) ^
        (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))) := by
  let c  := 2 * s
  let r  := Real.log (1 / δ) + Real.log c
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by linarith
  have hδc : Real.exp (-r) = δ / c := by
    rw [show -r = -Real.log (1 / δ) + -Real.log c by ring,
      Real.exp_add, show Real.exp (-Real.log (1 / δ)) = δ by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp, show Real.exp (-Real.log c) = c⁻¹ by grind [Real.exp_neg, Real.exp_log]]
    rfl
  have htargetCutoff : Real.exp (-(r - Real.log c)) = δ := by
    rw [show r - Real.log c = Real.log (1 / δ) by ring, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have htargetCut : ∀ x : {w : ℂ // w ∈ Metric.closedBall (0 : ℂ) (1 / 2)},
      ‖z + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1 := by
    intro x
    have hx : ‖x.1‖ ≤  1 / 2  := by
      simpa using x.2
    have hnorm : ‖z + c • x.1‖ ≤ ‖z‖ + s := by
      calc
        ‖z + c • x.1‖ ≤ ‖z‖ + c * ‖x.1‖ := (norm_add_le _ _).trans_eq (by simp [abs_of_pos hc])
        _ ≤ ‖z‖ + c * (1 / 2) := by
          gcongr
        _ = ‖z‖ + s := by ring
    linarith
  have hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖x‖ ≤ 1 := by
    intro x hx
    have hx' : ‖x‖ ≤  1 / 2  := by
      simp_all
    linarith
  have hrad : c * (1 / 2) = s := by ring
  have htargetUnit : ∀ x ∈ Metric.closedBall z (c * (1 / 2)), ‖x‖ ≤ 1 := by
    intro x hx
    have hx'' : ‖x - z‖ ≤ s := by
      simp_all [dist_eq_norm]
    have hnorm : ‖x‖ ≤ ‖z‖ + s := by
      calc
        ‖x‖ ≤ ‖x - z‖ + ‖z‖ := Eq.trans_le (by simp) (norm_add_le _ _)
        _ ≤ ‖z‖ + s := (add_le_add hx'' le_rfl).trans_eq (by ring)
    linarith
  have hscale : ∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball z (c * (1 / 2)))) p ∂P = ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) * ∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 2))) p ∂P := by
      classical
      let G  := gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
      have hG : IsProbabilityMeasure G := by
        grind [ProbabilityTheory.instIsProbabilityMeasureGaussianReal]
      let targetMass (ω : Ω) := regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball z (c * (1 / 2)))
      let sourceMass (ω : Ω) := regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 2))
      let targetCoord (ω : Ω) := (targetMass ω).toReal
      let sourceCoord (q : Ω × ℝ) := c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) *
                                       (sourceMass q.1).toReal
      let scaleFactor (w : ℝ) := c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
      have htargetMassMeas  :=
        regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) (A := Metric.ball z (c * (1 / 2))) γ (r - Real.log c) hX hXc Metric.isOpen_ball.measurableSet
      have hsourceMassMeas : AEMeasurable sourceMass P :=
        regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) (A := Metric.ball 0 (1 / 2)) γ r hX hXc Metric.isOpen_ball.measurableSet
      have htargetCoordMeas : AEMeasurable targetCoord P :=
        ENNReal.measurable_toReal.comp_aemeasurable htargetMassMeas
      have hsourceCoordMeas : AEMeasurable sourceCoord (P.prod G) := by
        fun_prop
      have hmassLaw : Measure.map (fun ω : Ω => (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball z (c * (1 / 2)))).toReal) P = Measure.map (fun q : Ω × ℝ => c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 (1 / 2))).toReal) (P.prod (gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
          classical
          have hP  := hX.1
          let G  := gaussianReal 0 ⟨-Real.log c,
            neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
          let f  := (openBallAffineApprox z c (1 / 2))
          let g  := (openBallApprox 0 (1 / 2))
          have hfSupport n : tsupport (f n : ℂ → ℝ) ⊆ Metric.closedBall z (c * (1 / 2)) :=
            openBallAffineApprox_tsupport_subset _ n hc
          have hgSupport n  :=
            openBallApprox_tsupport_subset 0 (1 / 2) n
          have hfzero n x hx  :=
            boundedContinuousFunction_eq_zero_off_tsupport_subset   (hfSupport n) x hx
          have hgzero n x hx  :=
            boundedContinuousFunction_eq_zero_off_tsupport_subset   (hgSupport n) x hx
          have hfNonneg n x : 0 ≤ f n x := (openBallApproxFun_bounds 0 (1 / 2) n _).1
          have htargetMeas n  := regularizedGMC_test_integral_aemeasurable      hX hXc γ (r - Real.log c) Metric.isClosed_closedBall.measurableSet (by fun_prop) htargetUnit (hfzero n)
          have hsourceMeas n  := regularizedGMC_test_integral_aemeasurable  (X := X) (Xc := Xc) (K := Metric.closedBall 0 (1 / 2)) (f := g n) hX hXc γ r Metric.isClosed_closedBall.measurableSet (by fun_prop) hsourceUnit (hgzero n)
          let targetCutoff : ℕ → Ω → Fin 1 → ℝ := fun n ω _ =>
            ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω
          let sourceCutoff : ℕ → Ω × ℝ → Fin 1 → ℝ := fun n q _ =>
            c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) *
              ∫ x, g n x ∂regularizedGMC P Xc γ r q.1
          have htargetCutoffMeas n : AEMeasurable (targetCutoff n) P := by
            fun_prop
          have hsourceCutoffMeas n : AEMeasurable (sourceCutoff n) (P.prod G) := by
            apply aemeasurable_pi_iff.2
            intro j
            have hbase : AEMeasurable
                (fun q  => ∫ x, g n x ∂regularizedGMC P Xc γ r q.1) (P.prod G) := (show AEMeasurable
                                                                                (fun ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω)
                                                                                (Measure.map (fun q  => q.1) (P.prod G)) by
                                                                                rw [measurePreserving_fst.map_eq]
                                                                                fun_prop).comp_aemeasurable measurable_fst.aemeasurable
            fun_prop
          let targetLimit : Ω → Fin 1 → ℝ := fun ω _ =>
            (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball z (c * (1 / 2)))).toReal
          let sourceLimit : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
            c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) *
              (regularizedGMC P Xc γ r q.1 (Metric.ball 0 (1 / 2))).toReal
          have htargetLimitMeas : AEMeasurable targetLimit P := by
            fun_prop
          have hsourceLimitMeas : AEMeasurable sourceLimit (P.prod G) := by
            apply aemeasurable_pi_iff.2
            intro j
            have hm := regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) (A := Metric.ball 0 (1 / 2)) γ r hX hXc Metric.isOpen_ball.measurableSet
            fun_prop
          have htargetConvCoord j :
              TendstoInMeasure P (fun n ω => targetCutoff n ω j) atTop
                (fun ω => targetLimit ω j) := by
            have hfinite := regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c)
            have hpoint ω (hω : IsFiniteMeasure
                (regularizedGMC P Xc γ (r - Real.log c) ω)) :
                Tendsto (fun n => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω)
                  atTop (𝓝 ((regularizedGMC P Xc γ (r - Real.log c) ω
                    (Metric.ball z (c * (1 / 2)))).toReal)) := by
              simpa [f, Measure.real_def] using openBallAffineApprox_integral_tendsto _ (regularizedGMC P Xc γ (r - Real.log c) ω) hc
            exact tendstoInMeasure_of_tendsto_ae
              (fun n => (htargetMeas n).aestronglyMeasurable)
              (hfinite.mono hpoint)
          have hsourceConvCoordProd j :
              TendstoInMeasure (P.prod G) (fun n q => sourceCutoff n q j) atTop
                (fun q => sourceLimit q j) := tendstoInMeasure_mul_snd_of_tendstoInMeasure
                                          (fun n ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω)
                                          (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 2))).toReal)
                                          (fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c)))
                                          (by fun_prop) (by
              have hfinite := regularizedGMC_finite_ae P X hX Xc hXc γ r
              have hpoint ω (hω : IsFiniteMeasure (regularizedGMC P Xc γ r ω)) :
                  Tendsto (fun n => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) atTop
                    (𝓝 ((regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 2))).toReal)) := by
                simpa [g, Measure.real_def] using openBallApprox_integral_tendsto 0 (1 / 2)
                  (regularizedGMC P Xc γ r ω)
              exact tendstoInMeasure_of_tendsto_ae
                (fun n => (hsourceMeas n).aestronglyMeasurable)
                (hfinite.mono fun ω => hpoint ω))
          have hcutoffLaw n : Measure.map (targetCutoff n) P =
              Measure.map (sourceCutoff n) (P.prod G) := by
            let fvec : Fin 1 → BoundedContinuousFunction ℂ ℝ := fun _ => f n
            have h := regularizedGMC_affine_cutoff_test_vector_law (P := P) (X := X) (Xc := Xc) hX hXc γ (by norm_num) _ hc hc1 (by
             intro x
             have hx : ‖x.1‖ ≤  1 / 2  := by
               simpa using x.2
             have hδcHalf : δ / c ≤  1 / 2  := (div_le_iff₀ (by positivity)).2 (by linarith)
             linarith) htargetCut hsourceUnit htargetUnit fvec (fun _ => hfNonneg n) fun _ => hfSupport n
            grind [openBallAffineApprox_comp_affine, integral_congr_ae]
          have hvecLaw := gmc_limit_test_vector_law (limitX := targetLimit) (limitY := sourceLimit) targetCutoff sourceCutoff (htargetCutoffMeas) (hsourceCutoffMeas) htargetLimitMeas hsourceLimitMeas hcutoffLaw (htargetConvCoord) hsourceConvCoordProd
          let eval (v : Fin 1 → ℝ) := v 0
          have heval : Measurable eval := by fun_prop
          have hleft : Measure.map eval (Measure.map targetLimit P) =
              Measure.map (fun ω => targetLimit ω 0) P := by
            rw [AEMeasurable.map_map_of_aemeasurable heval.aemeasurable htargetLimitMeas, show eval ∘ targetLimit = fun ω => targetLimit ω 0 by
                funext ω
                rfl]
          have hright : Measure.map eval (Measure.map sourceLimit (P.prod G)) =
              Measure.map (fun q => sourceLimit q 0) (P.prod G) := by
            rw [AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hsourceLimitMeas, show eval ∘ sourceLimit = fun q => sourceLimit q 0 by
                funext q
                rfl]
          grind
      change Measure.map targetCoord P = Measure.map sourceCoord (P.prod G) at hmassLaw
      let ψ (x : ℝ) := ENNReal.rpow (ENNReal.ofReal x) p
      have hψ : Measurable ψ := by dsimp [ψ]; fun_prop
      have hright : ∫⁻ y, ψ y ∂Measure.map sourceCoord (P.prod G) =
          ∫⁻ q, ψ (sourceCoord q) ∂P.prod G := by
        rw [lintegral_map' hψ.aemeasurable hsourceCoordMeas]
      have hbaseMomentMeas : AEMeasurable
          (fun ω => ENNReal.rpow (sourceMass ω) p) P :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hsourceMassMeas
      have hfactorMomentMeas : AEMeasurable
          (fun w => ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p) G := (ENNReal.continuous_rpow_const.measurable.comp
                                                                      (ENNReal.measurable_ofReal.comp (by fun_prop))).aemeasurable
      calc
        _ = ∫⁻ q, ψ (sourceCoord q) ∂P.prod G := (show ∫⁻ ω, ENNReal.rpow (targetMass ω) p ∂P =
          ∫⁻ y, ψ y ∂Measure.map targetCoord P by
          calc
            _ = ∫⁻ ω, ψ (targetCoord ω) ∂P := by
              apply lintegral_congr_ae
              filter_upwards [(regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c))] with ω hω
              change ENNReal.rpow (targetMass ω) p =
                ENNReal.rpow (ENNReal.ofReal ((targetMass ω).toReal)) p
              rw [ENNReal.ofReal_toReal (by
                  let _ := hω
                  exact measure_ne_top _ _)]
            _ = _ := by rw [lintegral_map' hψ.aemeasurable htargetCoordMeas]).trans (Eq.trans (by grind) hright)
        _ = _ := (show ∫⁻ q, ψ (sourceCoord q) ∂P.prod G =
          (∫⁻ ω, ENNReal.rpow (sourceMass ω) p ∂P) *
            (∫⁻ w, ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p ∂G) by
          calc
            _ = ∫⁻ q, ENNReal.rpow (sourceMass q.1) p *
                  ENNReal.rpow (ENNReal.ofReal (scaleFactor q.2)) p ∂P.prod G := by
              apply lintegral_congr_ae
              filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := P) (ν := G)).ae
                                 (regularizedGMC_finite_ae P X hX Xc hXc γ r))] with q hq
              have hnotTop : sourceMass q.1 ≠ ∞ := by
                let _ := hq
                exact measure_ne_top _ _
              change ENNReal.rpow
                (ENNReal.ofReal (scaleFactor q.2 * (sourceMass q.1).toReal)) p = _
              rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hnotTop]
              simpa [mul_comm] using
                (ENNReal.mul_rpow_of_ne_top 
                   ENNReal.ofReal_ne_top hnotTop p)
            _ = _ := by rw [lintegral_prod_mul hbaseMomentMeas hfactorMomentMeas]).trans (by
              rw [gaussianScaleFactor_rpow_integral (c := c) γ hc p hc1]
              ac_rfl)
  rw [show r - Real.log c = Real.log (1 / δ) by ring, hrad] at hscale
  have hbase := regularizedGMC_subunit_moment_le (P := P) (X := X) (Xc := Xc) (A := Metric.ball 0 (1 / 2)) (p := p) γ r hX hXc hp Metric.isOpen_ball.measurableSet hp1
  calc
    _ ≤ ENNReal.ofReal (c ^
          (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))) := hscale.trans_le (by gcongr)
    _ = _ := by rfl

end DOZZ.Proofs
