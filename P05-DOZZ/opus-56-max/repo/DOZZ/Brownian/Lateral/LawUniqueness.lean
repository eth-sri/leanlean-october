module

public import DOZZ.Brownian.Coupling.SkeletonDensity
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
import DOZZ.Brownian.Coupling.GaussianRadius
import DOZZ.Brownian.Coupling.RadialTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import DOZZ.Brownian.Coupling.VectorMarkov
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.Statements.Complex.RealUpperTail
public import Mathlib.Topology.Order.LiminfLimsup
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical Distributions

namespace DOZZ.Proofs

variable {n : ℕ} {Ω : Type*} (a : ℝ) [MeasurableSpace Ω] {A : TwoSidedPath} {P : Measure Ω}
  (μ : Measure ℂ) {X : Ω → Distr} (γ : ℝ) {r : ℝ} {t : ℝ≥0} {Xc : Ω → ℂ → ℝ → ℝ}
  (hc : IsCircleAverage P X Xc)

/-- Radial heat propagation with an arbitrary Cartesian terminal test, in adjoint form. -/
theorem lintegral_radial_profile_heat (ht : 0 < t) {u f : ℝ → ℝ≥0∞} (hu : Measurable u) (hf : Measurable f) {H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hH : Measurable H) :
     ∫⁻ z , u ‖z‖ *
      ∫⁻ w, f ‖z + w‖ * H (z + w) ∂radialGaussianVectorMeasure t  =
    ∫⁻ w ,
       f ‖w‖ * radialHeatConvolution t u w  * H w := by
  have hfu : Measurable  fun w : _ => f ‖w‖ * H w  :=
    (hf.comp continuous_norm.measurable).mul hH
  have hinner (z : EuclideanSpace ℝ _) :
       ∫⁻ w, f ‖z + w‖ * H (z + w) ∂radialGaussianVectorMeasure t  =
        ∫⁻ w, radialGaussianVectorDensity t (w - z) * (f ‖w‖ * H w) := by
    rw [← lintegral_map hfu (by fun_prop),
      radialGaussianVectorMeasure_add_map_eq_density t z ht,
      lintegral_withDensity_eq_lintegral_mul volume
        (show Measurable  fun w => radialGaussianVectorDensity t (w - z)  from
          (measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)) hfu]
    rfl
  simp_rw [hinner]
  calc
    _ = ∫⁻ z, ∫⁻ w,  u ‖z‖ * radialGaussianVectorDensity t (w - z)  * (f ‖w‖ * H w) := by
      apply lintegral_congr
      intro z
      rw [← lintegral_const_mul _ (show Measurable  fun w =>
        radialGaussianVectorDensity t (w - z) * _  from
          ((measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)).mul hfu)]
      ring_nf
    _ = _ := (lintegral_lintegral_swap (((hu.comp measurable_fst.norm).mul ((measurable_radialGaussianVectorDensity t).comp (measurable_snd.sub measurable_fst))).mul
                                          (hfu.comp measurable_snd)).aemeasurable).trans (by
          apply lintegral_congr
          intro w
          rw [lintegral_mul_const _ (show Measurable  fun z =>
            u _ * radialGaussianVectorDensity t (w - z)  from
              (hu.comp continuous_norm.measurable).mul
                ((measurable_radialGaussianVectorDensity t).comp (measurable_const.sub measurable_id))), show  ∫⁻ z, u _ * radialGaussianVectorDensity ..  = radialHeatConvolution t u w by
              grind [lintegral_radial_heat_density_reverse]]
          ac_rfl)

/-- A finite product of radial observation tests is measurable on the actual Wiener source. -/
theorem measurable_wienerRadial_product (times : Fin n → ℝ≥0) (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable  fun V  => ∏ i, f i ‖wienerVectorEval (times i) V‖  :=
  Finset.measurable_prod Finset.univ fun i _ =>
    (hf i).comp (measurable_wienerVectorEval _).norm

/-- The spherical average of the longitudinal exponential, with its continuous zero value. -/
def radialAngularFactor (a r : ℝ) : ℝ :=
  if a * r = 0 then 1 else Real.sinh (a * r) / (a * r)

/-- The angular factor is measurable on its entire real state carrier. -/
theorem measurable_radialAngularFactor : Measurable (radialAngularFactor a) := Measurable.ite (by measurability)
                                                                                   measurable_const (by fun_prop)

/-- At zero tilt every direction has likelihood one. -/
theorem radialAngularFactor_zero : radialAngularFactor 0 r = 1 := by
  simp [radialAngularFactor]

/-- For a nonzero tilt and positive radius the angular average is the literal sinh quotient. -/
theorem radialAngularFactor_of_ne_zero (ha : a ≠ 0) (hr : r ≠ 0) :
    radialAngularFactor a r = Real.sinh (a * r) / (a * r) := by
  simp [radialAngularFactor, mul_ne_zero ha hr]

/-- Drift only the first of the three actual coordinate paths. -/
def wienerTripleDrift (a : ℝ) (V : BrownianTriple) : BrownianTriple :=
  fun i => if i = 0 then driftedBrownianPath a (V i) else V i

/-- The drifted Wiener vector is precisely the vector inside the Rogers--Pitman norm. -/
theorem wienerVectorEval_drift (V : BrownianTriple) :
    wienerVectorEval t (wienerTripleDrift a V) = rogersPitmanVectorAt a V t := by
  grind [wienerVectorEval, wienerTripleDrift, rogersPitmanVectorAt, driftedBrownianPath, ContinuousMap.coe_mk]

/-- Finite-horizon Gaussian tilting acts on the actual independent Wiener triple. -/
theorem wienerTriple_drift_stopped_lintegral {T : ℝ≥0} (hT : T ≠ 0) {F : BrownianTriple → ℝ≥0∞} (hF : Measurable F) :
     ∫⁻ V, F (wienerTripleStop T (wienerTripleDrift a V)) ∂wienerTripleMeasure  =
    ∫⁻ V, brownianGaussianLikelihood a T (V 0 T) * F (wienerTripleStop T V) ∂wienerTripleMeasure := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => BrownianPath) 0
  have he : MeasurePreserving e wienerTripleMeasure _ :=
    measurePreserving_piFinSuccAbove 
      ..
  have hmR : Measurable  fun V : BrownianTriple =>
      brownianGaussianLikelihood a T (V 0 T) * F _  :=
    ((measurable_brownianGaussianLikelihood ..).comp
      ((ContinuousMap.measurable_eval T).comp
        (by fun_prop))).mul
        (hF.comp (measurable_wienerTripleStop T))
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding
      _,
    ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding
      _,
    lintegral_prod_symm _ (show Measurable  fun p => F (wienerTripleStop T _)  from
      (hF.comp ((measurable_wienerTripleStop T).comp (by
      apply measurable_pi_iff.mpr
      intro i
      dsimp only [wienerTripleDrift]
      split_ifs
      · exact continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))
      fun_prop))).comp e.symm.measurable).aemeasurable,
    lintegral_prod_symm _ (show Measurable  fun p => brownianGaussianLikelihood a T (e.symm p 0 T) *
      _  from hmR.comp e.symm.measurable).aemeasurable]
  apply lintegral_congr
  intro W
  let tail i := stopBrownianPath (W i) T
  have hscalar := brownianFiniteTilt_stoppedPath_lintegral (P := wienerPathMeasure) (F :=  fun p : BrownianPath => F (e.symm (p, tail)) ) a T hT wienerPathMeasure_isBrownian.toIsPreBrownianReal (by fun_prop)
  have hstop p : wienerTripleStop T (e.symm (p, W)) =
      e.symm (stopBrownianPath p T, tail) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    rfl
  have hdrift p : wienerTripleDrift a (e.symm (p, W)) =
      e.symm (driftedBrownianPath a p, W) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    rfl
  simp_rw [hdrift, hstop]
  assumption

/-- The terminal radial likelihood for the drifted norm skeleton. -/
def radialTerminalLikelihood (a t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a ^ 2 * t / 2)) * ENNReal.ofReal (radialAngularFactor a r)

/-- All finite Rogers--Pitman observation tests have the actual Cartesian terminal tilt. -/
theorem rogersPitman_skeleton_terminal_tilt {times : Fin (n + 1) → ℝ≥0} (hT : times (Fin.last n) ≠ 0) (hle : ∀ i, times i ≤ times (Fin.last n)) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
     ∫⁻ V, F  fun i => ‖rogersPitmanVectorAt a V (times i)‖  ∂wienerTripleMeasure  =
    ∫⁻ V, brownianGaussianLikelihood a (times (Fin.last n)) (V 0 (times (Fin.last n))) *
      F (wienerRadialSamples times V) ∂wienerTripleMeasure := by
  have h := wienerTriple_drift_stopped_lintegral (F := fun V => F _) a hT (hF.comp (measurable_wienerRadialSamples times))
  simp_rw [ fun V => wienerRadialSamples_stop _ times V hle ] at h
  change  ∫⁻ V, F  fun i => ‖_‖  ∂wienerTripleMeasure  = _ at h
  grind [wienerVectorEval_drift]

include hc in
/-- An annular test approximation converges in measure to any authored circle witness. -/
theorem circle_test_approximation_tendstoInMeasure {x : ℂ} {f : ℕ → TestFn} (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => X ω (f n)) atTop (fun ω => Xc ω x r) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  exact hc.2.2 x r f hf

/-- Rational evaluations determine a full continuous radial path. -/
def radialRationalCode (A : TwoSidedPath) : ℚ → ℝ := fun q => A (q : ℝ)

/-- Encoding a path by its rational evaluations is measurable. -/
theorem measurable_radialRationalCode : Measurable radialRationalCode :=
  Measurable.of_eval fun q => ContinuousMap.measurable_eval _

/-- The path code has a measurable inverse on its image. -/
theorem radialRationalCode_measurableEmbedding : MeasurableEmbedding radialRationalCode :=
  measurable_radialRationalCode.measurableEmbedding (by
      intro A A' h
      apply ContinuousMap.ext
      exact congrFun (Rat.denseRange_cast.equalizer A.continuous A'.continuous h))

/-- Reconstruct a continuous path from its rational code, with a measurable default off the image. -/
def radialPathFromRationalCode : (ℚ → ℝ) → TwoSidedPath :=
  radialRationalCode_measurableEmbedding.invFun

/-- Reconstruction is measurable, including on codes which do not extend continuously. -/
theorem measurable_radialPathFromRationalCode : Measurable radialPathFromRationalCode :=
  radialRationalCode_measurableEmbedding.measurable_invFun

/-- Every actual continuous path is reconstructed exactly. -/
theorem radialPathFromRationalCode_code :
    radialPathFromRationalCode (radialRationalCode A) = A :=
  radialRationalCode_measurableEmbedding.leftInverse_invFun A

include hc in
/-- The field-and-radial-path input to transport is almost everywhere measurable. -/
theorem radial_GMC_pair_aemeasurable (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {A : Ω → TwoSidedPath} (hA : ∀ s , ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) :
    AEMeasurable (fun ω => (A ω, M ω)) P := (show AEMeasurable A P by
      apply aemeasurable_twoSidedPath_of_eval
      intro s
      exact (hc.2.1 0 s).aemeasurable.congr ((hA s).mono fun ω hω => hω.symm)).prodMk
                                        (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)

/-- Extend a finite plane measure to a total measurable operation on all plane measures.
Infinite measures are replaced by zero only outside the finite carrier. -/
def finitePlaneMeasureValue (μ : Measure ℂ) : Measure ℂ := by
  classical
  exact if μ univ < ⊤ then μ else 0

/-- Totalization always produces a finite measure. -/
theorem finitePlaneMeasureValue_finite :
    IsFiniteMeasure (finitePlaneMeasureValue μ) := by
  classical
  by_cases h : μ univ < ⊤
  · exact ⟨by simpa only [finitePlaneMeasureValue, ite_eq_left h] using h⟩
  · simp only [finitePlaneMeasureValue, ite_eq_right h]
    infer_instance

/-- Pack the totalized value in the measurable finite-measure carrier. -/
def finitePlaneMeasureOrZero (μ : Measure ℂ) : FiniteMeasure ℂ :=
  ⟨finitePlaneMeasureValue μ, finitePlaneMeasureValue_finite μ⟩

/-- The totalized finite measure is measurable in the original measure. -/
theorem measurable_finitePlaneMeasureOrZero : Measurable finitePlaneMeasureOrZero := by
  classical
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const) measurable_id measurable_const

/-- The actual radial projection has a measurable extension to all path/measure inputs. -/
def totalizedLateralProjection (γ : ℝ) (A : TwoSidedPath)
    (μ : Measure ℂ) : Measure ℝ :=
  lateralProjectedGMC γ A (finitePlaneMeasureOrZero μ : Measure ℂ)

/-- On a finite chaos, the extension is the literal projection `DOZZ.lateralProjectedGMC`. -/
theorem totalizedLateralProjection_eq (hμ : IsFiniteMeasure μ) :
    totalizedLateralProjection γ A μ = lateralProjectedGMC γ A μ := by
  unfold totalizedLateralProjection
  rw [show (finitePlaneMeasureOrZero μ : Measure ℂ) = μ by
      simp [finitePlaneMeasureOrZero, finitePlaneMeasureValue]]

/-- The circle-average lateral projection has the same law across characterized field/GMC
models. See [KRV, §3.1]. -/
theorem isLateralGMCOf_map_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω → Measure ℝ} {Z' : Ω' → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) (hZ' : IsLateralGMCOf P' γ Z') :
    P.map Z = P'.map Z' := by
  obtain ⟨X, M, hS⟩ := hZ.2.2.2.2.2.2.2.2
  obtain ⟨X', M', hS'⟩ := hZ'.2.2.2.2.2.2.2.2
  rcases hS with ⟨hX, hM, A, ⟨Xc, hc, hAc⟩, -, -, -, -, -, -, -, he⟩
  rcases hS' with ⟨hX', hM', A', ⟨Xc', hc', hAc'⟩, -, -, -, -, -, -, -, he'⟩
  rw [Measure.map_congr he, Measure.map_congr he']
  let T (p : TwoSidedPath × Measure ℂ) := totalizedLateralProjection γ p.1 p.2
  have hT : Measurable (fun p : TwoSidedPath × Measure ℂ => totalizedLateralProjection γ p.1 p.2) := by
      change Measurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
        lateralProjectedGMC p.1.1 p.1.2 (p.2 : _)) ∘
         fun p : TwoSidedPath × _ => ((γ, p.1), finitePlaneMeasureOrZero p.2) )
      exact Measurable.comp measurable_lateralProjectedGMC_finite ((measurable_const.prodMk measurable_fst).prodMk
                                                                     (measurable_finitePlaneMeasureOrZero.comp measurable_snd))
  rw [show (fun ω => lateralProjectedGMC ..) =
      T ∘  fun ω => (A ω, M ω)  by
      funext ω
      exact (totalizedLateralProjection_eq _ γ (hM.1 ω)).symm, show (fun ω => lateralProjectedGMC ..) =
      T ∘  fun ω => (A' ω, M' ω)  by
      funext ω
      exact (totalizedLateralProjection_eq _ γ (hM'.1 ω)).symm, ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (radial_GMC_pair_aemeasurable γ hc hX hZ.1 hZ.2.1 hM hAc),
    ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (radial_GMC_pair_aemeasurable γ hc' hX' hZ.1 hZ.2.1 hM' hAc'),
    show P.map _ = P'.map _ by
      have hm := radial_GMC_pair_aemeasurable γ hc hX hZ.1 hZ.2.1 hM hAc
      have hm' := radial_GMC_pair_aemeasurable γ hc' hX' hZ.1 hZ.2.1 hM' hAc'
      apply Measure.ext
      intro S hS
      rw [Measure.map_apply_of_aemeasurable hm hS, Measure.map_apply_of_aemeasurable hm' hS]
      have h : (∫⁻ ω, (fun A μ => S.indicator (fun x => 1) (A, μ)) (A ω) (M ω) ∂P) = ∫⁻ ω, (fun A μ => S.indicator (fun x => 1) (A, μ)) (A' ω) (M' ω) ∂P' := by
          obtain ⟨G, hG, he, he'⟩ := (show ∃ G : (TestFn → ℝ) → TwoSidedPath, Measurable G ∧ (fun ω => G fun f => X ω f) =ᵐ[P] A ∧ (fun ω => G fun f => X' ω f) =ᵐ[P'] A' by
              classical
              choose g hg he he' using  fun q : ℚ =>
                           (show ∃ G : (TestFn → ℝ) → ℝ, Measurable G ∧ (fun ω => G fun f => X ω f) =ᵐ[P] (fun ω => Xc ω (0 : ℂ) (q : ℝ)) ∧ (fun ω => G fun f => X' ω f) =ᵐ[P'] (fun ω => Xc' ω (0 : ℂ) (q : ℝ)) by
                  obtain ⟨f, _, _, hf⟩ := exists_testFn_circleEnergyGap_tendsto_zero (0 : ℂ) (q : ℝ)
                  obtain ⟨k, -, hk, hk'⟩ := (show ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ᵐ ω ∂P, Tendsto (fun n => ((fun n ω => (X ω) (f n)) : ℕ → Ω → ℝ) (k n) ω) atTop (𝓝 (((fun ω => Xc ω 0 ↑q) : Ω → ℝ) ω))) ∧ (∀ᵐ ω ∂P', Tendsto (fun n => ((fun n ω => (X' ω) (f n)) : ℕ → Ω' → ℝ) (k n) ω) atTop (𝓝 (((fun ω => Xc' ω 0 ↑q) : Ω' → ℝ) ω))) by
                      obtain ⟨i, hi, hia⟩ := (circle_test_approximation_tendstoInMeasure hc hf).exists_seq_tendsto_ae
                      obtain ⟨j, hj, hja⟩ := ((circle_test_approximation_tendstoInMeasure hc' hf).comp hi.tendsto_atTop).exists_seq_tendsto_ae
                      refine ⟨i ∘ j, hi.comp hj, ?_, hja⟩
                      filter_upwards [hia] with ω hω
                      exact hω.comp hj.tendsto_atTop)
                  refine ⟨fun e => limsup (fun n => e (f (k n))) atTop, by fun_prop, ?_, ?_⟩
                  · filter_upwards [hk] with ω hω
                    exact hω.limsup_eq
                  · filter_upwards [hk'] with ω hω
                    exact hω.limsup_eq) 
              refine ⟨fun e =>
            radialPathFromRationalCode _, measurable_radialPathFromRationalCode.comp
            (Measurable.of_eval hg), ?_, ?_⟩
              · filter_upwards [ by
                    filter_upwards [ ae_all_iff.mpr he ,  ae_all_iff.mpr fun q : ℚ => hAc (q : ℝ) ] with ω hω ha
                    funext q
                    exact (hω q).trans (ha q).symm ] with ω hω
                exact (congrArg radialPathFromRationalCode hω).trans (radialPathFromRationalCode_code)
              · filter_upwards [ by
                    filter_upwards [ ae_all_iff.mpr he' ,  ae_all_iff.mpr fun q : ℚ => hAc' (q : ℝ) ] with ω hω ha
                    funext q
                    exact (hω q).trans (ha q).symm ] with ω hω
                exact (congrArg radialPathFromRationalCode hω).trans (radialPathFromRationalCode_code))
          exact Eq.trans (by
                  apply lintegral_congr_ae
                  filter_upwards [he] with ω hω
                  grind) ((equatorGFF_GMC_law_transport hX hX' hM hM' hZ.1 hZ.2.1 (fun e => (fun A μ => S.indicator (fun x => 1) (A, μ)) (G e)) (by fun_prop)).trans (by
             apply lintegral_congr_ae
             filter_upwards [he'] with ω hω
             grind))
      rw [show (fun ω => S.indicator ..) =
          ((fun ω => (A ω, M ω)) ⁻¹' S).indicator _ by rfl, show (fun ω => S.indicator ..) =
          ((fun ω => (A' ω, M' ω)) ⁻¹' S).indicator _ by rfl] at h
      change (∫⁻ ω, (_ ⁻¹' S).indicator 1 ω ∂P) =
        (∫⁻ ω, (_ ⁻¹' S).indicator 1 ω ∂P') at h
      simp_all [lintegral_indicator_one₀ (hm.nullMeasurable hS), lintegral_indicator_one₀ (hm'.nullMeasurable hS)]]

end DOZZ.Proofs
