module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.BoundedSourceHomogeneousL2Space
public import HypoellipticAleksandrov.Autonomous.BarrierRectErrorQuantitative
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import HypoellipticAleksandrov.Autonomous.SingularFatouOfRealBounds
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import HypoellipticAleksandrov.Autonomous.BellmanDvvSmul
public import HypoellipticAleksandrov.Bellman.BarrierReferenceAxisIncrement
public import HypoellipticAleksandrov.Autonomous.PositionConvolutionVelocityHasDerivAt
public import HypoellipticAleksandrov.Bellman.AutonomousOperatorAdd
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.VisitTimeQuadraticZeroOffWindow
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import HypoellipticAleksandrov.Autonomous.EnlargedPositionVisitMassPowerSumDecayLe
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Algebra.Order.Field.GeomSum
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Convolution MatrixOrder Classical

namespace KineticAleksandrovChallenge

/-- Compact Green bounds pass to the noncompact sublinear barrier by extended Fatou.
All cutoff generator errors have been proved quantitatively, and the signed endpoint is retained. -/
theorem barrier_green_cutoff_removal {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (f : Z → ℝ) (hf : ContDiff ℝ 2 f) (alpha D Bv : ℝ) (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hD : 0 ≤ D) (hBv : 0 ≤ Bv) (hm : ∀ z w , |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha)) (hbv : ∀ z : Z, |deriv (fun v => f (z.1, v)) z.2| ≤ Bv) (c : ℝ) (hc : 0 < c) (w : Z → ℝ) (hw : Measurable w) (hwn : ∀ q, 0 ≤ w q) (hbound : ∀ q, c * w q ≤ physicalSpatialOperator A.a f q) (Y : ℝ) (z : Z) (T : NNReal) (hT : 0 < (T : ℝ)) (hfi : Integrable f (kernelXV E T z)):
    ENNReal.ofReal c * (∫⁻ q, ENNReal.ofReal (w q) ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal ((∫ q, f q ∂kernelXV E T z) - f z) := by
  -- Derived compact Green bounds have a vanishing, explicit inverse-radius error.
  -- The premises describe the actual test and its generator, and no Green identity is assumed.
  obtain ⟨C, hC, hb⟩ : ∃ C , 0 ≤ C ∧ ∀ R , 1 ≤ R →
        (∫⁻ q, ENNReal.ofReal (c * (barrierRectCutoff Y R q * w q))
          ∂physicalOccupationMeasure E z T) ≤
        ENNReal.ofReal ((∫ q, barrierRectCutoff Y R q * f q ∂kernelXV E T z) -
          barrierRectCutoff Y R z * f z + C * T / R) := by
    obtain ⟨D1, D2, hD1, hD2, hb1, hb2⟩ := barrierCutoff_derivative_bounds
    let C := (2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) + 2 * Lam * D1 * Bv
    have hL := A.hlam.le.trans A.hLam
    refine ⟨C, by positivity, fun R hR => ?_⟩
    have hR0 := zero_lt_one.trans_le hR
    let F := fun q => barrierRectCutoff Y R q * f q
    let G := fun q => c * (barrierRectCutoff Y R q * w q)
    let mu := physicalOccupationMeasure E z T
    have hFc := barrierRectCutoff_contDiff Y R f hf
    have hFs := barrierRectCutoff_hasCompactSupport Y R hR0 f
    have hFL := physicalSpatialOperator_continuous_compact A F hFc hFs
    have hFi := physicalSpatialOperator_occupation_integrable A F hFc hFs E z T
    have hGm : Measurable G := (((barrierCutoff_contDiff.continuous.comp
        ((continuous_fst.sub continuous_const).div_const _)).mul
          (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))).measurable.mul hw).const_mul c
    have hGn (q : Z) : 0 ≤ G q :=
      mul_nonneg hc.le (mul_nonneg (barrierRectCutoff_bounds _ _ _).1 (hwn q))
    have hGb (q : Z) : G q ≤ physicalSpatialOperator A.a F q + C / R := by
      have herr := barrierRectError_quantitative A.a f Lam alpha D Bv D1 D2 Y R
        hL ha ha1 hD hBv hD1 hD2 hm hbv hb1 hb2 hR q
        (A.hlam.le.trans (A.bounds _ _).1) (A.bounds _ _).2
      have hid := barrierRectError_eq_operator A.a f hf Y R hR0 q
      have hlift := mul_le_mul_of_nonneg_left (hbound q) (barrierRectCutoff_bounds Y R q).1
      grind
    obtain ⟨K, hbK⟩ := hFL.1.bounded_above_of_compact_support hFL.2
    have hGi : Integrable G mu := by
      apply (integrable_const (K + C / R)).mono' hGm.aestronglyMeasurable
      filter_upwards with q
      rw [Real.norm_eq_abs, abs_of_nonneg (hGn q)]
      have hLb :=
        (le_abs_self _).trans (by simpa using hbK q)
      grind
    have hi := integral_mono hGi (hFi.add (integrable_const (C / R))) hGb
    change (∫ q, G q ∂physicalOccupationMeasure E z T) ≤
      ∫ q, physicalSpatialOperator A.a F q + C / R ∂physicalOccupationMeasure E z T at hi
    rw [integral_add hFi (integrable_const (C / R)), integral_const,
      smul_eq_mul, measureReal_def, physicalOccupationMeasure_mass_eq A E hE,
      ENNReal.toReal_ofReal hT.le] at hi
    rw [fullspace_physical_green_compact_c2 A E hE F hFc hFs z T hT] at hi
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hGn)]
    apply ENNReal.ofReal_le_ofReal
    exact hi.trans_eq (by ring)
  let F := fun n : ℕ => fun q =>
    ENNReal.ofReal (c * (barrierRectCutoff Y (n + 1) q * w q))
  let b := fun n : ℕ => (∫ q, barrierRectCutoff Y (n + 1) q * f q ∂kernelXV E T z) -
    barrierRectCutoff Y (n + 1) z * f z + C * T / (n + 1)
  have hmF (n : ℕ) : Measurable (F n) :=
    (((barrierRectCutoff_continuous _ _).measurable.mul hw).const_mul c).ennreal_ofReal
  have hpF (q : Z) : Tendsto (fun n => F n q) atTop (𝓝 (ENNReal.ofReal (c * w q))) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y q] with n hn
    grind
  have hcut0 : Tendsto (fun n : ℕ => barrierRectCutoff Y (n + 1) z * f z)
      atTop (𝓝 (f z)) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y z] with n hn
    grind
  have herr : Tendsto (fun n : ℕ => C * T / (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_const_nhds ).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbt : Tendsto b atTop (𝓝 ((∫ q, f q ∂kernelXV E T z) - f z)) := by
    simpa using ((barrierRectCutoff_integral_tendsto (kernelXV E T z) f
      hf.continuous.measurable hfi Y).sub hcut0).add herr
  have hboundF (n : ℕ) :=
    hb (n + 1) (by
      simp)
  simpa [ENNReal.ofReal_mul hc.le,
    lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne] using singular_fatou_of_real_bounds (physicalOccupationMeasure E z T) F
    (fun q => ENNReal.ofReal (c * w q)) hmF hpF b _ hbt hboundF

/-- The actual position-smoothed continuous barrier converges at every physical point. -/
theorem barrier_position_mollifier_tendsto {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (q : ℝ × ℝ) :
    Tendsto (fun n => positionConvolution (barrierMollifier n)
      (bellmanOriginExtension phi) q) atTop (𝓝 (bellmanOriginExtension phi q)) := by
  have hc : Continuous (fun X : ℝ => bellmanOriginExtension phi (X, q.2)) :=
    (h.origin_extension_continuous ha).comp (continuous_id.prodMk continuous_const)
  have hh := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (φ := barrierMollifierBump) barrierMollifierRadius_tendsto hc q.1
  simpa only [positionConvolution_displacement, barrierMollifier, convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hh

/-- A selected barrier gives a uniform quantitative occupation bound with no return-time input.
Both constants are chosen before the coefficient field, pole, time and translation. -/
theorem deterministic_barrier_occupation_uniform
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam) - 2 < alpha)
    (ha1 : alpha < 1) (M : ℝ) :
    ∃ c C , 0 < c ∧ 0 < C ∧
      ∀ (A : SmoothAutonomous lam Lam) z (T : NNReal) Y,
        0 < (T : ℝ) → |z.2| ≤ M * Real.sqrt T →
        let E := fullSpaceEvolution A
        ENNReal.ofReal c *
          (∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
            ∂physicalOccupationMeasure E z T) ≤
          ENNReal.ofReal (C * T ^ (alpha / 2)) := by
  obtain ⟨hlo, _⟩ := exists_bellman_barrier lam Lam hlam hLam
  have ha0 := lt_of_le_of_lt (sub_nonneg.mpr hlo) ha
  obtain ⟨phi, c, D, h, hc, hbound⟩ :=
    exists_bellman_barrier_with_modulus lam Lam hlam hLam alpha ha ha1
  obtain ⟨C, hC, hendpoint⟩ :=
    deterministic_barrier_endpoint_uniform hlam hLam h ha0 ha1 M
  refine ⟨c, C, hc, hC, ?_⟩
  intro A z T Y hT hz
  have he := hendpoint A z T Y hz
  -- Position regularization and extended Fatou retain the singular weight at every atom.
  -- The first bound is the signed terminal endpoint difference.
  have deterministic_barrier_green_fatou : let E := fullSpaceEvolution A
      ENNReal.ofReal c *
        (∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
          ∂physicalOccupationMeasure E z T) ≤
        ENNReal.ofReal (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
          bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z) := by
    let E := fullSpaceEvolution A
    let f := fun n => fun q : Z => ENNReal.ofReal c *
      ENNReal.ofReal (regularizedBarrierWeight alpha n (q.1 - Y, q.2))
    let F := fun q : Z => ENNReal.ofReal c * rhoWeight (gamma alpha) (q.1 - Y, q.2)
    let b := fun n =>
      (∫ q, positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
        (q.1 - Y, q.2) ∂kernelXV E T z) -
      positionConvolution (barrierMollifier n) (bellmanOriginExtension phi) (z.1 - Y, z.2)
    have hm (n : ℕ) : Measurable (f n) := measurable_const.mul
      (ENNReal.measurable_ofReal.comp ((regularizedBarrierWeight_measurable alpha n).comp
        ((measurable_fst.sub_const Y).prodMk measurable_snd)))
    have hp (q : Z) : Tendsto (fun n => f n q) atTop (𝓝 (F q)) :=
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto
        (rhoWeight (gamma alpha) (q.1 - Y, q.2)) |>.comp
          (regularizedBarrierWeight_tendsto alpha ha0 ha1 (q.1 - Y, q.2))
    have hi (n : ℕ) : (∫⁻ q, f n q ∂physicalOccupationMeasure E z T) ≤
        ENNReal.ofReal (b n) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      -- The actual position-regularized homogeneous Bellman barrier satisfies occupation Green.
      -- No modulus, joint regularity, bounded jet or Green identity is taken as a premise.
      let E := fullSpaceEvolution A
      let Phi := positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
      let f := fun q : Z => Phi (q.1 - Y, q.2)
      let w := fun q : Z => positionConvolution (barrierMollifier n)
        (fun u => bellmanGauge u ^ (alpha - 2)) (q.1 - Y, q.2)
      have hE := fullSpaceEvolution_spec A
      let : IsProbabilityMeasure (kernelXV E T z) := ⟨kernelXV_mass_one A E hE T z⟩
      have hPhi := barrier_position_regularization_joint h ha0 ha1 (barrierMollifier n) (barrierMollifier_spec n)
      obtain ⟨D, hD, hm⟩ := barrier_coordinate_modulus h ha0 ha1
      have hconvmod := positionConvolution_modulus (barrierMollifier n) (barrierMollifier_spec n) (bellmanOriginExtension phi)
        (h.origin_extension_continuous ha0) alpha D hm
      have hfm (q u : Z) : |f q - f u| ≤
          D * (|q.1 - u.1| ^ (alpha / 3) + |q.2 - u.2| ^ alpha) := by
        grind
      -- Position regularization has a global bounded actual velocity derivative.
      -- The bound is proved from joint C² regularity on a compact rectangle and homogeneous decay
      -- outside.
      obtain ⟨Bv, hBv, hbv⟩ : ∃ Bv , 0 ≤ Bv ∧ ∀ q : ℝ × ℝ,
            |deriv (fun v => positionConvolution (barrierMollifier n) (bellmanOriginExtension phi) (q.1, v)) q.2| ≤ Bv := by
        let f := positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
        have hf := barrier_position_regularization_joint h ha0 ha1 (barrierMollifier n) (barrierMollifier_spec n)
        have he (q : ℝ × ℝ) :=
          (bellman_hasDerivAt_second (hf.differentiable (by norm_num) q)).deriv
        -- The actual regularized velocity derivative is bounded outside a fixed rectangle.
        obtain ⟨S, Cv, hS, hCv, hbfar⟩ : ∃ S Cv , 0 < S ∧ 0 ≤ Cv ∧ ∀ q : ℝ × ℝ,
              S + 1 < |q.1| ∨ 1 ≤ |q.2| →
              |deriv (fun v => positionConvolution (barrierMollifier n) (bellmanOriginExtension phi) (q.1, v)) q.2| ≤ Cv := by
          obtain ⟨S, hS, hbS⟩ := (barrierMollifier_spec n).2.1.isBounded.exists_pos_norm_lt
          have hbS' : ∀ x ∈ tsupport (barrierMollifier n), |x| < S := by
            assumption
          obtain ⟨_, _, hv, _⟩ := h.origin_jet_bounds
          obtain ⟨Cv, hCv, hbv⟩ := hv
          refine ⟨S, Cv, hS, hCv, fun q hq => ?_⟩
          rw [(barrier_position_convolution_velocity_jets h ha0 ha1 (barrierMollifier n) (barrierMollifier_spec n) q.1 q.2).1.deriv]
          have hbound (Y : ℝ) : |(barrierMollifier n) (q.1 - Y) * bellmanDv phi (Y, q.2)| ≤
              (barrierMollifier n) (q.1 - Y) * Cv := by
            by_cases hη : (barrierMollifier n) (q.1 - Y) = 0
            · simp_all
            -- Outside a fixed rectangle, every nonzero convolution summand has gauge at least one.
            have barrier_convolution_far_gauge : 1 ≤ bellmanGauge (Y, q.2) := by
              rcases hq with hx | hv
              · have he := hbS' (q.1 - Y) (subset_tsupport (barrierMollifier n) hη)
                have ht : |q.1| ≤ |q.1 - Y| + |Y| := by
                  grind
                exact (Real.one_le_rpow (by linarith) (by norm_num)).trans
                  (barrier_position_gauge_lower (Y, q.2))
              · exact hv.trans (bellmanGauge_coordinate_bounds (Y, q.2)).2
            have hρ := barrier_convolution_far_gauge
            have hv := (hbv (Y, q.2) (barrier_gauge_one_ne_zero hρ)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith)) hCv)
            rw [mul_one] at hv
            rw [abs_mul, abs_of_nonneg ((barrierMollifier_spec n).2.2.1 _)]
            exact mul_le_mul_of_nonneg_left hv ((barrierMollifier_spec n).2.2.1 _)
          calc
            _ ≤ ∫ Y, |(barrierMollifier n) (q.1 - Y) * bellmanDv phi (Y, q.2)| := abs_integral_le_integral_abs
            _ ≤ _ :=
              integral_mono (position_kernel_integrable (barrierMollifier n) (fun Y => bellmanDv phi (Y, q.2))
            (barrierMollifier_spec n).1.continuous (barrierMollifier_spec n).2.1
            (barrier_velocity_fibers_locallyIntegrable h ha0 ha1 q.2).1 q.1).abs ((((barrierMollifier_spec n).1.continuous.integrable_of_hasCompactSupport (barrierMollifier_spec n).2.1).comp_sub_left q.1).mul_const Cv) hbound
            _ = Cv := by
              rw [integral_mul_const, integral_sub_left_eq_self, (barrierMollifier_spec n).2.2.2, one_mul]
        obtain ⟨B, hb⟩ := ((isCompact_Icc ).prod
          (isCompact_Icc )).exists_bound_of_continuousOn ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hf.continuous_fderiv (by norm_num))).continuousOn
        refine ⟨max B Cv, hCv.trans (le_max_right _ _), fun q => ?_⟩
        by_cases hq : q ∈ Icc (-(S + 1)) (S + 1) ×ˢ Icc (-1) 1
        · rw [he q]
          have hqb : |(fderiv ℝ f q) (0, 1)| ≤ B := by
            simpa using hb q hq
          exact hqb.trans (le_max_left _ _)
        grind
      have hfbv (q : Z) := hbv (q.1 - Y, q.2)
      have hwn (q : Z) : 0 ≤ w q := integral_nonneg
        (fun X => mul_nonneg ((barrierMollifier_spec n).2.2.1 _) (Real.rpow_nonneg (bellmanGauge_nonneg _) _))
      have hfbound (q : Z) :=
        (barrier_position_regularization_of_positive_degree ha0 ha1 h hbound (barrierMollifier n) (barrierMollifier_spec n)) A Y q
      have hfi : Integrable f (kernelXV E T z) := by
        convert (deterministic_barrier_endpoint_of_modulus alpha D
        ha0.le ha1.le hD Phi hPhi.continuous hconvmod A z T Y).1.add (integrable_const (Phi (z.1 - Y, z.2))) using 1
        funext q
        simp only [Pi.add_apply, f]
        simp
      exact barrier_green_cutoff_removal A E hE f (hPhi.comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)) alpha D Bv
        ha0.le ha1.le hD hBv hfm hfbv c hc w ((positionConvolution_measurable (barrierMollifier n) (barrierMollifier_spec n).1.continuous.measurable
        _ (bellmanGauge_continuous.measurable.pow_const _)).comp
          ((measurable_fst.sub measurable_const).prodMk measurable_snd)) hwn hfbound Y z T hT hfi
    -- Actual mollification preserves uniform integrability of signed endpoint differences.
    simpa [F, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using singular_fatou_of_real_bounds (physicalOccupationMeasure E z T) f F hm hp b _
      (by
          let E := fullSpaceEvolution A
          have hE := fullSpaceEvolution_spec A
          let : IsProbabilityMeasure (kernelXV E T z) := ⟨kernelXV_mass_one A E hE T z⟩
          obtain ⟨D, hD, hm⟩ := barrier_coordinate_modulus h ha0 ha1
          let Phi := fun n => positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
          have hc (n : ℕ) :=
            (barrier_position_regularization_joint h ha0 ha1 _ (barrierMollifier_spec n)).continuous
          have hmod (n : ℕ) := positionConvolution_modulus (barrierMollifier n) (barrierMollifier_spec n)
            (bellmanOriginExtension phi) (h.origin_extension_continuous ha0) alpha D hm
          let f := fun n => fun q : Z => Phi n (q.1 - Y, q.2) - Phi n (z.1 - Y, z.2)
          let g := fun q : Z => D * (|q.1 - z.1| ^ (alpha / 3) + |q.2 - z.2| ^ alpha)
          have hgi := ((terminal_position_fractional_moment A z T
            (a := alpha / 3) (by linarith) (by linarith)).1.add (terminal_velocity_fractional_moment A z T ha0.le (by linarith)).1).const_mul D
          have hfm (n : ℕ) : Measurable (f n) :=
            ((hc n).measurable.comp ((measurable_fst.sub_const Y).prodMk measurable_snd)).sub_const _
          have hfb (n : ℕ) (q : Z) : ‖f n q‖ ≤ g q := by
            simpa using hmod n (q.1 - Y, q.2) (z.1 - Y, z.2)
          have hlim : Tendsto (fun n => ∫ q, f n q ∂kernelXV E T z) atTop
              (𝓝 (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
                bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z)) := by
            apply tendsto_integral_of_dominated_convergence g (fun n => (hfm n).aestronglyMeasurable) hgi
              (fun n => Eventually.of_forall (hfb n))
            filter_upwards with q
            exact (barrier_position_mollifier_tendsto h ha0 (q.1 - Y, q.2)).sub
              (barrier_position_mollifier_tendsto h ha0 (z.1 - Y, z.2))
          apply hlim.congr'
          filter_upwards with n
          have hi : Integrable (fun q => Phi n (q.1 - Y, q.2)) (kernelXV E T z) := by
            convert (hgi.mono' (hfm n).aestronglyMeasurable (Eventually.of_forall (hfb n))).add (integrable_const (Phi n (z.1 - Y, z.2))) using 1
            funext q
            simp
            ring
          rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, measureReal_def,
            kernelXV_mass_one A E hE, ENNReal.toReal_one, one_mul]) hi
  apply (deterministic_barrier_green_fatou).trans
  apply ENNReal.ofReal_le_ofReal
  apply (integral_mono he.1 he.1.abs (fun q => le_abs_self _)).trans he.2

/-- Averaging over `(2t,3t]` uses its length `t` and the full occupation through `3t`. -/
theorem box_return_time_average (E : FullSpaceEvolution) (z : Z) (A0 r Y t C : ℝ)
    (ht : 0 < t) (hC : 0 ≤ C)
    (hcomp : ∀ s ∈ Ioc (2 * t) (3 * t),
      (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal ≤
        C * (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal) :
    t * (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal ≤
      C * ∫ s in Ioc 0 (3 * t),
        (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal := by
  have hi := box_action_integrableOn E z A0 r Y (3 * t)
  have hs : Ioc (2 * t) (3 * t) ⊆ Ioc 0 (3 * t) :=
    fun s hs => ⟨by grind, hs.2⟩
  have hmono := setIntegral_mono_on
    (integrableOn_const (by simp))
    ((hi.mono_set hs).const_mul C) measurableSet_Ioc hcomp
  have hvol : volume.real (Ioc (2 * t) (3 * t)) = t := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [setIntegral_const, hvol, smul_eq_mul, integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      (Filter.Eventually.of_forall hs)) hC)

/-- Concentration follows from occupation and the full bounded-Borel return-time conclusion.
The explicit conditional input quantifies over every coefficient field and every nonnegative
bounded Borel datum; it is not a box-specific comparison assumption. -/
theorem box_concentration_of_return_time
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam) - 2 < alpha)
    (ha1 : alpha < 1) (A0 : ℝ) (hA0 : 0 < A0)
    (hReturn : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      F, (∀ p, 0 ≤ F p) →
      ∀ (t s : NNReal) (z : Z), 0 < (t : ℝ) →
        2 * t ≤ (s : ℝ) → s ≤ 3 * (t : ℝ) →
        |z.2| ≤ Real.sqrt t →
        let E := fullSpaceEvolution A
        fullSpaceAction E F ⟨t, fun _ => z.1, fun _ => z.2⟩ ≤
          C * fullSpaceAction E F ⟨s, fun _ => z.1, fun _ => z.2⟩) :
    ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) z Y r t,
      0 < r → |z.2| ≤ 3 * r →
      (kernelXV (fullSpaceEvolution A) t z (box A0 r Y)).toReal ≤
        C * (1 + t / r ^ 2) ^ (-gamma alpha / 2) := by
  obtain ⟨CR, hCR, hreturn⟩ := hReturn
  -- The literal source box occupation estimate, with its constant before all dynamic data.
  obtain ⟨B, hB, hocc⟩ : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) z Y r (T : NNReal),
          0 < r → |z.2| ≤ 1 * Real.sqrt T →
          (∫ t in Ioc 0 (T : ℝ),
            (kernelXV (fullSpaceEvolution A) (Real.toNNReal t) z
              (box A0 r Y)).toReal) ≤ C * r ^ (gamma alpha) * T ^ (alpha / 2) := by
      have hg : 0 < gamma alpha := by dsimp only [gamma]; linarith
      obtain ⟨c, B, hc, hB, hb⟩ :=
        deterministic_barrier_occupation_uniform lam Lam hlam hLam alpha ha ha1 1
      let D := (A0 ^ 2 + A0 ^ 6) ^ (1 / 6 : ℝ)
      have hD : 0 < D := by positivity
      refine ⟨D ^ (gamma alpha) * B / c, by positivity, ?_⟩
      intro A z Y r T hr hz
      let E := fullSpaceEvolution A
      by_cases hT : (T : ℝ) = 0
      · simp [hT, Ioc_self, Measure.restrict_empty, integral_zero_measure]
        positivity
      let L := ∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
        ∂physicalOccupationMeasure E z T
      have hw : L ≤ ENNReal.ofReal (B * T ^ (alpha / 2) / c) := by
        have hh := mul_le_mul (le_refl ((ENNReal.ofReal c)⁻¹)) (hb A z T Y (lt_of_le_of_ne T.property (Ne.symm hT)) hz) bot_le bot_le
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
          ENNReal.ofReal_ne_top, one_mul] at hh
        exact hh.trans_eq (by
          rw [ENNReal.ofReal_div_of_pos hc]
          simp [div_eq_mul_inv]
          ring)
      have hbox := (box_measure_le_weight (physicalOccupationMeasure E z T) hA0 hr hg.le).trans
        (mul_le_mul le_rfl hw bot_le bot_le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hD.le hr.le) _)] at hbox
      have he : (D * r) ^ (gamma alpha) * (B * T ^ (alpha / 2) / c) =
          (D ^ (gamma alpha) * B / c) * r ^ (gamma alpha) * T ^ (alpha / 2) := by
        rw [Real.mul_rpow hD.le hr.le]
        ring
      rw [he, physicalOccupationMeasure_apply _ _ _ _ (box_measurable A0 r Y),
        ← box_occupation_ofReal_integral] at hbox
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbox
  have hg : 0 < gamma alpha := by dsimp only [gamma]; linarith
  let K := CR * B * 3 ^ (alpha / 2)
  have hK : 0 < K := by positivity
  let C := 10 ^ (gamma alpha / 2) + K * 2 ^ (gamma alpha / 2)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro A z Y r t hr hz
  let E := fullSpaceEvolution A
  let f := fun s => (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal
  let x := t / r ^ 2
  have hx : 0 ≤ x := div_nonneg t.property (sq_nonneg r)
  have hx1 : 0 < 1 + x := by linarith
  have hdecay : 0 ≤ (1 + x) ^ (-gamma alpha / 2) := Real.rpow_nonneg hx1.le _
  by_cases hlarge : 9 * r ^ 2 ≤ t
  · have ht : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) hlarge
    have hv : |z.2| ≤ Real.sqrt t := hz.trans
      (Real.le_sqrt_of_sq_le (by nlinarith))
    have hfcomp (s : ℝ) (hs : s ∈ Ioc (2 * (t : ℝ)) (3 * t)) :
        f t ≤ CR * f s := by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hh := hreturn A (boxIndicatorDatum A0 r Y) (fun p => by
        exact indicator_nonneg (fun _ _ => zero_le_one) _)
        t (Real.toNNReal s) z ht
        (by simpa only [Real.coe_toNNReal s hs0] using hs.1.le)
        (by simpa using hs.2) hv
      dsimp only at hh
      rw [← box_action_eq_fullSpaceAction A E
        (fullSpaceEvolution_spec A) z t A0 r Y,
        ← box_action_eq_fullSpaceAction A E
        (fullSpaceEvolution_spec A) z (Real.toNNReal s) A0 r Y] at hh
      simpa only [f, Real.toNNReal_coe] using hh
    have hav := box_return_time_average E z A0 r Y t CR ht hCR.le hfcomp
    have htime : 0 ≤ 3 * (t : ℝ) := by positivity
    have hoc := hocc A z Y r (Real.toNNReal (3 * t)) hr (by
      simpa only [Real.coe_toNNReal _ htime, one_mul] using
        hv.trans (Real.sqrt_le_sqrt (by linarith)))
    simp at hoc
    have hprod := hav.trans (mul_le_mul_of_nonneg_left hoc hCR.le)
    have hpow : (3 * (t : ℝ)) ^ (alpha / 2) =
        (3 : ℝ) ^ (alpha / 2) * (t : ℝ) ^ (alpha / 2) :=
      Real.mul_rpow (by norm_num) t.property
    rw [hpow] at hprod
    have hraw : f t ≤ K * (r ^ (gamma alpha) * t ^ (alpha / 2) / t) := by
      have hdiv : f t ≤
          (CR * (B * r ^ (gamma alpha) *
            ((3 : ℝ) ^ (alpha / 2) * (t : ℝ) ^ (alpha / 2)))) / (t : ℝ) :=
        (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hprod)
      convert hdiv using 1
      ring
    rw [box_decay_scaling hr ht] at hraw
    have hxlarge : 1 ≤ x := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    have hfinal := hraw.trans (mul_le_mul_of_nonneg_left
      (box_decay_large_comparison hxlarge hg.le) hK.le)
    have hKC : K * 2 ^ (gamma alpha / 2) ≤ C := by
      exact le_add_of_nonneg_left (by positivity)
    have hbound : K * (2 ^ (gamma alpha / 2) *
        (1 + x) ^ (-gamma alpha / 2)) ≤ C * (1 + x) ^ (-gamma alpha / 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKC hdecay
    simpa only [f, Real.toNNReal_coe] using hfinal.trans hbound
  · have hxsmall : 1 + x ≤ 10 := by
      have hh := (div_lt_iff₀ (by positivity)).mpr (lt_of_not_ge hlarge)
      linarith
    have hp := Real.rpow_le_rpow_of_nonpos hx1 hxsmall
      (by linarith : -gamma alpha / 2 ≤ 0)
    have hm := mul_le_mul_of_nonneg_left hp
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (gamma alpha / 2))
    have hone : (10 : ℝ) ^ (gamma alpha / 2) * 10 ^ (-gamma alpha / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      rw [show gamma alpha / 2 + -gamma alpha / 2 = 0 by ring, Real.rpow_zero]
    rw [hone] at hm
    have hmass : (kernelXV E t z (box A0 r Y)).toReal ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (subset_univ _)).trans (kernelXV_mass_le_one E t z))).trans_eq
          ENNReal.toReal_one
    have hsmallC : 10 ^ (gamma alpha / 2) ≤ C := by
      exact le_add_of_nonneg_right (by positivity)
    exact (hmass.trans hm).trans (mul_le_mul_of_nonneg_right hsmallC hdecay)

/-- A short slab beginning in bin `j` retains the bin's concentration decay. -/
theorem position_concentration_slab_le
    (f : ℝ → ℝ) (B g r b : ℝ) (j : ℕ) (hB : 0 ≤ B) (hg : 0 ≤ g) (hr : 0 < r)
    (hab : j * r ^ 2 ≤ b) (hlen : b - j * r ^ 2 ≤ r ^ 2)
    (hi : Integrable f (volume.restrict (Ioc (j * r ^ 2) b)))
    (hf : ∀ t , 0 ≤ t → f t ≤ B * (1 + t / r ^ 2) ^ (-g / 2)) :
    f b + r ^ (-2 : ℤ) * (∫ t in Ioc (j * r ^ 2) b, f t) ≤
      2 * B * (1 + j) ^ (-g / 2) := by
  have hr2 := sq_pos_of_pos hr
  let D := B * (1 + j) ^ (-g / 2)
  have hD : 0 ≤ D := mul_nonneg hB (Real.rpow_nonneg (by positivity) _)
  have hbound (t : ℝ) (ht : j * r ^ 2 ≤ t) : f t ≤ D := by
    apply (hf t ((mul_nonneg (Nat.cast_nonneg j) hr2.le).trans ht)).trans
    apply mul_le_mul_of_nonneg_left _ hB
    have hratio := (le_div_iff₀ hr2).mpr ht
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith) (by linarith)
  have hb := hbound b hab
  have hiBound : (∫ t in Ioc (j * r ^ 2) b, f t) ≤
      D * (b - j * r ^ 2) := by
    simpa [Measure.real,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      mul_comm] using integral_mono_ae hi (integrable_const D)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hbound t ht.1.le)
  have hlenBound := mul_le_mul_of_nonneg_left hlen hD
  have hz : 0 ≤ r ^ (-2 : ℤ) := zpow_nonneg hr.le _
  have hnum := mul_le_mul_of_nonneg_left (hiBound.trans hlenBound) hz
  have he : r ^ (-2 : ℤ) * (D * r ^ 2) = D := by
    field_simp
  linarith

/-- The position-visits statement, given the smooth autonomous estimates and a start time. -/
theorem positionVisitsStatement_holds_of_start_time (hTime : ∀
      lam Lam (_hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ Ct , 0 < Ct ∧ ∀ (A : SmoothAutonomous lam Lam) c
      J T P,
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j ,
        enlargedTimeVisitMass (visitsFromZero A c J T P) c P.time j ≤
          Ct * (1 + j) ^ (-1 / 2 : ℝ)) (hStart : ∀
      lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ A0 Cs , 0 < A0 ∧ 0 < Cs ∧
      ∀ (A : SmoothAutonomous lam Lam) c J T P,
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ a b k,
      0 ≤ a → a < b → b - a ≤ c.r ^ 2 → b ≤ T →
      enlargedPositionSlabMass (visitsFromZero A c J T P)
        c P.time 0 a b k ≤ Cs *
          ((kernelXV (fullSpaceEvolution A) (Real.toNNReal b)
            (P.position 0, P.velocity 0)
              (box A0 c.r ((k + 1 / 2) * c.r ^ 3))).toReal +
           c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
             (kernelXV (fullSpaceEvolution A) (Real.toNNReal t)
               (P.position 0, P.velocity 0)
                 (box A0 c.r ((k + 1 / 2) * c.r ^ 3))).toReal)):
    PositionVisitsStatement := by
  intro lam Lam hlam hLam alpha ha
  have ht := hTime lam Lam hlam hLam
  have hstart := hStart lam Lam hlam hLam
  -- Source position concentration, including the initial atom and the truncated final bin.
  obtain ⟨Cp, hCp, hcell⟩ : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c
        J T P,
        |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
        P.velocity 0 ∈ closure c.entrance → ∀ j k,
          enlargedPositionVisitMass (visitsFromZero A c J T P)
            c P.time 0 j k ≤ C * (1 + j) ^ (-(2 - alpha) / 2) := by
    obtain ⟨Ct, hCt, htime⟩ := ht
    obtain ⟨A0, Cs, hA0, hCs, hstart⟩ := hstart
    obtain ⟨B, hB, hbox⟩ := box_concentration_of_return_time lam Lam hlam hLam
      alpha ha.1 ha.2 A0 hA0 (return_time_ambient_of_scalar hlam hLam
        (return_time lam Lam hlam hLam))
    refine ⟨Ct + 2 * Cs * B, by positivity, ?_⟩
    intro A c J T P hbar hJ hT hvel j k
    let nu := visitsFromZero A c J T P
    have :=
      visitsFromZero_isFiniteMeasure A c J T P hbar hJ hT hvel
    have hs :=
      (enlargedVisitStarts_ae_support A c J P.time (P.time + T)
        P le_rfl (by linarith)).mono fun _ hp => hp.2.1
    have hdecay : 0 ≤ (1 + (j : ℝ)) ^ (-(2 - alpha) / 2) :=
      Real.rpow_nonneg (by positivity) _
    by_cases hj : j = 0
    · subst j
      have hm := (enlargedPositionVisitMass_le_timeVisitMass nu c P.time 0 0 k).trans
        (htime A c J T P hbar hJ hT hvel 0)
      simp at hm ⊢
      exact hm.trans (le_add_of_nonneg_right (by positivity))
    · by_cases hlate : T ≤ j * c.r ^ 2
      · rw [enlargedPositionVisitMass_eq_zero_of_horizon nu c P.time 0 T j k hs hlate]
        exact mul_nonneg (by positivity) hdecay
      · let a := j * c.r ^ 2
        let b := min ((j + 1) * c.r ^ 2) T
        have hr2 := sq_pos_of_pos c.positive
        have ha0 := mul_nonneg (Nat.cast_nonneg j) hr2.le
        have hab : a < b := lt_min (by nlinarith) (lt_of_not_ge hlate)
        have hlen : b - a ≤ c.r ^ 2 := by
          have h := min_le_left ((j + 1) * c.r ^ 2) T
          nlinarith
        let E := fullSpaceEvolution A
        let Y := (k + 1 / 2) * c.r ^ 3
        let f := fun t => (kernelXV E (Real.toNNReal t)
          (P.position 0, P.velocity 0) (box A0 c.r Y)).toReal
        have hz : |P.velocity 0| ≤ 3 * c.r := by
          have h := (c.active_abs_bounds (enlarged_closedEntrance_subset_active c hvel)).2
          rw [hbar] at h
          linarith
        have hf (t : ℝ) (ht : 0 ≤ t) : f t ≤ B * (1 + t / c.r ^ 2) ^ (-gamma alpha / 2) := by
          simpa only [Real.coe_toNNReal t ht] using
            hbox A (P.position 0, P.velocity 0) Y c.r (Real.toNNReal t) c.positive hz
        have hslab := position_concentration_slab_le f B (gamma alpha) c.r b j hB.le
          (by dsimp only [gamma]; linarith [ha.2]) c.positive hab.le hlen
          (position_box_probability_integrable E (P.position 0, P.velocity 0) A0 c.r Y a b) hf
        have hsource := hstart A c J T P hbar hJ hT hvel a b k ha0 hab hlen (min_le_right _ _)
        rw [enlargedPositionVisitMass_eq_truncated_slab nu c P.time 0 T j k hj hs]
        have h := hsource.trans (mul_le_mul_of_nonneg_left hslab hCs.le)
        apply h.trans
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hdecay
        nlinarith
  obtain ⟨Ct, hCt, htime⟩ := ht
  have hg := enlargedAdmissibleAlpha_gamma_range hlam hLam alpha ha
  constructor
  · refine ⟨Ct + Cp, add_pos hCt hCp, ?_⟩
    intro A c J T P hbar hJ hT hvel j
    constructor
    · apply (htime A c J T P hbar hJ hT hvel j).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp.le)
        (Real.rpow_nonneg (by positivity) _)
    · intro k
      apply (hcell A c J T P hbar hJ hT hvel j k).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCt.le)
        (Real.rpow_nonneg (by positivity) _)
  · intro q hq
    let g := 2 - alpha
    let F := (1 + 1 / (1 - (1 + g * (q - 1)) / 2)) *
      3 ^ (1 - (1 + g * (q - 1)) / 2)
    have hprod : g * (q - 1) < 1 := by
      have hh := mul_lt_mul_of_pos_right hg.2 (by linarith [hq.1] : 0 < q - 1)
      change (2 - alpha) * (q - 1) < 1
      linarith [hq.2]
    have hb : 0 < 1 - (1 + g * (q - 1)) / 2 := by linarith
    refine ⟨Cp ^ (q - 1) * Ct * F, by positivity, ?_⟩
    intro A c J R T P hR hT hTR hbar hJ hvel
    have :=
      visitsFromZero_isFiniteMeasure A c J T P hbar hJ hT hvel
    apply enlargedPositionVisitMass_power_sum_horizon_le
      (visitsFromZero A c J T P) c P.time 0 R T hR hT hTR
    · exact (enlargedVisitStarts_ae_support A c J P.time (P.time + T)
        P le_rfl (by linarith)).mono fun _ hp => hp.2.1
    · exact hCt.le
    · exact hCp.le
    · exact hg
    · exact hq
    · exact htime A c J T P hbar hJ hT hvel
    · exact hcell A c J T P hbar hJ hT hvel

/-- Every actual terminal family has mass at most one, including zero-duration poles. -/
theorem enlarged_terminal_family_mass_le_one {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) (p : Point):
    enlargedActiveTerminalFamily A c J b p univ ≤ 1 := by
  unfold enlargedActiveTerminalFamily
  split
  · simp
  · apply (Measure.restrict_le_self univ).trans
    change (if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
      finiteUnionExit A (visitActiveUnion c J) b
        (enlargedVisitPole _ _ ⟨p, hp⟩) else 0) univ ≤ 1
    split
    · simp
    · exact zero_le

/-- Every actual terminal fiber is finite. -/
instance enlarged_terminal_family_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) (p : Point):
    IsFiniteMeasure (enlargedActiveTerminalFamily A c J b p) :=
  ⟨(enlarged_terminal_family_mass_le_one A c J b p).trans_lt
    ENNReal.one_lt_top⟩

/-- The actual terminal family is measurable even on its zero-duration face. -/
theorem enlarged_terminal_family_measurable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ):
    Measurable (enlargedActiveTerminalFamily A c J b) := by
  let E := enlargedVisitExitKernel A (visitActiveUnion c J) b
  have hS : MeasurableSet {q : Point | q.time = b} :=
    (isClosed_eq continuous_time continuous_const).measurableSet
  have hm : Measurable (fun p => (E p).restrict {q | q.time = b}) :=
    Measure.measurable_of_measurable_coe _ fun B hB => by
      simp_rw [Measure.restrict_apply hB]
      exact E.measurable_coe (hB.inter hS)
  exact Measure.measurable_dirac.ite
    (hS.inter ((visitActiveUnion c J).isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)) hm

/-- Kernel packaging of the already defined actual terminal family. -/
def enlargedTerminalFamilyKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ): Kernel Point Point :=
  ⟨enlargedActiveTerminalFamily A c J b,
    enlarged_terminal_family_measurable A c J b⟩

/-- The actual terminal kernel is uniformly finite with bound one. -/
instance enlargedTerminalFamilyKernel_isFiniteKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ):
    IsFiniteKernel (enlargedTerminalFamilyKernel A c J b) :=
  ⟨1, ENNReal.one_lt_top,
    enlarged_terminal_family_mass_le_one A c J b⟩

end KineticAleksandrovChallenge
