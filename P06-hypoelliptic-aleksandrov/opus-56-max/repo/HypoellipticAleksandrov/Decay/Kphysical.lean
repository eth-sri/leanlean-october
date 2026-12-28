module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Connected.Basic
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ProbabilityTheory ENNReal MatrixOrder Topology NNReal Classical CompactlySupported BigOperators

namespace KineticAleksandrovChallenge

/-- Time derivative of the barrier. -/
theorem hasDerivAt_intervalHeat_time {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (x : ℝ) :
    HasDerivAt (fun t => intervalHeat lam t x)
      (-(2 * x * lam * (2 / Real.sqrt Real.pi) *
        Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2)) /
        (2 * Real.sqrt (lam * θ)) ^ 3) θ := by
  have h := (hasDerivAt_intervalErf (x / (2 * Real.sqrt (lam * θ)))).comp θ
    ((hasDerivAt_const θ x).div ((((hasDerivAt_id θ).const_mul lam).sqrt (mul_pos hlam hθ).ne').const_mul 2) (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (mul_pos hlam hθ)).ne'))
  dsimp at h
  convert h using 1
  · rfl
  · field_simp
    ring

/-- The source supersolution inequality for any coefficient at least `lam`. -/
theorem intervalHeat_supersolution {lam θ x A : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hx : 0 ≤ x) (hA : lam ≤ A) :
    0 ≤ deriv (fun t => intervalHeat lam t x) θ -
        A * deriv (deriv (intervalHeat lam θ)) x := by
  -- The barrier solves the half-line heat equation with diffusivity `lam`.
  have intervalHeat_heatEquation : deriv (fun t => intervalHeat lam t x) θ =
        lam * deriv (deriv (intervalHeat lam θ)) x := by
    rw [(hasDerivAt_intervalHeat_time hlam hθ x).deriv,
      deriv2_intervalHeat_space]
    ring
  have heq := intervalHeat_heatEquation
  -- Concavity on the nonnegative half-line.
  have intervalHeat_secondDerivative_nonpos : deriv (deriv (intervalHeat lam θ)) x ≤ 0 := by
    rw [deriv2_intervalHeat_space]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact neg_nonpos.2 (by positivity)
    · positivity
  have hneg := intervalHeat_secondDerivative_nonpos
  refine ?_
  nlinarith

/-- The one-dimensional native Hessian is the iterated scalar derivative. -/
theorem scalarSpatialHessian_one (u : TimeVelocity 1 → ℝ) (p : TimeVelocity 1) :
    scalarSpatialHessian u p 0 0 =
      deriv (deriv (fun v => u (p.1, fun _ => v))) (p.2 0) := by
  let g :=
    fun v => scalarSpatialGradient u (p.1, v)
  have hg : (fun t => g (fun _ => t) 0) =
      deriv (fun v => u (p.1, fun _ => v)) := by
    funext t
    exact (scalar_deriv_eq_native (fun v => u (p.1, v)) (fun _ => t)).symm
  have he := scalar_deriv_eq_native (fun v => g v 0) p.2
  rw [hg] at he
  have hi : (fderiv ℝ (fun v => g v 0) p.2) (basisVec 0) =
      (fderiv ℝ g p.2 (basisVec 0)) 0 := by
    let E := scalarToVecOneContinuousLinearEquiv.symm
    change (fderiv ℝ (E ∘ g) p.2) (basisVec 0) = _
    rw [E.comp_fderiv]
    rfl
  exact hi.symm.trans he.symm

/-- Affine pullback of the scalar heat barrier has its expected first derivative. -/
theorem deriv_intervalHeat_affine (lam θ s e : ℝ) :
    deriv (fun y => intervalHeat lam θ (s * (y - e))) =
      fun y => s * deriv (intervalHeat lam θ) (s * (y - e)) := by
  funext y
  have h := (hasDerivAt_intervalHeat_space lam θ (s * (y - e))).comp y
    (((hasDerivAt_id y).sub_const e).const_mul s)
  dsimp only [Function.comp_def, id_eq] at h
  rw [h.deriv, (hasDerivAt_intervalHeat_space lam θ (s * (y - e))).deriv]
  ring

/-- Affine pullback of the scalar heat barrier has its expected second derivative. -/
theorem deriv2_intervalHeat_affine {lam θ : ℝ} (s e y : ℝ):
    deriv (deriv (fun z => intervalHeat lam θ (s * (z - e)))) y =
      s ^ 2 * deriv (deriv (intervalHeat lam θ)) (s * (y - e)) := by
  have hd : DifferentiableAt ℝ (deriv (intervalHeat lam θ)) (s * (y - e)) := by
    rw [deriv_intervalHeat_space]
    fun_prop
  have h := (hd.hasDerivAt.comp y (((hasDerivAt_id y).sub_const e).const_mul s)).const_mul s
  dsimp at h
  rw [deriv_intervalHeat_affine, h.deriv]
  ring

/-- The endpoint barrier is a backward supersolution under the source ellipticity bound. -/
theorem endpointHeat_operator_nonpos {lam τ ε s e : ℝ} (hlam : 0 < lam)
    (hs : s ^ 2 = 1) (B : CoefficientField 1) (p : TimeVelocity 1)
    (hp : 0 < τ - p.1 + ε) (hx : 0 ≤ s * (p.2 0 - e))
    (hB : lam ≤ B p.1 p.2 0 0) :
    scalarParabolicOperator B 0 (endpointHeat lam τ ε s e) p ≤ 0 := by
  -- The time derivative reverses the forward half-line time.
  have scalarTimeDerivative_endpointHeat : scalarTimeDerivative (endpointHeat lam τ ε s e) p =
        -deriv (fun θ => intervalHeat lam θ (s * (p.2 0 - e))) (τ - p.1 + ε) := by
    have h := (hasDerivAt_intervalHeat_time hlam hp (s * (p.2 0 - e))).comp p.1
      (((hasDerivAt_const p.1 τ).sub (hasDerivAt_id p.1)).add_const ε)
    dsimp only [Function.comp_def, id_eq, Pi.sub_apply] at h
    change deriv (fun r => intervalHeat lam (τ - r + ε) (s * (p.2 0 - e))) p.1 = _
    rw [h.deriv, (hasDerivAt_intervalHeat_time hlam hp (s * (p.2 0 - e))).deriv]
    ring
  rw [scalarParabolicOperator_apply, scalarTimeDerivative_endpointHeat]
  simp [matrixContraction, vecDot]
  -- The native Hessian is the scalar heat Hessian when the orientation has square one.
  have scalarSpatialHessian_endpointHeat : scalarSpatialHessian (endpointHeat lam τ ε s e) p 0 0 =
        deriv (deriv (intervalHeat lam (τ - p.1 + ε))) (s * (p.2 0 - e)) := by
    rw [scalarSpatialHessian_one]
    change deriv (deriv (fun v => intervalHeat lam (τ - p.1 + ε) (s * (v - e))))
      (p.2 0) = _
    rw [deriv2_intervalHeat_affine, hs, one_mul]
  rw [scalarSpatialHessian_endpointHeat]
  have h := (intervalHeat_supersolution hlam hp hx hB)
  linarith

/-- Gaussian normalization gives the error-function limit at positive infinity. -/
theorem tendsto_intervalErf_atTop :
    Filter.Tendsto intervalErf Filter.atTop (nhds 1) := by
  have hi : Integrable (fun t => Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
    Filter.tendsto_id).const_mul (2 / Real.sqrt Real.pi)
  have hfull : (∫ t in Ioi 0, Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hfull] at ht
  have hnorm : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp
  aesop

/-- Smooth compact tests bounded by one determine an upper bound for supported mass. -/
theorem mass_le_of_interval_smooth_tests {U : Set (Vec 1)} (hU : IsOpen U)
    (μ : Measure (Vec 1)) [IsFiniteMeasure μ] (hμ : μ.restrict U = μ)
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ φ , ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∀ w, 0 ≤ φ w ∧ φ w ≤ 1) → ∫ w, φ w ∂μ ≤ C) :
    μ.real univ ≤ C := by
  have hbound : μ U ≤ ENNReal.ofReal C := by
    rw [hU.measure_eq_iSup_isCompact μ]
    refine iSup_le fun A => iSup_le fun hAU => iSup_le fun hA => ?_
    obtain ⟨φ, hφ, hφc, hφU, hφr, hφA⟩ := exists_smooth_cutoff hA hU hAU
    have hle : μ.real A ≤ ∫ w, φ w ∂μ := by
      rw [← integral_indicator_one hA.measurableSet]
      apply integral_mono ((integrable_const 1).indicator hA.measurableSet) (hφ.continuous.integrable_of_hasCompactSupport hφc )
      intro w
      by_cases hw : w ∈ A
      · simp_all
      simp_all
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (htest φ hφ hφc hφU hφr))
  have he : μ univ = μ U := by
    conv_lhs => rw [← hμ]
    simp
  rw [Measure.real, he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- The endpoint test bound gives the total positive parabolic mass bound. -/
theorem interval_endpoint_mass_bound {a c lam Lam σ τ s e : ℝ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam) (hs : s ^ 2 = 1)
    (B : CoefficientField 1) (hB : IsSectionTwoCoefficient lam Lam B)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hpar : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (hdpos : ∀ w ∈ oneDimensionalAxisBox a c, 0 < s * (w 0 - e))
    (hdnonneg : ∀ w ∈ closure (oneDimensionalAxisBox a c), 0 ≤ s * (w 0 - e))
    (v : Vec 1) (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    (P K hJ (scalarQuery σ τ hστ.le v hv)).real univ ≤
      intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
  have hvJ : v ∈ oneDimensionalAxisBox a c := by
    simpa using hv
  apply mass_le_of_interval_smooth_tests
    (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac))
    (P K hJ (scalarQuery σ τ hστ.le v hv))
  · apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact P_compl_eq_zero_stationary K hJ _
  · exact intervalErf_nonneg (div_nonneg (hdpos v hvJ).le (by positivity))
  · intro φ hφs hφc hφJ hφ
    -- Smooth tests on the interval satisfy the endpoint killing estimate.
    -- The endpoint geometry premises are discharged for both endpoints in `Killing`.
    let μ := P K hJ (scalarQuery σ τ hστ.le v hv)
    obtain ⟨Q, _hfirst, _hid, _hpos, _hsub, _hcomp, hrepr,
      _hmeas, _hend, _hkc, hsolve⟩ := hpar (fun _ _ _ _ => rfl)
    have hscaled : ∀ κ , 0 ≤ κ → κ < 1 →
        κ * (∫ w, φ w ∂μ) ≤ intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
      intro κ hκ0 hκ1
      let F : BoundedBorel (Vec 1) :=
        ⟨fun w => κ * φ w, measurable_const.mul hφs.continuous.measurable,
          ⟨1, zero_le_one, fun w => by
            rw [abs_of_nonneg (mul_nonneg hκ0 (hφ w).1)]
            exact (mul_le_of_le_one_right hκ0 (hφ w).2).trans hκ1.le⟩⟩
      have hFJ : tsupport (fun w => κ * φ w) ⊆ oneDimensionalAxisBox a c :=
        tsupport_mul_subset_right.trans hφJ
      obtain ⟨V, hV, heval, _hunique⟩ := hsolve τ F
        ⟨contDiff_const.mul hφs, hφc.mul_left, by
          simpa using hFJ⟩
      -- Positive endpoint distance on compact test support provides eventual terminal domination.
      have endpointHeat_terminal_domination : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
            ∀ v ∈ tsupport φ, κ * φ v ≤ intervalHeat lam ε (s * (v 0 - e)) := by
        by_cases hempty : (tsupport φ).Nonempty
        · have hc : Continuous (fun v : Vec 1 => s * (v 0 - e)) := by fun_prop
          obtain ⟨v₀, hv₀, hmin⟩ := hφc.exists_isMinOn hempty hc.continuousOn
          -- Positive distance has terminal heat-barrier limit one as time decreases to zero.
          have tendsto_intervalHeat_time_zero : Tendsto (fun θ => intervalHeat lam θ (s * (v₀ 0 - e))) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
            have hs : Tendsto (fun θ => 2 * Real.sqrt (lam * θ))
                (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
              have ht : Tendsto (fun θ : ℝ => θ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
                tendsto_id.mono_left nhdsWithin_le_nhds
              have hm : Tendsto (fun θ => lam * θ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
                simpa using (tendsto_const_nhds.mul ht)
              simpa using
                (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hm))
            have hsg : Tendsto (fun θ => 2 * Real.sqrt (lam * θ))
                (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
              refine tendsto_nhdsWithin_iff.mpr ⟨hs, ?_⟩
              filter_upwards [self_mem_nhdsWithin] with θ hθ
              simp_all
            have he := tendsto_intervalErf_atTop.comp (hsg.inv_tendsto_nhdsGT_zero.const_mul_atTop ((fun w hw => hdpos w (hφJ hw)) v₀ hv₀))
            assumption
          filter_upwards [((tendsto_intervalHeat_time_zero).eventually (eventually_gt_nhds hκ1)), self_mem_nhdsWithin] with ε hε hεpos v hv
          calc κ * φ v ≤ κ := mul_le_of_le_one_right hκ0 (hφ v).2
            _ ≤ _ := hε.le
            _ ≤ _ :=
              intervalHeat_mono_distance hlam hεpos (hmin hv)
        · exact Eventually.of_forall fun _ v hv => (hempty ⟨v, hv⟩).elim
      have hdom := endpointHeat_terminal_domination
      have hεbound : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
          V (σ, v) ≤ intervalHeat lam (τ - σ + ε) (s * (v 0 - e)) := by
        filter_upwards [hdom, self_mem_nhdsWithin] with ε hdomε hε
        have hε0 : 0 < ε := hε
        apply interval_terminal_comparison hac hστ hlam B hB F V
          (endpointHeat lam τ ε s e) hV
        · intro p hp
          exact (contDiffAt_endpointHeat hlam p (by linarith only [hp.1.2, hε0])).continuousAt
            |>.continuousWithinAt
        · intro p hp
          exact (contDiffAt_endpointHeat hlam p (by linarith only [hp.1.2, hε0])).of_le (by simp)
        · intro p hp
          -- The scalar diagonal inherits the source lower ellipticity bound.
          exact endpointHeat_operator_nonpos hlam hs B p (by linarith only [hp.1.2, hε0])
            (hdpos _ hp.2).le (by simpa using (hB.2.2.2.2.1 (p.1) (p.2)).diag_nonneg)
        · intro w hw
          change κ * φ w ≤ intervalHeat lam (τ - τ + ε) (s * (w 0 - e))
          rw [sub_self, zero_add]
          by_cases hwφ : w ∈ tsupport φ
          · exact hdomε w hwφ
          · rw [image_eq_zero_of_notMem_tsupport hwφ, mul_zero]
            exact intervalErf_nonneg (div_nonneg (hdnonneg w hw) (by positivity))
        · intro p hp
          exact intervalErf_nonneg (div_nonneg (hdnonneg _ (frontier_subset_closure hp.2))
            (by positivity))
        · simpa using subset_closure
            (by simpa using hv)
      have hlimit : Tendsto (fun ε => intervalHeat lam (τ - σ + ε) (s * (v 0 - e)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 (intervalHeat lam (τ - σ) (s * (v 0 - e)))) := by
        have hc := (contDiffAt_intervalHeat hlam (τ - σ, s * (v 0 - e))
          (sub_pos.mpr hστ)).continuousAt
        have ht0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have ht1 : Tendsto (fun ε => τ - σ + ε) (nhdsWithin 0 (Ioi 0))
            (𝓝 (τ - σ)) := by simpa using ht0.const_add (τ - σ)
        have ht := ht1.prodMk_nhds (tendsto_const_nhds (x := s * (v 0 - e)))
        exact hc.tendsto.comp
          (f := fun ε : ℝ => (τ - σ + ε, s * (v 0 - e))) ht
      have hbound := ge_of_tendsto hlimit hεbound
      have he := heval σ hστ.le ⟨v, hv⟩
      rw [hrepr] at he
      have hi : (∫ w, φ w ∂μ) =
          ∫ w , φ w.1
            ∂parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩ := integral_map measurable_subtype_coe.aemeasurable
          hφs.continuous.measurable.aestronglyMeasurable
      rw [hi, ← integral_const_mul]
      exact he ▸ hbound
    have ht : Tendsto (fun κ => κ * (∫ w, φ w ∂μ)) (nhdsWithin 1 (Iio 1))
        (𝓝 (∫ w, φ w ∂μ)) := by
      have hκ : Tendsto (fun κ : ℝ => κ) (nhdsWithin 1 (Iio 1)) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hκ.mul_const (∫ w, φ w ∂μ)
    apply le_of_tendsto ht
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with κ hκ0 hκ1
    exact hscaled κ hκ0.le hκ1

/-- The positive marginal is bounded by the half-line barrier at the nearer endpoint. -/
theorem interval_killing
    {lam Lam m Lb a c : ℝ} (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hsetting : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hr : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K)
    (σ τ : ℝ) (hστ : σ < τ) (v : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    (P K hJ (scalarQuery σ τ hστ.le v hv)).real univ ≤
      intervalErf (min (v 0 - a) (c - v 0) / (2 * Real.sqrt (lam * (τ - σ)))) := by
  have hp := (interval_evolution_clauses hac B b hsetting hJ S K hr).2.1
  have hleft := interval_endpoint_mass_bound hac hστ hsetting.1.1
    (s := 1) (by norm_num) B hsetting.1 hJ K hp
    (fun w hw => by
      have h := mem_oneDimensionalAxisBox_iff.mp hw
      simpa [vecOneCoordinate] using sub_pos.mpr h.1)
    (fun w hw => by
      simpa using sub_nonneg.mpr (interval_coordinate_closure hw).1) v hv
  rcases le_total (v 0 - a) (c - v 0) with hl | hr
  · rw [min_eq_left hl]
    simpa [intervalHeat] using hleft
  · rw [min_eq_right hr]
    convert (interval_endpoint_mass_bound hac hστ hsetting.1.1
    (s := -1) (by norm_num) B hsetting.1 hJ K hp
    (fun w hw => by
      change 0 < -1 * (w 0 - c)
      have hc : w 0 < c := (mem_oneDimensionalAxisBox_iff.mp hw).2
      linarith)
    (fun w hw => by
      have h := (interval_coordinate_closure hw).2
      linarith) v hv) using 1
    congr 2
    ring

/-- Fourier total variation is bounded by scalar marginal mass on the same kernel. -/
theorem interval_fourier_tv_le_mass {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (B : CoefficientField 1)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z ξ : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ)
    (ν : ComplexMeasure (Vec 1))
    (hν : IsFourierProjection K (movingQuery σ τ hστ v z hv) ξ ν) :
    TV ν ≤ (P K hJ (scalarQuery σ τ hστ v hv)).real univ := by
  have h := (Measure.le_iff.mp (fourierProjection_variation_le K _ ξ ν hν))
    univ MeasurableSet.univ
  have hm : K.firstMarginal (movingQuery σ τ hστ v z hv) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
    rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  rw [hm, ← interval_parabolic_mass_eq_master hJ K B hp σ τ hστ v z hv] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- Every finite nonnegative argument leaves a strictly positive Gaussian tail. -/
theorem intervalErf_lt_one {x : ℝ} (hx : 0 ≤ x) : intervalErf x < 1 := by
  have hi : Integrable (fun t => Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have : NeZero (volume.restrict (Ioi x) : Measure ℝ) := ⟨by
    simp⟩
  have htail : 0 < ∫ t in Ioi x, Real.exp (-t ^ 2) :=
    integral_exp_pos hi.integrableOn
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
    (hi.integrableOn ) hx
  have hfull : (∫ t in Ioi 0, Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hfull] at hsplit
  have hlt : (∫ t in 0..x, Real.exp (-t ^ 2)) < Real.sqrt Real.pi / 2 := by
    linarith
  have hk : 0 < 2 / Real.sqrt Real.pi := div_pos (by norm_num)
    (Real.sqrt_pos.2 Real.pi_pos)
  have hbound := mul_lt_mul_of_pos_left hlt hk
  have hnorm : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp
  simpa [intervalErf, hnorm] using hbound

/-- The scalar mass has the source killing decay with the exact squared-length rate. -/
theorem interval_mass_decay
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlength : 0 < length) :
    ∃ C k , 0 < C ∧ 0 < k ∧
      ∀ a c (_hac : a < c) (B : CoefficientField 1) b,
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c),
      (P K hJ (scalarQuery σ τ hστ v.1
        (by simpa only [movingDomain_stationary] using v.2))).real univ ≤
        C * Real.exp (-k * (τ - σ)) := by
  let q := intervalErf (1 / (4 * Real.sqrt lam))
  -- The killing-block contraction factor belongs to `(0,1)`.
  obtain ⟨hq, hq1⟩ : 0 < intervalErf (1 / (4 * Real.sqrt lam)) ∧
        intervalErf (1 / (4 * Real.sqrt lam)) < 1 := by
    have hx : 0 < 1 / (4 * Real.sqrt lam) := by positivity
    refine ⟨?_, intervalErf_lt_one hx.le⟩
    rw [← intervalErf_zero]
    exact strictMono_intervalErf hx
  have hT := sq_pos_of_pos hlength
  refine ⟨q⁻¹, -Real.log q / length ^ 2, inv_pos.mpr hq,
    div_pos (neg_pos.mpr (Real.log_neg hq hq1)) hT, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ v
  obtain ⟨_hm, hp, hc⟩ := interval_evolution_clauses hac B b hs hJ S K hr
  rw [← interval_zero_tv_eq_mass hJ K B hp σ τ hστ v]
  apply interval_exponential_of_blocks K hJ hr.2.2.2 hc hT hq hq1.le 0
  intro s w
  -- Every Fourier mode contracts over one squared-length killing block.
  have h := by
    have hlen := sub_pos.mpr hac
    have hT := sq_pos_of_pos hlen
    have hv : w.1 ∈ movingDomain (oneDimensionalAxisBox a c) stationary s := by
      simp
    have hkill := interval_killing hac B b hs hJ S K hr s (s + (c - a) ^ 2)
      (lt_add_of_pos_right s hT) w.1 hv
    have he : s + (c - a) ^ 2 - s = (c - a) ^ 2 := by ring
    rw [he] at hkill
    have hd : min (w.1 0 - a) (c - w.1 0) ≤ (c - a) / 2 := by
      grind
    have hm := intervalHeat_mono_distance hs.1.1 hT hd
    -- Over a squared-length block the largest endpoint barrier is length independent.
    have intervalHeat_squared_length : intervalHeat lam ((c - a) ^ 2) ((c - a) / 2) = intervalErf (1 / (4 * Real.sqrt lam)) := by
      unfold intervalHeat
      rw [Real.sqrt_mul hs.1.1.le, Real.sqrt_sq_eq_abs]
      grind
    rw [intervalHeat_squared_length] at hm
    exact (interval_fourier_tv_le_mass hJ K B (interval_evolution_clauses hac B b hs hJ S K hr).2.1 s (s + (c - a) ^ 2) (le_add_of_nonneg_right (sq_nonneg (c - a)))
      w.1 0 0 hv _ (intervalFourierKernel_spec K _ _ (le_add_of_nonneg_right (sq_nonneg (c - a))) 0 w)).trans (hkill.trans hm)
  simpa only [hlen] using h

/-- Elapsed-time integrals are ordinary integrals over `(0, ∞)`. -/
lemma lintegral_elapsed_top (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ : ElapsedTime ⊤, F τ.1 ∂elapsedVolume ⊤ = ∫⁻ t in Ioi (0 : ℝ), F t := by
  have h := lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime ⊤) F
  have hs : {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ⊤} = Ioi 0 := by
    ext t; simp
  refine Eq.trans h ?_
  rw [hs]

/-- Infinite-horizon interval Green mass is uniformly finite. -/
theorem interval_green_finite_mass
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlength : 0 < length) :
    ∃ C , ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ σ
      μ
      [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)),
      IsGreenMeasure K σ ⊤ μ Γ → Γ univ ≤ ENNReal.ofReal C * μ univ ∧ Γ univ < ⊤ := by
  obtain ⟨C, k, hC, hk, hmass⟩ :=
    interval_mass_decay lam Lam m Lb length hlam hlength
  refine ⟨C * k⁻¹, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ μ _ Γ hΓ
  have hp := (interval_evolution_clauses hac B b hs hJ S K hr).2.1
  have hpoint : ∀ p
      (t : ElapsedTime ⊤), K.master (elapsedQuery σ p t) univ ≤
      ENNReal.ofReal (C * Real.exp (-k * t.1)) := by
    intro p t
    have hv : p.1.1 ∈ oneDimensionalAxisBox a c := by
      simpa using p.2.1
    have hm := hmass a c hac B b hs hJ S K hr hlen σ (σ + t.1)
      (le_add_of_nonneg_right t.2.1.le) ⟨p.1.1, hv⟩
    have he := interval_parabolic_mass_eq_master hJ K B hp σ (σ + t.1)
      (le_add_of_nonneg_right t.2.1.le) p.1.1 p.1.2 p.2.1
    unfold Measure.real at hm
    rw [he] at hm
    have hf : K.master (elapsedQuery σ p t) univ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (K.mass_le_one _)
    rw [← ENNReal.ofReal_toReal hf]
    apply ENNReal.ofReal_le_ofReal
    simpa only [movingQuery, elapsedQuery, add_sub_cancel_left] using hm
  have hbound : Γ univ ≤ ENNReal.ofReal (C * k⁻¹) * μ univ := by
    rw [← lintegral_one, hΓ _ measurable_const]
    simp
    calc
      _ ≤ ∫⁻ _p, ∫⁻ t ,
          ENNReal.ofReal (C * Real.exp (-k * t.1)) ∂elapsedVolume ⊤ ∂μ :=
        lintegral_mono fun p => lintegral_mono (hpoint p)
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hC.le]
        -- The exponentially killed time profile has exact elapsed integral `1/k`.
        have lintegral_interval_killing_profile : (∫⁻ t , ENNReal.ofReal (Real.exp (-k * t.1))
              ∂elapsedVolume ⊤) = ENNReal.ofReal k⁻¹ := by
          rw [lintegral_elapsed_top (fun t => ENNReal.ofReal (Real.exp (-k * t)))]
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0)
            (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)]
          congr 1
          rw [integral_exp_mul_Ioi (neg_neg_of_pos hk) 0]
          simp
        rw [lintegral_const_mul _ (by fun_prop), lintegral_interval_killing_profile,
          lintegral_const]
  exact ⟨hbound, hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))⟩

/-- The actual normalized carrier measure has the exact canonical Green characterization. -/
theorem clockNativeGreen_spec {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    IsGreenMeasure (clockEvolution A c e).2 0 ⊤
      (Measure.dirac (clockInitialState c e he))
      (clockNativeGreen A c e he) :=
  greenMeasure_spec _ 0 ⊤ (by simp) _

/-- A canonical all-time Green kernel on the active interval. -/
def enlargedActiveGreenKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock): Kernel Point Point :=
  visitExtendKernel {p | p.velocity 0 ∈ c.active}
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
    (fun p => stripGreen A c.activeInterval ⊤
      (densityClockPole c p.1 p.2))
    ((Measure.measurable_measure.mpr
      (stripGreen_measurable_apply A c.activeInterval ⊤)).comp
      (measurable_subtype_coe.subtype_mk))

/-- The active Green kernel agrees with the canonical Green at every valid starting velocity. -/
theorem enlargedActiveGreenKernel_apply {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    enlargedActiveGreenKernel A c e =
      stripGreen A c.activeInterval ⊤ (densityClockPole c e he) := by
  change (if hp : e.velocity 0 ∈ c.active then
    stripGreen A c.activeInterval ⊤ (densityClockPole c e hp) else 0) = _
  simp_all

/-- Uniform quadratic mass makes the all-time physical active family a finite kernel. -/
instance enlargedActiveGreenKernel_isFiniteKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock):
    IsFiniteKernel (enlargedActiveGreenKernel A c) := by
  have hlam := A.hlam
  have hLam := A.hLam
  refine ⟨ENNReal.ofReal ((3 * c.r / 2) ^ 2 / (2 * lam)), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  by_cases he : e.velocity 0 ∈ c.active
  · rw [enlargedActiveGreenKernel_apply A c e he]
    apply (stripGreen_quadratic_mass A c.activeInterval ⊤ _).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff_of_pos_right (by linarith)).2
    change (e.velocity 0 - (c.vbar - 3 * c.r / 4)) *
      (c.vbar + 3 * c.r / 4 - e.velocity 0) ≤ (3 * c.r / 2) ^ 2
    nlinarith only [sq_nonneg (e.velocity 0 - c.vbar), sq_nonneg c.r]
  · change (if hp : e.velocity 0 ∈ c.active then
      stripGreen A c.activeInterval ⊤ (densityClockPole c e hp)
      else 0) univ ≤ _
    simp_all

/-- The actual normalized infinite Green measure has finite mass, by the interval density
  estimate. -/
instance clockNativeGreen_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    IsFiniteMeasure (clockNativeGreen A c e he) := by
  have hlam := A.hlam
  have hLam := A.hLam
  obtain ⟨C, hc⟩ := interval_green_finite_mass
    (3 * lam / 5) (3 * Lam) (9 / 25) 9 (3 / 2) (by positivity) (by norm_num)
  have hh := @hc (-3 / 4) (3 / 4) (by norm_num)
    (c.extendedCoefficient lam A.a e) c.extendedVectorDrift
    (c.extended_sourceSetting A e)
    (intervalDomain_measurable clockNormalizedInterval)
    (clockEvolution A c e).1
    (clockEvolution A c e).2
    (clockEvolution_spec A c e) (by norm_num) 0
    (Measure.dirac (clockInitialState c e he)) isFiniteMeasure_dirac
    (clockNativeGreen A c e he)
    (clockNativeGreen_spec A c e he)
  tauto

/-- Finite mass survives the established physical coordinate map. -/
instance clockGreen_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    IsFiniteMeasure (clockGreen A c e he) := by
  unfold clockGreen
  infer_instance

/-- Every infinite pole determines the same physical pole at any later finite terminal time. -/
def stripPoleFinite (H : Interval) (e : StripPole H ⊤) (T : ℝ) (hT : e.1.time < T) :
    StripPole H T := ⟨e.1, WithTop.coe_lt_coe.mpr hT, e.2.2⟩

/-- Every finite terminal Green measure is the physical-time restriction of the infinite one. -/
theorem stripGreen_finite_restrict_infinite {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (e : StripPole H ⊤) (T : ℝ) (hT : e.1.time < T):
    stripGreen A H T (stripPoleFinite H e T hT) =
      (stripGreen A H ⊤ e).restrict {p | p.time < T} :=
  stripGreenOfKernel_horizonRestriction H _ T (stripPoleFinite H e T hT)

/-- An almost-everywhere property of all finite Green measures holds for their actual infinite
  limit. -/
theorem stripGreen_infinite_ae_of_finite {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (e : StripPole H ⊤) (P : Point → Prop) (hP : ∀ T , ∀ ht : e.1.time < T,
      ∀ᵐ p ∂stripGreen A H T (stripPoleFinite H e T ht), P p):
    ∀ᵐ p ∂stripGreen A H ⊤ e, P p := by
  let t (n : ℕ) := e.1.time + n + 1
  have ht (n : ℕ) : e.1.time < t n := by
    grind
  have hn (n : ℕ) : ∀ᵐ p ∂stripGreen A H ⊤ e,
      p.time < t n → P p := by
    apply (ae_restrict_iff'
      (isOpen_lt continuous_time continuous_const).measurableSet).mp
    have hr := stripGreen_finite_restrict_infinite A H e (t n) (ht n)
    grind
  filter_upwards [ae_all_iff.mpr hn] with p hp
  obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
  apply hp n
  linarith

/-- Actual infinite Green measure is strictly future supported inside the velocity interval. -/
theorem stripGreen_infinite_ae_future_carrier {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (e : StripPole H ⊤):
    ∀ᵐ p ∂stripGreen A H ⊤ e,
      e.1.time < p.time ∧ p.velocity 0 ∈ H.carrier := by
  apply stripGreen_infinite_ae_of_finite A H e
  intro T ht
  filter_upwards [reconstruction_green_ae_time_gt H
    (stripEvolution A H).2 T (stripPoleFinite H e T ht),
    stripGreenOfKernel_ae_mem_stripPast H (stripEvolution A H).2 T
      (stripPoleFinite H e T ht)] with p hp hq
  exact ⟨hp, hq.2⟩

/-- Velocity in the active interval differs from the centre by less than half its size. -/
theorem Clock.active_distance (c : Clock) {v : ℝ} (hv : v ∈ c.active) :
    |v - c.vbar| < |c.vbar| / 2 := by
  have hh : |v - c.vbar| < 3 * c.r / 4 := by
    rw [abs_lt]
    exact ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
  linarith only [hh, c.radius]

/-- The two source absolute-velocity bounds on the active interval. -/
theorem Clock.active_abs_bounds (c : Clock) {v : ℝ} (hv : v ∈ c.active) :
    |c.vbar| / 2 ≤ |v| ∧ |v| ≤ 3 * |c.vbar| / 2 := by
  have hd := c.active_distance hv
  grind

/-- The actual physical infinite Green has finite mass after weighting by velocity. -/
instance clockWeightedGreen_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    IsFiniteMeasure ((stripGreen A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|)) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  apply lt_of_le_of_lt
    (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (3 * |c.vbar| / 2)) ?_) ?_
  · filter_upwards [stripGreen_infinite_ae_future_carrier A c.activeInterval
      ⟨e, WithTop.coe_lt_top _, he⟩] with p hp
    exact ENNReal.ofReal_le_ofReal (c.active_abs_bounds hp.2).2
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The literal full velocity domain. -/
def autonomousWholeDomain : Set (Vec 1) := univ

/-- A pair of operator and kernel families on the stationary full domain. -/
abbrev FullSpaceEvolution :=
  TerminalOperatorFamily autonomousWholeDomain (fun _ => 0) ×
    MovingFiberKernel autonomousWholeDomain (fun _ => 0)

/-- The full velocity domain is an admissible evolution domain. -/
theorem autonomousWholeDomain_admissible : IsAdmissibleEvolutionDomain autonomousWholeDomain :=
  Or.inl rfl

/-- The full velocity domain is Borel. -/
theorem autonomousWholeDomain_measurable : MeasurableSet autonomousWholeDomain :=
  measurableSet_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible

/-- The autonomous realization, with the physical position and velocity correctly exchanged. -/
def IsFullSpaceEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) : Prop :=
  RealizesTerminalEvolution autonomousWholeDomain (fun _ => 0) autonomousWholeDomain_measurable
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2

/-- Uniqueness holds for every realizing pair, rather than for a selected construction. -/
theorem fullSpaceEvolution_unique {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E E' : FullSpaceEvolution)
    (hE : IsFullSpaceEvolution A E) (hE' : IsFullSpaceEvolution A E') : E = E' := by
  obtain ⟨hS, hK⟩ := terminalEvolution_unique autonomousWholeDomain (fun _ => 0)
    autonomousWholeDomain_admissible (evolutionCoefficient A.a) (identityDrift 1)
    E.1 E'.1 E.2 E'.2 hE hE'
  grind

/-- Existence and uniqueness precede the definition of a canonical full-space family. -/
theorem existsUnique_fullSpaceEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam):
    ∃! E , IsFullSpaceEvolution A E := by
  -- The autonomous full-space evolution is supplied by the full-coefficient existence theorem.
  obtain ⟨E, hE⟩ : ∃ E , IsFullSpaceEvolution A E := by
    obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
      exists_terminalEvolution (A.evolutionData autonomousWholeDomain_admissible)
    exact ⟨(S, K), hc, hi, he, hcomp⟩
  exact ⟨E, hE, fun E' hE' => fullSpaceEvolution_unique A E' E hE' hE⟩

/-- The canonical pair is chosen solely from its proved unique characterization. -/
def fullSpaceEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam): FullSpaceEvolution :=
  (existsUnique_fullSpaceEvolution A).exists.choose

/-- Physical scalar phase space, position followed by velocity. -/
abbrev Z := ℝ × ℝ

/-- The generator equation uses positive transport and diffusion on its right side. -/
def autonomousGeneratorResidual (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) : ℝ :=
  kineticTimeDerivative u p - p.velocity 0 * kineticPositionGradient u p 0 -
    a (p.position 0) (p.velocity 0) * kineticVelocityHessian u p 0 0

/-- Scalar projection from the evolution state. -/
def nativeToXV (q : EvolutionAmbientState 1) : Z := (q.2 0, q.1 0)

/-- Whole-space query starting at zero in physical scalar coordinates. -/
def wholeQuery (t : NNReal) (z : Z) : EvolutionQuery autonomousWholeDomain (fun _ => 0) :=
  wholeSpaceQuery 0 t t.property (fun _ => z.2) (fun _ => z.1)

/-- Physical kernel obtained by pushing the actual master measure forward. -/
def kernelXV (E : FullSpaceEvolution) (t : NNReal) (z : Z) : Measure Z :=
  (E.2.master (wholeQuery t z)).map nativeToXV

/-- Coordinate projection is measurable. -/
theorem nativeToXV_measurable : Measurable nativeToXV := (measurable_pi_apply 0 |>.comp measurable_snd).prodMk
    (measurable_pi_apply 0 |>.comp measurable_fst)

/-- The physical scalar kernel inherits the actual master sub-Markov bound. -/
theorem kernelXV_mass_le_one (E : FullSpaceEvolution) (t : NNReal) (z : Z) :
    kernelXV E t z univ ≤ 1 := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable MeasurableSet.univ, preimage_univ]
  exact E.2.mass_le_one _

/-- Evaluation of the actual physical kernel on any Borel set is measurable in elapsed time. -/
theorem kernelXV_realTime_measurable (E : FullSpaceEvolution) (z : Z)
    (s : Set Z) (hs : MeasurableSet s) :
    Measurable (fun t => kernelXV E (Real.toNNReal t) z s) := by
  have he (t : ℝ) : kernelXV E (Real.toNNReal t) z s =
      E.2.master (wholeQuery (Real.toNNReal t) z) (nativeToXV ⁻¹' s) :=
    Measure.map_apply nativeToXV_measurable hs
  simp_rw [he]
  -- Nonnegative elapsed queries depend measurably on real time.
  exact (E.2.jointlyMeasurable_apply _ (nativeToXV_measurable hs)).comp
    (by
        apply Measurable.subtype_mk
        fun_prop)

/-- The actual physical terminal kernel as a measurable function of elapsed real time. -/
def physicalElapsedKernel (E : FullSpaceEvolution) (z : Z) : Kernel ℝ Z where
  toFun t := kernelXV E (Real.toNNReal t) z
  measurable' := Measure.measurable_of_measurable_coe _
    (fun s hs => kernelXV_realTime_measurable E z s hs)

/-- The elapsed physical kernel is uniformly sub-Markov, hence finite. -/
instance physicalElapsedKernel_isFinite (E : FullSpaceEvolution) (z : Z) :
    IsFiniteKernel (physicalElapsedKernel E z) :=
  ⟨⟨1, ENNReal.one_lt_top, fun t => kernelXV_mass_le_one E (Real.toNNReal t) z⟩⟩

/-- Occupation is integration of the actual terminal kernel over the source time window. -/
def physicalOccupationMeasure (E : FullSpaceEvolution) (z : Z) (T : ℝ) : Measure Z :=
  physicalElapsedKernel E z ∘ₘ volume.restrict (Ioc 0 T)

/-- Source boxes are evaluated by the exact time integral of physical kernel masses. -/
theorem physicalOccupationMeasure_apply (E : FullSpaceEvolution) (z : Z) (T : ℝ)
    (s : Set Z) (hs : MeasurableSet s) :
    physicalOccupationMeasure E z T s =
      ∫⁻ t in Ioc 0 T, kernelXV E (Real.toNNReal t) z s :=
  Measure.bind_apply hs (physicalElapsedKernel E z).aemeasurable

/-- Every finite observation window gives a genuinely finite occupation measure. -/
instance physicalOccupationMeasure_isFinite (E : FullSpaceEvolution) (z : Z) (T : ℝ) :
    IsFiniteMeasure (physicalOccupationMeasure E z T) := by
  -- The actual occupation measure has total mass at most the observation time.
  have physicalOccupationMeasure_mass_le : physicalOccupationMeasure E z T univ ≤ ENNReal.ofReal T := by
    rw [physicalOccupationMeasure_apply _ _ _ _ MeasurableSet.univ]
    apply (lintegral_mono (fun t => kernelXV_mass_le_one E (Real.toNNReal t) z)).trans_eq
    simp
  exact ⟨(physicalOccupationMeasure_mass_le).trans_lt ENNReal.ofReal_lt_top⟩

/-- Actual native initial state corresponding to a physical point. -/
def velocityInitialState (z : Z) : EvolutionState autonomousWholeDomain (fun _ => 0) 0 :=
  ⟨(wholeQuery 0 z).1.2.2, (wholeQuery 0 z).2.2⟩

/-- Actual finite-horizon occupation measure. -/
def velocityGreen (E : FullSpaceEvolution) (T : ℝ) (hT : 0 < T) (z : Z) :
    Measure (ElapsedTime (ENNReal.ofReal T) × EvolutionAmbientState 1) :=
  greenMeasure E.2 0 (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)
    (Measure.dirac (velocityInitialState z))

/-- Finite-horizon occupation is a finite measure. -/
instance velocityGreen_isFiniteMeasure (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) : IsFiniteMeasure (velocityGreen E T hT z) := by
  -- Finite-horizon occupation has mass at most the elapsed horizon.
  have velocityGreen_mass_le : velocityGreen E T hT z univ ≤ ENNReal.ofReal T := by
    simpa [one_mul,
      elapsedVolume_univ T hT] using greenMeasure_timeMarginal_le E.2 0 (ENNReal.ofReal T)
      (Measure.dirac (velocityInitialState z)) (velocityGreen E T hT z)
      (greenMeasure_spec E.2 0 _ _ _) univ MeasurableSet.univ
  exact ⟨(velocityGreen_mass_le).trans_lt ENNReal.ofReal_lt_top⟩

/-- Remove only the elapsed-time subtype; spatial coordinates remain native. -/
def velocityElapsedRaw {T : ℝ}
    (q : ElapsedTime (ENNReal.ofReal T) × EvolutionAmbientState 1) :
    ℝ × EvolutionAmbientState 1 := (q.1.1, q.2)

/-- Occupation measure on the ambient finite-dimensional raw coordinates. -/
def velocityGreenRaw (E : FullSpaceEvolution) (T : ℝ) (hT : 0 < T) (z : Z) :
    Measure (ℝ × EvolutionAmbientState 1) :=
  (velocityGreen E T hT z).map velocityElapsedRaw

/-- Raw occupation is finite. -/
instance velocityGreenRaw_isFiniteMeasure (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) : IsFiniteMeasure (velocityGreenRaw E T hT z) := by
  unfold velocityGreenRaw
  infer_instance

/-- Embed scalar physical coordinates in the one-dimensional vector carrier. -/
def physicalState (z : Z) : EvolutionAmbientState 1 := (fun _ => z.1, fun _ => z.2)

/-- Open entrance velocity interval. -/
def Clock.entrance (c : Clock) : Set ℝ :=
  Set.Ioo (c.vbar - c.r / 2) (c.vbar + c.r / 2)

/-- A position cell of width `r³`, on a grid with origin `x`. -/
def enlargedPositionCell (r x : ℝ) (k : ℤ) : Set ℝ :=
  Ico (x + k * r ^ 3) (x + (k + 1) * r ^ 3)

/-- The source position-resolved start count on an elapsed half-open time slab. -/
def enlargedPositionSlabMass (nu : Measure Point) (c : Clock) (s x a b : ℝ) (k : ℤ) : ℝ :=
  (nu {p | s + a < p.time ∧ p.time ≤ s + b ∧
    p.position 0 ∈ enlargedPositionCell c.r x k ∧
      p.velocity 0 ∈ closure c.entrance}).toReal

/-- Return from the vector carrier to scalar physical coordinates. -/
def scalarState (z : EvolutionAmbientState 1) : Z := (z.1 0, z.2 0)

/-- The full-space terminal measure pushed into physical scalar coordinate order. -/
def Kphysical {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (t : ℝ) (z : Z): Measure Z :=
  if ht : 0 ≤ t then
    ((fullSpaceEvolution A).2.master
      (wholeSpaceQuery 0 t ht (physicalState z).2 (physicalState z).1)).map
      (fun x => scalarState x.swap)
  else Measure.dirac z

end KineticAleksandrovChallenge
