module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Occupation.HasLineDerivAtZIndepSpatial
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology MatrixOrder ContDiff ENNReal ProbabilityTheory Pointwise Convolution Matrix

namespace KineticAleksandrovChallenge

/-- On functions independent of the transported variable the operator is the parabolic one. -/
theorem transportedOperator_zIndep {d : ℕ} (B : CoefficientField d) (b : Vec d → Vec d)
    {w : TimeVelocity d → ℝ} {x : EvolutionVec d}
    (hw : ContDiffAt ℝ 2 w (evolutionToTimeVelocity d x)) :
    transportedOperator (zIndependentCoefficient B) b (w ∘ evolutionToTimeVelocity d) x =
      scalarParabolicOperator B (fun _ _ => 0) w (evolutionToTimeVelocity d x) := by
  have h1 {y} (hy : ContDiffAt ℝ 2 w (evolutionToTimeVelocity d y)) v :
      fderiv ℝ (w ∘ evolutionToTimeVelocity d) y v =
        fderiv ℝ w (evolutionToTimeVelocity d y) (evolutionToTimeVelocity d v) := by
    rw [fderiv_comp _ (hy.differentiableAt (by simp)) (evolutionToTimeVelocity d).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  have h2 v v' : fderiv ℝ (fun y => fderiv ℝ (w ∘ evolutionToTimeVelocity d) y v) x v' =
      fderiv ℝ (fun p => fderiv ℝ w p (evolutionToTimeVelocity d v)) (evolutionToTimeVelocity d x)
        (evolutionToTimeVelocity d v') := by
    have he : (fun y => fderiv ℝ (w ∘ evolutionToTimeVelocity d) y v) =ᶠ[𝓝 x]
        (fun p => fderiv ℝ w p (evolutionToTimeVelocity d v)) ∘ evolutionToTimeVelocity d := by
      filter_upwards [(evolutionToTimeVelocity d).continuous.continuousAt.eventually
        (hw.eventually (by simp))] with y hy using h1 hy v
    rw [he.fderiv_eq, fderiv_comp _ (((hw.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by simp)) (evolutionToTimeVelocity d).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  have hV i : evolutionToTimeVelocity d (basisV i) = (0, basisVec i) := by
    rw [evolutionToTimeVelocity_apply, timeCoord_basisV, diffusedCoord_basisV]
  have hZ i : evolutionToTimeVelocity d (basisZ i) = 0 := by simp [basisZ]
  simp only [transportedOperator, h1 hw, h2, hV, hZ, evolutionToTimeVelocity_basisT,
    scalarParabolicOperator, scalarTimeDerivative_eq_fderiv (hw.differentiableAt (by simp)),
    matrixContraction, scalarSpatialHessian_eq_fderiv hw]
  simp [vecDot]

/-- Hörmander regularity for a distributional solution of `Lop u = g` with smooth `g`
(packed coordinates), with Hörmander's theorem as the explicit hypothesis `hH`. -/
theorem exists_smooth_representative_transported_source {n : ℕ} {lam Lam m : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hm : 0 < m) (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    {U : Set (EvolutionVec n)} (hU : IsOpen U) {u g : EvolutionVec n → ℝ}
    (hu : IsWeakTransportedSolution B b U u g) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∃ f , ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f := by
  obtain ⟨hX, hspan⟩ :=
    hormander_hypotheses_transportedFields hlam hB_smooth hB_ell hb_smooth hm hb_coercive U
  exact exists_smooth_aeRepresentative_of_hormander_aux hU _ _ _ _ hX hspan contDiffOn_const (hasWeakHormanderEquation_transportedFields hlam hB_smooth hB_ell hb_smooth hu hg)

/-- `U₀` lies in the closed region. -/
theorem duhamelFiber_subset_closedFiber {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (T : ℝ) :
    duhamelFiber Ω γ T ⊆ duhamelClosedFiber Ω γ T := fun _ hp =>
  ⟨hp.1.le, subset_closure hp.2⟩

theorem continuous_packQ {d : ℕ} : Continuous (packQ d) := by
  have : packQ d = (evolutionProdCLE d).symm := by
    rfl
  rw [this]
  fun_prop

theorem evolutionProdMeasurableEquiv_apply {n : ℕ} (x : EvolutionVec n) :
    evolutionProdMeasurableEquiv n x = evolutionProdCLE n x := rfl

theorem packQ_eq_symm {d : ℕ} (q : ℝ × (Vec d × Vec d)) :
    packQ d q = (evolutionProdMeasurableEquiv d).symm q := by
  rw [MeasurableEquiv.eq_symm_apply, evolutionProdMeasurableEquiv_apply]
  simp [packQ]

/-- Integrals over the packed space are integrals over product coordinates. -/
theorem integral_evolution_eq_prod {d : ℕ} (F : EvolutionVec d → ℝ) :
    ∫ x, F x = ∫ q , F (packQ d q) := by
  have h := (measurePreserving_evolutionProdMeasurableEquiv ).integral_comp'
    (fun q => F ((evolutionProdMeasurableEquiv d).symm q))
  simp at h
  rw [h]
  simp [← packQ_eq_symm]

theorem hasCompactSupport_comp_packQ {d : ℕ} {f : EvolutionVec d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun q => f (packQ d q)) := by
  have : (fun q => f (packQ d q)) = f ∘ (evolutionProdCLE d).symm.toHomeomorph := by
    rfl
  rw [this]
  exact hf.comp_homeomorph _

/-- A smooth step: `0` on `(-∞, 1]`, `1` on `[2, ∞)`. -/
def layerStep (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

/-- The derivative of the smooth step, supported in `[1,2]` with total mass one. -/
def layerKernel : ℝ → ℝ := deriv layerStep

theorem contDiff_layerStep : ContDiff ℝ (⊤ : ℕ∞) layerStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem layerStep_of_le {s : ℝ} (h : s ≤ 1) : layerStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem continuous_layerKernel : Continuous layerKernel :=
  contDiff_layerStep.continuous_deriv (by simp)

theorem layerKernel_eq_zero_of_le {s : ℝ} (h : s ≤ 1) : layerKernel s = 0 := by
  have hz : ∀ x ∈ Iio 1, layerKernel x = 0 := by
    intro x hx
    have hev : layerStep =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using layerStep_of_le (le_of_lt hy)
    exact (hev.deriv_eq).trans (deriv_const _ _)
  have := closure_minimal (fun x hx => hz x hx) (isClosed_eq continuous_layerKernel continuous_const)
  rw [closure_Iio] at this
  exact this h

theorem layerStep_of_ge {s : ℝ} (h : 2 ≤ s) : layerStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem layerKernel_eq_zero_of_ge {s : ℝ} (h : 2 ≤ s) : layerKernel s = 0 := by
  have hz : ∀ x ∈ Ioi 2, layerKernel x = 0 := by
    intro x hx
    have hev : layerStep =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using layerStep_of_ge (le_of_lt hy)
    exact (hev.deriv_eq).trans (deriv_const _ _)
  have := closure_minimal (fun x hx => hz x hx) (isClosed_eq continuous_layerKernel continuous_const)
  rw [closure_Ioi] at this
  exact this h

theorem hasCompactSupport_layerKernel : HasCompactSupport layerKernel := by
  apply HasCompactSupport.intro (isCompact_Icc )
  intro x hx
  by_cases h : x ≤ 1
  · exact layerKernel_eq_zero_of_le h
  · exact layerKernel_eq_zero_of_ge (by
      by_contra h2
      exact hx ⟨le_of_lt (not_le.1 h), le_of_lt (not_le.1 h2)⟩)

theorem integrable_layerKernel : Integrable layerKernel :=
  continuous_layerKernel.integrable_of_hasCompactSupport hasCompactSupport_layerKernel

/-- Where the kernel is nonzero, the rescaled argument lies in `(1,2)`. -/
theorem layerKernel_ne_zero_mem {s : ℝ} (h : layerKernel s ≠ 0) : 1 < s ∧ s < 2 := by
  constructor
  · by_contra h1
    exact h (layerKernel_eq_zero_of_le (not_lt.1 h1))
  · by_contra h2
    exact h (layerKernel_eq_zero_of_ge (not_lt.1 h2))

theorem hasDerivAt_layerStep (s : ℝ) : HasDerivAt layerStep (layerKernel s) s :=
  ((contDiff_layerStep.differentiable (by simp)) s).hasDerivAt

/-- **The terminal-layer limit.**  The averages of `m` against the rescaled layer kernel at `t = r`
converge to the integral of the left limit `m₀`. -/
theorem layer_prod_tendsto {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] (r : ℝ) (m : ℝ × E → ℝ)
    (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, |m q| ≤ M) (K : Set E)
    (hK : MeasurableSet K) (hKν : ν K < ⊤) (hmK : ∀ t w, w ∉ K → m (t, w) = 0) (m₀ : E → ℝ)
    (hlim : ∀ w, Tendsto (fun t => m (t, w)) (𝓝[<] r) (𝓝 (m₀ w))) :
    Tendsto (fun h =>
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * m q ∂(volume.prod ν))
      (𝓝[>] 0) (𝓝 (∫ w, m₀ w ∂ν)) := by
  -- The kernel is bounded.
  obtain ⟨Mρ, hMρ0, hMρ⟩ : ∃ M , 0 ≤ M ∧ ∀ s, |layerKernel s| ≤ M := by
    obtain ⟨M, hM⟩ := continuous_layerKernel.bounded_above_of_compact_support
      hasCompactSupport_layerKernel
    exact ⟨max M 0, le_max_right _ _, fun s => by
      simp_all⟩
  have hGint : ∀ h , 0 < h →
      Integrable (fun q => h⁻¹ * layerKernel ((r - q.1) / h) * m q)
        (volume.prod ν) := by
    intro h hh
    have h1 : Integrable ((Icc (r - 2 * h) (r - h)).indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    have h2 : Integrable (K.indicator (fun _ => (1 : ℝ))) ν :=
      (integrable_indicator_iff hK).2 (integrableOn_const hKν.ne)
    have h3 := (h1.mul_prod h2).const_mul (h⁻¹ * Mρ * M)
    refine h3.mono' ((fun h => (measurable_const.mul (continuous_layerKernel.measurable.comp
      ((measurable_const.sub measurable_fst).div_const h))).mul hm) h).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have hb0 : 0 ≤ (h⁻¹ * Mρ * M) * ((Icc (r - 2 * h) (r - h)).indicator (fun _ => (1 : ℝ)) q.1 *
        K.indicator (fun _ => (1 : ℝ)) q.2) :=
      mul_nonneg (by positivity) (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hw : q.2 ∈ K
    · by_cases ht : layerKernel ((r - q.1) / h) = 0
      · rw [ht, abs_zero, mul_zero, zero_mul]
        exact hb0
      · have hq1 : q.1 ∈ Icc (r - 2 * h) (r - h) := by
          obtain ⟨a1, a2⟩ := (layerKernel_ne_zero_mem ht)
          rw [lt_div_iff₀ hh] at a1
          rw [div_lt_iff₀ hh] at a2
          constructor <;> linarith
        simp [indicator_of_mem hq1, indicator_of_mem hw, mul_one, abs_inv, abs_of_pos hh]
        gcongr
        · grind
        grind
    · rw [hmK q.1 q.2 hw, abs_zero, mul_zero]
      exact hb0
  have hEq : ∀ h , 0 < h →
      ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * m q ∂(volume.prod ν) =
        ∫ w, ∫ s, layerKernel s * m (r - h * s, w) ∂volume ∂ν := by
    intro h hh
    rw [integral_prod_symm _ (hGint h hh)]
    congr 1
    funext w
    -- The affine substitution `t = r - h s` against the rescaled kernel.
    set g := fun t => h⁻¹ * layerKernel ((r - t) / h) * (fun t => m (t, w)) t with hg
    have h2 : ∫ x, g (r - x) = h • ∫ s, g (r - h * s) := by
      have := Measure.integral_comp_mul_left (fun x => g (r - x)) h
      simp only [abs_inv, abs_of_pos hh] at this
      rw [this, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    have h3 : ∀ s, g (r - h * s) = h⁻¹ * (layerKernel s * (fun t => m (t, w)) (r - h * s)) := by
      grind
    rw [(integral_sub_left_eq_self g volume r).symm, h2]
    simp_rw [h3]
    rw [integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  -- For a fixed `w`, the inner layer integral converges to `m₀ w`.
  have hΦ : Tendsto (fun h => ∫ w, ∫ s, layerKernel s * m (r - h * s, w) ∂volume ∂ν)
      (𝓝[>] 0) (𝓝 (∫ w, m₀ w ∂ν)) := tendsto_integral_filter_of_dominated_convergence
       
       
      (fun w => ((∫ s, |layerKernel s|) * M) * K.indicator (fun _ => 1) w)
      (Eventually.of_forall fun h => (((continuous_layerKernel.measurable.comp measurable_fst).mul
            (hm.comp ((measurable_const.sub (measurable_const.mul measurable_fst)).prodMk
              measurable_snd))).stronglyMeasurable.integral_prod_left'
          ).aestronglyMeasurable)
      (Eventually.of_forall fun h => Eventually.of_forall fun w => by
        by_cases hw : w ∈ K
        · simp [indicator_of_mem hw, mul_one]
          calc ‖∫ s, layerKernel s * m (r - h * s, w)‖
              ≤ ∫ s, ‖layerKernel s * m (r - h * s, w)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ s, |layerKernel s| * M := by
              apply integral_mono_of_nonneg (Eventually.of_forall fun s => norm_nonneg _)
                (integrable_layerKernel.norm.mul_const M)
              exact Eventually.of_forall fun s => by
                dsimp only
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
            _ = (∫ s, |layerKernel s|) * M := by rw [integral_mul_const]
        simp_all)
      (((integrable_indicator_iff hK).2 (integrableOn_const hKν.ne)).const_mul _)
      (Eventually.of_forall fun w => by
          have h := tendsto_integral_filter_of_dominated_convergence
             (l := 𝓝[>] (0 : ℝ))
            (F := fun (h : ℝ) s => layerKernel s * (fun t => m (t, w)) (r - h * s)) (f := fun s => layerKernel s * (m₀ w))
            (fun s => |layerKernel s| * M)
            (Eventually.of_forall fun h =>
              (continuous_layerKernel.measurable.mul
                ((hm.comp (measurable_id.prodMk measurable_const)).comp (measurable_const.sub (measurable_const.mul measurable_id)))).aestronglyMeasurable)
            (Eventually.of_forall fun h => Eventually.of_forall fun s => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left ((fun t => hM (t, w)) _) (abs_nonneg _))
            (integrable_layerKernel.norm.mul_const M)
            (Eventually.of_forall fun s => by
              by_cases hs : layerKernel s = 0
              · simp_all
              · have hs1 := (layerKernel_ne_zero_mem hs).1
                have : Tendsto (fun h => r - h * s) (𝓝[>] 0) (𝓝[<] r) := by
                  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
                  · have hc : Continuous fun h => r - h * s := by fun_prop
                    have := hc.tendsto 0
                    simp at this
                    exact this.mono_left nhdsWithin_le_nhds
                  · filter_upwards [self_mem_nhdsWithin] with h hh
                    simp
                    have := mul_pos hh (by linarith)
                    linarith
                exact ((hlim w).comp this).const_mul _)
          -- The smooth step has total derivative mass one.
          simpa [integral_mul_const, (by
              have h0 : Tendsto layerStep atBot (𝓝 0) := by
                apply tendsto_const_nhds.congr'
                filter_upwards [Iic_mem_atBot 1] with y hy using (layerStep_of_le hy).symm
              have h1 : Tendsto layerStep atTop (𝓝 1) := by
                apply tendsto_const_nhds.congr'
                filter_upwards [Ici_mem_atTop 2] with y hy using (layerStep_of_ge hy).symm
              have := integral_of_hasDerivAt_of_tendsto hasDerivAt_layerStep integrable_layerKernel h0 h1
              simpa using this)] using h)
  refine hΦ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  grind

/-- The smooth step tends to one at `+∞`. -/
theorem tendsto_layerStep_atTop : Tendsto layerStep atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ici_mem_atTop 2] with y hy using (layerStep_of_ge hy).symm

/-- **Terminal-layer identity.**  If the cut-off weak identities hold for every layer width `h`,
then in the limit the weak identity holds on the open slab `t < r`, with the terminal trace
`m₀` as boundary term. -/
theorem layer_slice_identity {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [T2Space E] [SecondCountableTopology E] (ν : Measure E) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] (r : ℝ) (U Ψ Λ : ℝ × E → ℝ) (hU : Measurable U) (C : ℝ)
    (hC0 : 0 ≤ C) (hUb : ∀ q, |U q| ≤ C) (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ)
    (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ)
    (hI : ∀ h , 0 < h →
      ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q) ∂(volume.prod ν) +
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * (U q * Ψ q)
          ∂(volume.prod ν) = 0)
    (m₀ : E → ℝ)
    (hlim : ∀ w, Tendsto (fun t => U (t, w) * Ψ (t, w)) (𝓝[<] r) (𝓝 (m₀ w))) :
    ∫ q, {q | q.1 < r}.indicator (fun q => U q * Λ q) q
        ∂(volume.prod ν) + ∫ w, m₀ w ∂ν = 0 := by
  obtain ⟨MΨ, hMΨ⟩ := hΨ.bounded_above_of_compact_support hΨc
  have hKc := hΨc.image continuous_snd
  have hΛint : Integrable Λ (volume.prod ν) := by
    have : Integrable Λ (volume.prod ν) := hΛ.integrable_of_hasCompactSupport hΛc
    exact this
  have h1 : Tendsto (fun h => ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q)
      ∂(volume.prod ν)) (𝓝[>] 0)
      (𝓝 (∫ q, {q | q.1 < r}.indicator (fun q => U q * Λ q) q
        ∂(volume.prod ν))) := by
    refine tendsto_integral_filter_of_dominated_convergence
       
      
      
      (fun q => C * |Λ q|) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun h => ((contDiff_layerStep.continuous.measurable.comp
        ((measurable_const.sub measurable_fst).div_const h)).mul
          (hU.mul hΛ.measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun h => Eventually.of_forall fun q => ?_
      have h0 : 0 ≤ layerStep ((r - q.1) / h) := Real.smoothTransition.nonneg _
      have h1 : layerStep ((r - q.1) / h) ≤ 1 := Real.smoothTransition.le_one _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
      have := hUb q
      calc layerStep ((r - q.1) / h) * (|U q| * |Λ q|) ≤ 1 * (C * |Λ q|) := by
            gcongr
        _ = _ := one_mul _
    · exact (hΛint.norm.const_mul C)
    · refine Eventually.of_forall fun q => ?_
      by_cases hq : q.1 < r
      · rw [indicator_of_mem (show q ∈ {q : ℝ × E | q.1 < r} from hq)]
        have ht : Tendsto (fun h => (r - q.1) / h) (𝓝[>] 0) atTop := by
          simp [div_eq_mul_inv]
          exact tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hq)
        have := (tendsto_layerStep_atTop.comp ht).mul_const (U q * Λ q)
        simpa using this
      · rw [indicator_of_notMem (show q ∉ {q : ℝ × E | q.1 < r} from hq)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have : (r - q.1) / h ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hh)
        rw [layerStep_of_le (by linarith)]
        simp
  have h4 : Tendsto (fun h =>
      ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q) ∂(volume.prod ν) +
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * (U q * Ψ q)
          ∂(volume.prod ν)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    grind
  exact tendsto_nhds_unique (h1.add (layer_prod_tendsto ν r (fun q => U q * Ψ q) (hU.mul hΨ.measurable)
    (C * max MΨ 0) (mul_nonneg hC0 (le_max_right _ _))
    (fun q => by
      rw [abs_mul]
      refine mul_le_mul (hUb q) ?_ (abs_nonneg _) hC0
      simp_all)
    (Prod.snd '' tsupport Ψ) hKc.isClosed.measurableSet hKc.measure_lt_top
    (fun t w hw => by
      have : Ψ (t, w) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hw ⟨_, h, rfl⟩)
      grind)
    m₀ hlim)) h4

theorem timeCoord_basisT {d : ℕ} : evolutionTimeCoord d basisT = 1 := by
  rfl

/-- Product rule for a time cutoff. -/
theorem fderiv_cutoff_mul {d : ℕ} {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) {f : EvolutionVec d → ℝ}
    {x : EvolutionVec d} (hf : DifferentiableAt ℝ f x) (v : EvolutionVec d) :
    fderiv ℝ (fun y => χ (evolutionTimeCoord d y) * f y) x v =
      χ (evolutionTimeCoord d x) * fderiv ℝ f x v +
        deriv χ (evolutionTimeCoord d x) * evolutionTimeCoord d v * f x := by
  have hc : HasFDerivAt (fun y => χ (evolutionTimeCoord d y))
      (deriv χ (evolutionTimeCoord d x) • evolutionTimeCoord d) x :=
    (hχ _).hasDerivAt.comp_hasFDerivAt x (evolutionTimeCoord d).hasFDerivAt
  rw [(hc.fun_mul hf.hasFDerivAt).fderiv]
  simp
  ring

/-- The cutoff commutation formula for the transported adjoint. -/
theorem transportedAdjoint_cutoff_mul {d : ℕ} {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    (hB : IsSmoothFullKineticCoefficient B) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : EvolutionVec d) :
    transportedAdjoint B b (fun y => χ (evolutionTimeCoord d y) * ψ y) x =
      χ (evolutionTimeCoord d x) * transportedAdjoint B b ψ x -
        deriv χ (evolutionTimeCoord d x) * ψ x := by
  have hχd := hχ.differentiable (by simp)
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun w : EvolutionVec d =>
      B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j) :=
    fun i j => (hB i j).comp (evolutionProdCLE d).contDiff
  have hF :=
    fun i j => (hA i j).mul hψ
  have hψd := differentiableAt_of_contDiff hψ
  unfold transportedAdjoint
  have t3 : ∀ l, fderiv ℝ (fun y => χ (evolutionTimeCoord d y) * ψ y) x (basisZ l) =
      χ (evolutionTimeCoord d x) * fderiv ℝ ψ x (basisZ l) := by
    intro l
    rw [fderiv_cutoff_mul hχd (hψd x), timeCoord_basisZ]
    ring
  have t2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
        (χ (evolutionTimeCoord d w) * ψ w)) y (basisV j)) x (basisV i) =
      χ (evolutionTimeCoord d x) * fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) x (basisV i) := by
    intro i j
    have hin : (fun y => fderiv ℝ (fun w =>
        B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
          (χ (evolutionTimeCoord d w) * ψ w)) y (basisV j)) =
        fun y => χ (evolutionTimeCoord d y) * fderiv ℝ (fun w =>
          B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
            (basisV j) := by
      funext y
      have hfun : (fun w =>
          B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
            (χ (evolutionTimeCoord d w) * ψ w)) =
          fun w => χ (evolutionTimeCoord d w) * (B (evolutionTimeCoord d w)
            (diffusedCoord d w) (transportedCoord d w) i j * ψ w) := by
        grind
      rw [hfun, fderiv_cutoff_mul hχd ((hF i j).differentiable (by simp) y), timeCoord_basisV]
      ring
    rw [hin, fderiv_cutoff_mul hχd ((((fun i j => contDiff_fderiv_apply (hF i j) _) i j).differentiable (by simp)) x), timeCoord_basisV]
    ring
  simp only [t2, t3, (fderiv_cutoff_mul hχd (hψd x) basisT), timeCoord_basisT]
  simp only [mul_left_comm _ (χ (evolutionTimeCoord d x)), ← Finset.mul_sum]
  ring

/-- The cutoff in the source-time variable. -/
def sliceCutoff (r h t : ℝ) : ℝ := layerStep ((r - t) / h)

theorem contDiff_sliceCutoff (r h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sliceCutoff r h) :=
  contDiff_layerStep.comp ((contDiff_const.sub contDiff_id).div_const h)

theorem deriv_sliceCutoff (r h t : ℝ) :
    deriv (sliceCutoff r h) t = -(h⁻¹ * layerKernel ((r - t) / h)) := by
  have h1 : HasDerivAt (fun t => (r - t) / h) (-h⁻¹) t := by
    have := ((hasDerivAt_id t).const_sub r).div_const h
    grind
  have : deriv (sliceCutoff r h) t = layerKernel ((r - t) / h) * -h⁻¹ := ((hasDerivAt_layerStep ((r - t) / h)).comp t h1).deriv
  linarith

/-- Where the cutoff is nonzero, the time is below `r - h`. -/
theorem lt_of_sliceCutoff_ne_zero {r h t : ℝ} (hh : 0 < h) (hne : sliceCutoff r h t ≠ 0) :
    t < r - h := by
  by_contra hlt
  apply hne
  apply layerStep_of_le
  rw [div_le_iff₀ hh]
  linarith

/-- The potential is the integral of the integrand over all later source times. -/
theorem potential_eq_integral_Ioi {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) {hΩ : MeasurableSet Ω} (g : TimeVelocity d → ℝ)
    (hg : ∀ r, Measurable (fun v => g (r, v))) (T : ℝ)
    (hgU : tsupport g ⊆ duhamelFiber Ω γ T) (p : TimeVelocity d) :
    parabolicDuhamelPotential K hΩ T g p =
      ∫ r in Ioi p.1, parabolicDuhamelIntegrand K hΩ g p r := by
  symm
  -- The source slice integrand vanishes after the terminal time.
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun r hr => by
        refine parabolicDuhamelIntegrand_eq_zero_of_slice K hΩ g hg p r (fun v => ?_)
        apply image_eq_zero_of_notMem_tsupport
        intro h
        exact absurd (hgU h).1 (not_lt.2 (not_lt.1 fun h => hr.2 ⟨hr.1, h.le⟩)))

/-- Passing the kinetic cutoff identity to the limit retains the terminal source term. -/
theorem slice_weak_identity {d : ℕ} {B : FullKineticCoefficient d}
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {D : Set (EvolutionVec d)} (hD : IsOpen D) {V u : EvolutionVec d → ℝ}
    (hV : ContDiffOn ℝ 2 V D)
    (hVeq : ∀ p ∈ D, transportedOperator B b V p = 0)
    (huV : ∀ p ∈ D, u p = V p) (hum : Measurable u)
    (C : ℝ) (hC0 : 0 ≤ C) (hub : ∀ p, |u p| ≤ C)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (r : ℝ) (hψD : ∀ x ∈ tsupport ψ, evolutionTimeCoord d x < r → x ∈ D)
    (m₀ : EvolutionAmbientState d → ℝ)
    (hlim : ∀ w, Tendsto (fun t => u (packQ d (t, w)) * ψ (packQ d (t, w)))
      (𝓝[<] r) (𝓝 (m₀ w))) :
    (∫ q ,
      {q : ℝ × EvolutionAmbientState d | q.1 < r}.indicator
        (fun q => u (packQ d q) * transportedAdjoint B b ψ (packQ d q)) q) +
      ∫ w, m₀ w = 0 := by
  refine layer_slice_identity volume r
    (fun q => u (packQ d q)) (fun q => ψ (packQ d q))
    (fun q => transportedAdjoint B b ψ (packQ d q))
    (hum.comp continuous_packQ.measurable) C hC0 (fun q => hub _)
    (hψ.continuous.comp continuous_packQ) (hasCompactSupport_comp_packQ hc)
    ((contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ) (hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc)) ?_ m₀ hlim
  intro h hh
  -- Testing a classical kinetic slice with the terminal-layer cutoff gives its weak identity.
  have kinetic_slice_cutoff_identity : (∫ x, u x * (layerStep ((r - evolutionTimeCoord d x) / h) * transportedAdjoint B b ψ x)) +
        ∫ x, u x * (h⁻¹ * layerKernel ((r - evolutionTimeCoord d x) / h) * ψ x) = 0 := by
    set Ladj := transportedAdjoint B b with hLadj
    have hU := hD
    have hχ := contDiff_sliceCutoff r h
    let φ := fun x => sliceCutoff r h (evolutionTimeCoord d x) * ψ x
    have hφsub : tsupport φ ⊆ D := by
      intro x hx
      have h1 := tsupport_mul_subset_right hx
      have h2 : tsupport φ ⊆ {x | evolutionTimeCoord d x ≤ r - h} := by
        apply closure_minimal
        · intro y hy
          exact (lt_of_sliceCutoff_ne_zero hh (left_ne_zero_of_mul hy)).le
        · exact isClosed_le (evolutionTimeCoord d).continuous continuous_const
      grind
    have key := integral_transportedAdjoint_contDiffOn hD hB hBs hb hV φ ((hχ.comp (evolutionTimeCoord d).contDiff).mul hψ) hc.mul_left hφsub
    have hR : (∫ x in D, transportedOperator B b V x * φ x) = 0 := by
      rw [setIntegral_congr_fun hU.measurableSet (g := fun _ => (0 : ℝ))]
      · simp
      · intro x hx
        grind
    rw [hR] at key
    have hL : (∫ x in D, V x * Ladj φ x) = ∫ x, u x * Ladj φ x := by
      rw [setIntegral_congr_fun hU.measurableSet ]
      · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have := fun h' => hx (hφsub h')
        rw [hLadj, transportedAdjoint_eq_zero_of_notMem_tsupport φ this, mul_zero]
      · intro x hx
        grind
    rw [hL] at key
    have hexp : ∀ x, Ladj φ x = sliceCutoff r h (evolutionTimeCoord d x) * Ladj ψ x +
        h⁻¹ * layerKernel ((r - evolutionTimeCoord d x) / h) * ψ x := by
      intro x
      simp only [hLadj, φ]
      rw [transportedAdjoint_cutoff_mul hB hχ hψ x, deriv_sliceCutoff]
      ring
    simp_rw [hexp, mul_add] at key
    have hmeasu := hum
    have hbd : ∀ᵐ x ∂(volume : Measure (EvolutionVec d)), ‖u x‖ ≤ C :=
      Eventually.of_forall fun x => by simpa using hub x
    have i1 : Integrable (fun x => u x * (sliceCutoff r h (evolutionTimeCoord d x) *
        Ladj ψ x)) := by
      have : Integrable (fun x => sliceCutoff r h (evolutionTimeCoord d x) * Ladj ψ x) :=
        ((hχ.continuous.comp (evolutionTimeCoord d).continuous).mul (contDiff_transportedAdjoint hB hb hψ).continuous
          ).integrable_of_hasCompactSupport (hasCompactSupport_transportedAdjoint hc).mul_left
      exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
    have i2 : Integrable (fun x => u x * (h⁻¹ * layerKernel ((r - evolutionTimeCoord d x) / h)
        * ψ x)) := by
      have : Integrable (fun x : EvolutionVec d =>
          h⁻¹ * layerKernel ((r - evolutionTimeCoord d x) / h) * ψ x) :=
        ((continuous_const.mul (continuous_layerKernel.comp
          ((continuous_const.sub (evolutionTimeCoord d).continuous).div_const h))).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
      exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
    exact (integral_add i1 i2).symm.trans key
  have h1 := kinetic_slice_cutoff_identity
  rw [integral_evolution_eq_prod, integral_evolution_eq_prod] at h1
  simp only [timeCoord_packQ] at h1
  rw [← h1]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring

/-- Integrating terminal slice solutions over the source time solves the inhomogeneous equation
weakly. -/
theorem weak_identity_of_slices {d : ℕ} {B : FullKineticCoefficient d}
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    {b : Vec d → Vec d} (hb : IsSmoothDrift b) {M : Set (EvolutionVec d)} (hM : IsOpen M)
    {I : EvolutionVec d → ℝ → ℝ} {g : EvolutionVec d → ℝ} (hg : Continuous g)
    (hI : Measurable (Function.uncurry I)) {a c C : ℝ} (hC0 : 0 ≤ C) (hIb : ∀ x r, |I x r| ≤ C)
    (hI0 : ∀ r ∉ Icc a c, ∀ x, I x r = 0)
    (hsl : ∀ r, ∃ V, ContDiffOn ℝ 2 V (M ∩ {x | evolutionTimeCoord d x < r}) ∧
      ∀ x ∈ M ∩ {x | evolutionTimeCoord d x < r}, transportedOperator B b V x = 0 ∧ I x r = V x)
    (hlim : ∀ r w, packQ d (r, w) ∈ M →
      Tendsto (fun t => I (packQ d (t, w)) r) (𝓝[<] r) (𝓝 (g (packQ d (r, w)))))
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ M) :
    (∫ x, (∫ r in Ioi (evolutionTimeCoord d x), I x r) * transportedAdjoint B b ψ x) =
      -∫ x, g x * ψ x := by
  let Λ q := transportedAdjoint B b ψ (packQ d q)
  have hΛc : Continuous Λ :=
    (contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ
  have hΛ : Integrable Λ := hΛc.integrable_of_hasCompactSupport
    (hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc))
  have per r : (∫ q, {q : ℝ × (Vec d × Vec d) | q.1 < r}.indicator
      (fun q => I (packQ d q) r * Λ q) q) + ∫ w, g (packQ d (r, w)) * ψ (packQ d (r, w)) = 0 := by
    obtain ⟨V, hV, hVe⟩ := hsl r
    refine slice_weak_identity hB hBs hb
      (hM.inter (isOpen_lt (evolutionTimeCoord d).continuous continuous_const)) hV
      (fun x hx => (hVe x hx).1) (fun x hx => (hVe x hx).2)
      (hI.comp (measurable_id.prodMk measurable_const)) C hC0 (fun x => hIb x r) hψ hc r
      (fun x hx hxr => ⟨hs hx, hxr⟩) _ fun w => ?_
    have hψt : Tendsto (fun t => ψ (packQ d (t, w))) (𝓝[<] r) (𝓝 (ψ (packQ d (r, w)))) :=
      ((hψ.continuous.comp (continuous_packQ.comp
        (continuous_id.prodMk continuous_const))).tendsto r).mono_left nhdsWithin_le_nhds
    by_cases h0 : ψ (packQ d (r, w)) = 0
    · rw [h0, mul_zero]
      refine squeeze_zero_norm (fun t => ?_) (by simpa [h0] using hψt.abs.const_mul C)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hIb _ _) (abs_nonneg _)
    · exact (hlim r w (hs (subset_closure h0))).mul hψt
  let F (r : ℝ) (q : ℝ × (Vec d × Vec d)) :=
    {q : ℝ × (Vec d × Vec d) | q.1 < r}.indicator (fun q => I (packQ d q) r * Λ q) q
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm : Measurable (Function.uncurry F) :=
      Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst)
        ((hI.comp ((continuous_packQ.measurable.comp measurable_snd).prodMk measurable_fst)).mul
          (hΛc.measurable.comp measurable_snd)) measurable_const
    refine (Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (C := C) (s := Icc a c) (by simp))) hΛ.norm).mono' hm.aestronglyMeasurable
      (.of_forall fun z => ?_)
    have hn := mul_nonneg hC0 (norm_nonneg (Λ z.2))
    by_cases hr : z.1 ∈ Icc a c
    · simp only [Function.uncurry, F, indicator, hr, if_true]
      split_ifs
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hIb _ _) (norm_nonneg _)
      · simpa using hn
    · simp [Function.uncurry, F, indicator, hr, hI0 _ hr]
  have h2 : Integrable (fun q : ℝ × (Vec d × Vec d) => g (packQ d q) * ψ (packQ d q)) :=
    ((hg.comp continuous_packQ).mul (hψ.continuous.comp continuous_packQ)
      ).integrable_of_hasCompactSupport (hasCompactSupport_comp_packQ hc).mul_left
  have e q : (∫ r in Ioi (evolutionTimeCoord d (packQ d q)), I (packQ d q) r) *
      transportedAdjoint B b ψ (packQ d q) = ∫ r, F r q := by
    rw [timeCoord_packQ, ← integral_mul_const, ← integral_indicator measurableSet_Ioi]
    simp [F, Λ, indicator]
  rw [integral_evolution_eq_prod, integral_evolution_eq_prod]
  simp_rw [e]
  rw [← integral_integral_swap hF]
  refine (integral_congr_ae (.of_forall fun r => eq_neg_of_add_eq_zero_left (per r))).trans ?_
  rw [integral_neg]
  exact congrArg _ (integral_prod _ h2).symm

/-- A smooth kinetic weak solution satisfies its source equation at every interior point. -/
theorem operator_eq_of_smooth_weak {d : ℕ} {U : Set (EvolutionVec d)} (hU : IsOpen U)
    {B : FullKineticCoefficient d} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {u f : EvolutionVec d → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hf : ContinuousOn f U) (hweak : IsWeakTransportedSolution B b U u f) :
    ∀ x ∈ U, transportedOperator B b u x = f x := by
  -- The full kinetic operator preserves smoothness on an open set with smooth coefficients.
  have contDiffOn_duhamel_operator : ContDiffOn ℝ (⊤ : ℕ∞) (transportedOperator B b u) U := ((smooth_direction hU hu basisT).add (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((fun i j => (hB i j).comp (evolutionProdCLE d).contDiff) i j).contDiffOn.mul
        (smooth_direction hU (smooth_direction hU hu (basisV j))
          (basisV i)))).add (ContDiffOn.sum fun i _ => ((fun i => (contDiff_pi.mp hb i).comp (diffusedCoord d).contDiff) i).contDiffOn.mul
        (smooth_direction hU hu (basisZ i)))
  have hop := (contDiffOn_duhamel_operator).continuousOn
  have hcont := hop.sub hf
  intro x hx
  exact sub_eq_zero.mp ((Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hcont.locallyIntegrableOn hU.measurableSet) (fun ψ hψ hc hs => by
      have hEq := (integral_transportedAdjoint_contDiffOn hU hB hBs hb (hu.of_le (by simp)) ψ hψ hc hs).symm.trans (hweak.2 ψ hψ hc hs)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]] at hEq
      have hfun : (fun x => ψ x • (transportedOperator B b u x - f x)) =
          fun x => transportedOperator B b u x * ψ x - f x * ψ x := by
        funext x
        simp
        ring
      simp only [Pi.sub_apply]
      rw [hfun, integral_sub (integrable_evolution_mul_test hop hψ.continuous hc hs) (integrable_evolution_mul_test hf hψ.continuous hc hs), hEq, sub_self]))) hU hcont continuousOn_const) hx)

/-- A continuous weak solution with smooth source is smooth and solves the equation pointwise. -/
theorem contDiffOn_of_weak {d : ℕ} {lam Lam m : ℝ} {B : FullKineticCoefficient d}
    {b : Vec d → Vec d} (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) (hm : 0 < m) (hcoerc : HasUnitDirectionDriftCoercivity m b)
    {U : Set (EvolutionVec d)} (hU : IsOpen U) {u f : EvolutionVec d → ℝ} (hu : ContinuousOn u U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (h : ∀ ψ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x, u x * transportedAdjoint B b ψ x) = ∫ x, f x * ψ x) :
    ContDiffOn ℝ (⊤ : ℕ∞) u U ∧ ∀ x ∈ U, transportedOperator B b u x = f x := by
  have hset {ψ : EvolutionVec d → ℝ} (hs : tsupport ψ ⊆ U) (w : EvolutionVec d → ℝ) :
      (∫ x in U, w x * ψ x) = ∫ x, w x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]
  have hw : IsWeakTransportedSolution B b U u f :=
    ⟨hu.locallyIntegrableOn hU.measurableSet, fun ψ hψ hc hs => by
      rw [hset hs, ← h ψ hψ hc hs]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ fun h => hx (hs h), mul_zero]⟩
  obtain ⟨v, hv, hae⟩ :=
    exists_smooth_representative_transported_source hlam hB hell hb hm hcoerc hU hw hf
  have hs := hv.congr (Measure.eqOn_open_of_ae_eq hae hU hu hv.continuousOn)
  exact ⟨hs, operator_eq_of_smooth_weak hU hB hBs hb hs hf.continuousOn hw⟩

end KineticAleksandrovChallenge
