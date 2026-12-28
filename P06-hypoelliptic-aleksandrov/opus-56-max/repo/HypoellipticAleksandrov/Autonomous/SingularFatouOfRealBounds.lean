module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable
public import HypoellipticAleksandrov.Autonomous.BellmanDvvSmul
public import HypoellipticAleksandrov.Bellman.BarrierReferenceAxisIncrement
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.NNReal.Basic
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Autonomous.BoundedConservationDatumSub
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Autonomous.EnlargedPositionVisitMassPowerSumDecayLe
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Convolution Classical

namespace KineticAleksandrovChallenge

/-- The continuous extension satisfies the same homogeneity including at the origin. -/
theorem barrierExtension_scaling {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (r : ℝ) (hr : 0 < r) (q : ℝ × ℝ) :
    bellmanOriginExtension phi (bellmanPlaneDilation r q) =
      r ^ alpha * bellmanOriginExtension phi q := by
  by_cases hq : q = (0, 0)
  · subst q
    simp [bellmanPlaneDilation, mul_zero, bellmanOriginExtension_zero]
  · rw [bellmanOriginExtension_eqOn phi (bellmanPlaneDilation_ne_zero r hr q hq),
      bellmanOriginExtension_eqOn phi hq]
    exact h.2 r hr q hq

/-- Recover a point from its positive-radius kinetic normalization. -/
theorem barrier_normalized_point (r : ℝ) (hr : 0 < r) (x v : ℝ) :
    bellmanPlaneDilation r (x / r ^ 3, v / r) = (x, v) := by
  simp [bellmanPlaneDilation]
  grind

/-- Rescaling a uniform position increment produces its exact alpha/3 power. -/
theorem barrier_position_increment {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (D : ℝ)
    (hb : ∀ x y v , |y - x| ≤ 1 →
      |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤ D)
    (x y v : ℝ) :
    |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤
      D * |y - x| ^ (alpha / 3) := by
  by_cases hxy : y = x
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans (abs_nonneg _) (hb x x v (by simp)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  let r := |y - x| ^ (1 / 3 : ℝ)
  have hdiff := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hr : 0 < r := Real.rpow_pos_of_pos hdiff _
  have hr3 : r ^ 3 = |y - x| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiff.le]
    norm_num
  have hn : |y / r ^ 3 - x / r ^ 3| ≤ 1 := by
    grind
  have hx := barrierExtension_scaling h r hr (x / r ^ 3, v / r)
  have hy := barrierExtension_scaling h r hr (y / r ^ 3, v / r)
  rw [barrier_normalized_point r hr] at hx hy
  rw [hy, hx, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr alpha)]
  have hpower : r ^ alpha = |y - x| ^ (alpha / 3) := by
    rw [← Real.rpow_mul hdiff.le]
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left (hb (x / r ^ 3) (y / r ^ 3) (v / r) hn) (Real.rpow_nonneg hr.le _)).trans_eq
    (by grind)

/-- Rescaling a uniform velocity increment produces its exact alpha power. -/
theorem barrier_velocity_increment {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (D : ℝ)
    (hb : ∀ x y X , |y - x| ≤ 1 →
      |bellmanOriginExtension phi (X, y) - bellmanOriginExtension phi (X, x)| ≤ D)
    (x y X : ℝ) :
    |bellmanOriginExtension phi (X, y) - bellmanOriginExtension phi (X, x)| ≤
      D * |y - x| ^ alpha := by
  by_cases hxy : y = x
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (le_trans (abs_nonneg _) (hb x x X (by simp)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  let r := |y - x|
  have hr := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hn : |y / r - x / r| ≤ 1 := by
    grind
  have hx := barrierExtension_scaling h r hr (X / r ^ 3, x / r)
  have hy := barrierExtension_scaling h r hr (X / r ^ 3, y / r)
  rw [barrier_normalized_point r hr] at hx hy
  rw [hy, hx, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr alpha)]
  exact (mul_le_mul_of_nonneg_left (hb (x / r) (y / r) (X / r ^ 3) hn) (Real.rpow_nonneg hr.le _)).trans_eq (mul_comm _ _)

/-- The actual extended Bellman witness has the source modulus without a new analytic premise. -/
theorem barrier_coordinate_modulus {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∃ D , 0 ≤ D ∧ ∀ z w ,
      |bellmanOriginExtension phi z - bellmanOriginExtension phi w| ≤
        D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  -- One constant controls every reference-scale increment in either coordinate.
  obtain ⟨D, hD, hb⟩ : ∃ D , 0 ≤ D ∧ ∀ x y v , |y - x| ≤ 1 →
        |bellmanOriginExtension phi (y, v) - bellmanOriginExtension phi (x, v)| ≤ D ∧
        |bellmanOriginExtension phi (v, y) - bellmanOriginExtension phi (v, x)| ≤ D := by
    obtain ⟨_, hX, hv, _⟩ := h.origin_jet_bounds
    obtain ⟨CX, hCX, hbX⟩ := hX
    obtain ⟨Cv, hCv, hbv⟩ := hv
    have hψ := h.origin_extension_continuous ha
    obtain ⟨B, hBb⟩ :=
      (isCompact_closedBall 0 2).exists_bound_of_continuousOn hψ.continuousOn
    let B' := max B 0
    have hB : 0 ≤ B' := le_max_right _ _
    have hball q (hq : ‖q‖ ≤ 2) : |bellmanOriginExtension phi q| ≤ B' :=
      (by
        have hh := hBb q (by simpa using hq)
        rw [Real.norm_eq_abs] at hh
        exact hh.trans (le_max_left _ _))
    refine ⟨CX + Cv + 2 * B', by positivity, fun x y v hxy => ?_⟩
    constructor
    · have hh := barrier_reference_axis_increment (bellmanOriginExtension phi)
        (fun t => (t, v)) (fun t u => by
          simp only [Prod.mk_sub_mk, sub_self,
          Prod.norm_def, Real.norm_eq_abs, norm_zero]
          exact max_le le_rfl (abs_nonneg (t - u)))
        CX B' hCX hB hball (fun t ht => ?_) x y hxy
      · exact hh.trans (by linarith only [hCv])
      · have hq := barrier_gauge_one_ne_zero ht
        have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
          (by norm_num)
        have he := (barrierExtension_eventuallyEq phi hq).comp_tendsto
          ((continuous_id.prodMk continuous_const).tendsto t)
        refine ⟨bellmanDx phi (t, v), (bellman_hasDerivAt_first hd).congr_of_eventuallyEq he, ?_⟩
        exact (hbX _ hq).trans (by
          have hh := Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith : alpha - 3 ≤ 0)
          simpa using mul_le_mul_of_nonneg_left hh hCX)
    · have hh := barrier_reference_axis_increment (bellmanOriginExtension phi)
        (fun t => (v, t)) (fun t u => by
          simp only [Prod.mk_sub_mk, sub_self,
          Prod.norm_def, Real.norm_eq_abs, norm_zero]
          exact max_le (abs_nonneg (t - u)) le_rfl)
        Cv B' hCv hB hball (fun t ht => ?_) x y hxy
      · exact hh.trans (by linarith only [hCX])
      · have hq := barrier_gauge_one_ne_zero ht
        have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
          (by norm_num)
        have he := (barrierExtension_eventuallyEq phi hq).comp_tendsto
          ((continuous_const.prodMk continuous_id).tendsto t)
        refine ⟨bellmanDv phi (v, t), (bellman_hasDerivAt_second hd).congr_of_eventuallyEq he, ?_⟩
        exact (hbv _ hq).trans (by
          have hh := Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by linarith : alpha - 1 ≤ 0)
          simpa using mul_le_mul_of_nonneg_left hh hCv)
  refine ⟨D, hD, fun z w => ?_⟩
  have hX := barrier_position_increment h D (fun x y v hh => (hb x y v hh).1)
    w.1 z.1 z.2
  have hv := barrier_velocity_increment h D (fun x y X hh => (hb x y X hh).2)
    w.2 z.2 w.1
  grind

/-- The source's selected witness and its modulus are chosen before any coefficient field.
Thus both constants and the witness have only the source parameter dependencies. -/
theorem exists_bellman_barrier_with_modulus (lam Lam : ℝ) (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam) - 2 < alpha)
    (ha1 : alpha < 1) :
    ∃ phi : (ℝ × ℝ) → ℝ, ∃ c C : ℝ,
      IsBellmanHomogeneous alpha phi ∧ 0 < c ∧ (∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
        c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q) := by
  obtain ⟨hlo, hb⟩ := exists_bellman_barrier lam Lam hlam hLam
  obtain ⟨phi, c, hhom, hc, hbound⟩ := hb alpha ha ha1
  have ha0 : 0 < alpha := lt_of_le_of_lt (sub_nonneg.mpr hlo) ha
  obtain ⟨C, hC, hmod⟩ := barrier_coordinate_modulus hhom ha0 ha1
  exact ⟨phi, c, C, hhom, hc, hbound⟩

/-- Scalar kernels have probability mass. -/
theorem kernelXV_mass_one {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (t : NNReal) (z : Z): kernelXV E t z univ = 1 := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable MeasurableSet.univ,
    preimage_univ, fullspace_mass_one A E hE]

/-- Quadratic velocity moment with its sharp diffusion correction. -/
def velocitySecondBarrier (Lam v0 tau : ℝ) (p : Point) : ℝ :=
  (p.velocity 0-v0)^2+2*Lam*(tau-p.time)

/-- Raw smoothness supplies global continuity on the native point carrier. -/
theorem terminal_raw_continuous (W : Point → ℝ)
    (hW : ContDiff ℝ (⊤ : ℕ∞) (rawLift W)) : Continuous W := by
  exact hW.continuous.comp (KineticPoint.homeomorphProd 1).continuous_toFun

/-- Raw smoothness supplies all comparison slices. -/
theorem terminal_raw_regular (W : Point → ℝ)
    (hW : ContDiff ℝ (⊤ : ℕ∞) (rawLift W)) (p : Point) : IsSliceRegularAt W p := by
  apply IsSliceRegularAt.of_contDiffAt
  exact (hW.of_le (by norm_num)).contDiffAt

/-- A smooth polynomial times the conservation cutoff is an actual bounded datum. -/
def momentCutoff (g : EvolutionAmbientState 1 → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (N : ℕ) : BoundedBorel (EvolutionAmbientState 1) := by
  have hs := hg.mul (conservationDatum_smooth N).1
  have hc : HasCompactSupport (fun x => g x * conservationDatum N x) :=
    (conservationDatum_smooth N).2.mul_left
  refine ⟨fun x => g x * conservationDatum N x, hs.continuous.measurable, ?_⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs.continuous
  exact ⟨max C 0, le_max_right _ _, fun x =>
    (show |g x * conservationDatum N x| ≤ C from
      by simpa using hC x).trans (le_max_left _ _)⟩

/-- A nonnegative supersolution bounds compact-data classical terminal solutions.
The bounded-above difference uses the proved epsilon-Lyapunov comparison. -/
theorem terminal_polynomial_comparison {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (tau : ℝ) (F : BoundedBorel (EvolutionAmbientState 1)) (u W : Point → ℝ) (hu : IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) tau F u) (hc : Continuous W) (hr : ∀ p, IsSliceRegularAt W p) (hn : ∀ p, p.time ≤ tau → 0 ≤ W p) (hop : ∀ p, p.time ≤ tau →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) W p ≤ 0) (ht : ∀ p, p.time = tau → F (p.position, p.velocity) ≤ W p) (p0 : Point) (hp0 : p0.time ≤ tau): u p0 ≤ W p0 := by
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible
  have hs : ∀ p ∈ movingClosedSlab autonomousWholeDomain (fun _ => 0) p0.time tau,
      p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) tau :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hreg (p : Point) (hp : p ∈ movingActiveSlab autonomousWholeDomain
      (fun _ => 0) p0.time tau) :=
    ((isClassicalViscousTerminalSolution_zero_iff _ _ _ _ _ _ _).2 hu).isSliceRegularAt hΩ continuous_const ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C, -, hC⟩ := hu.1
  have h := growth_comparison hΩ continuous_const A.hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one
      (u := fun p => u p - W p)
    ⟨C, fun p hp => by
      have hb := hC p (hs p hp)
      have hh := hn p hp.2.1
      grind⟩
    ((hu.2.1.mono hs).sub hc.continuousOn)
    (fun p hp => (hreg p hp).sub (hr p))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (hr p),
        viscousTransportedOperator_zero, hu.2.2.2.1 p ⟨hp.2.1, hp.2.2⟩,
        viscousTransportedOperator_zero]
      linarith [hop p hp.2.1.le])
    (fun p hp htime => by
      rw [hu.2.2.2.2.1 p ⟨htime, by simpa [← htime] using hp.2.2⟩]
      grind)
    (fun p _ hf => by
      change p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) at hf
      rw [movingDomain_wholeSpace, frontier_univ] at hf
      exact False.elim hf)
  have hm : p0 ∈ movingClosedSlab autonomousWholeDomain (fun _ => 0) p0.time tau :=
    ⟨le_rfl, hp0, by
      change p0.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) p0.time)
      rw [movingDomain_wholeSpace, closure_univ]; trivial⟩
  grind

/-- Fatou transfers compact polynomial comparison to the unbounded terminal moment. -/
theorem terminal_polynomial_lintegral_le {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (g : EvolutionAmbientState 1 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : ∀ x, 0 ≤ g x) (W : Point → ℝ) (hc : Continuous W) (hr : ∀ p, IsSliceRegularAt W p) (tau : ℝ) (hn : ∀ p, p.time ≤ tau → 0 ≤ W p) (hop : ∀ p, p.time ≤ tau →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) W p ≤ 0) (ht : ∀ p, p.time = tau → g (p.position, p.velocity) = W p) (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) (hq : q.1.2.1 = tau):
    (∫⁻ x, ENNReal.ofReal (g x) ∂E.2.master q) ≤
      ENNReal.ofReal (W ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩) := by
  let f := fun N x => ENNReal.ofReal (momentCutoff g hg N x)
  have hlim (x) : liminf (fun N => f N x) atTop = ENNReal.ofReal (g x) := by
    have he : (fun N => f N x) =ᶠ[atTop] fun _ => ENNReal.ofReal (g x) := by
      filter_upwards [conservationDatum_eventually_one x] with N hN
      change ENNReal.ofReal (g x * conservationDatum N x) = _
      grind
    rw [Filter.liminf_congr he, liminf_const]
  rw [← lintegral_congr hlim]
  apply (lintegral_liminf_le (fun N => (momentCutoff g hg N).measurable.ennreal_ofReal)).trans
  refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
  apply (Filter.Eventually.of_forall (fun N => ?_)).frequently
  let : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (boundedBorel_integrable (momentCutoff g hg N) _) (Filter.Eventually.of_forall
    (fun x => mul_nonneg (hg0 x) (conservationDatum_bounds N x).1))]
  -- Comparison bounds the integral of every actual compact polynomial test.
  exact ENNReal.ofReal_le_ofReal (by
      -- The compact polynomial truncation is admitted by the realization.
      obtain ⟨u, hu, hrep, -⟩ := hE.1 tau (momentCutoff g hg N)
        ⟨hg.mul (conservationDatum_smooth N).1, (conservationDatum_smooth N).2.mul_left,
          subset_fullspaceStates tau _⟩
      let state : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
        ⟨q.1.2.2, q.2.2⟩
      have horder := hq ▸ q.2.1
      have he := integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
        q.1.1 tau horder state (momentCutoff g hg N) (momentCutoff g hg N).measurable
      have huq : u ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ =
          ∫ x, momentCutoff g hg N x ∂E.2.master q := by
        have hquery : evolutionQueryOfState autonomousWholeDomain (fun _ => 0)
            q.1.1 tau horder state = q := by
          apply Subtype.ext
          change (q.1.1, tau, q.1.2.2) = q.1
          rw [← hq]
        rw [hquery] at he
        exact (hrep q.1.1 horder state).trans ((hE.2.1 q.1.1 tau horder state (terminalStateDatum (momentCutoff g hg N))).trans he.symm)
      rw [← huq]
      apply terminal_polynomial_comparison A tau _ u W hu hc hr hn hop
        (fun p hp => ?_) _ horder
      change g (p.position, p.velocity) * conservationDatum N (p.position, p.velocity) ≤ W p
      rw [ht p hp]
      exact (mul_le_mul_of_nonneg_left (conservationDatum_bounds N _).2 (hn p hp.le)).trans
        (by simp))

/-- Quadratic transported position moment with its integrated diffusion correction. -/
def positionSecondBarrier (Lam X0 tau : ℝ) (p : Point) : ℝ :=
  (p.position 0-X0+(tau-p.time)*p.velocity 0)^2+
    (2/3)*Lam*(tau-p.time)^3

/-- Exact quadratic velocity computation for the physical kinetic operator. -/
theorem velocitySecondBarrier_operator (a : ℝ → ℝ → ℝ) (Lam v0 tau : ℝ)
    (p : Point) :
    forwardScalarOperator a (velocitySecondBarrier Lam v0 tau) p =
      -2*(Lam-a (p.position 0) (p.velocity 0)) := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  have ht : deriv (fun s => velocitySecondBarrier Lam v0 tau
      ⟨s, p.position, p.velocity⟩) p.time = -2*Lam := by
    apply HasDerivAt.deriv
    convert (hasDerivAt_const p.time ((p.velocity 0-v0)^2)).add
      (((hasDerivAt_const p.time tau).sub (hasDerivAt_id p.time)).const_mul
        (2*Lam)) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  have hx : deriv (fun x => velocitySecondBarrier Lam v0 tau
      ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) = 0 := by
    change deriv (fun _ => (p.velocity 0-v0)^2+2*Lam*(tau-p.time)) _ = 0
    simp
  have hv : deriv (fun v => velocitySecondBarrier Lam v0 tau
      ⟨p.time, p.position, fun _ => v⟩) = fun v => 2*(v-v0) := by
    funext v
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id v).sub_const v0).fun_pow 2).add_const
      (2*Lam*(tau-p.time)) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  rw [kineticTimeDerivative]
  have hvv : deriv (fun v => 2*(v-v0)) (p.velocity 0) = 2 := by
    simp
  grind

/-- The velocity polynomial is a supersolution under the pointwise upper bound. -/
theorem velocitySecondBarrier_operator_nonpos (a : ℝ → ℝ → ℝ)
    (Lam v0 tau : ℝ) (p : Point) (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (velocitySecondBarrier Lam v0 tau) p ≤ 0 := by
  rw [velocitySecondBarrier_operator]
  linarith

/-- Starting-point quadratic velocity value has the exact source constant. -/
theorem velocitySecondBarrier_start (Lam X0 v0 T : ℝ) :
    velocitySecondBarrier Lam v0 T ⟨0, fun _ => X0, fun _ => v0⟩ = 2*Lam*T := by
  simp [velocitySecondBarrier, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_add, sub_zero]

/-- Velocity second-moment barrier is nonnegative on its terminal past. -/
theorem velocitySecondBarrier_nonneg {Lam : ℝ} (hLam : 0 ≤ Lam)
    (v0 tau : ℝ) (p : Point) (ht : p.time ≤ tau) :
    0 ≤ velocitySecondBarrier Lam v0 tau p := by
  dsimp [velocitySecondBarrier]
  positivity

/-- The actual velocity terminal moment, with the polynomial's sharp start value. -/
theorem kernelXV_velocity_2_moment {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (z : Z) (T : NNReal):
    (∫⁻ w, ENNReal.ofReal ((w.2-z.2)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*Lam*T) := by
  let W := velocitySecondBarrier Lam z.2 T ∘ terminalPhysicalPoint
  let g := fun x : EvolutionAmbientState 1 => (x.1 0-z.2)^2
  -- Raw coordinate smoothness of the quadratic velocity barrier.
  have hw := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Vec 1 × Vec 1) =>
      (q.2.1 0-z.2)^2+2*Lam*(T-q.1))
    fun_prop
  rw [kernelXV, lintegral_map (by fun_prop) nativeToXV_measurable]
  simpa [W, wholeQuery, wholeSpaceQuery, terminalPhysicalPoint,
    nativeToXV, velocitySecondBarrier_start] using terminal_polynomial_lintegral_le A E hE g (by fun_prop)
    (fun x => sq_nonneg _) W (terminal_raw_continuous W hw)
    (terminal_raw_regular W hw) T
    (fun p hp => velocitySecondBarrier_nonneg ((A.hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2) z.2 T (terminalPhysicalPoint p) hp)
    (fun p hp => by
      rw [terminalPhysicalPoint_operator]
      exact velocitySecondBarrier_operator_nonpos A.a Lam z.2 T (terminalPhysicalPoint p)
        (A.bounds _ _).2)
    (fun p hp => by
      dsimp only [W]
      rw [← hp]
      -- Terminal velocity data of the quadratic polynomial.
      exact ((by simp [velocitySecondBarrier, mul_zero] : velocitySecondBarrier Lam z.2 (terminalPhysicalPoint p).time (terminalPhysicalPoint p) = ((terminalPhysicalPoint p).velocity 0-z.2)^2)).symm)
    (wholeQuery T z) rfl

/-- Exact quadratic position computation; transport cancels the time derivative. -/
theorem positionSecondBarrier_operator (a : ℝ → ℝ → ℝ) (Lam X0 tau : ℝ)
    (p : Point) :
    forwardScalarOperator a (positionSecondBarrier Lam X0 tau) p =
      -2*(Lam-a (p.position 0) (p.velocity 0))*(tau-p.time)^2 := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  have ht : deriv (fun s => positionSecondBarrier Lam X0 tau
      ⟨s, p.position, p.velocity⟩) p.time =
      -2*(p.position 0-X0+(tau-p.time)*p.velocity 0)*p.velocity 0-
        2*Lam*(tau-p.time)^2 := by
    have hs := (hasDerivAt_const p.time tau).sub (hasDerivAt_id p.time)
    apply HasDerivAt.deriv
    convert ((hs.mul_const (p.velocity 0)).const_add (p.position 0-X0)).fun_pow 2 |>.add
      ((hs.fun_pow 3).const_mul ((2/3)*Lam)) using 1 <;>
      ((try funext s); (try dsimp [positionSecondBarrier]); all_goals ring)
  have hx : deriv (fun x => positionSecondBarrier Lam X0 tau
      ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) =
      2*(p.position 0-X0+(tau-p.time)*p.velocity 0) := by
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id (p.position 0)).sub_const X0).add_const
      ((tau-p.time)*p.velocity 0)).fun_pow 2 |>.add_const
        ((2/3)*Lam*(tau-p.time)^3) using 1 <;>
      ((try funext s); (try dsimp [positionSecondBarrier]); all_goals ring)
  have hv : deriv (fun v => positionSecondBarrier Lam X0 tau
      ⟨p.time, p.position, fun _ => v⟩) =
      fun v => 2*(p.position 0-X0+(tau-p.time)*v)*(tau-p.time) := by
    funext v
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id v).const_mul (tau-p.time)).const_add
      (p.position 0-X0)).fun_pow 2 |>.add_const
        ((2/3)*Lam*(tau-p.time)^3) using 1 <;>
      ((try funext s); (try dsimp [positionSecondBarrier]); all_goals ring)
  have hvv : deriv (fun v => 2*(p.position 0-X0+(tau-p.time)*v)*(tau-p.time))
      (p.velocity 0) = 2*(tau-p.time)^2 := by
    apply HasDerivAt.deriv
    convert ((((hasDerivAt_id (p.velocity 0)).const_mul (tau-p.time)).const_add
      (p.position 0-X0)).const_mul 2).mul_const (tau-p.time) using 1 <;>
      ((try funext s); (try dsimp ); all_goals ring)
  rw [kineticTimeDerivative, ht, hx, hv, hvv]
  ring

/-- The position polynomial is a supersolution under the same upper bound. -/
theorem positionSecondBarrier_operator_nonpos (a : ℝ → ℝ → ℝ)
    (Lam X0 tau : ℝ) (p : Point) (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (positionSecondBarrier Lam X0 tau) p ≤ 0 := by
  rw [positionSecondBarrier_operator]
  nlinarith

/-- Starting-point quadratic position value has the integrated diffusion time power. -/
theorem positionSecondBarrier_start (Lam X0 v0 T : ℝ) :
    positionSecondBarrier Lam X0 T ⟨0, fun _ => X0, fun _ => v0⟩ =
      v0^2*T^2+(2/3)*Lam*T^3 := by
  simp [positionSecondBarrier]
  ring

/-- Position second-moment barrier is nonnegative on the same past. -/
theorem positionSecondBarrier_nonneg {Lam : ℝ} (hLam : 0 ≤ Lam)
    (X0 tau : ℝ) (p : Point) (ht : p.time ≤ tau) :
    0 ≤ positionSecondBarrier Lam X0 tau p := by
  dsimp [positionSecondBarrier]
  positivity

/-- The exact deterministic second-moment conditions, with constants 2 and 4/3. -/
theorem terminal_second_moments {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal):
    let E := fullSpaceEvolution A
    (∫⁻ w, ENNReal.ofReal ((w.2-z.2)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*Lam*T) ∧
    (∫⁻ w, ENNReal.ofReal ((w.1-z.1)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*z.2^2*T^2+4/3*Lam*T^3) := by
  let E := fullSpaceEvolution A
  have hE := fullSpaceEvolution_spec A
  refine ⟨kernelXV_velocity_2_moment A E hE z T, ?_⟩
  -- The actual position terminal moment, with the polynomial's sharp start value.
  have kernelXV_position_2_moment : (∫⁻ w, ENNReal.ofReal ((w.1-z.1)^2) ∂kernelXV E T z) ≤
        ENNReal.ofReal (z.2^2*T^2+(2/3)*Lam*T^3) := by
    let W := positionSecondBarrier Lam z.1 T ∘ terminalPhysicalPoint
    let g := fun x : EvolutionAmbientState 1 => (x.2 0-z.1)^2
    -- Raw coordinate smoothness of the quadratic position barrier.
    have hw := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Vec 1 × Vec 1) =>
        (q.2.2 0-z.1+(T-q.1)*q.2.1 0)^2+(2/3:ℝ)*Lam*(T-q.1)^3)
      fun_prop
    rw [kernelXV, lintegral_map (by fun_prop) nativeToXV_measurable]
    simpa [W, wholeQuery, wholeSpaceQuery, terminalPhysicalPoint,
      nativeToXV, positionSecondBarrier_start] using terminal_polynomial_lintegral_le A E hE g (by fun_prop)
      (fun x => sq_nonneg _) W (terminal_raw_continuous W hw)
      (terminal_raw_regular W hw) T
      (fun p hp => positionSecondBarrier_nonneg ((A.hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2) z.1 T (terminalPhysicalPoint p) hp)
      (fun p hp => by
        rw [terminalPhysicalPoint_operator]
        exact positionSecondBarrier_operator_nonpos A.a Lam z.1 T (terminalPhysicalPoint p)
          (A.bounds _ _).2)
      (fun p hp => by
        dsimp only [W]
        rw [← hp]
        -- Terminal position data of the quadratic polynomial.
        have positionSecondBarrier_terminal : positionSecondBarrier Lam z.1 (terminalPhysicalPoint p).time (terminalPhysicalPoint p) = ((terminalPhysicalPoint p).position 0-z.1)^2 := by
          simp [positionSecondBarrier, sub_self, zero_mul, add_zero, zero_pow
            (by norm_num : (3 : ℕ) ≠ 0), mul_zero]
        exact (positionSecondBarrier_terminal).symm)
      (wholeQuery T z) rfl
  apply (kernelXV_position_2_moment).trans
  apply ENNReal.ofReal_le_ofReal
  have hL := A.hlam.le.trans A.hLam
  have hh : 0 ≤ z.2^2*T^2+(2/3)*Lam*T^3 := by positivity
  linarith

/-- Both actual real second moments are integrable, rather than merely total integrals. -/
theorem terminal_second_moments_integrable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal):
    let E := fullSpaceEvolution A
    Integrable (fun w => (w.2-z.2)^2) (kernelXV E T z) ∧
      Integrable (fun w => (w.1-z.1)^2) (kernelXV E T z) := by
  have h := terminal_second_moments A z T
  constructor
  · apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.2-z.2)))).mp
    exact ne_of_lt (h.1.trans_lt ENNReal.ofReal_lt_top)
  · apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.1-z.1)))).mp
    exact ne_of_lt (h.2.trans_lt ENNReal.ofReal_lt_top)

/-- Subunit nonnegative powers are bounded by one plus their argument. -/
theorem subunit_rpow_le_one_add {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    x ^ p ≤ 1+x := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 hp0).trans (by linarith)
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hp1
    rw [Real.rpow_one] at h
    linarith

/-- Jensen's inequality for a fractional power, with integrability proved from the first moment. -/
theorem integral_subunit_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (f : Ω → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f mu)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun x => (f x)^p) mu ∧
      (∫ x, (f x)^p ∂mu) ≤ (∫ x, f x ∂mu)^p := by
  have hpow : Integrable (fun x => (f x)^p) mu := by
    apply Integrable.mono' ((integrable_const 1).add hfi)
      ((Real.continuous_rpow_const hp0).measurable.comp hf).aestronglyMeasurable
    filter_upwards with x
    change ‖(f x)^p‖ ≤ 1+f x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
    exact subunit_rpow_le_one_add hp0 hp1 (hf0 x)
  exact ⟨hpow, (Real.concaveOn_rpow hp0 hp1).le_map_integral
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (Eventually.of_forall hf0) hfi hpow⟩

/-- Fractional powers of displacement are controlled by their second moment. -/
theorem integral_abs_rpow_le_second {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (f : Ω → ℝ) (hf : Measurable f)
    (hfi : Integrable (fun x => (f x)^2) mu) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    Integrable (fun x => |f x|^a) mu ∧
      (∫ x, |f x|^a ∂mu) ≤ (∫ x, (f x)^2 ∂mu)^(a/2) := by
  have hp1 : a/2 ≤ 1 := by linarith
  have he (x : Ω) : ((f x)^2)^(a/2) = |f x|^a := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1
    ring
  simpa [he] using integral_subunit_rpow_le mu (fun x => (f x)^2)
    (hf.pow_const 2) (fun _ => sq_nonneg _) hfi (by linarith) hp1

/-- Actual canonical velocity fractional moments, with no moment hypothesis. -/
theorem terminal_velocity_fractional_moment {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2):
    let E := fullSpaceEvolution A
    Integrable (fun w => |w.2-z.2|^a) (kernelXV E T z) ∧
      (∫ w, |w.2-z.2|^a ∂kernelXV E T z) ≤ (2*Lam*T)^(a/2) := by
  let E := fullSpaceEvolution A
  let : IsProbabilityMeasure (kernelXV E T z) :=
    ⟨kernelXV_mass_one A E (fullSpaceEvolution_spec A) T z⟩
  have hi := (terminal_second_moments_integrable A z T).1
  obtain ⟨hfi, hle⟩ := integral_abs_rpow_le_second (kernelXV E T z)
    (fun w => w.2-z.2) (by fun_prop) hi ha0 ha2
  refine ⟨hfi, hle.trans ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) ?_ (by linarith)
  have h := (terminal_second_moments A z T).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun w => sq_nonneg (w.2-z.2)))] at h
  have hL := A.hlam.le.trans A.hLam
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Actual canonical position fractional moments, with no moment hypothesis. -/
theorem terminal_position_fractional_moment {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2):
    let E := fullSpaceEvolution A
    Integrable (fun w => |w.1-z.1|^a) (kernelXV E T z) ∧
      (∫ w, |w.1-z.1|^a ∂kernelXV E T z) ≤
        (2*z.2^2*T^2+4/3*Lam*T^3)^(a/2) := by
  let E := fullSpaceEvolution A
  let : IsProbabilityMeasure (kernelXV E T z) :=
    ⟨kernelXV_mass_one A E (fullSpaceEvolution_spec A) T z⟩
  have hi := (terminal_second_moments_integrable A z T).2
  obtain ⟨hfi, hle⟩ := integral_abs_rpow_le_second (kernelXV E T z)
    (fun w => w.1-z.1) (by fun_prop) hi ha0 ha2
  refine ⟨hfi, hle.trans ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) ?_ (by linarith)
  have h := (terminal_second_moments A z T).2
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun w => sq_nonneg (w.1-z.1)))] at h
  have hL := A.hlam.le.trans A.hLam
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- The source modulus controls signed endpoint differences using the actual kernel moments. -/
theorem deterministic_barrier_endpoint_of_modulus {lam Lam : ℝ} (alpha B : ℝ) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hB : 0 ≤ B) (Phi : Z → ℝ) (hPhi : Continuous Phi) (hmod : ∀ z w , |Phi z-Phi w| ≤
      B*(|z.1-w.1|^(alpha/3)+|z.2-w.2|^alpha)) (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (Y : ℝ):
    let E := fullSpaceEvolution A
    Integrable (fun w => Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)) (kernelXV E T z) ∧
      (∫ w, |Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)| ∂kernelXV E T z) ≤
        B*((2*z.2^2*T^2+4/3*Lam*T^3)^(alpha/6)+
          (2*Lam*T)^(alpha/2)) := by
  let E := fullSpaceEvolution A
  have hx := terminal_position_fractional_moment A z T
    (a := alpha/3) (by linarith) (by linarith)
  have hv := terminal_velocity_fractional_moment A z T ha0 (by linarith)
  let f := fun w : Z => Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)
  let g := fun w : Z => B*(|w.1-z.1|^(alpha/3)+|w.2-z.2|^alpha)
  have hf : Measurable f := by
    fun_prop
  have hb (w : Z) : |f w| ≤ g w := by
    grind
  have hgi : Integrable g (kernelXV E T z) := (hx.1.add hv.1).const_mul B
  have hfi : Integrable f (kernelXV E T z) := by
    apply hgi.mono' hf.aestronglyMeasurable
    simp_all
  refine ⟨hfi, ?_⟩
  have he : alpha/3/2 = alpha/6 := by ring
  apply (integral_mono hfi.abs hgi hb).trans
  rw [integral_const_mul]
  rw [integral_add hx.1 hv.1]
  simpa [he] using mul_le_mul_of_nonneg_left (add_le_add hx.2 hv.2) hB

/-- The source velocity restriction gives the cubic position moment scale. -/
theorem position_moment_scale_le {v M T Lam : ℝ} (hT : 0 ≤ T)
    (hv : |v| ≤ M*Real.sqrt T) :
    2*v^2*T^2+4/3*Lam*T^3 ≤ (2*M^2+4/3*Lam)*T^3 := by
  have hsq : v^2 ≤ M^2*T := by
    have h := mul_self_le_mul_self (abs_nonneg v) hv
    rwa [← pow_two, ← pow_two, sq_abs, mul_pow, Real.sq_sqrt hT] at h
  nlinarith

/-- The homogeneous Bellman barrier has a uniform endpoint bound under the velocity restriction.
The constant precedes the coefficient field, pole, terminal time and position shift. -/
theorem deterministic_barrier_endpoint_uniform
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {alpha : ℝ} {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (Y : ℝ),
      |z.2| ≤ M * Real.sqrt (T : ℝ) →
      let E := fullSpaceEvolution A
      Integrable (fun w : Z => bellmanOriginExtension phi (w.1 - Y, w.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2)) (kernelXV E T z) ∧
      (∫ w, |bellmanOriginExtension phi (w.1 - Y, w.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2)| ∂kernelXV E T z) ≤
        C * (T : ℝ) ^ (alpha / 2) := by
  obtain ⟨B, hB, hb⟩ := barrier_coordinate_modulus h ha ha1
  -- The origin-extension modulus yields the exact source uniform endpoint time power.
  -- The constant is fixed before the coefficient, pole, terminal time and spatial shift.
  let D := 2*M^2+4/3*Lam
  let C0 := B*(D^(alpha/6)+(2*Lam)^(alpha/2))
  have hL := hlam.le.trans hLam
  have hD : 0 ≤ D := by positivity
  have hC : 0 ≤ C0 := mul_nonneg hB (add_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg (by positivity) _))
  refine ⟨C0+1, by linarith, ?_⟩
  intro A z T Y hv
  have h := deterministic_barrier_endpoint_of_modulus
    alpha B ha.le ha1.le hB (bellmanOriginExtension phi) (h.origin_extension_continuous ha) hb A z T Y
  refine ⟨h.1, h.2.trans ?_⟩
  have hp : 0 ≤ 2*z.2^2*T^2+4/3*Lam*T^3 := by
    positivity
  have he : (T^3)^(alpha/6) = (T : ℝ)^(alpha/2) := (Real.rpow_natCast_mul T.property 3 (alpha/6)).symm.trans
      (congrArg (fun a => (T : ℝ)^a) (by ring))
  have hpos : (D*(T : ℝ)^(3 : ℕ))^(alpha/6) = D^(alpha/6)*(T : ℝ)^(alpha/2) :=
    (Real.mul_rpow hD (pow_nonneg T.property 3)).trans
      (congrArg (fun a => D^(alpha/6)*a) he)
  have hvel : (2*Lam*(T : ℝ))^(alpha/2) = (2*Lam)^(alpha/2)*(T : ℝ)^(alpha/2) :=
    Real.mul_rpow (by positivity) T.property
  calc
    _ ≤ B*((D*T^3)^(alpha/6)+(2*Lam*T)^(alpha/2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow hp (position_moment_scale_le T.property hv)
    (show 0 ≤ alpha/6 by linarith)) le_rfl) hB
    _ = C0*T^(alpha/2) := by
      rw [hpos, hvel]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg T.property _)

/-- Position-only convolution, leaving the velocity coordinate fixed. -/
def positionConvolution (eta : ℝ → ℝ) (Phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ X, eta (q.1 - X) * Phi (X, q.2)

/-- The positive position smoothing radius tends to zero. -/
def barrierMollifierRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Every smoothing radius is strictly positive. -/
theorem barrierMollifierRadius_pos (n : ℕ) : 0 < barrierMollifierRadius n := by
  dsimp only [barrierMollifierRadius]
  positivity

/-- The source position bump at the actual shrinking radius. -/
def barrierMollifierBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨barrierMollifierRadius n / 2, barrierMollifierRadius n,
    half_pos (barrierMollifierRadius_pos n), half_lt_self (barrierMollifierRadius_pos n)⟩

/-- The actual nonnegative normalized smooth position mollifier. -/
def barrierMollifier (n : ℕ) : ℝ → ℝ := (barrierMollifierBump n).normed volume

/-- A compact smooth approximate-identity kernel at any fixed positive scale. -/
def IsNonnegativeUnitSmoothMollifier (eta : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
    (∀ X, 0 ≤ eta X) ∧ (∫ X, eta X) = 1

/-- Every sequence member satisfies the mollifier conditions. -/
theorem barrierMollifier_spec (n : ℕ) : IsNonnegativeUnitSmoothMollifier (barrierMollifier n) :=
  ⟨(barrierMollifierBump n).contDiff_normed,
    (barrierMollifierBump n).hasCompactSupport_normed,
    (barrierMollifierBump n).nonneg_normed, (barrierMollifierBump n).integral_normed⟩

/-- The actual source singular-weight regularization at the n-th position scale. -/
def regularizedBarrierWeight (alpha : ℝ) (n : ℕ) : Z → ℝ :=
  positionConvolution (barrierMollifier n) (fun q => bellmanGauge q ^ (alpha - 2))

/-- Extended Fatou passes quantitative finite bounds without removing singular atoms. -/
theorem singular_fatou_of_real_bounds {W : Type*} [MeasurableSpace W]
    (mu : Measure W) (f : ℕ → W → ENNReal) (F : W → ENNReal)
    (hm : ∀ n, Measurable (f n))
    (hp : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (F w)))
    (b : ℕ → ℝ) (B : ℝ) (hb : Tendsto b atTop (𝓝 B))
    (hi : ∀ n, (∫⁻ w, f n w ∂mu) ≤ ENNReal.ofReal (b n)) :
    (∫⁻ w, F w ∂mu) ≤ ENNReal.ofReal B := by
  rw [← funext (fun w => (hp w).liminf_eq)]
  apply (lintegral_liminf_le hm).trans
  exact (liminf_le_liminf (Eventually.of_forall hi)).trans_eq ((ENNReal.continuous_ofReal.tendsto B).comp hb).liminf_eq

end KineticAleksandrovChallenge
