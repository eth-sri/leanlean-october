module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable
public import HypoellipticAleksandrov.Autonomous.BellmanDvvSmul
public import HypoellipticAleksandrov.Bellman.BarrierReferenceAxisIncrement
public import HypoellipticAleksandrov.Autonomous.PositionConvolutionVelocityHasDerivAt
public import HypoellipticAleksandrov.Autonomous.SingularFatouOfRealBounds
public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.Autonomous.EnlargedPositionVisitMassPowerSumDecayLe
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Autonomous.ReconstructionIntervalAbsLe
public import HypoellipticAleksandrov.Occupation.PotentialEqIntegralIoi

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology Convolution Classical ProbabilityTheory MatrixOrder

namespace KineticAleksandrovChallenge

/-- Both actual velocity derivatives commute with position convolution, including at v=0. -/
theorem barrier_position_convolution_velocity_jets {alpha : ℝ} {Phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) (X v : ℝ) :
    HasDerivAt (fun w => positionConvolution eta (bellmanOriginExtension Phi) (X, w))
      (positionConvolution eta (bellmanDv Phi) (X, v)) v ∧
    HasDerivAt (fun w => positionConvolution eta (bellmanDv Phi) (X, w))
      (positionConvolution eta (bellmanDvv Phi) (X, v)) v := by
  obtain ⟨_, _, ⟨Cv, hCv, hbv⟩, ⟨Cvv, hCvv, hbvv⟩⟩ := h.origin_jet_bounds
  have hmv := measurable_of_continuousOn_compl_singleton (0, 0)
    (h.directional_contDiffOn (0, 1)).continuousOn
  constructor
  · apply position_convolution_velocity_hasDerivAt eta heta _ _ X v
      ((h.origin_extension_continuous ha).comp
        (continuous_id.prodMk continuous_const)).locallyIntegrable
      hmv ((alpha - 1) / 3) Cv (by linarith)
      (fun Y hY w => barrier_position_fiber_bound (alpha - 1) (by linarith)
        _ Cv hCv hbv Y w hY)
    · intro Y hY w
      have hq : (Y, w) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
      exact (bellman_hasDerivAt_second ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
        (by norm_num))).congr_of_eventuallyEq
        ((barrierExtension_eventuallyEq Phi hq).comp_tendsto
          ((continuous_const.prodMk continuous_id).tendsto w))
    · intro w
      exact (h.origin_extension_continuous ha).measurable.comp
        (measurable_id.prodMk measurable_const)
  · apply position_convolution_velocity_hasDerivAt eta heta _ _ X v
      (barrier_velocity_fibers_locallyIntegrable h ha ha1 v).1
      (measurable_of_continuousOn_compl_singleton (0, 0) h.dvv_continuousOn) ((alpha - 2) / 3) Cvv (by linarith)
      (fun Y hY w => barrier_position_fiber_bound (alpha - 2) (by linarith)
        _ Cvv hCvv hbvv Y w hY)
    · intro Y hY w
      have hq : (Y, w) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
      have hd := ((h.directional_contDiffOn (0, 1)).contDiffAt
        (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt (by norm_num)
      exact bellman_hasDerivAt_second hd
    · intro w
      exact hmv.comp (measurable_id.prodMk measurable_const)

/-- The convolution is the ordinary scalar convolution of each position fiber. -/
theorem positionConvolution_eq (eta : ℝ → ℝ) (Phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) :
    positionConvolution eta Phi q =
      ((fun X => Phi (X, q.2)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] eta) q.1 := by
  unfold positionConvolution convolution
  congr 1
  funext X
  exact mul_comm _ _

/-- Each actual position derivative fiber is locally integrable on the full position line. -/
theorem barrier_dx_fiber_locallyIntegrable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1) (v : ℝ) :
    LocallyIntegrable (fun X => bellmanDx phi (X, v)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hRb⟩ := hK.isBounded.exists_pos_norm_lt
  apply (barrier_jet_fiber_integrable h ha ha1 v (-R) R).1.mono_set
  intro x hx
  have hh := hRb x hx
  rw [Real.norm_eq_abs] at hh
  exact abs_le.mp hh.le

/-- A continuous function with a locally integrable derivative off zero has no point defect. -/
theorem singular_line_weak_derivative (f g : ℝ → ℝ) (hf : Continuous f)
    (hg : LocallyIntegrable g volume) (hd : ∀ x , x ≠ 0 → HasDerivAt f (g x) x)
    (test : ℝ → ℝ) (ht : ContDiff ℝ 1 test) (hs : HasCompactSupport test) :
    (∫ x, f x * deriv test x) = -(∫ x, g x * test x) := by
  have h1 := hg.integrable_smul_right_of_hasCompactSupport ht.continuous hs
  have h2 := (hf.locallyIntegrable (μ := volume)).integrable_smul_right_of_hasCompactSupport
    (ht.continuous_deriv (by norm_num)) hs.deriv
  simp at h1 h2
  let H := fun x => f x * test x
  let D := fun x => g x * test x + f x * deriv test x
  have hD : Integrable D volume := h1.add h2
  have hH := hf.mul ht.continuous
  have hHk : HasCompactSupport H := hs.mul_left
  have hdH (x : ℝ) (hx : x ≠ 0) :=
    (hd x hx).mul ((ht.differentiable (by norm_num) x).hasDerivAt)
  have he := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hD
  rw [compl_Iic, integral_Iic_of_hasDerivAt_of_tendsto
    (hH.continuousAt.continuousWithinAt )
    (fun x hx => hdH x hx.ne) hD.integrableOn
    (hHk.is_zero_at_infty.mono_left atBot_le_cocompact), integral_Ioi_of_hasDerivAt_of_tendsto
    (hH.continuousAt.continuousWithinAt )
    (fun x hx => hdH x hx.ne') hD.integrableOn
    (hHk.is_zero_at_infty.mono_left atTop_le_cocompact)] at he
  have hz : (∫ x, D x) = 0 := by linarith
  rw [integral_add h1 h2] at hz
  linarith

/-- The actual position convolution moves its derivative onto the source jet even at v=0. -/
theorem barrier_position_fiber_weak_dx {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (v : ℝ) (test : ℝ → ℝ) (ht : ContDiff ℝ 1 test) (hs : HasCompactSupport test) :
    (∫ X, bellmanOriginExtension phi (X, v) * deriv test X) =
      -(∫ X, bellmanDx phi (X, v) * test X) := by
  apply singular_line_weak_derivative _ _
    ((h.origin_extension_continuous ha).comp (continuous_id.prodMk continuous_const))
    (barrier_dx_fiber_locallyIntegrable h ha ha1 v) ?_ test ht hs
  intro X hX
  have hq : (X, v) ∈ bellmanPuncturedSet := fun he => hX (congrArg Prod.fst he)
  exact (bellman_hasDerivAt_first ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num))).congr_of_eventuallyEq
    ((barrierExtension_eventuallyEq phi hq).comp_tendsto
      ((continuous_id.prodMk continuous_const).tendsto X))

/-- The position derivative of the convolution equals the convolved actual source jet. -/
theorem barrier_position_convolution_position_jet {alpha : ℝ} {Phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) (X v : ℝ) :
    HasDerivAt (fun w => positionConvolution eta (bellmanOriginExtension Phi) (w, v))
      (positionConvolution eta (bellmanDx Phi) (X, v)) X := by
  have hf : LocallyIntegrable (fun Y => bellmanOriginExtension Phi (Y, v)) volume :=
    ((h.origin_extension_continuous ha).comp
      (continuous_id.prodMk continuous_const)).locallyIntegrable
  have hd := HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf heta.2.1 (heta.1.of_le (by norm_cast)) X
  have ht : ContDiff ℝ 1 (fun Y => eta (X - Y)) :=
    (heta.1.of_le (by norm_cast)).comp (contDiff_const.sub contDiff_id)
  have hw := barrier_position_fiber_weak_dx h ha ha1 v _ ht (heta.2.1.comp_homeomorph (Homeomorph.subLeft X))
  simp [deriv_comp_const_sub, mul_neg, integral_neg] at hw
  have he : positionConvolution (deriv eta) (bellmanOriginExtension Phi) (X, v) =
      positionConvolution eta (bellmanDx Phi) (X, v) := by
    dsimp only [positionConvolution]
    grind
  have hefun : ((fun Y => bellmanOriginExtension Phi (Y, v))
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] eta) =
      (fun w => positionConvolution eta (bellmanOriginExtension Phi) (w, v)) :=
    funext fun w => (positionConvolution_eq eta _ (w, v)).symm
  rwa [hefun, ← positionConvolution_eq (deriv eta) _ (X, v), he] at hd

/-- Regularity and the scalar forward-operator inequality for any actual source barrier.
The conclusion displays `v ∂X + a(X,v) ∂vv` without introducing another PDE interface. -/
theorem barrier_position_regularization_of_positive_degree
    {lam Lam alpha c : ℝ} {Phi : (ℝ × ℝ) → ℝ}
    (ha : 0 < alpha) (ha1 : alpha < 1) (h : IsBellmanHomogeneous alpha Phi)
    (hbound : ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b Phi q)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) :
    ∀ (A : SmoothAutonomous lam Lam) Y (q : ℝ × ℝ),
        c * positionConvolution eta (fun w => bellmanGauge w ^ (alpha - 2))
          (q.1 - Y, q.2) ≤
        q.2 * deriv (fun X =>
          positionConvolution eta (bellmanOriginExtension Phi) (X - Y, q.2)) q.1 +
        A.a q.1 q.2 * deriv (deriv (fun v =>
          positionConvolution eta (bellmanOriginExtension Phi) (q.1 - Y, v))) q.2 := by
  refine ?_
  intro A Y q
  have he : deriv (fun v =>
      positionConvolution eta (bellmanOriginExtension Phi) (q.1 - Y, v)) =
      (fun v => positionConvolution eta (bellmanDv Phi) (q.1 - Y, v)) := by
    funext v
    exact (barrier_position_convolution_velocity_jets h ha ha1 eta heta (q.1 - Y) v).1.deriv
  rw [he, (barrier_position_convolution_velocity_jets h ha ha1 eta heta
    (q.1 - Y) q.2).2.deriv]
  have hxe : deriv (fun X =>
      positionConvolution eta (bellmanOriginExtension Phi) (X - Y, q.2)) q.1 =
      positionConvolution eta (bellmanDx Phi) (q.1 - Y, q.2) := by
    simpa [Function.comp_def, id_eq] using ((barrier_position_convolution_position_jet h ha ha1 eta heta (q.1 - Y) q.2).comp q.1 ((hasDerivAt_id q.1).sub_const Y)).deriv
  rw [hxe]
  -- The coefficient is held at the evaluation point while integrating the source inequality.
  -- This is an inequality for the convolved actual source jets, without any derivative of `a`.
  have hiX := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_dx_fiber_locallyIntegrable h ha ha1 q.2) (q.1 - Y)
  have hivv := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_velocity_fibers_locallyIntegrable h ha ha1 q.2).2 (q.1 - Y)
  have hiw := position_kernel_integrable eta _ heta.1.continuous heta.2.1
    (barrier_weight_fiber_locallyIntegrable alpha ha ha1 q.2) (q.1 - Y)
  have hh := integral_mono_ae (hiw.const_mul c)
    ((hiX.const_mul q.2).add (hivv.const_mul (A.a q.1 q.2))) ?_
  · simpa [positionConvolution, integral_add (hiX.const_mul q.2)
      (hivv.const_mul (A.a q.1 q.2)), integral_const_mul] using hh
  · filter_upwards [volume.ae_ne 0] with X hX
    have hi := mul_le_mul_of_nonneg_left (hbound (X, q.2) (fun he => hX (congrArg Prod.fst he)) (A.a q.1 q.2) (A.bounds q.1 q.2)) (heta.2.2.1 (q.1 - Y - X))
    dsimp only [bellmanOperator] at hi
    simpa [mul_add, mul_left_comm] using hi

/-- The physical scalar spatial generator, with the source sign and coordinate convention. -/
def physicalSpatialOperator (a : ℝ → ℝ → ℝ) (f : Z → ℝ) (z : Z) : ℝ :=
  z.2 * deriv (fun X => f (X, z.2)) z.1 +
    a z.1 z.2 * deriv (deriv (fun v => f (z.1, v))) z.2

/-- A fixed unit inner radius and two-unit outer radius cutoff. -/
def barrierCutoffBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The same scalar cutoff is used on the two different kinetic scales. -/
def barrierCutoff : ℝ → ℝ := barrierCutoffBump

/-- The physical rectangular cutoff, centered at the barrier's position singularity. -/
def barrierRectCutoff (Y R : ℝ) (z : ℝ × ℝ) : ℝ :=
  barrierCutoff ((z.1 - Y) / R ^ 3) * barrierCutoff (z.2 / R)

/-- The literal scalar cutoff equals one throughout its inner unit interval. -/
theorem barrierCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : barrierCutoff x = 1 := by
  apply barrierCutoffBump.one_of_mem_closedBall
  aesop

/-- At every physical point, the expanding kinetic cutoff is eventually exactly one. -/
theorem barrierRectCutoff_eventually_one (Y : ℝ) (z : Z) :
    ∀ᶠ n : ℕ in atTop, barrierRectCutoff Y (n + 1) z = 1 := by
  have hn : ∀ᶠ n : ℕ in atTop, max |z.1 - Y| |z.2| ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hn] with n hn
  have hR0 : 0 < (n : ℝ) + 1 := by positivity
  have hcube : n + 1 ≤ ((n : ℝ) + 1) ^ 3 := by
    have hh := mul_nonneg hR0.le (show 0 ≤ ((n : ℝ) + 1) ^ 2 - 1 by nlinarith)
    linarith
  have hx' : |(z.1 - Y) / (n + 1) ^ 3| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 3), div_le_iff₀ (pow_pos hR0 3), one_mul]
    exact (le_max_left _ _).trans (hn.trans ((by linarith : (n : ℝ) ≤ n + 1).trans hcube))
  have hv' : |z.2 / (n + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0, one_mul]
    exact (le_max_right _ _).trans (hn.trans (by linarith))
  simp [barrierRectCutoff, barrierCutoff_eq_one hx', barrierCutoff_eq_one hv', one_mul]

/-- The fixed cutoff is C∞. -/
theorem barrierCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) barrierCutoff :=
  barrierCutoffBump.contDiff

/-- The literal rectangular cutoff is continuous on the physical plane. -/
theorem barrierRectCutoff_continuous (Y R : ℝ) : Continuous (barrierRectCutoff Y R) :=
  (barrierCutoff_contDiff.continuous.comp
    ((continuous_fst.sub continuous_const).div_const _)).mul
      (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))

/-- The cutoff takes values in the source unit interval. -/
theorem barrierCutoff_bounds (x : ℝ) : 0 ≤ barrierCutoff x ∧ barrierCutoff x ≤ 1 :=
  ⟨barrierCutoffBump.nonneg, barrierCutoffBump.le_one⟩

/-- The rectangular cutoff remains between zero and one. -/
theorem barrierRectCutoff_bounds (Y R : ℝ) (z : ℝ × ℝ) :
    0 ≤ barrierRectCutoff Y R z ∧ barrierRectCutoff Y R z ≤ 1 := ⟨mul_nonneg (barrierCutoff_bounds _).1 (barrierCutoff_bounds _).1,
    (mul_le_mul (barrierCutoff_bounds _).2 (barrierCutoff_bounds _).2
      (barrierCutoff_bounds _).1 zero_le_one).trans_eq (one_mul _)⟩

/-- Actual integrable endpoint tests converge under the expanding kinetic cutoff. -/
theorem barrierRectCutoff_integral_tendsto (mu : Measure Z) (f : Z → ℝ)
    (hf : Measurable f) (hi : Integrable f mu) (Y : ℝ) :
    Tendsto (fun n : ℕ => ∫ z, barrierRectCutoff Y (n + 1) z * f z ∂mu)
      atTop (𝓝 (∫ z, f z ∂mu)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => |f z|)
  · intro n
    have hc : Continuous (barrierRectCutoff Y (n + 1)) := (barrierCutoff_contDiff.continuous.comp
        ((continuous_fst.sub continuous_const).div_const _)).mul
          (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))
    fun_prop
  · exact hi.abs
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (barrierRectCutoff_bounds _ _ _).1]
    simpa using mul_le_mul_of_nonneg_right
      (barrierRectCutoff_bounds Y (n + 1) z).2 (abs_nonneg (f z))
  · filter_upwards with z
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y z] with n hn
    grind

/-- The physical position-velocity order is the swapped native scalar order. -/
def physicalStateCLE : EvolutionAmbientState 1 ≃L[ℝ] Z :=
  (scalarToVecOneContinuousLinearEquiv.symm.prodCongr
    scalarToVecOneContinuousLinearEquiv.symm).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

/-- The physical spatial generator agrees with the established physical operator. -/
theorem physicalSpatialOperator_eq_forward (a : ℝ → ℝ → ℝ) (f : Z → ℝ)
    (p : Point) :
    physicalSpatialOperator a f (p.position 0, p.velocity 0) =
      forwardScalarOperator a (fun q => f (q.position 0, q.velocity 0)) p := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar,
    kineticVelocityHessian_scalar]
  have ht : kineticTimeDerivative (fun q => f (q.position 0, q.velocity 0)) p = 0 := by
    change deriv (fun _ => f (p.position 0, p.velocity 0)) p.time = 0
    simp
  rw [ht]
  dsimp only [physicalSpatialOperator]
  ring

/-- Native compact spatial tests have exactly the physical generator after coordinate exchange. -/
theorem physicalSpatialOperator_eq_native (a : ℝ → ℝ → ℝ) (f : Z → ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (fun q => f (nativeToXV (q.position, q.velocity))) p =
      physicalSpatialOperator a f (p.velocity 0, p.position 0) := (terminalPhysicalPoint_operator a
    (fun q => f (q.position 0, q.velocity 0)) p).trans
      (physicalSpatialOperator_eq_forward a f (terminalPhysicalPoint p)).symm

/-- A physical compact C² spatial test gives a native bounded Borel terminal datum. -/
def physicalCompactDatum (f : Z → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    BoundedBorel (EvolutionAmbientState 1) := by
  let C := (hf.bounded_above_of_compact_support hc).choose
  have hb := (hf.bounded_above_of_compact_support hc).choose_spec
  refine ⟨f ∘ nativeToXV, hf.measurable.comp nativeToXV_measurable,
    max C 0, le_max_right _ _, fun x => ?_⟩
  have hh : |f (nativeToXV x)| ≤ C := by
    simpa only [Real.norm_eq_abs] using hb (nativeToXV x)
  exact hh.trans (le_max_left _ _)

/-- Compact physical C² tests retain native joint regularity. -/
theorem physicalCompactDatum_contDiff (f : Z → ℝ) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : ContDiff ℝ 2 (physicalCompactDatum f hf.continuous hc) := by
  have he : (physicalCompactDatum f hf.continuous hc : EvolutionAmbientState 1 → ℝ) =
      f ∘ physicalStateCLE := rfl
  rw [he]
  exact hf.comp physicalStateCLE.contDiff

/-- Compact physical support remains compact under the native coordinate equivalence. -/
theorem physicalCompactDatum_hasCompactSupport (f : Z → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : HasCompactSupport (physicalCompactDatum f hf hc) := by
  have he : (physicalCompactDatum f hf hc : EvolutionAmbientState 1 → ℝ) =
      f ∘ physicalStateCLE.toHomeomorph := rfl
  rw [he]
  exact hc.comp_homeomorph physicalStateCLE.toHomeomorph

/-- The literal scalar kinetic operator of a C² function is continuous. -/
theorem continuous_transportedOperator_c2 {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {f : EvolutionVec 1 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f) := by
  have hd (v : EvolutionVec 1) : ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
    contDiffOn_univ.mp
      ((hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).clm_apply contDiffOn_const)
  have hdd (v w : EvolutionVec 1) :
      Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x w) :=
    (contDiffOn_univ.mp
      (((hd v).contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).clm_apply
        contDiffOn_const) : ContDiff ℝ 0 _).continuous
  refine ((hd basisT).continuous.add ?_).add ?_
  · apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((evolutionCoefficient_smooth A) i j).comp
      (evolutionProdCLE 1).contDiff).continuous.mul (hdd (basisV j) (basisV i))
  · apply continuous_finsetSum
    intro i _
    exact (((contDiff_pi.mp (identityDrift_smooth 1)) i).comp
      (diffusedCoord 1).contDiff).continuous.mul (hd (basisZ i)).continuous

/-- Outside a test's closed support all terms of its actual operator vanish. -/
theorem transportedOperator_eq_zero_of_notMem_tsupport_one {f : EvolutionVec 1 → ℝ}
    {x : EvolutionVec 1} (hx : x ∉ tsupport f) (B : FullKineticCoefficient 1)
    (b : Vec 1 → Vec 1) : transportedOperator B b f x = 0 := by
  simp [transportedOperator, (fderiv_of_notMem_tsupport ℝ hx), (fderiv_of_notMem_tsupport ℝ (fun h => hx (tsupport_fderiv_apply_subset ℝ (basisV 0) h))),
    mul_zero]

/-- An actual compact C² native spatial test has a continuous compactly supported generator. -/
theorem compact_spatial_generator {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (F : EvolutionAmbientState 1 → ℝ) (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    Continuous (fun x : EvolutionAmbientState 1 =>
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩) ∧
    HasCompactSupport (fun x : EvolutionAmbientState 1 =>
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩) := by
  let f := fun q : Point => F (q.position, q.velocity)
  let π := fun x => (diffusedCoord 1 x, transportedCoord 1 x)
  let fraw := fun x => F (π x)
  have hfraw := hF.comp
    ((diffusedCoord 1).contDiff.prodMk (transportedCoord 1).contDiff)
  have hfeq : f ∘ evolutionHomeomorph 1 = fraw := by
    rfl
  let H := fun x : EvolutionAmbientState 1 =>
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f ⟨0, x.1, x.2⟩
  let x0 := fun x => (evolutionProdCLE 1).symm (0, x)
  have hHeq : H = (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) fraw)
      ∘ x0 := by
    funext x
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a)
      (b := identityDrift 1) (x := x0 x) (by rw [hfeq]; exact hfraw.contDiffAt)
    rw [hfeq] at hh
    have hx : evolutionHomeomorph 1 (x0 x) = ⟨0, x.1, x.2⟩ := by
      simp [x0, evolutionHomeomorph]
      rfl
    grind
  have hHc : Continuous H := by
    rw [hHeq]
    exact (continuous_transportedOperator_c2 A hfraw).comp ((evolutionProdCLE 1).symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hHk : HasCompactSupport H := by
    apply hc.of_isClosed_subset (isClosed_tsupport H)
    apply closure_minimal ?_ (isClosed_tsupport F)
    intro x hx
    by_contra hn
    have hnx : x0 x ∉ tsupport fraw := by
      intro hh
      have hhit := tsupport_comp_subset_preimage F ((diffusedCoord 1).continuous.prodMk (transportedCoord 1).continuous) hh
      aesop
    have hz := transportedOperator_eq_zero_of_notMem_tsupport_one hnx
      (evolutionCoefficient A.a) (identityDrift 1)
    simp_all
  grind

/-- A compact physical C² test has a continuous compactly supported physical generator. -/
theorem physicalSpatialOperator_continuous_compact {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (f : Z → ℝ) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    Continuous (physicalSpatialOperator A.a f) ∧
      HasCompactSupport (physicalSpatialOperator A.a f) := by
  let F := physicalCompactDatum f hf.continuous hc
  have hh := compact_spatial_generator A F
    (physicalCompactDatum_contDiff f hf hc) (physicalCompactDatum_hasCompactSupport f _ hc)
  let H := fun x : EvolutionAmbientState 1 => transportedForwardOperator (evolutionCoefficient
    A.a) (identityDrift 1)
    (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩
  have he : physicalSpatialOperator A.a f = H ∘ physicalStateCLE.symm := by
    funext q
    exact (physicalSpatialOperator_eq_native A.a f
      ⟨0, fun _ => q.2, fun _ => q.1⟩).symm
  rw [he]
  exact ⟨hh.1.comp physicalStateCLE.symm.continuous,
    hh.2.comp_homeomorph physicalStateCLE.symm.toHomeomorph⟩

/-- Every compact physical generator is integrable for the finite actual occupation measure. -/
theorem physicalSpatialOperator_occupation_integrable {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (f : Z → ℝ) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (E : FullSpaceEvolution) (z : Z) (T : ℝ) :
    Integrable (physicalSpatialOperator A.a f) (physicalOccupationMeasure E z T) := by
  obtain ⟨hL, hcL⟩ := physicalSpatialOperator_continuous_compact A f hf hc
  obtain ⟨C, hb⟩ := hL.bounded_above_of_compact_support hcL
  apply (integrable_const C).mono' hL.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall hb

/-- Literal position, second velocity and cross velocity errors of the rectangular cutoff. -/
def barrierRectError (a : ℝ → ℝ → ℝ) (f : Z → ℝ) (Y R : ℝ) (z : Z) : ℝ :=
  z.2 * (deriv barrierCutoff ((z.1 - Y) / R ^ 3) / R ^ 3) *
    barrierCutoff (z.2 / R) * f z +
  a z.1 z.2 * barrierCutoff ((z.1 - Y) / R ^ 3) *
    (deriv (deriv barrierCutoff) (z.2 / R) / R ^ 2) * f z +
  2 * a z.1 z.2 * barrierCutoff ((z.1 - Y) / R ^ 3) *
    (deriv barrierCutoff (z.2 / R) / R) * deriv (fun v => f (z.1, v)) z.2

/-- The conservative full-space kernel gives occupation mass exactly equal to elapsed time. -/
theorem physicalOccupationMeasure_mass_eq {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (z : Z) (T : ℝ): physicalOccupationMeasure E z T univ = ENNReal.ofReal T := by
  rw [physicalOccupationMeasure_apply _ _ _ _ MeasurableSet.univ]
  simp [kernelXV_mass_one A E hE, lintegral_const, one_mul,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]

open Matrix in
/-- Slice regularity is preserved by negation. -/
theorem IsSliceRegularAt.neg {n : ℕ} {u : KineticPoint n → ℝ} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) : IsSliceRegularAt (fun q => -u q) p :=
  ⟨hu.time.neg, hu.position.neg, hu.velocity.neg⟩

/-- A continuous homogeneous weak solution is pointwise smooth on its open domain. -/
theorem homogeneous_weak_contDiffOn {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) {U : Set (EvolutionVec 1)} (hU : IsOpen U) {u : EvolutionVec 1 → ℝ} (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      u (fun _ => 0)) (hc : ContinuousOn u U):
    ContDiffOn ℝ (⊤ : ℕ∞) u U := by
  obtain ⟨f, hf, hae⟩ := homogeneous_weak_smooth_representative A hU hu
  exact hf.congr (fun x hx => (Measure.eqOn_open_of_ae_eq hae hU hc hf.continuousOn) hx)

/-- The zero extension is continuous at terminal points for every bounded signed source. -/
theorem continuousAt_duhamelPotential_terminal {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (T : ℝ) (p : KineticPoint d) (hp : p.time = T) :
    ContinuousAt (duhamelPotential K T g) p := by
  rw [ContinuousAt, duhamelPotential_eq_zero_of_terminal_le K T g p hp.ge]
  -- Signed bounded potentials tend to zero at every point of the terminal face.
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hbound : Continuous (fun q : KineticPoint d => |T - q.time| * M) :=
    (continuous_const.sub continuous_time).abs.mul continuous_const
  have hzero : Tendsto (fun q : KineticPoint d => |T - q.time| * M) (𝓝 p) (𝓝 0) := by
    simpa only [hp, sub_self, abs_zero, zero_mul] using (hbound.continuousAt (x := p)).tendsto
  apply squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hzero
  rw [Real.norm_eq_abs]
  exact abs_duhamelPotential_le_abs_time K g M hM hgb q T

/-- The actual source integral is additive for signed bounded Borel data. -/
theorem duhamelSourceIntegral_add_bounded {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (f g : KineticPoint d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M N : ℝ) (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
    (q : EvolutionQuery Ω γ) :
    duhamelSourceIntegral K (fun p => f p + g p) q =
      duhamelSourceIntegral K f q + duhamelSourceIntegral K g q := by
  have hm : Measurable (fun w : EvolutionAmbientState d =>
      (⟨q.1.2.1, w.1, w.2⟩ : KineticPoint d)) :=
    (KineticPoint.measurable_equivProd_symm d).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact integral_add ⟨(hf.comp hm).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hfb _)⟩ ⟨(hg.comp hm).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hgb _)⟩

/-- The zero-extended source integrand retains the same literal additivity. -/
theorem duhamelIntegrand_add_bounded {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (f g : KineticPoint d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M N : ℝ) (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
    (p : KineticPoint d) (r : ℝ) :
    duhamelIntegrand K (fun p => f p + g p) p r =
      duhamelIntegrand K f p r + duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_add_bounded K f g hf hg M N hfb hgb _
  simp

/-- Finite-horizon potentials are additive for the actual signed bounded sources. -/
theorem duhamelPotential_add_bounded {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (f g : KineticPoint d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
    (T : ℝ) (p : KineticPoint d) :
    duhamelPotential K T (fun p => f p + g p) p =
      duhamelPotential K T f p + duhamelPotential K T g p := by
  unfold duhamelPotential
  simp_rw [duhamelIntegrand_add_bounded K f g hf hg M N hfb hgb]
  exact integral_add (integrableOn_duhamelIntegrand_bounded K hΩ hγ f hf M hM hfb p T)
    (integrableOn_duhamelIntegrand_bounded K hΩ hγ g hg N hN hgb p T)

/-- Negation is retained exactly by the master-kernel source integrand. -/
theorem duhamelIntegrand_neg {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d) (r : ℝ) :
    duhamelIntegrand K (fun p => -g p) p r = -duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact integral_neg _
  · exact neg_zero.symm

/-- Negation is retained exactly by the literal finite-horizon potential. -/
theorem duhamelPotential_neg {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (T : ℝ) (p : KineticPoint d) :
    duhamelPotential K T (fun p => -g p) p = -duhamelPotential K T g p := by
  unfold duhamelPotential
  simp_rw [duhamelIntegrand_neg]
  exact integral_neg _

/-- The literal source domain strictly after a chosen separating time. -/
def boundedSourceFutureSet {d : ℕ} (Ω : Set (Vec d)) (γ : ℝ → Vec d) (s T : ℝ) :
    Set (ℝ × EvolutionAmbientState d) :=
  {q | s < q.1 ∧ q ∈ boundedSourcePast Ω γ T}

/-- A bounded potential is an actual homogeneous weak solution before its source starts. -/
theorem duhamelPotential_weak_before_source
    {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) (s T : ℝ) (hsT : s ≤ T)
    (hgz : ∀ p , p.time < s → g p = 0) :
    IsWeakTransportedSolution B b
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ s)
      (duhamelPotential K T g ∘ evolutionHomeomorph d) (fun _ => 0) := by
  have hsub : evolutionPastOpenCylinder Ω γ s ⊆ evolutionPastOpenCylinder Ω γ T :=
    fun p hp => ⟨hp.1.trans_le hsT, hp.2⟩
  -- Restrict a kinetic weak solution to a subdomain without changing its source.
  have boundedSource_weak_restrict : IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ s) (duhamelPotential K T g) (fun p => -g p) := by
    refine ⟨(duhamel_bounded_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal
      hB hBs hb g hg M hM hgb T).1.mono_set hsub, fun ψ hψ hc hs => ?_⟩
    have heq := (duhamel_bounded_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal
      hB hBs hb g hg M hM hgb T).2 ψ hψ hc (fun x hx => hsub (hs hx))
    have htest : ∀ W ,
        tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' W →
        (∫ z in W, (fun p => -g p) z * ψ ((evolutionHomeomorph d).symm z)) =
          ∫ z, (fun p => -g p) z * ψ ((evolutionHomeomorph d).symm z) := by
      intro W hW
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hn : (evolutionHomeomorph d).symm z ∉ tsupport ψ := fun hx => hz (by simpa using hW hx)
      rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
    have hadj : ∀ W ,
        tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' W →
        (∫ z in W, (duhamelPotential K T g) z * transportedAdjoint B b ψ ((evolutionHomeomorph d).symm z)) =
          ∫ z, (duhamelPotential K T g) z * transportedAdjoint B b ψ ((evolutionHomeomorph d).symm z) := by
      intro W hW
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun hx => hz (by simpa using hW hx)), mul_zero]
    grind
  have hwr := boundedSource_weak_restrict
  have hsource : EqOn (fun p => -g p) (fun _ => 0)
      (evolutionPastOpenCylinder Ω γ s) := by
    intro p hp
    change -g p = 0
    rw [hgz p hp.1, neg_zero]
  -- Changing the source only outside the tested domain preserves the kinetic weak equation.
  have boundedSource_weak_source_congr : IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ s) (duhamelPotential K T g) (fun x => 0) := by
    refine ⟨hwr.1, fun ψ hψ hc hs => ?_⟩
    rw [hwr.2 ψ hψ hc hs]
    apply setIntegral_congr_fun (isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
      hγ s).measurableSet
    tauto
  exact (isWeakTransportedSolution_comp_iff B b _ _ _).2 (boundedSource_weak_source_congr)

/-- Uniformly bounded functions on a finite measure space converge strongly in L2 when
an actual almost-everywhere pointwise limit is supplied. -/
theorem tendsto_toLp_two_of_bounded_ae
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (f : ℕ → E → ℝ) (F : E → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hF : MemLp F 2 μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C)
    (hFb : ∀ᵐ x ∂μ, |F x| ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)) := by
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖(f n x - F x) ^ 2‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [hb n, hFb] with x hx hy
    have h := (abs_sub _ _).trans (add_le_add hx hy)
    rw [Real.norm_eq_abs]
    simpa using (sq_le_sq₀ (abs_nonneg (f n x - F x))
      (mul_nonneg (by norm_num) hC)).2 (by linarith)
  have hm (n : ℕ) := ((hf n).aestronglyMeasurable.sub hF.aestronglyMeasurable).pow 2
  have ha : ∀ᵐ x ∂μ, Tendsto (fun n => (f n x - F x) ^ 2) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have hc : Tendsto (fun _ : ℕ => F x) atTop (𝓝 (F x)) := tendsto_const_nhds
    simpa using (hx.sub hc).pow 2
  have hlim : Tendsto (fun n => ∫ x, (f n x - F x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (2 * C) ^ 2)
      hm (integrable_const _) hbound ha
  have hnorm (n : ℕ) : ‖(hf n).toLp (f n) - hF.toLp F‖ ^ 2 =
      ∫ x, (f n x - F x) ^ 2 ∂μ := by
    rw [← (hf n).toLp_sub hF, Lp.norm_toLp]
    -- The literal real square integral is the square of the real L2 seminorm.
    have integral_square_eq_eLpNorm_two_sq : (∫ x, (f n - F) x ^ 2 ∂μ) = (eLpNorm (f n - F) 2 μ).toReal ^ 2 := by
      rw [((hf n).sub hF).eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ => sq_nonneg _) _), ENNReal.toReal_ofNat,
        Real.norm_eq_abs, Real.rpow_two, sq_abs]
      exact (Real.rpow_inv_natCast_pow
        (integral_nonneg fun _ => sq_nonneg _) (by norm_num)).symm
    exact (integral_square_eq_eLpNorm_two_sq).symm
  have hn : Tendsto (fun n => ‖(hf n).toLp (f n) - hF.toLp F‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, ← hnorm, Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0 |>.comp hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

/-- Chosen continuous representative of a homogeneous L2 class. -/
def continuousWeakRepresentative {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (U : Set E) (H : Submodule ℝ (Lp ℝ 2 (μ.restrict U))) (hrep : ∀ u : H, ∃ f : E → ℝ, ContinuousOn f U ∧ (u.1 : E → ℝ) =ᵐ[μ.restrict U] f) (u : H) : E → ℝ := (hrep u).choose

/-- The chosen representative is continuous on the open domain. -/
theorem continuousWeakRepresentative_continuous {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (U : Set E) (H : Submodule ℝ (Lp ℝ 2 (μ.restrict U))) (hrep : ∀ u : H, ∃ f : E → ℝ, ContinuousOn f U ∧ (u.1 : E → ℝ) =ᵐ[μ.restrict U] f) (u : H) :
    ContinuousOn (continuousWeakRepresentative μ U H hrep u) U :=
  (hrep u).choose_spec.1

/-- The chosen representative equals its L2 class almost everywhere. -/
theorem continuousWeakRepresentative_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (U : Set E) (H : Submodule ℝ (Lp ℝ 2 (μ.restrict U))) (hrep : ∀ u : H, ∃ f : E → ℝ, ContinuousOn f U ∧ (u.1 : E → ℝ) =ᵐ[μ.restrict U] f) (u : H) :
    (u.1 : E → ℝ) =ᵐ[μ.restrict U] continuousWeakRepresentative μ U H hrep u :=
  (hrep u).choose_spec.2

/-- Restriction of the uniquely determined continuous representative to a compact set. -/
def compactRepresentativeMap {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] (U K : Set E) (hU : IsOpen U) (hKU : K ⊆ U) (H : Submodule ℝ (Lp ℝ 2 (μ.restrict U))) (hrep : ∀ u : H, ∃ f : E → ℝ, ContinuousOn f U ∧ (u.1 : E → ℝ) =ᵐ[μ.restrict U] f) : H →ₗ[ℝ] C(K, ℝ) := by
  let f := continuousWeakRepresentative μ U H hrep
  have hc (u : H) : ContinuousOn (f u) U :=
    continuousWeakRepresentative_continuous μ U H hrep u
  have he (u : H) : (u.1 : E → ℝ) =ᵐ[μ.restrict U] f u :=
    continuousWeakRepresentative_ae μ U H hrep u
  refine { toFun := fun u => ⟨fun z => f u z, (hc u).comp_continuous
      continuous_subtype_val (fun z => hKU z.2)⟩, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    have hae : f (u + v) =ᵐ[μ.restrict U] (fun z => f u z + f v z) := by
      filter_upwards [he (u + v), he u, he v, Lp.coeFn_add u.1 v.1] with z ha hb hd heq
      change (u.1 + v.1) z = f (u + v) z at ha
      simp only [Pi.add_apply] at heq
      linarith
    have hpoint := Measure.eqOn_open_of_ae_eq hae hU (hc (u + v)) ((hc u).add (hc v))
    ext z
    exact hpoint (hKU z.2)
  · intro c u
    have hae : f (c • u) =ᵐ[μ.restrict U] (fun z => c * f u z) := by
      filter_upwards [he (c • u), he u, Lp.coeFn_smul c u.1] with z ha hb heq
      change (c • u.1) z = f (c • u) z at ha
      simp at heq
      rw [← ha, heq, hb]
    have hpoint := Measure.eqOn_open_of_ae_eq hae hU (hc (c • u))
      (continuousOn_const.mul (hc u))
    ext z
    exact hpoint (hKU z.2)

/-- A genuine smooth compact test supported in the chosen open domain. -/
structure BoundedSourceSmoothTest {d : ℕ} (U : Set (EvolutionVec d)) where
  /-- The ambient smooth test function. -/
  toFun : EvolutionVec d → ℝ
  /-- Full smoothness of the test. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- Compactness of the closed support. -/
  compact : HasCompactSupport toFun
  /-- The closed support lies inside the testing domain. -/
  support : tsupport toFun ⊆ U

/-- The literal adjoint of a compact smooth test is in restricted L2. -/
theorem boundedSource_testAdjoint_memLp {d : ℕ} (B : FullKineticCoefficient d)
    (b : Vec d → Vec d) (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (U : Set (EvolutionVec d)) (φ : BoundedSourceSmoothTest U) :
    MemLp (transportedAdjoint B b φ.toFun) 2 (volume.restrict U) :=
  (contDiff_transportedAdjoint hB hb φ.smooth).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_transportedAdjoint φ.compact)

/-- Pairing a restricted L2 function with the actual kinetic adjoint test. -/
def boundedSource_testFunctional {d : ℕ} (B : FullKineticCoefficient d)
    (b : Vec d → Vec d) (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (U : Set (EvolutionVec d)) (φ : BoundedSourceSmoothTest U) :
    Lp ℝ 2 (volume.restrict U) →L[ℝ] ℝ :=
  innerSL ℝ ((boundedSource_testAdjoint_memLp B b hB hb U φ).toLp
    (transportedAdjoint B b φ.toFun))

/-- The common kernel of all actual distributional adjoint tests. -/
def boundedSourceHomogeneousL2Space {d : ℕ} (B : FullKineticCoefficient d)
    (b : Vec d → Vec d) (hB : IsSmoothFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (U : Set (EvolutionVec d)) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict U)) :=
  ⨅ φ , (boundedSource_testFunctional B b hB hb U φ).ker

end KineticAleksandrovChallenge
