module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.SingularFatouOfRealBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import HypoellipticAleksandrov.Autonomous.BellmanDvvSmul
public import Mathlib.Tactic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import HypoellipticAleksandrov.Bellman.AutonomousOperatorAdd
public import HypoellipticAleksandrov.Bellman.BarrierReferenceAxisIncrement
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology Convolution ENNReal BigOperators CompactlySupported

namespace KineticAleksandrovChallenge

/-- A measurable position convolution is a measurable physical-plane function. -/
theorem positionConvolution_measurable (eta : ℝ → ℝ) (heta : Measurable eta)
    (Phi : Z → ℝ) (hPhi : Measurable Phi) : Measurable (positionConvolution eta Phi) := by
  have hm : Measurable (fun p : Z × ℝ => eta (p.1.1 - p.2) * Phi (p.2, p.1.2)) :=
    (heta.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).mul
      (hPhi.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The regularized weight is measurable in the physical plane. -/
theorem regularizedBarrierWeight_measurable (alpha : ℝ) (n : ℕ) :
    Measurable (regularizedBarrierWeight alpha n) :=
  positionConvolution_measurable _ (barrierMollifier_spec n).1.continuous.measurable _
    (bellmanGauge_continuous.measurable.pow_const _)

/-- The singular weight is infinite at the origin for a positive exponent. -/
theorem rhoWeight_origin {g : ℝ} (hg : 0 < g) : rhoWeight g (0,0) = ⊤ := by
  have hr : rho (0,0) = 0 := by
    dsimp only [rho]
    norm_num
  rw [rhoWeight]
  simp_all

/-- The outer support radii tend to zero. -/
theorem barrierMollifierRadius_tendsto :
    Tendsto barrierMollifierRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Any locally integrable fiber can be tested against a translated compact smooth kernel. -/
theorem position_kernel_integrable (eta f : ℝ → ℝ) (heta : Continuous eta)
    (hc : HasCompactSupport eta) (hf : LocallyIntegrable f volume) (X : ℝ) :
    Integrable (fun Y => eta (X - Y) * f Y) volume := by
  simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', mul_comm] using hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf heta X

/-- Absolute real powers of exponent greater than minus one are locally integrable. -/
theorem bellman_abs_rpow_locallyIntegrable (p : ℝ) (hp : -1 < p) :
    LocallyIntegrable (fun x : ℝ => |x| ^ p) volume := by
  have hm : Measurable (fun x : ℝ => |x| ^ p) :=
    measurable_of_continuousOn_compl_singleton 0
      (continuous_abs.continuousOn.rpow_const (fun x hx => Or.inl
        (abs_pos.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using hx)).ne'))
  apply locallyIntegrable_of_norm_le_rpow (by simp) (C := 1) (α := -p)
  · simpa using (show -p < 1 by linarith)
  · filter_upwards [] with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      neg_neg, one_mul]
    exact le_rfl
  · exact hm.aestronglyMeasurable

/-- The position coordinate gives its own cube-root gauge lower bound. -/
theorem barrier_position_gauge_lower (q : ℝ × ℝ) : |q.1| ^ (1 / 3 : ℝ) ≤ bellmanGauge q := by
  have hh := Real.rpow_le_rpow (abs_nonneg q.1) (bellmanGauge_coordinate_bounds q).1
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have he : (bellmanGauge q ^ 3) ^ (1 / 3 : ℝ) = bellmanGauge q := by
    rw [← Real.rpow_natCast_mul (bellmanGauge_nonneg q)]
    norm_num
  rwa [he] at hh

/-- A negative homogeneous gauge bound has a uniform position-fiber power majorant. -/
theorem barrier_position_fiber_bound (beta : ℝ) (hb : beta ≤ 0)
    (f : (ℝ × ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta)
    (X v : ℝ) (hX : X ≠ 0) : |f (X, v)| ≤ C * |X| ^ (beta / 3) := by
  have hq : (X, v) ∈ bellmanPuncturedSet := fun he => hX (congrArg Prod.fst he)
  have hl := barrier_position_gauge_lower (X, v)
  have hh := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos (abs_pos.mpr hX) _) hl hb
  rw [← Real.rpow_mul (abs_nonneg X)] at hh
  have he : (1 / 3 : ℝ) * beta = beta / 3 := by ring
  rw [he] at hh
  exact (hbound _ hq).trans (mul_le_mul_of_nonneg_left hh hC)

/-- The convolved source weight is a genuine integrable position fiber. -/
theorem barrier_weight_fiber_locallyIntegrable (alpha : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) (v : ℝ) :
    LocallyIntegrable (fun X => bellmanGauge (X, v) ^ (alpha - 2)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  apply ((bellman_abs_rpow_locallyIntegrable ((alpha - 2) / 3)
    (by linarith)).integrableOn_isCompact hK).mono' (((bellmanGauge_continuous.comp (continuous_id.prodMk continuous_const)).measurable).pow_const _).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with X hX
  rw [Real.norm_eq_abs]
  have hh := barrier_position_fiber_bound (alpha - 2) (by linarith)
    (fun q => bellmanGauge q ^ (alpha - 2)) 1 zero_le_one
    (fun q _ => by rw [abs_of_nonneg (Real.rpow_nonneg (bellmanGauge_nonneg _) _), one_mul])
    X v hX
  grind

/-- On the zero-velocity axis, the weight has precisely the integrable position power. -/
theorem barrier_weight_position_axis (beta X : ℝ) :
    bellmanGauge (X, 0) ^ beta = |X| ^ (beta / 3) := by
  have he : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
  simp only [bellmanGauge, bellmanGaugePower, zero_pow (by decide : 6 ≠ 0),
    add_zero, he]
  rw [← Real.rpow_natCast_mul (abs_nonneg X), ← Real.rpow_mul (abs_nonneg X)]
  congr 1
  ring

/-- The regularized origin value has the explicit negative position-scale power lower bound. -/
theorem regularizedBarrierWeight_origin_lower (alpha : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) (n : ℕ) :
    barrierMollifierRadius n ^ ((alpha - 2) / 3) ≤ regularizedBarrierWeight alpha n (0, 0) := by
  let eta := barrierMollifier n
  have heta := barrierMollifier_spec n
  have hi := position_kernel_integrable eta (fun X => bellmanGauge (X, 0) ^ (alpha - 2))
    heta.1.continuous heta.2.1 (barrier_weight_fiber_locallyIntegrable alpha ha ha1 0) 0
  have hiη := (barrierMollifierBump n).integrable_normed (μ := volume)
  have hbound : ∀ᵐ X ∂volume,
      eta (0 - X) * barrierMollifierRadius n ^ ((alpha - 2) / 3) ≤
      eta (0 - X) * bellmanGauge (X, 0) ^ (alpha - 2) := by
    filter_upwards [volume.ae_ne 0] with X hX
    by_cases hη : eta (0 - X) = 0
    · simp_all
    have hsupport : 0 - X ∈ Function.support ((barrierMollifierBump n).normed volume) := hη
    rw [(barrierMollifierBump n).support_normed_eq] at hsupport
    have hx : |X| < barrierMollifierRadius n := by
      simpa [barrierMollifierBump] using hsupport
    rw [barrier_weight_position_axis]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hX) hx.le (by linarith)) (heta.2.2.1 _)
  have hh := integral_mono_ae ((hiη.comp_sub_left 0).mul_const
    (barrierMollifierRadius n ^ ((alpha - 2) / 3))) hi hbound
  rwa [integral_mul_const, integral_sub_left_eq_self, (barrierMollifierBump n).integral_normed,
    one_mul] at hh

/-- The position convolution can integrate the mollifier at a fixed displacement. -/
theorem positionConvolution_displacement (eta : ℝ → ℝ) (Phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) :
    positionConvolution eta Phi q = ∫ Y, eta Y * Phi (q.1 - Y, q.2) := by
  simpa [positionConvolution] using (integral_sub_left_eq_self
    (fun Y => eta (q.1 - Y) * Phi (Y, q.2)) volume q.1).symm

/-- The extended source weight is the pointwise mollifier limit at every point, including atoms. -/
theorem regularizedBarrierWeight_tendsto (alpha : ℝ) (ha : 0 < alpha) (ha1 : alpha < 1)
    (q : Z) :
    Tendsto (fun n => ENNReal.ofReal (regularizedBarrierWeight alpha n q))
      atTop (𝓝 (rhoWeight (gamma alpha) q)) := by
  by_cases hq : q = (0, 0)
  · subst q
    rw [rhoWeight_origin (by dsimp only [gamma]; linarith)]
    -- The extended regularized weight tends to infinity at the origin, retaining any origin atom.
    exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono (regularizedBarrierWeight_origin_lower alpha ha ha1) ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp (tendsto_nhdsWithin_iff.mpr ⟨barrierMollifierRadius_tendsto,
              Eventually.of_forall barrierMollifierRadius_pos⟩)))
  · -- Away from the physical origin the mollified weight tends to the literal source weight.
    have hr := bellmanGauge_pos q hq
    have hm : Measurable (fun X : ℝ => bellmanGauge (X, q.2) ^ (alpha - 2)) :=
      (bellmanGauge_continuous.measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const _
    have hh := ContDiffBump.convolution_tendsto_right (μ := volume)
      (φ := barrierMollifierBump)

       barrierMollifierRadius_tendsto
      (Eventually.of_forall (fun _ => hm.aestronglyMeasurable))
      (((bellmanGauge_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.rpow_const (Or.inl hr.ne')).tendsto.comp tendsto_snd) tendsto_const_nhds
    have ht : Tendsto (fun n => regularizedBarrierWeight alpha n q)
        atTop (𝓝 (bellmanGauge q ^ (alpha - 2))) := by
      simpa [regularizedBarrierWeight, positionConvolution_displacement,
        barrierMollifier, convolution_def, smul_eq_mul] using hh
    have he : rhoWeight (gamma alpha) q = ENNReal.ofReal (bellmanGauge q ^ (alpha - 2)) := by
      change (ENNReal.ofReal (bellmanGauge q)) ^ (-(2 - alpha)) = _
      have he : -(2 - alpha) = alpha - 2 := by ring
      rw [he, ENNReal.ofReal_rpow_of_pos hr]
    rw [he]
    exact (ENNReal.continuous_ofReal.tendsto _).comp ht

/-- The actual position convolution integrand, with the integration variable fixed. -/
def barrierConvolutionIntegrand (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) (Y : ℝ) : ℝ := κ (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)

/-- Position convolution of the continuous extension, in physical coordinate order. -/
def positionBarrierConvolution (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ Y, barrierConvolutionIntegrand κ phi q Y

/-- The scalar position projection used by the parameter jets. -/
def barrierPositionProjection : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The scalar velocity projection used by the parameter jets. -/
def barrierVelocityProjection : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The first parameter jet of the actual convolution integrand. -/
def barrierConvolutionJet (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) (Y : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (deriv κ (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)) • barrierPositionProjection +
    (κ (q.1 - Y) * bellmanDv phi (Y, q.2)) • barrierVelocityProjection

/-- The second parameter jet, displaying only position kernel and velocity source derivatives. -/
def barrierConvolutionSecondJet (κ : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ)
    (q : ℝ × ℝ) (Y : ℝ) : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  ((deriv (deriv κ) (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)) •
      barrierPositionProjection + (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) •
      barrierVelocityProjection).smulRight barrierPositionProjection +
    ((deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) • barrierPositionProjection +
      (κ (q.1 - Y) * bellmanDvv phi (Y, q.2)) • barrierVelocityProjection).smulRight
      barrierVelocityProjection

/-- Both scalar kernel derivatives used in the second parameter jet are continuous. -/
theorem barrier_kernel_derivatives_continuous (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) :
    Continuous (deriv κ) ∧ Continuous (deriv (deriv κ)) := ⟨hκ.continuous_deriv (by norm_num), hκ.deriv'.continuous_deriv_one⟩

/-- Compact scalar kernels and both derivatives have simultaneous finite global bounds. -/
theorem barrier_kernel_uniform_bounds (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
    (hs : HasCompactSupport κ) :
    ∃ K0 K1 K2 , 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧
      (∀ x, |κ x| ≤ K0) ∧ (∀ x, |deriv κ x| ≤ K1) ∧
        ∀ x, |deriv (deriv κ) x| ≤ K2 := by
  obtain ⟨hc1, hc2⟩ := barrier_kernel_derivatives_continuous κ hκ
  obtain ⟨K0, hb0⟩ := hκ.continuous.bounded_above_of_compact_support hs
  obtain ⟨K1, hb1⟩ := hc1.bounded_above_of_compact_support hs.deriv
  obtain ⟨K2, hb2⟩ := hc2.bounded_above_of_compact_support hs.deriv.deriv
  exact ⟨max K0 0, max K1 0, max K2 0, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, by simp_all, by simp_all, by simp_all⟩

/-- Both scalar coordinates of a parameter in the unit ball stay in their unit intervals. -/
theorem barrier_parameter_ball_bounds {q q0 : ℝ × ℝ} (hq : q ∈ Metric.ball q0 1) :
    |q.1 - q0.1| < 1 ∧ |q.2 - q0.2| < 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hq
  aesop

/-- Dominated C² jets give actual C² regularity of their parameter integral. -/
theorem singular_parameter_integral_contDiffOn_two
    {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace A] (mu : Measure A)
    {U : Set E} (hU : IsOpen U)
    (f : E → A → F) (f' : E → A → E →L[ℝ] F)
    (f'' : E → A → E →L[ℝ] (E →L[ℝ] F))
    (b0 b1 b2 : A → ℝ) (hb0 : Integrable b0 mu) (hb1 : Integrable b1 mu)
    (hb2 : Integrable b2 mu)
    (hm0 : ∀ x ∈ U, AEStronglyMeasurable (f x) mu)
    (hm1 : ∀ x ∈ U, AEStronglyMeasurable (f' x) mu)
    (hm2 : ∀ x ∈ U, AEStronglyMeasurable (f'' x) mu)
    (hn0 : ∀ᵐ a ∂mu, ∀ x ∈ U, ‖f x a‖ ≤ b0 a)
    (hn1 : ∀ᵐ a ∂mu, ∀ x ∈ U, ‖f' x a‖ ≤ b1 a)
    (hn2 : ∀ᵐ a ∂mu, ∀ x ∈ U, ‖f'' x a‖ ≤ b2 a)
    (hd0 : ∀ᵐ a ∂mu, ∀ x ∈ U, HasFDerivAt (fun y => f y a) (f' x a) x)
    (hd1 : ∀ᵐ a ∂mu, ∀ x ∈ U, HasFDerivAt (fun y => f' y a) (f'' x a) x)
    (hc2 : ∀ᵐ a ∂mu, ContinuousOn (fun x => f'' x a) U) :
    ContDiffOn ℝ 2 (fun x => ∫ a, f x a ∂mu) U ∧
      (∀ x ∈ U, HasFDerivAt (fun y => ∫ a, f y a ∂mu) (∫ a, f' x a ∂mu) x) ∧
      (∀ x ∈ U, HasFDerivAt (fun y => ∫ a, f' y a ∂mu) (∫ a, f'' x a ∂mu) x) := by
  have hi0 x (hx : x ∈ U) :=
    hb0.mono' (hm0 x hx) (hn0.mono (fun a ha => ha x hx))
  have hi1 x (hx : x ∈ U) :=
    hb1.mono' (hm1 x hx) (hn1.mono (fun a ha => ha x hx))
  have hd0I x (hx : x ∈ U) :
      HasFDerivAt (fun y => ∫ a, f y a ∂mu) (∫ a, f' x a ∂mu) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
    · filter_upwards [hU.mem_nhds hx] with y hy
      exact hm0 y hy
    · exact hi0 x hx
    · exact hm1 x hx
    · exact hn1
    · exact hb1
    · exact hd0
  have hd1I x (hx : x ∈ U) :
      HasFDerivAt (fun y => ∫ a, f' y a ∂mu) (∫ a, f'' x a ∂mu) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
    · filter_upwards [hU.mem_nhds hx] with y hy
      exact hm1 y hy
    · exact hi1 x hx
    · exact hm2 x hx
    · exact hn2
    · exact hb2
    · exact hd1
  have hcI : ContinuousOn (fun x => ∫ a, f'' x a ∂mu) U := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_of_dominated
    · filter_upwards [hU.mem_nhds hx] with y hy
      fun_prop
    · filter_upwards [hU.mem_nhds hx] with y hy
      exact hn2.mono (fun a ha => ha y hy)
    · assumption
    · exact hc2.mono (fun a ha => ha.continuousAt (hU.mem_nhds hx))
  refine ⟨?_, hd0I, hd1I⟩
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun y => ∫ a, f' y a ∂mu, ⟨U, hU.mem_nhds hx, hd0I⟩, contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun y => ∫ a, f'' y a ∂mu, ⟨U, hU.mem_nhds hx, hd1I⟩, contDiffAt_zero.mpr ⟨U, hU.mem_nhds hx, hcI⟩⟩⟩

/-- The extension's velocity slice is differentiable at every nonzero position. -/
theorem barrier_slice_hasFDerivAt {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (q : ℝ × ℝ) (Y : ℝ) (hY : Y ≠ 0) :
    HasFDerivAt (fun p => bellmanOriginExtension phi (Y, p.2))
      (bellmanDv phi (Y, q.2) • barrierVelocityProjection) q := by
  have hq : (Y, q.2) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
  exact ((bellman_hasDerivAt_second ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num))).congr_of_eventuallyEq
    ((barrierExtension_eventuallyEq phi hq).comp_tendsto
      ((continuous_const.prodMk continuous_id).tendsto q.2))).comp_hasFDerivAt q hasFDerivAt_snd

/-- A scalar combination of the two coordinate projections has its elementary norm bound. -/
theorem barrier_projection_norm_le (a b : ℝ) :
    ‖a • barrierPositionProjection + b • barrierVelocityProjection‖ ≤ |a| + |b| := (norm_add_le _ _).trans_eq (by
    simp [norm_smul, barrierPositionProjection,
      barrierVelocityProjection, ContinuousLinearMap.norm_snd])

/-- Scalar measurable coefficients give a measurable coordinate linear form. -/
theorem barrier_projection_measurable {T : Type*} [MeasurableSpace T]
    {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => a x • barrierPositionProjection + b x • barrierVelocityProjection) :=
  (ha.smul measurable_const).add (hb.smul measurable_const)

/-- Both convolution parameter jets are measurable in the position integration variable. -/
theorem barrierConvolutionJets_measurable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (q : ℝ × ℝ) :
    Measurable (barrierConvolutionJet κ phi q) ∧
      Measurable (barrierConvolutionSecondJet κ phi q) := by
  obtain ⟨hk1, hk2⟩ := barrier_kernel_derivatives_continuous κ hκ
  -- Actual punctured Bellman jets are Borel functions on the full plane.
  obtain ⟨hmv, hmvv⟩ : Measurable (bellmanDv phi) ∧ Measurable (bellmanDvv phi) := ⟨measurable_of_continuousOn_compl_singleton (0, 0)
        (h.directional_contDiffOn (0, 1)).continuousOn,
      measurable_of_continuousOn_compl_singleton (0, 0) h.dvv_continuousOn⟩
  have hm0 : Measurable (fun Y : ℝ => bellmanOriginExtension phi (Y, q.2)) :=
    (h.origin_extension_continuous ha).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hm1 : Measurable (fun Y : ℝ => bellmanDv phi (Y, q.2)) := hmv.comp (measurable_id.prodMk
    measurable_const)
  have hm2 : Measurable (fun Y : ℝ => bellmanDvv phi (Y, q.2)) := hmvv.comp (measurable_id.prodMk
    measurable_const)
  have hk0 : Measurable (fun Y : ℝ => κ (q.1 - Y)) := hκ.continuous.measurable.comp
    (measurable_const.sub measurable_id)
  have hk1' : Measurable (fun Y : ℝ => deriv κ (q.1 - Y)) := hk1.measurable.comp
    (measurable_const.sub measurable_id)
  have hk2' : Measurable (fun Y : ℝ => deriv (deriv κ) (q.1 - Y)) := hk2.measurable.comp
    (measurable_const.sub measurable_id)
  constructor
  · exact barrier_projection_measurable (hk1'.mul hm0) (hk0.mul hm1)
  · let LX := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
      barrierPositionProjection
    let Lv := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
      barrierVelocityProjection
    have h1 := barrier_projection_measurable (hk2'.mul hm0) (hk1'.mul hm1)
    have h2 := barrier_projection_measurable (hk1'.mul hm1) (hk0.mul hm2)
    exact (LX.continuous.measurable.comp h1).add (Lv.continuous.measurable.comp h2)

/-- Scalar continuous coefficients give a continuous coordinate linear form. -/
theorem barrier_projection_continuous {T : Type*} [TopologicalSpace T]
    {a b : T → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => a x • barrierPositionProjection + b x • barrierVelocityProjection) :=
  (ha.smul continuous_const).add (hb.smul continuous_const)

/-- The second convolution parameter jet is continuous off the null integration position. -/
theorem barrierConvolutionSecondJet_continuous {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (Y : ℝ) (hY : Y ≠ 0) :
    Continuous (fun q => barrierConvolutionSecondJet κ phi q Y) := by
  obtain ⟨hk1, hk2⟩ := barrier_kernel_derivatives_continuous κ hκ
  -- For fixed nonzero position the velocity jet functions are continuous in every parameter.
  obtain ⟨hv, hvv⟩ : Continuous (fun q : ℝ × ℝ => bellmanDv phi (Y, q.2)) ∧
        Continuous (fun q : ℝ × ℝ => bellmanDvv phi (Y, q.2)) := by
    have hmap : MapsTo (fun q : ℝ × ℝ => (Y, q.2)) univ bellmanPuncturedSet :=
      fun _ _ he => hY (congrArg Prod.fst he)
    have hc : ContinuousOn (fun q : ℝ × ℝ => (Y, q.2)) univ :=
      (continuous_const.prodMk continuous_snd).continuousOn
    exact ⟨continuousOn_univ.mp ((h.directional_contDiffOn (0, 1)).continuousOn.comp hc hmap),
      continuousOn_univ.mp (h.dvv_continuousOn.comp hc hmap)⟩
  have hp : Continuous (fun q : ℝ × ℝ => bellmanOriginExtension phi (Y, q.2)) :=
    (h.origin_extension_continuous ha).comp (continuous_const.prodMk continuous_snd)
  have hk0 : Continuous (fun q : ℝ × ℝ => κ (q.1 - Y)) := hκ.continuous.comp (continuous_fst.sub
    continuous_const)
  have hk1' : Continuous (fun q : ℝ × ℝ => deriv κ (q.1 - Y)) := hk1.comp (continuous_fst.sub
    continuous_const)
  have hk2' : Continuous (fun q : ℝ × ℝ => deriv (deriv κ) (q.1 - Y)) := hk2.comp
    (continuous_fst.sub continuous_const)
  let LX := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
    barrierPositionProjection
  let Lv := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip
    barrierVelocityProjection
  have h1 := barrier_projection_continuous (hk2'.mul hp) (hk1'.mul hv)
  have h2 := barrier_projection_continuous (hk1'.mul hv) (hk0.mul hvv)
  exact (LX.continuous.comp h1).add (Lv.continuous.comp h2)

/-- Position smoothing is C² on the entire physical plane, without a regularity premise. -/
theorem positionBarrierConvolution_jet_spec {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (hs : HasCompactSupport κ) :
    ∀ q0 ,
      ContDiffAt ℝ 2 (positionBarrierConvolution κ phi) q0 ∧
      HasFDerivAt (positionBarrierConvolution κ phi) (∫ Y, barrierConvolutionJet κ phi q0 Y) q0 ∧
      HasFDerivAt (fun q => ∫ Y, barrierConvolutionJet κ phi q Y)
        (∫ Y, barrierConvolutionSecondJet κ phi q0 Y) q0 := by
  intro q0
  -- A compact integration window contains every nearby translated kernel support.
  obtain ⟨R, hR, hwindow⟩ : ∃ R , 0 < R ∧ ∀ q ∈ Metric.ball q0 1, ∀ Y , Y ∉ Icc (-R) R →
        κ (q.1 - Y) = 0 ∧ deriv κ (q.1 - Y) = 0 ∧ deriv (deriv κ) (q.1 - Y) = 0 := by
    obtain ⟨S, hS, hSb⟩ := hs.isBounded.exists_pos_norm_lt
    let R := |q0.1| + S + 2
    refine ⟨R, by positivity, fun q hq Y hY => ?_⟩
    have hqX := (barrier_parameter_ball_bounds hq).1
    have hn : q.1 - Y ∉ tsupport κ := by
      intro ht
      have hsmall := hSb (q.1 - Y) ht
      rw [Real.norm_eq_abs] at hsmall
      grind
    exact ⟨image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn,
      deriv_of_notMem_tsupport (fun hh => hn (tsupport_deriv_subset hh))⟩
  let K := Icc (-R) R
  let U := Metric.ball q0 1
  let mu := volume.restrict K
  have hmu : IsFiniteMeasure mu := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let := hmu
  obtain ⟨K0, K1, K2, hK0, hK1, hK2, hbκ0, hbκ1, hbκ2⟩ :=
    barrier_kernel_uniform_bounds κ hκ hs
  obtain ⟨_, _, hv, hvv⟩ := h.origin_jet_bounds
  obtain ⟨Cv, hCv, hbv⟩ := hv
  obtain ⟨Cvv, hCvv, hbvv⟩ := hvv
  have hψ := h.origin_extension_continuous ha
  obtain ⟨B0, hB0b⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := q0.2 - 1) (b := q0.2 + 1))).exists_bound_of_continuousOn
      hψ.continuousOn
  let B := max B0 0
  have hbphi (q : ℝ × ℝ) (hq : q ∈ U) (Y : ℝ) (hY : Y ∈ K) :
      |bellmanOriginExtension phi (Y, q.2)| ≤ B := by
    have hqv := (barrier_parameter_ball_bounds hq).2
    have hv : q.2 ∈ Icc (q0.2 - 1) (q0.2 + 1) := by
      have hh := abs_lt.mp hqv
      constructor <;> linarith only [hh.1, hh.2]
    have hh := hB0b (Y, q.2) ⟨hY, hv⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_max_left _ _)
  let p1 := (alpha - 1) / 3
  let p2 := (alpha - 2) / 3
  let b0 := fun _ : ℝ => K0 * B
  let b1 := fun Y : ℝ => K1 * B + K0 * Cv * |Y| ^ p1
  let b2 := fun Y : ℝ => K2 * B + 2 * K1 * Cv * |Y| ^ p1 + K0 * Cvv * |Y| ^ p2
  have hi1 : Integrable (fun Y : ℝ => |Y| ^ p1) mu :=
    (bellman_abs_rpow_locallyIntegrable p1 (by dsimp only [p1]; linarith))
      |>.integrableOn_isCompact isCompact_Icc
  have hi2 : Integrable (fun Y : ℝ => |Y| ^ p2) mu :=
    (bellman_abs_rpow_locallyIntegrable p2 (by dsimp only [p2]; linarith))
      |>.integrableOn_isCompact isCompact_Icc
  have hb0 : Integrable b0 mu := integrable_const _
  have hb1 : Integrable b1 mu := (integrable_const _).add (hi1.const_mul (K0 * Cv))
  have hb2 : Integrable b2 mu := ((integrable_const _).add
    (hi1.const_mul (2 * K1 * Cv))).add (hi2.const_mul (K0 * Cvv))
  let : TopologicalSpace.PseudoMetrizableSpace
      ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := by
    let m : PseudoMetricSpace ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := inferInstance
    exact ⟨⟨m.toUniformSpace, rfl, inferInstance⟩⟩
  have hmeas0 (q : ℝ × ℝ) : Measurable (barrierConvolutionIntegrand κ phi q) :=
    (hκ.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
      (hψ.measurable.comp (measurable_id.prodMk measurable_const))
  have hmeas1 q := (barrierConvolutionJets_measurable h ha κ hκ q).1
  have hmeas2 q := (barrierConvolutionJets_measurable h ha κ hκ q).2
  have hae : ∀ᵐ Y ∂mu, Y ∈ K ∧ Y ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY hn
    exact ⟨hY, hn⟩
  have hs2 : ContDiffOn ℝ 2 (fun q => ∫ Y, barrierConvolutionIntegrand κ phi q Y ∂mu) U ∧
      (∀ q ∈ U, HasFDerivAt (fun p => ∫ Y, barrierConvolutionIntegrand κ phi p Y ∂mu)
        (∫ Y, barrierConvolutionJet κ phi q Y ∂mu) q) ∧
      (∀ q ∈ U, HasFDerivAt (fun p => ∫ Y, barrierConvolutionJet κ phi p Y ∂mu)
        (∫ Y, barrierConvolutionSecondJet κ phi q Y ∂mu) q) := by
    apply singular_parameter_integral_contDiffOn_two mu Metric.isOpen_ball
      (barrierConvolutionIntegrand κ phi) (barrierConvolutionJet κ phi)
      (barrierConvolutionSecondJet κ phi) b0 b1 b2 hb0 hb1 hb2
      (fun q _ => (hmeas0 q).aestronglyMeasurable)
      (fun q _ => (hmeas1 q).aestronglyMeasurable)
      (fun q _ => (hmeas2 q).aestronglyMeasurable)
    · filter_upwards [hae] with Y hY
      intro q hq
      rw [barrierConvolutionIntegrand, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbκ0 _) (hbphi q hq Y hY.1) (abs_nonneg _) hK0
    · filter_upwards [hae] with Y hY
      intro q hq
      have hvb := barrier_position_fiber_bound (alpha - 1) (by linarith) _ Cv hCv hbv
        Y q.2 hY.2
      -- The first convolution jet only needs the value and first velocity fiber majorants.
      have barrierConvolutionJet_norm_le : ‖barrierConvolutionJet κ phi q Y‖ ≤
            |deriv κ (q.1 - Y)| * |bellmanOriginExtension phi (Y, q.2)| +
              |κ (q.1 - Y)| * |bellmanDv phi (Y, q.2)| := by
        simpa [barrierConvolutionJet, abs_mul] using
          barrier_projection_norm_le
            (deriv κ (q.1 - Y) * bellmanOriginExtension phi (Y, q.2))
            (κ (q.1 - Y) * bellmanDv phi (Y, q.2))
      apply (barrierConvolutionJet_norm_le).trans
      calc
        _ ≤ K1 * B + K0 * (Cv * |Y| ^ ((alpha - 1) / 3)) := by
          gcongr
          all_goals first
          | exact hbκ1 _
          | exact hbphi q hq Y hY.1
          | exact hbκ0 _
        _ = _ := by ring
    · filter_upwards [hae] with Y hY
      intro q hq
      have hvb := barrier_position_fiber_bound (alpha - 1) (by linarith) _ Cv hCv hbv
        Y q.2 hY.2
      have hvvb := barrier_position_fiber_bound (alpha - 2) (by linarith) _ Cvv hCvv hbvv
        Y q.2 hY.2
      -- The second convolution jet needs only the locally integrable second velocity majorant.
      have barrierConvolutionSecondJet_norm_le : ‖barrierConvolutionSecondJet κ phi q Y‖ ≤
            |deriv (deriv κ) (q.1 - Y)| * |bellmanOriginExtension phi (Y, q.2)| +
              2 * |deriv κ (q.1 - Y)| * |bellmanDv phi (Y, q.2)| +
                |κ (q.1 - Y)| * |bellmanDvv phi (Y, q.2)| := by
        unfold barrierConvolutionSecondJet
        have h1 := barrier_projection_norm_le
          (deriv (deriv κ) (q.1 - Y) * bellmanOriginExtension phi (Y, q.2))
          (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2))
        have h2 := barrier_projection_norm_le
          (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2))
          (κ (q.1 - Y) * bellmanDvv phi (Y, q.2))
        have hh := norm_add_le
          ((deriv (deriv κ) (q.1 - Y) * bellmanOriginExtension phi (Y, q.2)) •
            barrierPositionProjection + (deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) •
            barrierVelocityProjection |>.smulRight barrierPositionProjection)
          ((deriv κ (q.1 - Y) * bellmanDv phi (Y, q.2)) • barrierPositionProjection +
            (κ (q.1 - Y) * bellmanDvv phi (Y, q.2)) • barrierVelocityProjection
              |>.smulRight barrierVelocityProjection)
        have hX : ‖barrierPositionProjection‖ = 1 := ContinuousLinearMap.norm_fst ℝ ℝ ℝ
        have hv : ‖barrierVelocityProjection‖ = 1 := ContinuousLinearMap.norm_snd ℝ ℝ ℝ
        simp only [ContinuousLinearMap.norm_smulRight_apply, hX, hv] at hh
        simp at h1 h2
        linarith
      apply (barrierConvolutionSecondJet_norm_le).trans
      calc
        _ ≤ K2 * B + 2 * K1 * (Cv * |Y| ^ ((alpha - 1) / 3)) +
            K0 * (Cvv * |Y| ^ ((alpha - 2) / 3)) := by
          gcongr
          all_goals first
          | exact hbκ2 _
          | exact hbphi q hq Y hY.1
          | exact hbκ1 _
          | exact hvb
          | exact hbκ0 _
        _ = _ := by ring
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY
      intro q _
      -- The displayed first jet is the actual Fréchet derivative of the integrand.
      convert ((((hκ.differentiable (by norm_num) (q.1 - Y)).hasDerivAt).comp_hasFDerivAt q
        ((hasFDerivAt_fst ).sub_const Y)).mul (barrier_slice_hasFDerivAt h q Y hY)) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        simp [barrierConvolutionJet, barrierPositionProjection]
        ring
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY
      intro q _
      -- The displayed second jet is the actual derivative of the displayed first jet.
      have hk := ((hκ.differentiable (by norm_num) (q.1 - Y)).hasDerivAt).comp_hasFDerivAt q
        ((hasFDerivAt_fst (𝕜 := ℝ) ).sub_const Y)
      have hk' := ((hκ.differentiable_deriv_two (q.1 - Y)).hasDerivAt).comp_hasFDerivAt q
        ((hasFDerivAt_fst (𝕜 := ℝ) ).sub_const Y)
      have hp := barrier_slice_hasFDerivAt h q Y hY
      -- The first velocity jet has its actual second slice derivative off the position origin.
      have barrier_dv_slice_hasFDerivAt : HasFDerivAt (fun p => bellmanDv phi (Y, p.2))
            (bellmanDvv phi (Y, q.2) • barrierVelocityProjection) q := by
        have hq : (Y, q.2) ∈ bellmanPuncturedSet := fun he => hY (congrArg Prod.fst he)
        have hd := ((h.directional_contDiffOn (0, 1)).contDiffAt
          (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt (by norm_num)
        exact (bellman_hasDerivAt_second hd).comp_hasFDerivAt q hasFDerivAt_snd
      have hp' := barrier_dv_slice_hasFDerivAt
      have hh := ((hk'.mul hp).smul_const barrierPositionProjection).add
        ((hk.mul hp').smul_const barrierVelocityProjection)
      convert hh using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        apply ContinuousLinearMap.ext
        intro u
        simp [barrierConvolutionSecondJet, barrierPositionProjection, barrierVelocityProjection]
        ring
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with Y hY
      exact (barrierConvolutionSecondJet_continuous h ha κ hκ Y hY).continuousOn
  have he : positionBarrierConvolution κ phi =ᶠ[𝓝 q0]
      fun q => ∫ Y, barrierConvolutionIntegrand κ phi q Y ∂mu := by
    filter_upwards [Metric.ball_mem_nhds q0 (by norm_num : (0 : ℝ) < 1)] with q hq
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) ?_).symm
    intro Y hY
    rw [barrierConvolutionIntegrand, (hwindow q hq Y hY).1, zero_mul]
  have hq0 : q0 ∈ U := Metric.mem_ball_self (by norm_num)
  have he1 : (fun q => ∫ Y, barrierConvolutionJet κ phi q Y) =ᶠ[𝓝 q0]
      fun q => ∫ Y, barrierConvolutionJet κ phi q Y ∂mu := by
    filter_upwards [Metric.ball_mem_nhds q0 (by norm_num : (0 : ℝ) < 1)] with q hq
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) ?_).symm
    intro Y hY
    obtain ⟨h0, h1, _⟩ := hwindow q hq Y hY
    simp only [barrierConvolutionJet, h0, h1, zero_mul, zero_smul, add_zero]
  have he2 : (∫ Y, barrierConvolutionSecondJet κ phi q0 Y) =
      ∫ Y, barrierConvolutionSecondJet κ phi q0 Y ∂mu := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) ?_).symm
    intro Y hY
    obtain ⟨h0, h1, h2⟩ := hwindow q0 hq0 Y hY
    simp only [barrierConvolutionSecondJet, h0, h1, h2, zero_mul, zero_smul, add_zero,
      ContinuousLinearMap.zero_smulRight]
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousLinearMap.ext
    intro u
    simp
  have hcd := (hs2.1 q0 hq0).contDiffAt (Metric.ball_mem_nhds q0 (by norm_num))
  refine ⟨hcd.congr_of_eventuallyEq he, ?_, ?_⟩
  · rw [he1.eq_of_nhds]
    exact (hs2.2.1 q0 hq0).congr_of_eventuallyEq he
  · rw [he2]
    exact (hs2.2.2 q0 hq0).congr_of_eventuallyEq he1

/-- The position convolution agrees with the literal parameter integral. -/
theorem positionConvolution_barrier_eq (eta : ℝ → ℝ) (phi : (ℝ × ℝ) → ℝ) :
    positionConvolution eta (bellmanOriginExtension phi) =
      positionBarrierConvolution eta phi := rfl

/-- Position smoothing has joint C² regularity required by the compact Green API. -/
theorem barrier_position_regularization_joint {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) :
    ContDiff ℝ 2 (positionConvolution eta (bellmanOriginExtension phi)) := by
  rw [positionConvolution_barrier_eq]
  -- Position smoothing is C² on the entire physical plane, including zero velocity.
  rw [contDiff_iff_contDiffAt]
  exact fun q => (positionBarrierConvolution_jet_spec h ha ha1 eta (heta.1.of_le (by simp)) heta.2.1 q).1

/-- Continuous barrier fibers against a fixed compact mollifier are genuinely integrable. -/
theorem positionConvolution_displacement_integrable (eta : ℝ → ℝ)
    (heta : IsNonnegativeUnitSmoothMollifier eta) (Phi : (ℝ × ℝ) → ℝ)
    (hPhi : Continuous Phi) (q : ℝ × ℝ) :
    Integrable (fun Y => eta Y * Phi (q.1 - Y, q.2)) volume := (heta.1.continuous.mul
      (hPhi.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).integrable_of_hasCompactSupport heta.2.1.mul_right

/-- A nonnegative normalized position convolution preserves the same coordinate modulus. -/
theorem positionConvolution_modulus (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta) (Phi : (ℝ × ℝ) → ℝ) (hPhi : Continuous Phi) (alpha D : ℝ) (hm : ∀ z w , |Phi z - Phi w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha)):
    ∀ z w , |positionConvolution eta Phi z - positionConvolution eta Phi w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  intro z w
  let B := D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha)
  have hzi := positionConvolution_displacement_integrable eta heta Phi hPhi z
  have hwi := positionConvolution_displacement_integrable eta heta Phi hPhi w
  have hbd (Y : ℝ) : |eta Y * Phi (z.1 - Y, z.2) - eta Y * Phi (w.1 - Y, w.2)| ≤
      eta Y * B := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (heta.2.2.1 Y)]
    apply mul_le_mul_of_nonneg_left _ (heta.2.2.1 Y)
    grind
  rw [positionConvolution_displacement, positionConvolution_displacement,
    ← integral_sub hzi hwi]
  calc
    _ ≤ ∫ Y, |eta Y * Phi (z.1 - Y, z.2) - eta Y * Phi (w.1 - Y, w.2)| :=
      abs_integral_le_integral_abs
    _ ≤ _ := integral_mono (hzi.sub hwi).abs ((heta.1.continuous.integrable_of_hasCompactSupport heta.2.1).mul_const B) hbd
    _ = B := by rw [integral_mul_const, heta.2.2.2, one_mul]

/-- The three jet fibers are integrable on every compact position interval, uniformly in v. -/
theorem barrier_jet_fiber_integrable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1)
    (v a b : ℝ) :
    IntegrableOn (fun X => bellmanDx phi (X, v)) (Icc a b) volume ∧
    IntegrableOn (fun X => bellmanDv phi (X, v)) (Icc a b) volume ∧
    IntegrableOn (fun X => bellmanDvv phi (X, v)) (Icc a b) volume := by
  have hi (beta : ℝ) (hb : -3 < beta) (hb0 : beta ≤ 0)
      (f : (ℝ × ℝ) → ℝ) (hc : ContinuousOn f bellmanPuncturedSet)
      (C : ℝ) (hC : 0 ≤ C)
      (hbound : ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta) :
      IntegrableOn (fun X => f (X, v)) (Icc a b) volume := by
    apply (((bellman_abs_rpow_locallyIntegrable (beta / 3) (by linarith)).smul C)
      |>.integrableOn_isCompact (isCompact_Icc )).mono' ((measurable_of_continuousOn_compl_singleton (0, 0) hc).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with X hX
    simpa using
      barrier_position_fiber_bound beta hb0 f C hC hbound X v hX
  obtain ⟨_, hX, hv, hvv⟩ := h.origin_jet_bounds
  obtain ⟨CX, hCX, hbX⟩ := hX
  obtain ⟨Cv, hCv, hbv⟩ := hv
  obtain ⟨Cvv, hCvv, hbvv⟩ := hvv
  exact ⟨hi (alpha - 3) (by linarith) (by linarith) _ h.dx_continuousOn CX hCX hbX, hi (alpha - 1) (by linarith) (by linarith) _
      (h.directional_contDiffOn (0, 1)).continuousOn Cv hCv hbv, hi (alpha - 2) (by linarith) (by linarith) _ h.dvv_continuousOn Cvv hCvv hbvv⟩

/-- All source velocity fibers are locally integrable, including at velocity zero. -/
theorem barrier_velocity_fibers_locallyIntegrable {alpha : ℝ} {Phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha Phi) (ha : 0 < alpha) (ha1 : alpha < 1) (v : ℝ) :
    LocallyIntegrable (fun X => bellmanDv Phi (X, v)) volume ∧
      LocallyIntegrable (fun X => bellmanDvv Phi (X, v)) volume := by
  have hi (f : ℝ → ℝ) (hf : ∀ a b, IntegrableOn f (Icc a b) volume) :
      LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_lt
    apply (hf (-R) R).mono_set
    intro x hx
    exact abs_le.mp (by simpa using (hR x hx).le)
  exact ⟨hi _ (fun a b => (barrier_jet_fiber_integrable h ha ha1 v a b).2.1),
    hi _ (fun a b => (barrier_jet_fiber_integrable h ha ha1 v a b).2.2)⟩

/-- A dominated source velocity jet passes through the position integral.
The derivative and majorant hypotheses here are discharged by the homogeneous source jets. -/
theorem position_convolution_velocity_hasDerivAt
    (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta)
    (f g : (ℝ × ℝ) → ℝ) (X : ℝ) (v : ℝ)
    (hf : LocallyIntegrable (fun Y => f (Y, v)) volume)
    (hg : Measurable g) (p C : ℝ) (hp : -1 < p)
    (hb : ∀ Y , Y ≠ 0 → ∀ w , |g (Y, w)| ≤ C * |Y| ^ p)
    (hd : ∀ Y , Y ≠ 0 → ∀ w ,
      HasDerivAt (fun u => f (Y, u)) (g (Y, w)) w)
    (hfm : ∀ w , Measurable (fun Y => f (Y, w))) :
    HasDerivAt (fun w => positionConvolution eta f (X, w))
      (positionConvolution eta g (X, v)) v := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    
    (F' := fun w Y => eta (X - Y) * g (Y, w))
    (s := univ)
    (by simp) ?_ (position_kernel_integrable eta _ heta.1.continuous heta.2.1 hf X)
    ?_ ?_ ((position_kernel_integrable eta (fun Y => |Y| ^ p)
    heta.1.continuous heta.2.1 (bellman_abs_rpow_locallyIntegrable p hp) X).const_mul C) ?_).2
  · exact Eventually.of_forall (fun w =>
      ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        (hfm w)).aestronglyMeasurable)
  · exact ((heta.1.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
      (hg.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · filter_upwards [volume.ae_ne 0] with Y hY w _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heta.2.2.1 (X - Y))]
    exact (mul_le_mul_of_nonneg_left (hb Y hY w) (heta.2.2.1 (X - Y))).trans_eq
      (by ring)
  · filter_upwards [volume.ae_ne 0] with Y hY w _
    exact (hd Y hY w).const_mul (eta (X - Y))

end KineticAleksandrovChallenge
