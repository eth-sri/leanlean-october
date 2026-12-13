module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusDirectional
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PDEFoundation.Measure.OneDimensionalCoordinate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE

variable {lam Lam : ℝ}

section
open MeasureTheory Filter
open scoped Topology
/-- A fixed genuine smooth cutoff with the required normalized radii. -/
def clockCutoff : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 7 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The cutoff equals one throughout the normalized active interval. -/
theorem clockCutoff_eq_one {y : ℝ} (hy : |y| ≤ 3 / 4) : clockCutoff y = 1 := by
  apply clockCutoff.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, clockCutoff] using hy

/-- Away from the cutoff region it vanishes on a neighborhood, not just at one point. -/
theorem clockCutoff_eventually_zero {y : ℝ} (hy : ¬ |y| < 1) :
    ∀ᶠ t in 𝓝 y, clockCutoff t = 0 := by
  have hh : (7 / 8 : ℝ) < |y| := by linarith only [not_lt.mp hy]
  have hn : ∀ᶠ t in 𝓝 y, (7 / 8 : ℝ) < |t| :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hh
  filter_upwards [hn] with t ht
  apply clockCutoff.zero_of_le_dist
  simpa only [Real.dist_eq, sub_zero, clockCutoff] using ht.le

section
variable (c : Clock)
include c

/-- The exact convex diffusion extension from the source proof. -/
def Clock.extendedDiffusion (lam : ℝ) (a : ℝ → ℝ → ℝ)
    (e : Point) (s y : ℝ) : ℝ :=
  clockCutoff y * c.diffusion a e s y + (1 - clockCutoff y) * lam

/-- The exact convex derivative to be integrated for the transport extension. -/
def Clock.extendedDriftDerivative (y : ℝ) : ℝ :=
  clockCutoff y * (c.vbar ^ 2 / (c.vbar + c.r * y) ^ 2) + 1 - clockCutoff y

/-- The exact integral transport extension, normalized to vanish at zero. -/
def Clock.extendedDrift (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, c.extendedDriftDerivative t

/-- The diffusion extension is genuinely smooth, including outside the raw denominator region. -/
theorem Clock.extendedDiffusion_smooth
    (A : SmoothAutonomous lam Lam) (e : Point) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (c.extendedDiffusion lam A.a e)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hy : |q.2| < 1
  · exact ((clockCutoff.contDiffAt.comp q contDiffAt_snd).mul
      (c.diffusion_contDiffAt A e q (c.normalized_ne_zero hy))).add
      ((contDiffAt_const.sub (clockCutoff.contDiffAt.comp q contDiffAt_snd)).mul
        contDiffAt_const)
  · have hz := clockCutoff_eventually_zero hy
    have hq :=
      (continuous_snd.continuousAt.tendsto.eventually hz)
    apply (contDiffAt_const (c := lam)).congr_of_eventuallyEq
    filter_upwards [hq] with p hp
    simp only [Function.uncurry, Clock.extendedDiffusion, hp, zero_mul, sub_zero, one_mul, zero_add]

/-- The extended drift derivative is globally smooth. -/
theorem Clock.extendedDriftDerivative_smooth :
    ContDiff ℝ (⊤ : ℕ∞) c.extendedDriftDerivative := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : |y| < 1
  · have hd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t : ℝ => c.vbar ^ 2 / (c.vbar + c.r * t) ^ 2) y :=
      contDiffAt_const.div
        ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).pow 2)
        (pow_ne_zero _ (c.normalized_ne_zero hy))
    exact ((clockCutoff.contDiffAt.mul hd).add contDiffAt_const).sub clockCutoff.contDiffAt
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [clockCutoff_eventually_zero hy] with t ht
    simp only [Clock.extendedDriftDerivative, ht, zero_mul, zero_add, sub_zero]

end

/-- The extension agrees with the raw diffusion on the normalized active interval. -/
theorem Clock.extendedDiffusion_eq {lam : ℝ} (c : Clock) (a : ℝ → ℝ → ℝ)
    (e : Point) (s y : ℝ) (hy : y ∈ normalizedActive) :
    c.extendedDiffusion lam a e s y = c.diffusion a e s y := by
  have hy' := hy
  have hb := (abs_lt.mpr
    ⟨by linarith only [hy'.1], hy'.2⟩).le
  simp only [Clock.extendedDiffusion, clockCutoff_eq_one hb, one_mul, sub_self, zero_mul,
    add_zero]

/-- The global diffusion bounds depend only on the original ellipticity constants. -/
theorem Clock.extendedDiffusion_bounds (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (c : Clock) (A : SmoothAutonomous lam Lam)
    (e : Point) (s y : ℝ) :
    3 * lam / 5 ≤ c.extendedDiffusion lam A.a e s y ∧
      c.extendedDiffusion lam A.a e s y ≤ 3 * Lam := by
  by_cases hy : |y| < 1
  · have hb := c.diffusion_bounds hlam hLam A e s y hy
    have ht0 : 0 ≤ clockCutoff y := clockCutoff.nonneg
    have ht1 : clockCutoff y ≤ 1 := clockCutoff.le_one
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr hb.1)
    have h2 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (by
      linarith only [hlam] : 3 * lam / 5 ≤ lam))
    have h3 := mul_nonneg ht0 (sub_nonneg.mpr hb.2)
    have h4 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (by
      linarith only [hlam, hLam] : lam ≤ 3 * Lam))
    simp only [Clock.extendedDiffusion]
    constructor <;> nlinarith only [h1, h2, h3, h4]
  · have ht : clockCutoff y = 0 := by
      apply clockCutoff.zero_of_le_dist
      have hh : (7 / 8 : ℝ) ≤ |y| := by linarith only [not_lt.mp hy]
      simpa only [Real.dist_eq, sub_zero, clockCutoff] using hh
    simp only [Clock.extendedDiffusion, ht, zero_mul, sub_zero, one_mul, zero_add]
    constructor <;> linarith only [hlam, hLam]

section
variable (c : Clock)

/-- The convex extension of the derivative retains the universal source bounds. -/
theorem Clock.extendedDriftDerivative_bounds (y : ℝ) :
    (9 / 25 : ℝ) ≤ c.extendedDriftDerivative y ∧ c.extendedDriftDerivative y ≤ 9 := by
  by_cases hy : |y| < 1
  · have hb := c.drift_deriv_bounds hy
    rw [(c.hasDerivAt_drift hy).deriv] at hb
    have ht0 : 0 ≤ clockCutoff y := clockCutoff.nonneg
    have ht1 : clockCutoff y ≤ 1 := clockCutoff.le_one
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr hb.1)
    have h2 := mul_nonneg ht0 (sub_nonneg.mpr hb.2)
    simp only [Clock.extendedDriftDerivative]
    constructor <;> nlinarith only [h1, h2, ht0, ht1]
  · have ht : clockCutoff y = 0 := by
      apply clockCutoff.zero_of_le_dist
      have hh : (7 / 8 : ℝ) ≤ |y| := by linarith only [not_lt.mp hy]
      simpa only [Real.dist_eq, sub_zero, clockCutoff] using hh
    simp only [Clock.extendedDriftDerivative, ht, zero_mul, zero_add, sub_zero]
    norm_num

/-- The integrated extension has exactly the constructed derivative at every point. -/
theorem Clock.hasDerivAt_extendedDrift (y : ℝ) :
    HasDerivAt c.extendedDrift (c.extendedDriftDerivative y) y := by
  have hc := c.extendedDriftDerivative_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The transport extension is globally C-infinity, not merely continuously differentiable. -/
theorem Clock.extendedDrift_smooth :
    ContDiff ℝ (⊤ : ℕ∞) c.extendedDrift := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (c.hasDerivAt_extendedDrift y).differentiableAt, ?_⟩
  have hd :=
    funext (fun y => (c.hasDerivAt_extendedDrift y).deriv)
  rw [hd]
  exact c.extendedDriftDerivative_smooth

/-- The derivative of the extension has the universal bounds everywhere. -/
theorem Clock.extendedDrift_deriv_bounds (y : ℝ) :
    (9 / 25 : ℝ) ≤ deriv c.extendedDrift y ∧ deriv c.extendedDrift y ≤ 9 := by
  rw [(c.hasDerivAt_extendedDrift y).deriv]
  exact c.extendedDriftDerivative_bounds y

/-- The integrated transport extension agrees with the original drift on `J*`. -/
theorem Clock.extendedDrift_eq {y : ℝ} (hy : y ∈ normalizedActive) :
    c.extendedDrift y = c.drift y := by
  have hy' := hy
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y, |t| ≤ 3 / 4 := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ht | ht
    · rw [abs_of_nonneg ht.1]
      exact ht.2.trans hy'.2.le
    · rw [abs_of_nonpos ht.2]
      linarith only [ht.1, hy'.1]
  have hh : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt c.drift (c.extendedDriftDerivative t) t := by
    intro t ht
    have hb := hd t ht
    have hs : |t| < 1 := by linarith only [hb]
    simpa only [Clock.extendedDriftDerivative, clockCutoff_eq_one hb, one_mul,
      add_sub_cancel_right] using! c.hasDerivAt_drift hs
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    (c.extendedDriftDerivative_smooth.continuous.intervalIntegrable 0 y)
  simpa only [Clock.extendedDrift, Clock.drift, mul_zero, zero_div, sub_zero] using heq
end

end

section
open HypoellipticAleksandrov.Parabolic
section
variable (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point)

/-- The full backward operator is the autonomous scalar operator in dimension one. -/
theorem backwardOperator_autonomous :
    backwardOperator (autonomousCoefficient a) u p = autonomousScalarOperator a u p := by
  simp only [backwardOperator, autonomousScalarOperator, autonomousCoefficient,
    fullKineticCoefficientAt, matrixContraction, vecDot, Fin.sum_univ_one]

/-- The full forward operator agrees with the scalar forward evaluator. -/
theorem forwardOperator_autonomous :
    forwardKineticOperator (autonomousCoefficient a) u p = forwardScalarOperator a u p := by
  simp only [forwardKineticOperator, forwardScalarOperator, autonomousCoefficient,
    fullKineticCoefficientAt, matrixContraction, vecDot, Fin.sum_univ_one]

/-- The source reflection converts the autonomous backward equation to its forward equation. -/
theorem autonomousScalarOperator_reflection :
    forwardScalarOperator (reflectedAutonomous a) (u ∘ kineticReflection) p =
      -autonomousScalarOperator a u (kineticReflection p) := by
  rw [forwardScalarOperator, autonomousScalarOperator, kineticTimeDerivative_reflection,
    kineticPositionGradient_reflection, kineticVelocityHessian_reflection]
  simp only [reflectedAutonomous, kineticReflection, Pi.neg_apply]
  ring

end

/-- Reflection preserves the scalar pointwise coefficient bounds. -/
theorem reflectedAutonomous_bounds (A : SmoothAutonomous lam Lam) :
    ∀ x v, lam ≤ reflectedAutonomous A.a x v ∧ reflectedAutonomous A.a x v ≤ Lam := by
  intro x v
  exact A.bounds (-x) v

/-- Reflection preserves genuine C-infinity smoothness of the scalar coefficient. -/
theorem reflectedAutonomous_smooth (A : SmoothAutonomous lam Lam) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (reflectedAutonomous A.a)) := by
  exact A.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd)
end

section
open scoped MatrixOrder
/-- Swapping physical coordinates preserves smoothness for the evolution convention. -/
theorem evolutionCoefficient_smooth (A : SmoothAutonomous lam Lam) :
    IsSmoothFullKineticCoefficient (evolutionCoefficient A.a) := by
  intro i j
  exact A.smooth.comp
    (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (contDiff_snd.snd)).prodMk
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (contDiff_snd.fst)))

section
variable (a : ℝ → ℝ → ℝ)

/-- A one-dimensional scalar coefficient is symmetric. -/
theorem autonomousCoefficient_symmetric :
    IsSymmetricFullKineticCoefficient (autonomousCoefficient a) := by
  intro t x v
  rfl

/-- The evolution coefficient is symmetric too. -/
theorem evolutionCoefficient_symmetric :
    IsSymmetricFullKineticCoefficient (evolutionCoefficient a) := by
  intro t y z
  rfl

end

private theorem scalar_matrix_le {a b : ℝ} (hab : a ≤ b) :
    Matrix.diagonal (fun _ : Fin 1 => a) ≤ Matrix.diagonal (fun _ : Fin 1 => b) := by
  rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr hab

private theorem scalar_diagonal (a : ℝ) :
    Matrix.diagonal (fun _ : Fin 1 => a) = fun _ _ => a := by
  ext i j
  have hi := Fin.eq_zero i
  have hj := Fin.eq_zero j
  subst i
  subst j
  exact Matrix.diagonal_apply_eq _ _

private theorem scalar_smul_identity (a : ℝ) :
    a • (1 : Mat 1) = fun _ _ => a := by
  ext i j
  have hi := Fin.eq_zero i
  have hj := Fin.eq_zero j
  subst i
  subst j
  simp

/-- Pointwise scalar ellipticity is exactly full-matrix Loewner ellipticity in dimension one. -/
theorem autonomousCoefficient_bounds (A : SmoothAutonomous lam Lam) :
    HasEverywhereLoewnerBounds lam Lam (autonomousCoefficient A.a) := by
  intro t x v
  simp only [scalar_smul_identity]
  have heq : autonomousCoefficient A.a t x v =
      Matrix.diagonal (fun _ : Fin 1 => A.a (x 0) (v 0)) :=
    (scalar_diagonal _).symm
  rw [← scalar_diagonal lam, ← scalar_diagonal Lam, heq]
  exact ⟨scalar_matrix_le (A.bounds (x 0) (v 0)).1,
    scalar_matrix_le (A.bounds (x 0) (v 0)).2⟩

/-- The physical bounds survive the Section Two coordinate exchange. -/
theorem evolutionCoefficient_bounds (A : SmoothAutonomous lam Lam) :
    HasEverywhereLoewnerBounds lam Lam (evolutionCoefficient A.a) := by
  intro t y z
  simp only [scalar_smul_identity]
  have heq : evolutionCoefficient A.a t y z =
      Matrix.diagonal (fun _ : Fin 1 => A.a (z 0) (y 0)) :=
    (scalar_diagonal _).symm
  rw [← scalar_diagonal lam, ← scalar_diagonal Lam, heq]
  exact ⟨scalar_matrix_le (A.bounds (z 0) (y 0)).1,
    scalar_matrix_le (A.bounds (z 0) (y 0)).2⟩
end

section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Convolution Topology
/-- Shrinking normalized scalar bumps with fixed inner-to-outer radius ratio. -/
def scalarBorelBump (j : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨(1 / ((j : ℝ) + 1)) / 2, 1 / ((j : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

/-- Mollification in the two physical scalar coordinates. -/
def scalarBorelConvolution (φ : ContDiffBump (0 : ℝ × ℝ))
    (a : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x v => (φ.normed volume ⋆[lsmul ℝ ℝ, volume] Function.uncurry a) (x, v)

section
variable (hlam : 0 < lam) (a : ℝ → ℝ → ℝ) (ha : Measurable (Function.uncurry a)) (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam)
include hlam ha hb

/-- Bounded Borel scalar coefficients are locally integrable. -/
theorem scalar_borel_locallyIntegrable :
    LocallyIntegrable (Function.uncurry a) volume := by
  apply (locallyIntegrable_const Lam).mono ha.aestronglyMeasurable
  filter_upwards with z
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (hlam.le.trans (hb z.1 z.2).1),
    Real.norm_of_nonneg (hlam.le.trans (hb z.1 z.2).1 |>.trans (hb z.1 z.2).2)]
  exact (hb z.1 z.2).2

/-- Scalar convolution is smooth and retains the original pointwise interval. -/
theorem scalarBorelConvolution_spec
    (φ : ContDiffBump (0 : ℝ × ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (scalarBorelConvolution φ a)) ∧
      ∀ x v, lam ≤ scalarBorelConvolution φ a x v ∧
        scalarBorelConvolution φ a x v ≤ Lam := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hloc := scalar_borel_locallyIntegrable hlam a ha hb
  refine ⟨φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hloc, ?_⟩
  intro x v
  have hi := φ.hasCompactSupport_normed.convolutionExists_left
    (μ := volume) (lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) hloc (x, v)
  have hl := integral_mono ((φ.integrable_normed (μ := volume)).smul_const lam) hi
    (fun y => mul_le_mul_of_nonneg_left (hb ((x, v) - y).1 ((x, v) - y).2).1
      (φ.nonneg_normed y))
  have hu := integral_mono hi ((φ.integrable_normed (μ := volume)).smul_const Lam)
    (fun y => mul_le_mul_of_nonneg_left (hb ((x, v) - y).1 ((x, v) - y).2).2
      (φ.nonneg_normed y))
  simpa only [scalarBorelConvolution, convolution, lsmul_apply, smul_eq_mul,
    integral_mul_const, φ.integral_normed, one_mul] using And.intro hl hu

/-- Smooth autonomous approximations preserve ellipticity and converge almost everywhere. -/
theorem scalar_borel_coefficient_approximation :
    ∃ C : ℕ → ℝ → ℝ → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (C j)) ∧
        ∀ x v, lam ≤ C j x v ∧ C j x v ≤ Lam) ∧
      ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
        Tendsto (fun j => C j z.1 z.2) atTop (𝓝 (a z.1 z.2)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let C := fun j => scalarBorelConvolution (scalarBorelBump j) a
  refine ⟨C, fun j => scalarBorelConvolution_spec hlam a ha hb _, ?_⟩
  have hr : Tendsto (fun j => (scalarBorelBump j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ j in atTop, (scalarBorelBump j).rOut ≤ 2 * (scalarBorelBump j).rIn := by
    filter_upwards with j
    dsimp only [scalarBorelBump]
    linarith
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hratio
    (scalar_borel_locallyIntegrable hlam a ha hb)

end

/-- Tonelli lifts position-velocity null sets to physical spacetime. -/
theorem scalar_borel_phase_ae_lift {p : (ℝ × ℝ) → Prop}
    (hp : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z) :
    ∀ᵐ P ∂(volume : Measure Point), p (P.position 0, P.velocity 0) := by
  have hv := volumePreserving_vecOneEquivReal.prod volumePreserving_vecOneEquivReal
  have hpv := hv.quasiMeasurePreserving.ae hp
  have hproj : Measure.QuasiMeasurePreserving
      (Prod.snd : ℝ × (Vec 1 × Vec 1) → Vec 1 × Vec 1) volume volume :=
    Measure.quasiMeasurePreserving_snd
  have hp' := hproj.ae hpv
  have h := (KineticPoint.measurePreserving_equivProd 1).quasiMeasurePreserving.ae hp'
  change ∀ᵐ P : Point ∂volume, p (P.position 0, P.velocity 0) at h
  exact h
end

section
open Set MeasureTheory Filter HypoellipticAleksandrov.Parabolic
open scoped Topology ENNReal
/-- The literal scalar Hessian contraction defect; the classical solution stays fixed. -/
def scalarBorelError (C a : ℝ → ℝ → ℝ) (H : Point → ℝ) (P : Point) : ℝ :=
  |(C (P.position 0) (P.velocity 0) - a (P.position 0) (P.velocity 0)) * H P|

/-- The autonomous operator difference is exactly the negative scalar contraction. -/
theorem scalar_borel_operator_sub (C a : ℝ → ℝ → ℝ) (u : Point → ℝ) (P : Point) :
    autonomousScalarOperator C u P - autonomousScalarOperator a u P =
      -(C (P.position 0) (P.velocity 0) - a (P.position 0) (P.velocity 0)) *
        kineticVelocityHessian u P 0 0 := by
  unfold autonomousScalarOperator
  ring

/-- Scalar ellipticity bounds the contraction defect without differentiating coefficients. -/
theorem scalar_borel_error_bound (hlam : 0 < lam)
    {C a : ℝ → ℝ → ℝ} (hC : ∀ x v, lam ≤ C x v ∧ C x v ≤ Lam)
    (ha : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) (H : Point → ℝ) (P : Point) :
    scalarBorelError C a H P ≤ 2 * Lam * |H P| := by
  change |(C (P.position 0) (P.velocity 0) - a (P.position 0) (P.velocity 0)) * H P| ≤ _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hl := hC (P.position 0) (P.velocity 0)
  have hr := ha (P.position 0) (P.velocity 0)
  apply abs_le.mpr
  constructor <;> linarith

/-- For a fixed compact set and continuous Hessian, the scalar defect vanishes in Lp. -/
theorem scalar_borel_inner_error (hlam : 0 < lam)
    (a : ℝ → ℝ → ℝ) (ha : Measurable (Function.uncurry a))
    (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam)
    (C : ℕ → ℝ → ℝ → ℝ)
    (hC : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (C j)) ∧
      ∀ x v, lam ≤ C j x v ∧ C j x v ≤ Lam)
    (hc : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      Tendsto (fun j => C j z.1 z.2) atTop (𝓝 (a z.1 z.2)))
    (K : Set Point) (hK : IsCompact K) (H : Point → ℝ) (hH : ContinuousOn H K)
    {p : ℝ} (hp : 0 < p) :
    (∀ j, ∀ P, scalarBorelError (C j) a H P ≤ 2 * Lam * |H P|) ∧
    (∀ j, MemLp (scalarBorelError (C j) a H) (ENNReal.ofReal p) (volume.restrict K)) ∧
    Tendsto (fun j => (eLpNorm (scalarBorelError (C j) a H)
      (ENNReal.ofReal p) (volume.restrict K)).toReal) atTop (𝓝 0) := by
  have : IsFiniteMeasureOnCompacts (volume : Measure Point) :=
    Measure.IsFiniteMeasureOnCompacts.map
      (volume : Measure (ℝ × (Vec 1 × Vec 1))) (KineticPoint.homeomorphProd 1).symm
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hproj : Measurable (fun P : Point => (P.position 0, P.velocity 0)) :=
    (((continuous_apply 0).comp continuous_position).prodMk
      ((continuous_apply 0).comp continuous_velocity)).measurable
  have hHm : AEStronglyMeasurable H (volume.restrict K) :=
    hH.aestronglyMeasurable hK.measurableSet
  have hm j : AEStronglyMeasurable (scalarBorelError (C j) a H) (volume.restrict K) := by
    exact continuous_abs.comp_aestronglyMeasurable
      ((((hC j).1.continuous.measurable.comp hproj).aestronglyMeasurable.restrict.sub
        (ha.comp hproj).aestronglyMeasurable.restrict).mul hHm)
  have hbounds j := scalar_borel_error_bound hlam (hC j).2 hb H
  obtain ⟨B, hB⟩ := hK.bddAbove_image hH.abs
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hHM P (hP : P ∈ K) : |H P| ≤ M :=
    (hB (mem_image_of_mem _ hP)).trans (le_max_left _ _)
  have hLam0 := hlam.le.trans (hb 0 0).1 |>.trans (hb 0 0).2
  have hbound j : ∀ᵐ P ∂(volume.restrict K), scalarBorelError (C j) a H P ≤
      2 * Lam * M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with P hP
    exact (hbounds j P).trans (mul_le_mul_of_nonneg_left (hHM P hP) (by positivity))
  have heconv : ∀ᵐ P ∂(volume.restrict K),
      Tendsto (fun j => scalarBorelError (C j) a H P) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (scalar_borel_phase_ae_lift hc)] with P hP
    have ht := ((hP.sub_const (a (P.position 0) (P.velocity 0))).mul_const (H P)).abs
    simpa only [sub_self, zero_mul, abs_zero, scalarBorelError] using ht
  refine ⟨hbounds, ?_, borel_bounded_error_norm_tendsto (volume.restrict K) hp
    (by positivity) (fun j => scalarBorelError (C j) a H) hm
    (fun j => Filter.Eventually.of_forall fun P => abs_nonneg _) hbound heconv⟩
  intro j
  apply (memLp_const (2 * Lam * M)).of_le (hm j)
  filter_upwards [hbound j] with P hP
  simpa only [scalarBorelError, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Lam * M)] using hP
end

section
open HypoellipticAleksandrov.Parabolic MeasureTheory Set Filter
open scoped Topology ENNReal
/-- The coefficient limit preserves the complete source estimate on a fixed inner cylinder. -/
theorem scalar_borel_smooth_inner_limit (lam Lam : ℝ) (hlam : 0 < lam) (_hLam : lam ≤ Lam)
    (p : ℝ) (hp : 1 ≤ p) (alpha C₀ : ℝ) (localised : Bool)
    (hsmooth : ∀ a : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) →
      (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (P₀ : Point) (R : ℝ), 0 < R → ∀ u f : Point → ℝ,
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R), autonomousScalarOperator a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
        (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R))).toReal)
    (a : ℝ → ℝ → ℝ) (ha : Measurable (Function.uncurry a))
    (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam)
    (C : ℕ → ℝ → ℝ → ℝ)
    (hC : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (C j)) ∧
      ∀ x v, lam ≤ C j x v ∧ C j x v ≤ Lam)
    (hc : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      Tendsto (fun j => C j z.1 z.2) atTop (𝓝 (a z.1 z.2)))
    {D : Set (Point)} (u f : Point → ℝ) (hreg : IsKineticC112On u D)
    (P₁ : Point) (r : ℝ) (hr : 0 < r)
    (hK : IsCompact (closure (backwardCylinder P₁ r)))
    (hKD : closure (backwardCylinder P₁ r) ⊆ D) (hf : Measurable f)
    (hLp : MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₁ r)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₁ r)),
      autonomousScalarOperator a u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₁ r), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) + C₀ * r ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₁ r))).toReal := by
  classical
  let Q := backwardCylinder P₁ r
  let K := closure Q
  let H : Point → ℝ := fun P => kineticVelocityHessian u P 0 0
  have hH : ContinuousOn H K :=
    (continuous_apply 0).comp_continuousOn
      ((continuous_apply 0).comp_continuousOn
        (hreg.continuousOn_kineticVelocityHessian.mono hKD))
  let Hext := K.indicator H
  let e := fun j => scalarBorelError (C j) a Hext
  have he0 j P : 0 ≤ e j P := abs_nonneg _
  have hQ : IsOpen Q := isOpen_backwardCylinder P₁ r hr
  have hQK : Q ⊆ K := subset_closure
  have hregQ := comparison_regular_mono hreg (hQK.trans hKD)
  have hcontK := hreg.continuousOn.mono hKD
  have hHext : Measurable Hext :=
    hH.measurable_piecewise continuousOn_const hK.measurableSet
  have hproj : Measurable (fun P : Point => (P.position 0, P.velocity 0)) :=
    (((continuous_apply 0).comp continuous_position).prodMk
      ((continuous_apply 0).comp continuous_velocity)).measurable
  have hAm := ha.comp hproj
  have hem j : Measurable (e j) :=
    continuous_abs.measurable.comp
      ((((hC j).1.continuous.measurable.comp hproj).sub hAm).mul hHext)
  have heq j : e j =ᵐ[volume.restrict K] scalarBorelError (C j) a H := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with P hP
    simp only [e,scalarBorelError,Hext,indicator_of_mem hP]
  obtain ⟨_,hmraw,htraw⟩ := scalar_borel_inner_error hlam a ha hb C hC hc K hK H hH
    (lt_of_lt_of_le zero_lt_one hp)
  have hmK j : MemLp (e j) (ENNReal.ofReal p) (volume.restrict K) :=
    (hmraw j).ae_eq (heq j).symm
  have hμ : volume.restrict Q ≤ volume.restrict K := Measure.restrict_mono_set volume hQK
  have hme j : MemLp (e j) (ENNReal.ofReal p) (volume.restrict Q) := (hmK j).mono_measure hμ
  have hte : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
      (volume.restrict Q)).toReal) atTop (𝓝 0) := by
    have htK : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
        (volume.restrict K)).toReal) atTop (𝓝 0) := by
      simpa only [eLpNorm_congr_ae (heq _)] using htraw
    apply squeeze_zero (fun j => ENNReal.toReal_nonneg) _ htK
    intro j
    exact ENNReal.toReal_mono (hmK j).eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)
  let F := borelSource localised u f
  let G := fun j => borelSource localised u (f + e j)
  have hFp := borelSource_memLp hQ localised u f hregQ.continuousOn hLp
  have hpert j : MemLp (fun P => max ((f + e j) P) 0) (ENNReal.ofReal p)
      (volume.restrict Q) := by
    apply (hLp.add (hme j)).of_le ((hf.add (hem j)).sup measurable_const).aestronglyMeasurable
    filter_upwards with P
    change ‖max (f P + e j P) 0‖ ≤ ‖max (f P) 0 + e j P‖
    simp only [Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (add_nonneg (le_max_right _ _) (he0 j P))]
    exact max_le (by linarith only [le_max_left (f P) 0])
      (add_nonneg (le_max_right (f P) 0) (he0 j P))
  have hGp j := borelSource_memLp hQ localised u (f + e j) hregQ.continuousOn (hpert j)
  have htG := borel_source_norm_tendsto hp F G e hFp hme
    (fun j => (hGp j).aestronglyMeasurable)
    (Filter.Eventually.of_forall (borelSource_nonneg localised u f))
    (fun j => Filter.Eventually.of_forall (borelSource_nonneg localised u (f + e j)))
    (fun j => Filter.Eventually.of_forall (he0 j))
    (fun j => Filter.Eventually.of_forall fun P => borelSource_error_le localised u f P (he0 j P))
    hte
  have hineq j : ∀ P ∈ K, u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) +
      C₀ * r ^ alpha * (eLpNorm (G j) (ENNReal.ofReal p) (volume.restrict Q)).toReal := by
    apply hsmooth (C j) (hC j).1 (hC j).2
      P₁ r hr u (f + e j) hcontK hregQ (hf.add (hem j)) (hpert j)
    filter_upwards [hsub,ae_restrict_mem hQ.measurableSet] with P hsubP hP
    have heP : e j P = scalarBorelError (C j) a H P := by
      simp only [e,scalarBorelError,Hext,indicator_of_mem (hQK hP)]
    have hdiff := scalar_borel_operator_sub (C j) a u P
    have hab := neg_le_abs ((C j (P.position 0) (P.velocity 0) -
      a (P.position 0) (P.velocity 0)) * H P)
    dsimp only [scalarBorelError, H] at heP
    change autonomousScalarOperator (C j) u P ≤ f P + e j P
    rw [heP]
    linarith only [hdiff, hsubP, hab]
  intro P hP
  exact ge_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.mul htG))
    (Filter.Eventually.of_forall fun j => hineq j P hP)
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
