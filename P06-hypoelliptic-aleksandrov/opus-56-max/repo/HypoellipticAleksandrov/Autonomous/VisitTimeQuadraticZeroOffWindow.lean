module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.EnlargedPositionVisitMassPowerSumDecayLe
public import Mathlib.Tactic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Evolution.TerminalKernelDomainDominationOfMasterEq
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Green.GreenPotentials
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.ReconstructionGreenPotentialError
public import HypoellipticAleksandrov.Autonomous.NestedIntervalDomainFrontierOfEndpoint
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import HypoellipticAleksandrov.Autonomous.VisitQuadraticSecond
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.EnlargedActiveGreenMixtureLeAllTime
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators CompactlySupported Topology Classical MatrixOrder Matrix.Norms.Elementwise Convolution

namespace KineticAleksandrovChallenge

/-- The source double q-power sum follows from the literal time and cell counts.
This helper is applied only after its two decay premises are proved for the same measure. -/
theorem enlargedPositionVisitMass_power_sum_horizon_le
    (nu : Measure Point) [IsFiniteMeasure nu] (c : Clock) (s x R T : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2)
    (hs : ∀ᵐ p ∂nu, p.time < s + T)
    (Ct Cp g q : ℝ) (hCt : 0 ≤ Ct) (hCp : 0 ≤ Cp)
    (hg : 1 < g ∧ g < 2) (hq : 1 < q ∧ q < 3 / 2)
    (htime : ∀ j ,
      enlargedTimeVisitMass nu c s j ≤ Ct * (1 + j) ^ (-1 / 2 : ℝ))
    (hcell : ∀ j k,
      enlargedPositionVisitMass nu c s x j k ≤ Cp * (1 + j) ^ (-g / 2)) :
    (∑' j , ∑' k , ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) ≤
      ENNReal.ofReal ((Cp ^ (q - 1) * Ct *
        ((1 + 1 / (1 - (1 + g * (q - 1)) / 2)) *
          3 ^ (1 - (1 + g * (q - 1)) / 2))) *
            (1 + R / c.r) ^ (1 - g * (q - 1))) := by
  let N := ⌊T / c.r ^ 2⌋₊ + 1
  have hr := c.positive
  have hr2 := sq_pos_of_pos hr
  have hNlo : T / c.r ^ 2 < N := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (T / c.r ^ 2)
  have hNhi : N ≤ T / c.r ^ 2 + 1 := by
    have h := Nat.floor_le (by positivity : 0 ≤ T / c.r ^ 2)
    grind
  have hNhorizon : N ≤ 2 + (R / c.r) ^ 2 := by
    have ht := div_le_div_of_nonneg_right hTR hr2.le
    rw [div_pow] at ⊢
    linarith
  have hz : ∀ j , j ∉ Finset.range (N + 1) →
      (∑' k , ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) = 0 := by
    intro j hj
    have hjN : N ≤ j := by
      grind
    have htj : T ≤ j * c.r ^ 2 := ((div_lt_iff₀ hr2).mp hNlo).le.trans (mul_le_mul_of_nonneg_right (by gcongr) hr2.le)
    simp [(fun k => enlargedPositionVisitMass_eq_zero_of_horizon nu c s x T j k hs htj), Real.zero_rpow (by grind : q ≠ 0), ENNReal.ofReal_zero,
      tsum_zero]
  rw [tsum_eq_sum hz]
  apply (Finset.sum_le_sum (fun j _ =>
    enlargedPositionVisitMass_power_sum_decay_le nu c s x j Ct Cp g q hCp
      hq.1 (htime j) (hcell j))).trans
  have hcoef : 0 ≤ Cp ^ (q - 1) * Ct := mul_nonneg (Real.rpow_nonneg hCp _) hCt
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg hcoef (Real.rpow_nonneg (by positivity) _)), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left
    (position_decay_power_sum_horizon_le g q hg hq R c.r hR.le hr N hNhorizon) hcoef
  linarith

/-- Elapsed-time kernel action, with physical state order `(X,v)`. -/
def fullSpaceAction (E : FullSpaceEvolution) (F : BoundedBorel (EvolutionAmbientState 1))
    (p : Point) : ℝ :=
  if hp : 0 ≤ p.time then
    ∫ x, F (x.2, x.1) ∂E.2.master
      (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position)
  else F (p.position, p.velocity)

/-- Scalar terminal data on the existing evolution carrier. -/
def scalarTerminalDatum (F : BoundedBorel Z) : BoundedBorel (EvolutionAmbientState 1) :=
  F.pullback scalarState (by unfold scalarState; fun_prop)

/-- The scalar physical spacetime point, with order `(t,X,v)`. -/
def point (t X v : ℝ) : Point := ⟨t, fun _ => X, fun _ => v⟩

/-- The literal elapsed-time action of the canonical kernel on scalar physical data. -/
def S {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (t : ℝ) (F : BoundedBorel Z) (z : Z): ℝ :=
  fullSpaceAction (fullSpaceEvolution A)
    (scalarTerminalDatum F) (point t z.1 z.2)

/-- Repack the scalar return comparison without changing its constant or data quantifiers. -/
theorem return_time_ambient_of_scalar
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hReturn : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) F,
      (∀ z, 0 ≤ F z) → ∀ t s X v ,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
      S A t F (X, v) ≤ C * S A s F (X, v)) :
    ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      F, (∀ p, 0 ≤ F p) →
      ∀ (t s : NNReal) (z : Z), 0 < (t : ℝ) →
        2 * (t : ℝ) ≤ s → s ≤ 3 * (t : ℝ) →
        |z.2| ≤ Real.sqrt t →
        let E := fullSpaceEvolution A
        fullSpaceAction E F ⟨t, fun _ => z.1, fun _ => z.2⟩ ≤
          C * fullSpaceAction E F ⟨s, fun _ => z.1, fun _ => z.2⟩ := by
  obtain ⟨C, hC, h⟩ := hReturn
  refine ⟨C, hC, ?_⟩
  intro A F hF t s z ht hs hs1 hv
  let G := F.pullback physicalState (by unfold physicalState; fun_prop)
  have he : scalarTerminalDatum G = F := by
    apply BoundedBorel.ext
    intro w
    change F (fun _ => w.1 0, fun _ => w.2 0) = F w
    have hw : (fun _ => w.1 0, fun _ => w.2 0) = w := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    grind
  simpa [S, he, point] using h A G (fun w => hF (physicalState w)) t s z.1 z.2 ht hs hs1 hv

/-- Source boxes are Borel. -/
theorem box_measurable (A0 r Y : ℝ) : MeasurableSet (box A0 r Y) := (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const |>.inter
    (isClosed_le continuous_snd.abs continuous_const)).measurableSet

/-- Real full-space box probabilities are integrable on every finite time slab. -/
theorem position_box_probability_integrable (E : FullSpaceEvolution) (z : Z)
    (A0 r Y a b : ℝ) :
    Integrable (fun t => (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal)
      (volume.restrict (Ioc a b)) := by
  apply Integrable.mono' (integrable_const 1) (kernelXV_realTime_measurable E z _ (box_measurable A0 r Y)).ennreal_toReal.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ (box A0 r Y))).trans
      (kernelXV_mass_le_one E (Real.toNNReal t) z))

/-- The definition agrees exactly with the source kernel formula at times `0,t`. -/
theorem fullSpaceAction_eq_zeroTime {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (F : BoundedBorel (EvolutionAmbientState 1)) (p : Point) (hp : 0 ≤ p.time) :
    fullSpaceAction E F p = ∫ x, F (x.2, x.1) ∂E.2.master
      (wholeSpaceQuery 0 p.time hp p.velocity p.position) := by
  rw [fullSpaceAction, dite_eq_left hp]
  have hk := fullspace_kernel_timeShift A E hE p.time
    (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position)
  have hq : autonomousQueryShift p.time
      (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position) =
      wholeSpaceQuery 0 p.time hp p.velocity p.position := by
    apply Subtype.ext
    dsimp only [autonomousQueryShift, wholeSpaceQuery]
    congr 1 <;> ring
  rw [hq] at hk
  exact congrArg (fun μ => ∫ x, F (x.2, x.1) ∂μ) hk.symm

/-- The action is exactly the integral against the physical terminal measure. -/
theorem S_eq_integral {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (t : ℝ) (ht : 0 ≤ t) (F : BoundedBorel Z) (z : Z):
    S A t F z = ∫ w, F w ∂Kphysical A t z := by
  unfold S Kphysical
  rw [fullSpaceAction_eq_zeroTime A _ (fullSpaceEvolution_spec A)
    _ _ ht, dite_eq_left ht,
    integral_map_of_stronglyMeasurable (by unfold scalarState; fun_prop)
      F.measurable.stronglyMeasurable]
  rfl

/-- Smooth nonnegative terminal-test comparison extends to every bounded Borel datum. -/
theorem return_measure_comparison (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : ℝ) (hC : 0 ≤ C)
    (htest : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f → (∀ z, 0 ≤ f z) →
      (∫ z, f z ∂μ) ≤ C * ∫ z, f z ∂ν)
    (F : BoundedBorel (ℝ × ℝ)) (hF : ∀ z, 0 ≤ F z) :
    (∫ z, F z ∂μ) ≤ C * ∫ z, F z ∂ν := by
  let c := ENNReal.ofReal C
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (c • ν) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν univ)⟩
  have horder : μ ≤ c • ν := by
    apply measure_le_of_smooth_integral_le isOpen_univ (by simp)
    intro f hs hf _ hfn
    simpa only [integral_smul_measure, c, ENNReal.toReal_ofReal hC, smul_eq_mul] using
      htest f hs hf hfn
  have hmono := integral_mono_measure horder (Eventually.of_forall hF)
    (integrable_boundedBorel F (c • ν))
  simpa only [integral_smul_measure, c, ENNReal.toReal_ofReal hC, smul_eq_mul] using hmono

/-- A smooth-test comparison for the actual semigroup extends to bounded Borel data. -/
theorem return_time_borel_of_smooth_tests {lam Lam : ℝ} (C : ℝ) (hC : 0 ≤ C) (A : SmoothAutonomous lam Lam) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (z : Z) (htest : ∀ F : BoundedBorel Z, (∀ w, 0 ≤ F w) →
      ContDiff ℝ (⊤ : ℕ∞) F →
      S A t F z ≤ C * S A s F z) (F : BoundedBorel Z) (hF : ∀ w, 0 ≤ F w):
    S A t F z ≤ C * S A s F z := by
  rw [S_eq_integral A t ht,
    S_eq_integral A s hs]
  apply return_measure_comparison _ _ C hC ?_ F hF
  intro f hf hfc hfn
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  let G : BoundedBorel Z := ⟨f, hf.continuous.measurable, max B 0,
    le_max_right _ _, fun w =>
      (show |f w| ≤ B by simpa using hB w).trans (le_max_left _ _)⟩
  simpa [S_eq_integral A t ht,
    S_eq_integral A s hs] using htest G hfn hf

/-- The homogeneous solutions used for propagation live on the full positive-time slab. -/
def IsNonnegativeHomogeneousSolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (u : Point → ℝ) : Prop :=
  (∃ M , ∀ p, 0 < p.time → |u p| ≤ M) ∧
    (∀ p, 0 < p.time → 0 ≤ u p) ∧
    IsKineticC112On u {p | 0 < p.time} ∧
    (∀ p, 0 < p.time → autonomousScalarOperator A.a u p = 0)

/-- The later cylinder follows the same transport centre and doubles the radius. -/
def returnDoubleCenter (z : Point) (ell : ℝ) : Point :=
  ⟨z.time + 8 * ell ^ 2, z.position + (8 * ell ^ 2) • z.velocity, z.velocity⟩

/-- Reflection preserves the smooth autonomous coefficient class. -/
def returnReflectedCoefficient {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    SmoothAutonomous lam Lam :=
  ⟨A.hlam, reflectedAutonomous A.a, reflectedAutonomous_smooth A, reflectedAutonomous_bounds A⟩

/-- A numerical radius factor making the Holder error at most half the positive height. -/
def returnHolderRadiusFactor (alpha D : ℝ) : ℝ := (1 / (2 * (D + 1))) ^ (1 / alpha)

/-- The radius after `n` doublings. -/
def returnExpandedRadius (ell : ℝ) (n : ℕ) : ℝ := 2 ^ n * ell

/-- The transported centre after `n` doublings, with the geometric time sum evaluated. -/
def returnExpandedCenter (z : Point) (ell : ℝ) (n : ℕ) : Point :=
  let dt := (8 / 3) * ((returnExpandedRadius ell n) ^ 2 - ell ^ 2)
  ⟨z.time + dt, z.position + dt • z.velocity, z.velocity⟩

/-- The fixed compact future box, separated from the reference box in time. -/
def returnFutureRegion : Set Point :=
  {z | z.time ∈ Icc 2 3 ∧
    vecEuclideanNorm z.position ≤ 1 / 8 ∧ vecEuclideanNorm z.velocity ≤ 2}

/-- One-dimensional Euclidean norm is the absolute value of the unique coordinate. -/
theorem return_norm_one (w : Vec 1) : vecEuclideanNorm w = |w 0| := by
  simp [vecEuclideanNorm, vecNormSq, vecDot,
    ← pow_two, Real.sqrt_sq_eq_abs]

/-- The scaled autonomous coefficient retains exactly the original ellipticity constants. -/
def returnScaledCoefficient {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (r X : ℝ) :
    SmoothAutonomous lam Lam where
  hlam := A.hlam
  a x v := A.a (X + r ^ 3 * x) (r * v)
  smooth := by
    change ContDiff ℝ (⊤ : ℕ∞)
      ((Function.uncurry A.a) ∘ fun z : ℝ × ℝ => (X + r ^ 3 * z.1, r * z.2))
    exact A.smooth.comp (by fun_prop)
  bounds x v := A.bounds _ _

/-- The fixed compact reference box around time one. -/
def returnReferenceRegion : Set Point :=
  {z | z.time ∈ Icc (15 / 16) (17 / 16) ∧
    vecEuclideanNorm z.position ≤ 1 / 8 ∧ vecEuclideanNorm z.velocity ≤ 2}

/-- Small nested open boxes around `(1,0,v)`, with physical Euclidean coordinate radii. -/
def returnBox (v R : ℝ) : Set Point :=
  {p | |p.time - 1| < R / 64 ∧ vecEuclideanNorm p.position < R / 64 ∧
    vecEuclideanNorm (p.velocity - fun _ => v) < R / 64}

/-- The centre lies in every positive-radius return box. -/
theorem returnBox_center (v R : ℝ) (hR : 0 < R) : point 1 0 v ∈ returnBox v R := by
  simp [returnBox, point, return_norm_one]
  grind

/-- Every return box used in the iteration lies in the reference region. -/
theorem returnBox_subset_reference (v R : ℝ) (hv : |v| ≤ 1) (hR : R ≤ 1) :
    returnBox v R ⊆ returnReferenceRegion := by
  intro p hp
  have ht := abs_lt.mp hp.1
  have hvel := vecEuclideanNorm_add_le (p.velocity - fun _ => v) (fun _ => v)
  rw [sub_add_cancel, return_norm_one (fun _ => v)] at hvel
  exact ⟨⟨by linarith, by linarith⟩,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- The concrete return boxes increase with their radius parameter. -/
theorem returnBox_mono (v : ℝ) {a b : ℝ} (hab : a ≤ b) :
    returnBox v a ⊆ returnBox v b := fun p hp => ⟨hp.1.trans_le (by linarith), hp.2.1.trans_le (by linarith),
    hp.2.2.trans_le (by linarith)⟩

/-- The nested radii in the source iteration. -/
def returnIterationRadius (n : ℕ) : ℝ := 1 - (1 / 2) ^ (n + 1)

/-- The consecutive radius gap is the exact dyadic gap in the source. -/
theorem returnIterationRadius_gap (n : ℕ) :
    returnIterationRadius (n + 1) - returnIterationRadius n =
      (1 / 4) * (1 / 2) ^ n := by
  simp [returnIterationRadius]
  ring

/-- The fixed radius factor is positive and at most one. -/
theorem returnHolderRadiusFactor_bounds (alpha D : ℝ) (ha : 0 < alpha) (hD : 0 < D) :
    0 < returnHolderRadiusFactor alpha D ∧ returnHolderRadiusFactor alpha D ≤ 1 := by
  have hb : 0 < 1 / (2 * (D + 1)) := by positivity
  have hb1 : 1 / (2 * (D + 1)) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  exact ⟨Real.rpow_pos_of_pos hb _, Real.rpow_le_one hb.le hb1 (by positivity)⟩

/-- A value-relative radius makes the absolute modulus smaller than half that value. -/
theorem return_holder_radius (alpha D h value M : ℝ)
    (ha : 0 < alpha) (hD : 0 < D) (hh : 0 < h)
    (hvalue : 0 < value) (hM : 0 < M) (hvalueM : value ≤ M) :
    let ell := returnHolderRadiusFactor alpha D * h * (value / M) ^ (1 / alpha)
    0 < ell ∧ ell ≤ h ∧ D * M * (ell / h) ^ alpha ≤ value / 2 := by
  let δ := returnHolderRadiusFactor alpha D
  have hδ := returnHolderRadiusFactor_bounds alpha D ha hD
  have hratio := div_pos hvalue hM
  have hroot : 0 < (value / M) ^ (1 / alpha) := Real.rpow_pos_of_pos hratio _
  have hδpower : δ ^ alpha = 1 / (2 * (D + 1)) := by
    dsimp [δ, returnHolderRadiusFactor]
    rw [← Real.rpow_mul (by positivity)]
    rw [one_div_mul_cancel ha.ne', Real.rpow_one]
  have hpower : (δ * h * (value / M) ^ (1 / alpha) / h) ^ alpha =
      (1 / (2 * (D + 1))) * (value / M) := by
    have he : δ * h * (value / M) ^ (1 / alpha) / h =
        δ * (value / M) ^ (1 / alpha) := by field_simp
    rw [he, Real.mul_rpow hδ.1.le hroot.le, hδpower,
      ← Real.rpow_mul hratio.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  refine ⟨mul_pos (mul_pos hδ.1 hh) hroot, ?_, ?_⟩
  · have hprod := mul_le_mul hδ.2 (Real.rpow_le_one hratio.le ((div_le_one hM).mpr hvalueM) (by positivity)) hroot.le zero_le_one
    nlinarith
  · rw [hpower]
    have he : D * M * (1 / (2 * (D + 1)) * (value / M)) =
        (D / (2 * (D + 1))) * value := by field_simp
    rw [he]
    have hcoef : D / (2 * (D + 1)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef hvalue.le).trans_eq (by ring)

/-- The height-relative radius produces the source nonlinear height expression. -/
theorem return_holder_height_factor (alpha beta c δ h value M : ℝ)
    (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hvalue : 0 < value) (hM : 0 < M) :
    c * (δ * h * (value / M) ^ (1 / alpha)) ^ beta * (value / 2) =
      (c * δ ^ beta / 2) * h ^ beta * value ^ (1 + beta / alpha) * M ^ (-beta / alpha) := by
  rw [Real.mul_rpow (mul_nonneg hδ hh) (Real.rpow_nonneg (div_nonneg hvalue.le hM.le) _),
    Real.mul_rpow hδ hh, ← Real.rpow_mul (div_nonneg hvalue.le hM.le)]
  have he : 1 / alpha * beta = beta / alpha := by ring
  rw [Real.div_rpow hvalue.le hM.le, Real.rpow_add hvalue,
    Real.rpow_one, neg_div, Real.rpow_neg hM.le]
  ring

/-- The expanded radius never decreases. -/
theorem returnExpandedRadius_mono {ell : ℝ} (hell : 0 ≤ ell) {m n : ℕ} (hmn : m ≤ n) :
    returnExpandedRadius ell m ≤ returnExpandedRadius ell n := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) hell

/-- Radius doubling is multiplication by two. -/
theorem returnExpandedRadius_succ (ell : ℝ) (n : ℕ) :
    returnExpandedRadius ell (n + 1) = 2 * returnExpandedRadius ell n := by
  simp [returnExpandedRadius]
  ring

/-- Smooth autonomous scalar coefficients satisfy the full ellipticity predicate. -/
theorem autonomous_fullElliptic {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    FullElliptic lam Lam (autonomousCoefficient A.a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fullKineticCoefficientAt (autonomousCoefficient A.a)) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact A.smooth.continuous.comp
        ((continuous_apply 0 |>.comp continuous_position).prodMk
          (continuous_apply 0 |>.comp continuous_velocity))
    exact hc.measurable
  · aesop
  · exact Filter.Eventually.of_forall fun p =>
      (autonomousCoefficient_bounds A p.time p.position p.velocity).1
  · exact Filter.Eventually.of_forall fun p =>
      (autonomousCoefficient_bounds A p.time p.position p.velocity).2

/-- The actual strip Green measure restricted to the observation cylinder.
The zero value outside the cylinder is immaterial to all interior assertions. -/
def autonomousCylinderGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point): Measure Point := by
  classical
  exact
  if hP : P ∈ forwardCylinder Z₀ R hR then
    (stripGreen A (capacityCylinderInterval Z₀ R hR)
      (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
        (forwardCylinder Z₀ R hR)
  else 0

/-- Compact cylinder sources have the exact ABP potential regularity and equation. -/
theorem autonomous_cylinder_green_potentials {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (Z₀ : Point) (R : ℝ) (hR : 0 < R) (g : Point → ℝ) (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd 1).symm z))) (hgc : HasCompactSupport g) (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR) (hg0 : ∀ P, 0 ≤ g P):
    IsKineticC112On (fun P => ∫ z, g z ∂autonomousCylinderGreen A
        Z₀ R hR P) (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        0 ≤ ∫ z, g z ∂autonomousCylinderGreen A Z₀ R hR P) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        forwardKineticOperator (autonomousCoefficient A.a)
          (fun P => ∫ z, g z ∂autonomousCylinderGreen A Z₀ R hR P)
          P = -g P) := by
  classical
  let Q := forwardCylinder Z₀ R hR
  let H := capacityCylinderInterval Z₀ R hR
  let T := Z₀.time + R ^ 2
  let E := stripEvolution A H
  have hE := stripEvolution_spec A H
  have hpacked : ContDiff ℝ (⊤ : ℕ∞) (g ∘ reconstructionPhysicalHomeomorph) := by
    convert hgs.comp ((evolutionProdCLE 1).contDiff.comp nestedSwapPacked_contDiff) using 1
    funext x
    exact congrArg g (nestedSwapPacked_physical x).symm
  let f : exitProbeSubmodule :=
    ⟨g ∘ reconstructionPhysicalHomeomorph, hpacked,
      hgc.comp_homeomorph reconstructionPhysicalHomeomorph⟩
  have hf : exitProbePhysical f = g := by
    funext P
    change g (reconstructionPhysicalHomeomorph
      (reconstructionPhysicalHomeomorph.symm P)) = g P
    rw [Homeomorph.apply_symm_apply]
  have hs : tsupport (exitProbePhysical f) ⊆ {P | P.time < T ∧ P.velocity 0 ∈ H.carrier} := by
    rw [hf]
    intro P hP
    exact ⟨WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ P R hR (hgQ hP)).2.1,
      (capacityCylinderPole Z₀ P R hR (hgQ hP)).2.2⟩
  let V := nestedSourcePotential H E T f
  let F := fun P => ∫ z, g z ∂autonomousCylinderGreen A Z₀ R hR P
  have heq : ∀ P ∈ Q, F P = V P := by
    intro P hP
    have hi : Q.indicator g = g := by
      funext z
      by_cases hz : z ∈ Q
      · simp_all
      · rw [indicator_of_notMem hz]
        symm
        by_contra hgz
        exact hz (hgQ (subset_closure hgz))
    dsimp only [F, autonomousCylinderGreen]
    rw [dite_eq_left hP,
      ← integral_indicator (isOpen_forwardCylinder Z₀ R hR).measurableSet, hi]
    have hr := nestedSourcePotential_eq_green A H E T f
      (capacityCylinderPole Z₀ P R hR hP)
    rw [hf] at hr
    exact hr.symm
  obtain ⟨-, hsm, -⟩ :=
    kinetic_duhamel (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      A.hlam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun P => by simp_all)
      (nested_native_probe_raw_smooth f) ((exitProbePhysical_continuous_compact f).2.comp_homeomorph
    (sectionTwoHomeomorph 1)) (nested_native_probe_source_support H T f hs)
  have hmap : MapsTo (evolutionHomeomorph 1) (evolutionHomeomorph 1 ⁻¹' Q)
      (sectionTwoPoint ⁻¹' evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) := fun x hx => (nested_mem_native_past H T _).mpr
      ⟨WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ _ R hR hx).2.1,
        (capacityCylinderPole Z₀ _ R hR hx).2.2⟩
  have hVF := (nested_physical_contDiffOn hsm).mono (fun _ hx => hmap hx)
  obtain ⟨-, -, hop⟩ := nestedSourcePotential_regular_source A H E hE T f
    (fun P => by simp_all) hs
  refine ⟨isKineticC112On_of_contDiffOn (isOpen_forwardCylinder Z₀ R hR) (hVF.congr (fun x hx => heq _ hx)),
    fun P _ => integral_nonneg hg0, ?_⟩
  intro P hP
  have hn : F =ᶠ[𝓝 P] V := by
    filter_upwards [(isOpen_forwardCylinder Z₀ R hR).mem_nhds hP] with z hz
    exact heq z hz
  rw [forwardKineticOperator_eq_of_eventuallyEq _ hn, forwardOperator_autonomous]
  rw [hop P (WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ P R hR hP).2.1)
    (capacityCylinderPole Z₀ P R hR hP).2.2, hf]

/-- The cylinder's actual counting measure includes the possible initial atom once. -/
def visitStartsQ {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R) (P : Point) (_hP : P ∈ forwardCylinder Z0 R hR): Measure Point :=
  Measure.sum (enlargedVisitEntrance A c
    (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2) P)

/-- A forward-cylinder start has the literal strict physical pole support used by visits. -/
theorem visitCylinderStart_mem (Z0 : Point) (R : ℝ) (hR : 0 < R) (P : Point)
    (hP : P ∈ forwardCylinder Z0 R hR) :
    Z0.time < P.time ∧ P.time < Z0.time + R ^ 2 ∧
      P.velocity 0 ∈ (capacityCylinderInterval Z0 R hR).carrier :=
  ⟨hP.1, hP.2.1, (capacityCylinderPole Z0 P R hR hP).2.2⟩

/-- The actual cylinder counting measure is finite. -/
theorem visitStartsQ_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R) (P : Point) (hP : P ∈ forwardCylinder Z0 R hR):
    IsFiniteMeasure (visitStartsQ A c Z0 R hR P hP) :=
  enlargedVisitStarts_finite_of_outer_pole A c _ _ _ P
    ((visitCylinderStart_mem Z0 R hR P hP).imp_left le_of_lt)

/-- One ellipticity constant bounds every actual cylinder count by `C * (1 + R / r)`. -/
theorem exists_visitStartsQ_mass_constant {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C , 0 < C ∧
      ∀
        (A : SmoothAutonomous lam Lam) c Z0 R hR
        P hP,
        visitStartsQ A c Z0 R hR P hP univ ≤
          ENNReal.ofReal (C * (1 + R / c.r)) := by
  obtain ⟨C, hC, hc⟩ := exists_visitCount_mass_constant hlam hLam
  refine ⟨C, hC, ?_⟩
  intro A c Z0 R hR P hP
  have hw : ((capacityCylinderInterval Z0 R hR).hi -
      (capacityCylinderInterval Z0 R hR).lo) / 2 = R := by
    dsimp only [capacityCylinderInterval]
    ring
  simpa [hw, visitStartsQ] using hc A c (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2)
    (by nlinarith) P ((visitCylinderStart_mem Z0 R hR P hP).imp_left le_of_lt)

/-- A translated cutoff with inner radius three quarters of the interval length. -/
def visitTimeCutoff (a r : ℝ) (hr : 0 < r) (t : ℝ) : ℝ :=
  reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity) (t - (a + r ^ 2 / 2))

/-- The time cutoff is smooth and lies between zero and one. -/
theorem visitTimeCutoff_properties (a r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (visitTimeCutoff a r hr) ∧
      (∀ t, 0 ≤ visitTimeCutoff a r hr t ∧ visitTimeCutoff a r hr t ≤ 1) :=
  ⟨(reconstructionPositionBump _ _).contDiff.comp (contDiff_id.sub contDiff_const),
    fun _ => ⟨(reconstructionPositionBump _ _).nonneg,
      (reconstructionPositionBump _ _).le_one⟩⟩

/-- Closed active velocity support makes the actual localized quadratic integrable. -/
theorem visitTimeQuadratic_integrable_of_active_support (c : Clock) (b : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.active) :
    Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)) mu := by
  have hc : Continuous (fun p : Point => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)) :=
    ((visitTimeCutoff_properties b c.r c.positive).1.continuous.comp
    continuous_time).mul ((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity))
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    hc.measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have hf := visitQuadratic_nonneg c hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he.1, abs_of_nonneg hf]
  have hm := mul_le_mul_of_nonneg_right he.2 hf
  simp at hm
  exact hm.trans (visitQuadratic_le c _)

/-- The actual active exit mixture discharges the localized test's support condition. -/
theorem visitTimeQuadratic_integrable_activeExitMixture {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T b : ℝ) (mu : Measure Point) [IsFiniteMeasure mu]:
    Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0))
      (enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ mu) :=
  visitTimeQuadratic_integrable_of_active_support c b _
    (visitActiveExitMixture_ae_velocity A c J T mu)

/-- The actual active Green mixture has closed active velocity support. -/
theorem visitActiveGreenMixture_ae_closedActive {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (mu : Measure Point):
    ∀ᵐ q ∂(enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
    finiteUnionGreen A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    exact (visitUnionGreen_ae_velocity A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)).mono fun q hq =>
        subset_closure ((visitActiveUnion_carrier c J).le hq).1
  · simp

/-- The time-localized quadratic has exactly the source transport-diffusion operator. -/
theorem visitTimeQuadratic_operator (c : Clock) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (a : ℝ → ℝ → ℝ) (p : Point) :
    forwardScalarOperator a (fun q => eta q.time * visitQuadratic c (q.velocity 0)) p =
      deriv eta p.time * visitQuadratic c (p.velocity 0) -
        2 * a (p.position 0) (p.velocity 0) * eta p.time := by
  have hquad (v : ℝ) : HasDerivAt (visitQuadratic c) (-2 * (v - c.vbar)) v := by
    have h := ((visitQuadratic_smooth c).differentiable (by norm_num) v).hasDerivAt
    rwa [visitQuadratic_deriv] at h
  have hfirst :=
    funext fun v => ((hquad v).const_mul (eta p.time)).deriv
  have hsecond : deriv (deriv (fun v => eta p.time * visitQuadratic c v)) (p.velocity 0) =
      eta p.time * (-2) := by
    simp_all
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp only [kineticTimeDerivative, ((heta.differentiable (by norm_num) p.time).hasDerivAt.mul_const _).deriv, deriv_const, add_zero, hsecond]
  ring

/-- One universal cutoff constant bounds every actual localized quadratic operator. -/
theorem visitTimeQuadratic_uniform_operator_bound : ∃ D , 0 ≤ D ∧
    ∀ c b lam Lam (_hlam : 0 < lam) (A : SmoothAutonomous lam Lam)
      p, p.velocity 0 ∈ closure c.active →
      |forwardScalarOperator A.a
        (fun q => visitTimeCutoff b c.r c.positive q.time *
          visitQuadratic c (q.velocity 0)) p| ≤ 9 * D / 16 + 2 * Lam := by
  -- A single constant controls the derivative of every rescaled time cutoff.
  obtain ⟨D, hD, hd⟩ : ∃ D , 0 ≤ D ∧
      ∀ a r hr t,
        |deriv (visitTimeCutoff a r hr) t| ≤ D / r ^ 2 := by
    obtain ⟨D, hD, hd⟩ := reconstructionUnitBump_properties.2.2.2
    refine ⟨4 * D / 3, by positivity, ?_⟩
    intro a r hr t
    have hs : ContDiff ℝ (⊤ : ℕ∞)
        (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity) : ℝ → ℝ) :=
      (reconstructionPositionBump _ _).contDiff
    have hc := (hs.differentiable (by norm_num) (t - (a + r ^ 2 / 2))).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const (a + r ^ 2 / 2))
    have he : deriv (visitTimeCutoff a r hr) t =
        deriv (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity))
          (t - (a + r ^ 2 / 2)) := by
      have hf : visitTimeCutoff a r hr = fun x =>
          reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity)
            (x - (a + r ^ 2 / 2)) := rfl
      rw [hf]
      simpa [id_eq, mul_one, Function.comp_def] using hc.deriv
    rw [he]
    convert (reconstructionPositionBump_deriv_bound (3 * r ^ 2 / 4) (by positivity)
      D hd (t - (a + r ^ 2 / 2))) using 1
    field_simp
  refine ⟨D, hD, ?_⟩
  intro c b lam Lam hlam A p hp
  let eta := visitTimeCutoff b c.r c.positive
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have hf := visitQuadratic_nonneg c hp
  have ha := A.bounds (p.position 0) (p.velocity 0)
  have hfirst : |deriv eta p.time * visitQuadratic c (p.velocity 0)| ≤ 9 * D / 16 := by
    rw [abs_mul, abs_of_nonneg hf]
    have hc : D / c.r ^ 2 * (9 * c.r ^ 2 / 16) = 9 * D / 16 := by
      field_simp [c.positive.ne']
    exact (mul_le_mul (hd b c.r c.positive p.time) (visitQuadratic_le c _)
      hf (by positivity)).trans_eq hc
  have hsecond : |2 * A.a (p.position 0) (p.velocity 0) * eta p.time| ≤ 2 * Lam := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hlam.le.trans ha.1)) he.1)]
    nlinarith
  rw [visitTimeQuadratic_operator c eta (visitTimeCutoff_properties b c.r c.positive).1]
  grind

/-- The actual active Green mixture discharges the localized operator's support condition. -/
theorem visitTimeQuadratic_operator_integrable_activeGreenMixture {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T b : ℝ) (mu : Measure Point) [IsFiniteMeasure mu]:
    Integrable (fun p => forwardScalarOperator A.a
      (fun q => visitTimeCutoff b c.r c.positive q.time *
        visitQuadratic c (q.velocity 0)) p)
      (enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ mu) := by
    have hlam := A.hlam
    have hLam := A.hLam
    obtain ⟨D, _hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
    -- The exact localized operator is continuous without differentiating the coefficient.
    have visitTimeQuadratic_operator_continuous : Continuous (fun p : Point => forwardScalarOperator A.a
          (fun q => visitTimeCutoff b c.r c.positive q.time *
            visitQuadratic c (q.velocity 0)) p) := by
      let eta := visitTimeCutoff b c.r c.positive
      have he := (visitTimeCutoff_properties b c.r c.positive).1
      rw [funext (visitTimeQuadratic_operator c eta he A.a)]
      exact (((he.continuous_deriv (by norm_num)).comp continuous_time).mul ((visitQuadratic_smooth c).continuous.comp
        ((continuous_apply 0).comp continuous_velocity))).sub
        ((continuous_const.mul (visitCoefficient_continuous A)).mul
          (he.continuous.comp continuous_time))
    apply Integrable.mono' (integrable_const (9 * D / 16 + 2 * Lam))
      (visitTimeQuadratic_operator_continuous).measurable.aestronglyMeasurable
    filter_upwards [(visitActiveGreenMixture_ae_closedActive A c J T mu)] with p hp
    simp_all

/-- The actual localized quadratic obeys the bounded smooth Green identity. -/
theorem visitTimeQuadratic_active_identity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b T : ℝ) (e : FiniteUnionPole (visitActiveUnion c J) (T : WithTop ℝ)):
    let f := fun q : Point => visitTimeCutoff b c.r c.positive q.time *
      visitQuadratic c (q.velocity 0)
    f e.1 = (∫ p, f p ∂finiteUnionExit A (visitActiveUnion c J) T e) -
      ∫ p, forwardScalarOperator A.a f p
        ∂finiteUnionGreen A (visitActiveUnion c J) T e := by
  dsimp only
  apply visitUnion_identity_bounded_smooth A (visitActiveUnion c J) T e
    (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0))
  · -- Raw physical smoothness of the time-localized quadratic.
    exact ((visitTimeCutoff_properties b c.r c.positive).1.comp contDiff_fst).mul (capacity_velocity_smooth (visitQuadratic_smooth c))
  · obtain ⟨D, _hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
    refine ⟨max (9 * c.r ^ 2 / 16) (9 * D / 16 + 2 * Lam), ?_⟩
    intro p hp
    have hv : p.velocity 0 ∈ closure c.active :=
      subset_closure ((visitActiveUnion_carrier c J).le hp).1
    have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
    have hf := visitQuadratic_nonneg c hv
    constructor
    · rw [abs_mul, abs_of_nonneg he.1, abs_of_nonneg hf]
      have hm := mul_le_mul_of_nonneg_right he.2 hf
      simp only [one_mul] at hm
      exact (hm.trans (visitQuadratic_le c _)).trans (le_max_left _ _)
    · exact (hd c b lam Lam A.hlam A p hv).trans (le_max_right _ _)

/-- Every actual entrance satisfies the genuine integrated short-time quadratic identity. -/
theorem visitTimeQuadratic_entrance_green_identity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ):
    let mu := enlargedVisitEntrance A c J s T P n
    let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
    let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
    let f := fun q => visitTimeCutoff b c.r c.positive q.time *
      visitQuadratic c (q.velocity 0)
    (∫ p, f p ∂mu) = (∫ p, f p ∂E ∘ₘ mu) -
      ∫ p, forwardScalarOperator A.a f p ∂G ∘ₘ mu := by
  classical
  let mu := enlargedVisitEntrance A c J s T P n
  let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
  let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
  let f := fun q : Point => visitTimeCutoff b c.r c.positive q.time *
    visitQuadratic c (q.velocity 0)
  let g := forwardScalarOperator A.a f
  have hE :=
    visitTimeQuadratic_integrable_activeExitMixture A c J T b mu
  have hG :=
    visitTimeQuadratic_operator_integrable_activeGreenMixture A c J T b mu
  have hiE : Integrable (fun p => ∫ q, f q ∂E p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hE
    simpa using hE.integral_comp
  have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hG
    simpa using hG.integral_comp
  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) - ∫ q, g q ∂G p := by
    filter_upwards [enlargedEntrance_ae_activePole A c J s T P hP n]
      with p ⟨_, hp⟩
    let ep := enlargedVisitPole (visitActiveUnion c J) T ⟨p, hp⟩
    have he : E p = finiteUnionExit A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
        finiteUnionExit A (visitActiveUnion c J) T
          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
      aesop
    have hg : G p = finiteUnionGreen A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
        finiteUnionGreen A (visitActiveUnion c J) T
          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
      aesop
    have hh := visitTimeQuadratic_active_identity A c J b T ep
    rwa [← he, ← hg] at hh
  change (∫ p, f p ∂mu) = (∫ p, f p ∂E ∘ₘ mu) - ∫ p, g p ∂G ∘ₘ mu
  rw [integral_congr_ae hp, integral_sub hiE hiG]
  rw [nested_integral_bind mu E E.measurable f hE,
    nested_integral_bind mu G G.measurable g hG]

/-- The localized test counts every actual entrance in the closed interval of length r squared. -/
theorem visitTimeQuadratic_entrance_integral_lower {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ) (P : Point) (n : ℕ):
    5 * c.r ^ 2 / 16 *
      (enlargedVisitEntrance A c J s T P n
        {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal ≤
      ∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
        ∂enlargedVisitEntrance A c J s T P n := by
  let W := {p : Point | p.time ∈ Icc b (b + c.r ^ 2)}
  have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
  -- The localized quadratic is integrable against every actual entrance measure.
  have visitTimeQuadratic_integrable_entrance : Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
        visitQuadratic c (p.velocity 0))
        (enlargedVisitEntrance A c J s T P n) := by
    apply visitTimeQuadratic_integrable_of_active_support
    exact (visitGamma_ae_closedEntrance P c J s T _ _ n).mono
      (fun p hp => subset_closure (visitClosedEntrance_subset_active c hp))
  have hi := integral_mono_ae ((integrable_const (5 * c.r ^ 2 / 16)).indicator hW)
    (visitTimeQuadratic_integrable_entrance) (by
      filter_upwards [visitGamma_ae_closedEntrance P c J s T _ _ n] with p hp
      by_cases ht : p ∈ W
      · -- It equals one on the whole closed interval, including a possible initial atom.
        have visitTimeCutoff_eq_one : visitTimeCutoff b c.r c.positive (p.time) = 1 := by
          apply (reconstructionPositionBump _ _).one_of_mem_closedBall
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          change |(p.time) - (b + c.r ^ 2 / 2)| ≤ 3 * c.r ^ 2 / 4
          grind
        rw [indicator_of_mem ht, visitTimeCutoff_eq_one, one_mul]
        exact visitQuadratic_entrance_lower c hp
      · rw [indicator_of_notMem ht]
        exact mul_nonneg ((visitTimeCutoff_properties b c.r c.positive).2 p.time).1
          ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
            (visitQuadratic_entrance_lower c hp)))
  rw [integral_indicator hW, integral_const] at hi
  simpa only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] using hi

/-- The closed support has the same length-three bounding interval. -/
theorem visitTimeCutoff_tsupport (a r : ℝ) (hr : 0 < r) :
    tsupport (visitTimeCutoff a r hr) ⊆ Icc (a - r ^ 2) (a + 2 * r ^ 2) := by
  -- Its nonzero support is confined to an interval of length three r squared.
  have visitTimeCutoff_support : Function.support (visitTimeCutoff a r hr) ⊆ Ioo (a - r ^ 2) (a + 2 * r ^ 2) := by
    intro t ht
    have hb : t - (a + r ^ 2 / 2) ∈
        Function.support (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity)) := ht
    rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hb
    change |t - (a + r ^ 2 / 2)| < 2 * (3 * r ^ 2 / 4) at hb
    grind
  have h := closure_mono (visitTimeCutoff_support)
  have ho : a - r ^ 2 < a + 2 * r ^ 2 := by nlinarith
  rwa [closure_Ioo ho.ne] at h

/-- The cutoff derivative vanishes outside the same closed time window. -/
theorem visitTimeCutoff_deriv_tsupport (a r : ℝ) (hr : 0 < r) :
    tsupport (deriv (visitTimeCutoff a r hr)) ⊆ Icc (a - r ^ 2) (a + 2 * r ^ 2) :=
  tsupport_deriv_subset.trans (visitTimeCutoff_tsupport a r hr)

/-- Both localized test terms vanish outside the closed window of length three r squared. -/
theorem visitTimeQuadratic_zero_off_window (c : Clock) (b : ℝ) (a : ℝ → ℝ → ℝ)
    (p : Point) (ht : p.time ∉ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)) :
    forwardScalarOperator a
        (fun q => visitTimeCutoff b c.r c.positive q.time *
          visitQuadratic c (q.velocity 0)) p = 0 := by
  have he : visitTimeCutoff b c.r c.positive p.time = 0 := by
    by_contra hn
    exact ht (visitTimeCutoff_tsupport b c.r c.positive (subset_closure hn))
  have hd : deriv (visitTimeCutoff b c.r c.positive) p.time = 0 := by
    by_contra hn
    exact ht (visitTimeCutoff_deriv_tsupport b c.r c.positive (subset_closure hn))
  · rw [visitTimeQuadratic_operator c _
      (visitTimeCutoff_properties b c.r c.positive).1, he, hd]
    simp only [zero_mul, mul_zero, sub_zero]

end KineticAleksandrovChallenge
