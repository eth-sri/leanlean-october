module

public import HypoellipticAleksandrov.Definitions
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.ReconstructionGreenPotentialError
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.VisitQuadraticSecond
public import HypoellipticAleksandrov.Autonomous.EnlargedActiveGreenMixtureLeAllTime
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.NNReal.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology Classical BigOperators CompactlySupported

namespace KineticAleksandrovChallenge

/-- Exchange spatial fields, keeping terminal time. -/
def terminalPhysicalPoint (p : Point) : Point := ⟨p.time, p.velocity, p.position⟩

/-- Bounded cancellation of two convex profiles, in evolution coordinates. -/
def velocityOccupationBarrier (r Lam T : ℝ) (p : Point) : ℝ :=
  velocityHeatProfile (r ^ 2) Lam T (terminalPhysicalPoint p) -
    velocityHeatProfile (r ^ 2) 0 T (terminalPhysicalPoint p)

/-- Slice regularity holds throughout the past when the regularization is positive. -/
theorem velocityOccupationBarrier_regular {r Lam : ℝ} (hr : 0 < r) (hLam : 0 ≤ Lam)
    (T : ℝ) (p : Point) (hp : p.time ≤ T) :
    IsSliceRegularAt (velocityOccupationBarrier r Lam T) p := by
  apply IsSliceRegularAt.of_contDiffAt
  apply ContDiffAt.sub
  · apply ContDiffAt.sqrt (by fun_prop)
    positivity
  · apply ContDiffAt.sqrt (by fun_prop)
    positivity

/-- Increasing the squared regularization by `h` changes the profile by at most `sqrt h`.
This bound is independent of the velocity. -/
theorem velocityConvexProfile_increment {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h)
    (v : ℝ) :
    0 ≤ velocityConvexProfile (R + h) v - velocityConvexProfile R v ∧
      velocityConvexProfile (R + h) v - velocityConvexProfile R v ≤ Real.sqrt h := by
  have ha := add_nonneg hR (sq_nonneg v)
  have hb : 0 ≤ R + h + v ^ 2 := by linarith
  have hs := Real.sqrt_nonneg (R + v ^ 2)
  have hu := Real.sqrt_nonneg h
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have hz := Real.sq_sqrt hh
  have hm : Real.sqrt (R + v ^ 2) ≤ Real.sqrt (R + h + v ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  unfold velocityConvexProfile
  constructor
  · linarith
  · nlinarith

/-- The cancellation is nonnegative and uniformly bounded by the square-root time scale. -/
theorem velocityOccupationBarrier_bounds {r Lam : ℝ} (hLam : 0 ≤ Lam) (T : ℝ) (p : Point) (hp : p.time ≤ T):
    0 ≤ velocityOccupationBarrier r Lam T p ∧
      velocityOccupationBarrier r Lam T p ≤ Real.sqrt (2 * Lam * (T - p.time)) := by
  simpa [velocityOccupationBarrier, velocityHeatProfile, terminalPhysicalPoint,
    zero_mul] using velocityConvexProfile_increment (sq_nonneg r)
    (mul_nonneg (mul_nonneg (by norm_num) hLam)
      (sub_nonneg.mpr hp)) (p.position 0)

/-- Physical and evolution operators agree under the explicit spatial exchange. -/
theorem terminalPhysicalPoint_operator (a : ℝ → ℝ → ℝ) (W : Point → ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (W ∘ terminalPhysicalPoint) p = forwardScalarOperator a W (terminalPhysicalPoint p) := by
  rw [forwardScalarOperator]
  simp [matrixContraction, vecDot, identityDrift]
  change kineticTimeDerivative W (terminalPhysicalPoint p) +
      a (p.velocity 0) (p.position 0) *
        kineticVelocityHessian W (terminalPhysicalPoint p) 0 0 +
      p.position 0 * kineticPositionGradient W (terminalPhysicalPoint p) 0 = _
  dsimp only [terminalPhysicalPoint]
  ring

/-- First derivative of the convex profile. -/
theorem velocityConvexProfile_hasDerivAt {R : ℝ} (hR : 0 < R) (v : ℝ) :
    HasDerivAt (velocityConvexProfile R) (v / Real.sqrt (R + v ^ 2)) v := by
  have hd : HasDerivAt (fun w => R + w ^ 2) (2 * v) v := by
    have hpow : HasDerivAt (fun w => w ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    exact hpow.const_add R
  convert (hd.sqrt
    (ne_of_gt (add_pos_of_pos_of_nonneg hR (sq_nonneg v)))) using 1
  · rfl
  · field_simp

/-- Second derivative of the convex profile. -/
theorem velocityConvexProfile_second_deriv {R : ℝ} (hR : 0 < R) (v : ℝ) :
    deriv (deriv (velocityConvexProfile R)) v =
      R / Real.sqrt (R + v ^ 2) ^ 3 := by
  -- The total first derivative agrees with the explicit smooth formula.
  have velocityConvexProfile_deriv : deriv (velocityConvexProfile R) = fun v => v / Real.sqrt (R + v ^ 2) := by
    funext v
    exact (velocityConvexProfile_hasDerivAt hR v).deriv
  rw [velocityConvexProfile_deriv]
  have hp := add_pos_of_pos_of_nonneg hR (sq_nonneg v)
  change deriv (id / velocityConvexProfile R) v = _
  rw [((hasDerivAt_id v).div (velocityConvexProfile_hasDerivAt hR v) (ne_of_gt (Real.sqrt_pos.2 hp))).deriv]
  dsimp only [velocityConvexProfile, id_eq]
  have hsq := Real.sq_sqrt hp.le
  field_simp
  nlinarith

/-- Exact operator of the expanding regularized absolute value. -/
theorem velocityHeatProfile_operator {R Lam T : ℝ} (p : Point)
    (hR : 0 < R + 2 * Lam * (T - p.time)) (a : ℝ → ℝ → ℝ) :
    forwardScalarOperator a (velocityHeatProfile R Lam T) p =
      -Lam / Real.sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) +
        a (p.position 0) (p.velocity 0) *
          (R + 2 * Lam * (T - p.time)) /
            Real.sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) ^ 3 := by
  have ht : kineticTimeDerivative (velocityHeatProfile R Lam T) p =
      -Lam / Real.sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) := by
    have hd : HasDerivAt (fun t => R + 2 * Lam * (T - t) + (p.velocity 0) ^ 2)
        (-2 * Lam) p.time := by
      convert (((hasDerivAt_const p.time T).sub (hasDerivAt_id p.time)).const_mul
        (2 * Lam) |>.const_add R |>.add_const ((p.velocity 0) ^ 2)) using 1
      · funext t
        rfl
      · ring
    unfold kineticTimeDerivative velocityHeatProfile velocityConvexProfile
    rw [(hd.sqrt (ne_of_gt (add_pos_of_pos_of_nonneg hR (sq_nonneg _)))).deriv]
    field_simp
  have hx : kineticPositionGradient (velocityHeatProfile R Lam T) p 0 = 0 := by
    rw [kineticPositionGradient_scalar]
    change deriv (fun _ => velocityHeatProfile R Lam T p) (p.position 0) = 0
    simp
  have hv : kineticVelocityHessian (velocityHeatProfile R Lam T) p 0 0 =
      (R + 2 * Lam * (T - p.time)) /
        Real.sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) ^ 3 := by
    rw [kineticVelocityHessian_scalar]
    exact velocityConvexProfile_second_deriv hR _
  rw [forwardScalarOperator, ht, hx, hv]
  ring

/-- Each expanding profile is slice regular on its positive-parameter region. -/
theorem velocityHeatProfile_native_regular (R Lam T : ℝ) (p : Point)
    (hR : 0 < R + 2 * Lam * (T - p.time)) :
    IsSliceRegularAt (velocityHeatProfile R Lam T ∘ terminalPhysicalPoint) p := by
  apply IsSliceRegularAt.of_contDiffAt
  apply ContDiffAt.sqrt (by fun_prop)
  positivity

/-- The expanding convex profile is a supersolution under the coefficient upper bound. -/
theorem velocityHeatProfile_operator_nonpos {R Lam T : ℝ} (p : Point)
    (hR : 0 < R + 2 * Lam * (T - p.time)) (hLam : 0 ≤ Lam)
    (a : ℝ → ℝ → ℝ) (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (velocityHeatProfile R Lam T) p ≤ 0 := by
  rw [velocityHeatProfile_operator p hR]
  let Q := R + 2 * Lam * (T - p.time)
  have hp : 0 < Q + (p.velocity 0) ^ 2 := add_pos_of_pos_of_nonneg hR (sq_nonneg _)
  have he : -Lam / Real.sqrt (Q + (p.velocity 0) ^ 2) +
      a (p.position 0) (p.velocity 0) * Q /
        Real.sqrt (Q + (p.velocity 0) ^ 2) ^ 3 =
      (a (p.position 0) (p.velocity 0) * Q - Lam * (Q + (p.velocity 0) ^ 2)) /
        Real.sqrt (Q + (p.velocity 0) ^ 2) ^ 3 := by
    grind
  rw [he]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith
  · positivity

/-- The bounded cancellation has a strictly negative forcing on the velocity band. -/
theorem velocityOccupationBarrier_operator {lam Lam r : ℝ} (A : SmoothAutonomous lam Lam) (hr : 0 < r) (T : ℝ) (p : Point) (hp : p.time ≤ T):
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (velocityOccupationBarrier r Lam T) p ≤
        -lam * (r ^ 2 / Real.sqrt (r ^ 2 + (p.position 0) ^ 2) ^ 3) := by
  have hlam := A.hlam
  have hLam := (A.hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2
  have hR : 0 < r ^ 2 + 2 * Lam * (T - p.time) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
      (mul_nonneg (mul_nonneg (by norm_num) hLam) (sub_nonneg.mpr hp))
  have h0 : 0 < r ^ 2 + 2 * 0 * (T - p.time) := by positivity
  have he : velocityOccupationBarrier r Lam T =
      (fun p => (velocityHeatProfile (r ^ 2) Lam T ∘ terminalPhysicalPoint) p -
        (velocityHeatProfile (r ^ 2) 0 T ∘ terminalPhysicalPoint) p) := rfl
  rw [← viscousTransportedOperator_zero, he,
    viscousTransportedOperator_sub (velocityHeatProfile_native_regular _ _ _ p hR)
      (velocityHeatProfile_native_regular _ _ _ p h0),
    viscousTransportedOperator_zero, viscousTransportedOperator_zero,
    terminalPhysicalPoint_operator, terminalPhysicalPoint_operator,
    velocityHeatProfile_operator (terminalPhysicalPoint p) h0 A.a]
  have hh := velocityHeatProfile_operator_nonpos (terminalPhysicalPoint p) hR hLam
    A.a (A.bounds _ _).2
  have hd : 0 ≤ r ^ 2 / Real.sqrt (r ^ 2 + (p.position 0) ^ 2) ^ 3 := by positivity
  dsimp only [terminalPhysicalPoint] at hh ⊢
  simp
  rw [mul_div_assoc]
  have hm := mul_le_mul_of_nonneg_right (A.bounds (p.velocity 0) (p.position 0)).1 hd
  linarith

/-- A smooth compact unit probe multiplied by the density is a valid compact source. -/
theorem velocity_profile_source_bound {lam Lam r : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (hr : 0 < r) (T : ℝ) (f : ℝ × EvolutionAmbientState 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ {q | q.1 < T}) (hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (p : Point) (hp : p.time < T):
    duhamelPotential E.2 T
      (fun q => f (q.time, q.position, q.velocity) *
        (lam * velocityOccupationDensity r (q.position 0))) p ≤
      Real.sqrt (2 * Lam * (T - p.time)) := by
  let g := fun q : Point => f (q.time, q.position, q.velocity) *
    (lam * velocityOccupationDensity r (q.position 0))
  have hu : tsupport g ⊆ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T := by
    intro q hq
    refine ⟨hfU (tsupport_comp_subset_preimage f
        (KineticPoint.homeomorphProd 1).continuous (tsupport_mul_subset_left hq)), ?_⟩
    change q.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) q.time
    rw [movingDomain_wholeSpace]
    trivial
  have hLn := A.hlam.le.trans A.hLam
  have hpoint : p ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T := by
    refine ⟨hp, ?_⟩
    change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
    rw [movingDomain_wholeSpace]
    trivial
  -- The cancellation barrier is continuous, including the terminal slice.
  exact (duhamel_le_barrier A autonomousWholeDomain_admissible hE T g
    (velocityOccupationBarrier r Lam T)
    (fun q => mul_nonneg (hf01 _).1
      (mul_nonneg A.hlam.le (velocityOccupationDensity_nonneg r _))) (hf.mul (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))) (hfc.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right hu
    (by
        apply Continuous.sub <;> apply Real.continuous_sqrt.comp <;>
          exact (continuous_const.add (continuous_const.mul
            (continuous_const.sub continuous_time))).add
              ((continuous_apply 0).comp continuous_position |>.pow 2))
    (velocityOccupationBarrier_regular hr hLn T)
    (fun q hq => (velocityOccupationBarrier_bounds hLn T q hq.1).1)
    (fun q hq => by
      have he := velocityOccupationBarrier_operator A hr T q hq.1.le
      have hm := mul_le_mul_of_nonneg_right (hf01 (q.time, q.position, q.velocity)).2
        (mul_nonneg A.hlam.le (velocityOccupationDensity_nonneg r (q.position 0)))
      change _ ≤ -lam * velocityOccupationDensity r (q.position 0) at he
      linarith) p hpoint).trans (velocityOccupationBarrier_bounds hLn T p hp.le).2

/-- Uniform measurable-band occupation bound, with a constant depending only on ellipticity. -/
theorem velocityGreenRaw_band_mass_le {lam Lam r T : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (hr : 0 < r) (hT : 0 < T) (z : Z):
    velocityGreenRaw E T hT z (velocityRawBand r) ≤
      ENNReal.ofReal ((64 * r / lam) * Real.sqrt (2 * Lam * T)) := by
  have hlam := A.hlam
  have hLam := A.hLam
  let mu := (velocityGreenRaw E T hT z).restrict (velocityRawBand r)
  have hs : mu.restrict {q | q.1 < T} = mu := by
    rw [Measure.restrict_comm, velocityGreenRaw_restrict_past]
    exact measurableSet_lt measurable_fst measurable_const
  -- A unit test of restricted band occupation is bounded by its actual convex source.
  simpa [mu, univ_inter] using measure_mass_le_of_smooth_unit_tests mu
    (isOpen_lt continuous_fst continuous_const) hs
    ((64 * r / lam) * Real.sqrt (2 * Lam * T))
    (fun f hf hfc hfU hf01 =>
      by
          let mu := velocityGreenRaw E T hT z
          let g := fun q =>
            f q * (lam * velocityOccupationDensity r (q.2.1 0))
          have hi : Integrable g mu := (hf.mul
            (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
              ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))).continuous.integrable_of_hasCompactSupport hfc.mul_right
          have hc0 : 0 ≤ 64 * r / lam := by positivity
          have hm : (∫ q in velocityRawBand r, f q ∂mu) ≤
              (64 * r / lam) * ∫ q, g q ∂mu := by
            rw [← integral_indicator (velocityRawBand_measurable r), ← integral_const_mul]
            apply integral_mono ((hf.continuous.integrable_of_hasCompactSupport hfc).indicator (velocityRawBand_measurable r)) (hi.const_mul _)
            intro q
            by_cases hq : q ∈ velocityRawBand r
            · rw [indicator_of_mem hq]
              have hl : 1 ≤ (64 * r / lam) *
                  (lam * velocityOccupationDensity r (q.2.1 0)) := by
                have he : (64 * r / lam) * (lam * velocityOccupationDensity r (q.2.1 0)) =
                    (64 * r) * velocityOccupationDensity r (q.2.1 0) := by
                  field_simp
                rw [he]
                -- The second derivative controls the entire velocity band with a uniform constant.
                have velocityConvexProfile_band_lower : 1 / (64 * r) ≤ r ^ 2 / Real.sqrt (r ^ 2 + (q.2.1 0) ^ 2) ^ 3 := by
                  have hsq := Real.sq_sqrt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
                    (sq_nonneg (q.2.1 0))).le
                  have hv2 : (q.2.1 0) ^ 2 ≤ 9 * r ^ 2 := by
                    have h := pow_le_pow_left₀ (abs_nonneg (q.2.1 0)) hq 2
                    rw [sq_abs] at h
                    linarith
                  have hb : Real.sqrt (r ^ 2 + (q.2.1 0) ^ 2) ≤ 4 * r := by
                    nlinarith
                  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
                  nlinarith
                simpa [velocityOccupationDensity, mul_comm] using
                  (div_le_iff₀ (by positivity)).mp (velocityConvexProfile_band_lower)
              have hh := mul_le_mul_of_nonneg_left hl (hf01 q).1
              linarith
            · rw [indicator_of_notMem hq]
              exact mul_nonneg hc0 (mul_nonneg (hf01 q).1
                (mul_nonneg A.hlam.le (velocityOccupationDensity_nonneg r _)))
          -- The compact convex-source bound holds for its literal raw Green integral.
          exact hm.trans (mul_le_mul_of_nonneg_left
            (by
                let g := fun q : Point => f (q.time, q.position, q.velocity) *
                  (lam * velocityOccupationDensity r (q.position 0))
                have hs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g) := hf.mul
                  (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
                    ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))
                have hb := velocity_profile_source_bound A E hE hr T f hf hfc hfU hf01
                  ⟨0, fun _ => z.2, fun _ => z.1⟩ hT
                change (∫ q, rawLift g q ∂(velocityGreen E T hT z).map velocityElapsedRaw) ≤ _
                rw [integral_map (velocityElapsedRaw_measurable T).aemeasurable
                  hs.continuous.aestronglyMeasurable]
                have hI (D : ℝ) (hD : 0 < D) (hDT : D = T) :
                    (∫ q ,
                      g ⟨0 + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure E.2 0 (ENNReal.ofReal D)
                        (ENNReal.ofReal_pos.mpr hD) (Measure.dirac (velocityInitialState z))) =
                    ∫ q, rawLift g (velocityElapsedRaw q) ∂velocityGreen E T hT z := by
                  subst D
                  apply integral_congr_ae
                  aesop
                exact ((hI (T - 0) (sub_pos.mpr hT) (by ring)).symm.trans (duhamelPotential_eq_greenMeasure E.2 autonomousWholeDomain_measurable
                  continuous_const T g (fun q => mul_nonneg (hf01 _).1
                  (mul_nonneg A.hlam.le (velocityOccupationDensity_nonneg r _))) (hs.continuous.comp (KineticPoint.homeomorphProd 1).continuous) (hfc.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right 0 hT (velocityInitialState z)).symm).trans_le (by simpa [velocityInitialState, wholeQuery, wholeSpaceQuery] using hb)) hc0))

/-- Velocity band on the native terminal state. -/
def velocityNativeBand (r : ℝ) : Set (EvolutionAmbientState 1) := {w | |w.1 0| ≤ 3 * r}

/-- Actual transition probability of the velocity band, extended to negative times by time zero. -/
def velocityBandProbability (E : FullSpaceEvolution) (r : ℝ) (z : Z) (t : ℝ) : ℝ≥0∞ :=
  E.2.master (wholeQuery (Real.toNNReal t) z) (velocityNativeBand r)

/-- Native terminal velocity bands are measurable. -/
theorem velocityNativeBand_measurable (r : ℝ) : MeasurableSet (velocityNativeBand r) := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_fst))
    measurable_const

/-- Green band mass is the unnormalized elapsed-time integral of transition probabilities. -/
theorem velocityGreenRaw_band_eq_lintegral (E : FullSpaceEvolution)
    {T : ℝ} (hT : 0 < T) (r : ℝ) (z : Z) :
    velocityGreenRaw E T hT z (velocityRawBand r) =
      ∫⁻ t in Ioo 0 T, velocityBandProbability E r z t := by
  let B := velocityElapsedRaw (T := T) ⁻¹' velocityRawBand r
  have hB :=
    (velocityElapsedRaw_measurable T) (velocityRawBand_measurable r)
  rw [velocityGreenRaw, Measure.map_apply (velocityElapsedRaw_measurable T)
    (velocityRawBand_measurable r), ← lintegral_indicator_one hB]
  rw [velocityGreen, greenMeasure_spec E.2 0 (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)
    (Measure.dirac (velocityInitialState z)) _ (measurable_one.indicator hB)]
  rw [lintegral_dirac]
  have he (t : ElapsedTime (ENNReal.ofReal T)) :
      elapsedQuery 0 (velocityInitialState z) t = wholeQuery (Real.toNNReal t.1) z := by
    apply Subtype.ext
    simp [elapsedQuery, velocityInitialState, wholeQuery, wholeSpaceQuery,
      Real.coe_toNNReal _ t.2.1.le, zero_add]
  have hh : (∫⁻ t ,
      ∫⁻ w, B.indicator 1 (t, w) ∂E.2.master (elapsedQuery 0 (velocityInitialState z) t)
        ∂elapsedVolume (ENNReal.ofReal T)) =
      ∫⁻ t , velocityBandProbability E r z t
        ∂elapsedVolume (ENNReal.ofReal T) := by
    apply lintegral_congr
    intro t
    rw [he]
    exact lintegral_indicator_one (velocityNativeBand_measurable r)
  rw [hh]
  apply (lintegral_subtype_comap
    (measurableSet_elapsedTime (ENNReal.ofReal T)) (velocityBandProbability E r z)).trans
  have hset : {t | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal T} = Ioo 0 T := by
    ext t
    exact and_congr_right fun _ => ENNReal.ofReal_lt_ofReal_iff hT
  grind

/-- In physical scalar coordinates the same probability is the band mass of `kernelXV`. -/
theorem velocityBandProbability_eq_kernelXV (E : FullSpaceEvolution) (r t : ℝ) (z : Z) :
    velocityBandProbability E r z t =
      kernelXV E (Real.toNNReal t) z {w | |w.2| ≤ 3 * r} := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable]
  · rfl
  · exact measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const

/-- The physical spacetime map for elapsed occupation is measurable. -/
theorem measurable_enlargedOccupationPoint (P : Point) :
    Measurable (fun tz : ℝ × Z => enlargedTerminalPoint (P.time + tz.1) tz.2) := (KineticPoint.measurable_equivProd_symm 1).comp
    ((measurable_const.add measurable_fst).prodMk
      ((Measurable.of_eval fun _ => measurable_fst.comp measurable_snd).prodMk
        (Measurable.of_eval fun _ => measurable_snd.comp measurable_snd)))

/-- Full-space occupation of a physical velocity band is its elapsed probability integral. -/
theorem enlargedFullSpaceOccupation_band_eq {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (P : Point) (T r : ℝ):
    enlargedFullSpaceOccupation A P T {p | |p.velocity 0| ≤ 3 * r} =
      ∫⁻ t in Ioc 0 T, kernelXV (fullSpaceEvolution A)
        (Real.toNNReal t) (P.position 0, P.velocity 0) {w | |w.2| ≤ 3 * r} := by
  have hB : MeasurableSet {p : Point | |p.velocity 0| ≤ 3 * r} :=
    measurableSet_le (continuous_abs.measurable.comp
      ((continuous_apply 0).comp continuous_velocity).measurable) measurable_const
  change (((volume.restrict (Ioc 0 T)) ⊗ₘ
    physicalElapsedKernel (fullSpaceEvolution A)
      (P.position 0, P.velocity 0)).map
        (fun tz => enlargedTerminalPoint (P.time + tz.1) tz.2)) _ = _
  rw [Measure.map_apply (measurable_enlargedOccupationPoint P) hB,
    Measure.compProd_apply (hB.preimage (measurable_enlargedOccupationPoint P))]
  rfl

/-- Source horizon conversion for the quadratic count inequality. -/
theorem enlarged_mass_arithmetic {r R M D : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hM : 5 * r ^ 2 / 16 * M ≤ 9 * r ^ 2 / 16 + D * R * r) :
    M ≤ (9 / 5 + 16 / 5 * D) * (1 + R / r) := by
  have hraw : M ≤ 9 / 5 + 16 / 5 * D * (R / r) := by
    convert ((le_div_iff₀ (by positivity : 0 < 5 * r ^ 2 / 16)).mpr
        (by simpa [mul_comm] using hM)) using 1
    field_simp
  have hx := div_nonneg hR hr.le
  nlinarith

/-- The actual enlarged count has the source horizon bound independently of the outer interval. -/
theorem enlargedVisitStarts_mass_le {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (R T : ℝ) (P : Point) (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2) (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier) (hvel : P.velocity 0 ∈ closure c.entrance):
    enlargedVisitStarts A c J P.time (P.time + T) P univ ≤
      ENNReal.ofReal (enlargedVisitMassConstant lam Lam * (1 + R / c.r)) := by
  have hlam := A.hlam
  have hLam := A.hLam
  have hPT : P.time < P.time + T := by linarith
  have hv :=
    hJ (subset_closure (enlarged_closedEntrance_subset_active c hvel))
  have hLn := A.hlam.le.trans A.hLam
  have hr := c.positive
  have hsqrt : Real.sqrt T ≤ R := by
    have h := Real.sqrt_le_sqrt hTR
    rwa [Real.sqrt_sq_eq_abs, abs_of_pos hR] at h
  have hscale : (64 * c.r / lam) * Real.sqrt (2 * Lam * T) ≤
      (64 * c.r / lam) * (Real.sqrt (2 * Lam) * R) := by
    rw [Real.sqrt_mul (by positivity)]
    gcongr
  apply visit_sum_mass_le_of_partial_mass_le
  intro N
  let mu := enlargedVisitEntrance A c J P.time (P.time + T) P
  let tm := fun n => (mu n).bind
    (enlargedActiveTerminalFamily A c J (P.time + T))
  have := enlarged_terminalPiece_isFiniteMeasure A c J P.time (P.time + T)
      P le_rfl hPT
  have he := ENNReal.toReal_mono ENNReal.one_ne_top (enlarged_active_terminal_mass_le_one A c J
    P.time (P.time + T) P ⟨le_rfl, hPT, hv⟩ hJ N)
  change ((∑ n ∈ Finset.range N, tm n) univ).toReal ≤ (1 : ENNReal).toReal at he
  rw [visit_partial_real_mass tm N univ MeasurableSet.univ, ENNReal.toReal_one] at he
  -- Finite active occupation sums inherit the full-space velocity-band capacity.
  have enlargedActivePiece_partial_capacity_of_domination : (∑ n ∈ Finset.range N,
        (enlargedActivePiece A c J P.time (P.time + T) P n univ).toReal) ≤
          (64 * c.r / lam) * Real.sqrt (2 * Lam * T) := by
    let gm := enlargedActivePiece A c J P.time (P.time + T) P
    have hPT : P.time < P.time + T := by linarith
    let B : Set Point := {q | |q.velocity 0| ≤ 3 * c.r}
    have hs : ∀ᵐ q ∂(∑ n ∈ Finset.range N, gm n), q ∈ B := by
      apply ae_finsetSum_measure_iff.mpr
      intro n _
      -- Actual active pieces have the physical active-velocity support.
      have enlargedActivePiece_ae_active : ∀ᵐ q ∂enlargedActivePiece A c J P.time (P.time + T) P n,
            q.velocity 0 ∈ c.active := by
        unfold enlargedActivePiece
        exact visitActiveGreenMixture_ae_active A c J (P.time + T) _
      apply (enlargedActivePiece_ae_active).mono
      intro q hq
      have hv := (c.active_abs_bounds hq).2
      grind
    have he := congrArg (fun m => m univ)
      (Measure.restrict_eq_self_of_ae_mem hs)
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at he
    -- The source velocity occupation bound is independent of the outer waiting interval.
    have enlargedFullSpaceOccupation_band_le : enlargedFullSpaceOccupation A P T {p | |p.velocity 0| ≤ 3 * c.r} ≤
          ENNReal.ofReal ((64 * c.r / lam) * Real.sqrt (2 * Lam * T)) := by
      rw [enlargedFullSpaceOccupation_band_eq]
      simp_rw [← velocityBandProbability_eq_kernelXV]
      rw [← restrict_Ioo_eq_restrict_Ioc,
        ← velocityGreenRaw_band_eq_lintegral _ hT]
      exact velocityGreenRaw_band_mass_le A _
        (fullSpaceEvolution_spec A) c.positive hT _
    have hb := ((enlarged_active_occupation_le_fullspace A c J T hT P hv N) B).trans
      (enlargedFullSpaceOccupation_band_le)
    rw [he] at hb
    have hradius := c.positive
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal (by positivity), visit_partial_real_mass gm N univ MeasurableSet.univ] at hr
  have hnum := (enlargedQuadratic_partial_mass_bound A c J
    P.time (P.time + T) P le_rfl hPT hJ N).trans (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left ((enlargedActivePiece_partial_capacity_of_domination).trans hscale) (by positivity)))
  have heq : 2 * Lam * ((64 * c.r / lam) * (Real.sqrt (2 * Lam) * R)) =
      (128 * Lam / lam * Real.sqrt (2 * Lam)) * R * c.r := by ring
  rw [mul_one, heq] at hnum
  have hbound := enlarged_mass_arithmetic hr hR.le
    (by positivity) hnum
  rw [← visit_partial_real_mass mu N univ MeasurableSet.univ] at hbound
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) ?_).mpr hbound
  positivity

/-- The canonical total enlarged visit count is finite, including the initial atom. -/
theorem enlargedVisitStarts_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (R T : ℝ) (P : Point) (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2) (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier) (hvel : P.velocity 0 ∈ closure c.entrance):
    IsFiniteMeasure (enlargedVisitStarts A c J P.time (P.time + T) P) :=
  ⟨(enlargedVisitStarts_mass_le A c J R T P
    hR hT hTR hbar hJ hvel).trans_lt ENNReal.ofReal_lt_top⟩

/-- Every canonical observed visit count is finite, with an arbitrary positive horizon. -/
theorem visitsFromZero_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point) (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier) (hT : 0 < T) (hvel : P.velocity 0 ∈ closure c.entrance):
    IsFiniteMeasure (visitsFromZero A c J T P) :=
  enlargedVisitStarts_isFiniteMeasure A c J (1 + T) T P
    (by linarith) hT (by nlinarith) hbar hJ hvel

/-- The admissible barrier degree gives the source range `1 < gamma < 2`. -/
theorem enlargedAdmissibleAlpha_gamma_range {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : enlargedAdmissibleAlpha lam Lam hlam hLam alpha) :
    1 < 2 - alpha ∧ 2 - alpha < 2 := by
  have hb := bellmanAdjointExponent_two_le (Lam / lam) ((le_div_iff₀ hlam).2
    (by linarith))
  obtain ⟨hal, hau⟩ := ha
  constructor <;> linarith

/-- A visit cell beyond the supported time horizon has zero mass. -/
theorem enlargedPositionVisitMass_eq_zero_of_horizon
    (nu : Measure Point) (c : Clock) (s x T : ℝ) (j : ℕ) (k : ℤ)
    (hs : ∀ᵐ p ∂nu, p.time < s + T) (hj : T ≤ j * c.r ^ 2) :
    enlargedPositionVisitMass nu c s x j k = 0 := by
  have hz : nu (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    apply hs.mono
    intro p hp hcell
    have hl := (enlargedTimeBin_bounds c.r s p.time j hcell.1.1).1
    linarith
  unfold enlargedPositionVisitMass
  simp_all

/-- The observation-horizon count converts to the source factor `(1+R/r)^(2-q)`. -/
theorem time_decay_power_sum_horizon_le (q : ℝ) (hq : 1 < q) (hq2 : q < 2)
    (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r) (N : ℕ)
    (hN : N ≤ 2 + (R / r) ^ 2) :
    (∑ i ∈ Finset.range (N + 1), (1 + (i : ℝ)) ^ (-q / 2)) ≤
      ((1 + 1 / (1 - q / 2)) * 3 ^ (1 - q / 2)) *
        (1 + R / r) ^ (2 - q) := by
  have hb : 0 < 1 - q / 2 := by linarith
  have hx := div_nonneg hR hr.le
  have hs : N + 1 ≤ 3 * (1 + R / r) ^ 2 := by nlinarith
  have hp := Real.rpow_le_rpow (by positivity) hs hb.le
  have he : (3 * (1 + R / r) ^ 2) ^ (1 - q / 2) =
      3 ^ (1 - q / 2) * (1 + R / r) ^ (2 - q) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
      ← Real.rpow_natCast_mul (by linarith)]
    ring
  rw [he] at hp
  -- The literal time-decay sequence has the source power growth for `1 < q < 2`.
  have time_decay_power_sum_le : (∑ i ∈ Finset.range (N + 1), (1 + (i : ℝ)) ^ (-q / 2)) ≤
        (1 + 1 / (1 - q / 2)) * (N + 1) ^ (1 - q / 2) := by
    let f := fun x : ℝ => x ^ (-q / 2)
    have hb : 0 < 1 - q / 2 := by linarith
    have hf : AntitoneOn f (Icc 1 (1 + N)) := fun x hx y hy hxy => Real.rpow_le_rpow_of_nonpos (by grind) hxy (by linarith)
    have hs := hf.sum_le_integral
    have hi : (∫ x in 1..1 + N, f x) =
        (((1 + N) ^ (1 - q / 2) - 1) / (1 - q / 2)) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow]
      ring
    rw [hi] at hs
    have hsum : (∑ i ∈ Finset.range (N + 1), (1 + (i : ℝ)) ^ (-q / 2)) =
        1 + ∑ i ∈ Finset.range N, f (1 + (i + 1 : ℕ)) := by
      rw [Finset.sum_range_succ']
      simp
      ring
    rw [hsum]
    have hp : 1 ≤ ((N : ℝ) + 1) ^ (1 - q / 2) :=
      Real.one_le_rpow (by linarith) hb.le
    rw [add_comm _ _] at hs
    apply (add_le_add_right hs 1).trans
    have hle : (((N : ℝ) + 1) ^ (1 - q / 2) - 1) / (1 - q / 2) ≤
        ((N : ℝ) + 1) ^ (1 - q / 2) / (1 - q / 2) :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hb.le
    grind
  apply (time_decay_power_sum_le).trans
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (mul_assoc _ _ _).symm

/-- The combined decay exponent is summable up to the source horizon power. -/
theorem position_decay_power_sum_horizon_le (g q : ℝ)
    (hg : 1 < g ∧ g < 2) (hq : 1 < q ∧ q < 3 / 2)
    (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r) (N : ℕ)
    (hN : N ≤ 2 + (R / r) ^ 2) :
    (∑ j ∈ Finset.range (N + 1),
      (1 + (j : ℝ)) ^ (-(1 + g * (q - 1)) / 2)) ≤
      ((1 + 1 / (1 - (1 + g * (q - 1)) / 2)) *
        3 ^ (1 - (1 + g * (q - 1)) / 2)) *
          (1 + R / r) ^ (1 - g * (q - 1)) := by
  have hprod : 0 < g * (q - 1) := mul_pos (by linarith) (by linarith)
  have hprod1 : g * (q - 1) < 1 := by
    nlinarith
  have hs := time_decay_power_sum_horizon_le (1 + g * (q - 1))
    (by linarith) (by linarith) R r hR hr N hN
  grind

/-- A nonnegative bounded mass obeys the source largest-cell power inequality. -/
theorem position_mass_rpow_le {x M q : ℝ} (hx : 0 ≤ x) (hM : x ≤ M) (hq : 1 < q) :
    x ^ q ≤ M ^ (q - 1) * x := by
  calc
    x ^ q = x ^ (q - 1) * x := by
      calc
        _ = x ^ ((q - 1) + 1) := by simp
        _ = _ := by
          rw [Real.rpow_add_of_nonneg hx (by linarith) zero_le_one,
            Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx hM (by linarith)) hx

/-- Each position-resolved visit cell is measurable. -/
theorem measurableSet_enlargedPositionVisitCell (c : Clock) (s x : ℝ)
    (j : ℕ) (k : ℤ) :
    MeasurableSet (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) :=
  (measurableSet_enlargedStartCell c s x j k).inter
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Position cells partition the entrance-supported portion of one time bin. -/
theorem iUnion_enlargedPositionVisitCell (c : Clock) (s x : ℝ) (j : ℕ) :
    (⋃ k , enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) =
      {p | p.time ∈ enlargedTimeBin c.r s j ∧ p.velocity 0 ∈ closure c.entrance} := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact ⟨hk.1.1, hk.2⟩
  · intro hp
    obtain ⟨k, hk⟩ := enlargedPositionCell_covers c.r x (p.position 0) c.positive
    exact mem_iUnion.mpr ⟨k, ⟨⟨hp.1, hk⟩, hp.2⟩⟩

/-- The extended masses sum to the entrance-supported time-bin mass. -/
theorem tsum_enlargedPositionVisitCell_measure (nu : Measure Point) (c : Clock)
    (s x : ℝ) (j : ℕ) :
    (∑' k , nu (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance})) =
      nu {p | p.time ∈ enlargedTimeBin c.r s j ∧
        p.velocity 0 ∈ closure c.entrance} := by
  -- Distinct position-resolved visit cells in one time bin are disjoint.
  rw [← measure_iUnion (by
      intro k l hkl
      apply disjoint_left.mpr
      intro p hk hl
      exact disjoint_left.mp (enlargedPositionCell_disjoint c.r x c.positive hkl)
        hk.1.2 hl.1.2)
    (measurableSet_enlargedPositionVisitCell c s x j)]
  rw [iUnion_enlargedPositionVisitCell]

/-- Extended real masses of all position cells sum to the time-bin mass. -/
theorem tsum_ofReal_enlargedPositionVisitMass (nu : Measure Point) [IsFiniteMeasure nu]
    (c : Clock) (s x : ℝ) (j : ℕ) :
    (∑' k , ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k)) =
      ENNReal.ofReal (enlargedTimeVisitMass nu c s j) := by
  unfold enlargedPositionVisitMass enlargedTimeVisitMass
  simp_rw [ENNReal.ofReal_toReal (measure_ne_top nu _)]
  exact tsum_enlargedPositionVisitCell_measure nu c s x j

/-- Combining the two decay estimates gives the literal exponent used in the time sum. -/
theorem enlargedPositionVisitMass_power_sum_decay_le (nu : Measure Point) [IsFiniteMeasure nu] (c : Clock) (s x : ℝ) (j : ℕ) (Ct Cp g q : ℝ) (hCp : 0 ≤ Cp) (hq : 1 < q) (htime : enlargedTimeVisitMass nu c s j ≤ Ct * (1 + j) ^ (-1 / 2 : ℝ)) (hcell : ∀ k ,
      enlargedPositionVisitMass nu c s x j k ≤ Cp * (1 + j) ^ (-g / 2)):
    (∑' k , ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) ≤
      ENNReal.ofReal (Cp ^ (q - 1) * Ct *
        (1 + j) ^ (-(1 + g * (q - 1)) / 2)) := by
  have hp : 0 < 1 + (j : ℝ) := by positivity
  -- For each time bin, the q-power sum is largest-cell power times total mass.
  have enlargedPositionVisitMass_power_sum_le : (∑' k , ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) ≤
        ENNReal.ofReal ((Cp * (1 + j) ^ (-g / 2)) ^ (q - 1) * enlargedTimeVisitMass nu c s j) := by
    calc
      _ ≤ ∑' k , ENNReal.ofReal
          ((Cp * (1 + j) ^ (-g / 2)) ^ (q - 1) * enlargedPositionVisitMass nu c s x j k) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
          (position_mass_rpow_le ((fun _ => ENNReal.toReal_nonneg) k) (hcell k) hq)
      _ = ENNReal.ofReal ((Cp * (1 + j) ^ (-g / 2)) ^ (q - 1)) *
          ∑' k , ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k) := by
        simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hCp (Real.rpow_nonneg (LT.lt.le hp) (-g / 2))) _)]
        exact ENNReal.tsum_mul_left
      _ = _ := by
        rw [tsum_ofReal_enlargedPositionVisitMass,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hCp (Real.rpow_nonneg (LT.lt.le hp) (-g / 2))) _)]
  apply (enlargedPositionVisitMass_power_sum_le).trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left htime
    (Real.rpow_nonneg (mul_nonneg hCp (Real.rpow_nonneg hp.le (-g / 2))) (q - 1))).trans_eq
  rw [Real.mul_rpow hCp (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le]
  calc
    _ = Cp ^ (q - 1) * Ct *
        ((1 + j) ^ ((-g / 2) * (q - 1)) *
          (1 + j) ^ (-1 / 2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hp]
      congr 2
      ring

end KineticAleksandrovChallenge
