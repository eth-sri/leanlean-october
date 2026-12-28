module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Autonomous.VisitTimeQuadraticZeroOffWindow
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import HypoellipticAleksandrov.Autonomous.VisitQuadraticSecond
public import HypoellipticAleksandrov.Autonomous.EnlargedActiveGreenMixtureLeAllTime
public import HypoellipticAleksandrov.Autonomous.ActiveRestartMeasureIsFiniteMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.Prod
public import HypoellipticAleksandrov.Autonomous.EnlargedPositionVisitMassEqStartCellMass

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal

namespace KineticAleksandrovChallenge

/-- The actual localized quadratic is bounded above by nine-sixteenths r squared everywhere. -/
theorem visitTimeQuadratic_le (c : Clock) (b : ℝ) (p : Point) :
    visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0) ≤
      9 * c.r ^ 2 / 16 := by
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have h := mul_le_mul_of_nonneg_left (visitQuadratic_le c (p.velocity 0)) he.1
  nlinarith

/-- The true short-time count inequality holds for each actual entrance, with a universal cutoff. -/
theorem visitTimeQuadratic_entrance_mass_bound : ∃ D , 0 ≤ D ∧
    ∀
      lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
      c J s T b P
      (_hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) n,
      let mu := enlargedVisitEntrance A c J s T P n
      let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
      let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
      let B := visitBoundary s T (visitActiveInterval c) J
      5 * c.r ^ 2 / 16 * (mu {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal ≤
        9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal +
          (9 * D / 16 + 2 * Lam) *
            ((G ∘ₘ mu) {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal := by
  -- The actual localized Green operator is controlled by occupation only in its short window.
  obtain ⟨D, hD, hd⟩ : ∃ D , 0 ≤ D ∧
      ∀
        lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
        c J s T b mu
        (_hmuFinite : IsFiniteMeasure mu),
        let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ mu;
        -(∫ p, forwardScalarOperator A.a
          (fun q => visitTimeCutoff b c.r c.positive q.time *
            visitQuadratic c (q.velocity 0)) p ∂G) ≤
          (9 * D / 16 + 2 * Lam) *
            (G {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal := by
    obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
    refine ⟨D, hD, ?_⟩
    intro lam Lam hlam hLam A c J s T b mu hmuFinite
    let := hmuFinite
    let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ mu
    let f := forwardScalarOperator A.a
      (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0))
    let W := {p : Point | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}
    have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
    have hi := integral_mono_ae
      (visitTimeQuadratic_operator_integrable_activeGreenMixture A c J T b mu).neg
      ((integrable_const (9 * D / 16 + 2 * Lam)).indicator hW) (by
        filter_upwards [visitActiveGreenMixture_ae_closedActive A c J T mu]
          with p hp
        change -f p ≤ W.indicator (fun _ => 9 * D / 16 + 2 * Lam) p
        by_cases ht : p ∈ W
        · rw [indicator_of_mem ht]
          exact (neg_le_abs _).trans (hd c b lam Lam hlam A p hp)
        · have hz : f p = 0 := (visitTimeQuadratic_zero_off_window c b A.a p ht)
          rw [indicator_of_notMem ht, hz]
          exact neg_zero.le)
    change (∫ p, -f p ∂G) ≤ ∫ p, W.indicator (fun _ => 9 * D / 16 + 2 * Lam) p ∂G at hi
    rw [integral_neg, integral_indicator hW, integral_const] at hi
    change -(∫ p, f p ∂G) ≤ (9 * D / 16 + 2 * Lam) * (G W).toReal
    simpa only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] using hi
  refine ⟨D, hD, ?_⟩
  intro lam Lam hlam hLam A c J s T b P hP n
  let mu := enlargedVisitEntrance A c J s T P n
  have hi := (visitTimeQuadratic_entrance_integral_lower A c J s T b P n).trans (visitTimeQuadratic_entrance_green_identity A c J s T b P hP n).le
  rw [sub_eq_add_neg] at hi
  -- Removing the zero internal face bounds the localized exit integral by retained exit mass.
  exact hi.trans (add_le_add (by
      let mu := enlargedVisitEntrance A c J s T P n
      let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
      let B := visitBoundary s T (visitActiveInterval c) J
      let f := fun p : Point => visitTimeCutoff b c.r c.positive p.time *
        visitQuadratic c (p.velocity 0)
      have hiE :=
        visitTimeQuadratic_integrable_activeExitMixture A c J T b mu
      have hi := integral_mono_ae (hiE.restrict (s := Bᶜ))
        (integrable_const (9 * c.r ^ 2 / 16))
        (Filter.Eventually.of_forall (visitTimeQuadratic_le c b))
      have hx : (∫ p, f p ∂(E ∘ₘ mu).restrict Bᶜ) ≤
          9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal := by
        simpa [Measure.real, mul_comm] using hi
      -- The localized quadratic also has exactly zero outgoing internal-face integral.
      have visitTimeQuadratic_outgoing_integral_zero : (∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
            ∂enlargedVisitOutgoing A c J s T P n) = 0 := by
        have hz : (fun p => visitTimeCutoff b c.r c.positive p.time *
            visitQuadratic c (p.velocity 0)) =ᵐ[
              enlargedVisitOutgoing A c J s T P n] 0 := by
          filter_upwards [visitQuadratic_ae_zero_outgoing A c J s T P n] with p hp
          simp_all
        rw [integral_congr_ae hz]
        simp
      have hz : (∫ p, f p ∂(E ∘ₘ mu).restrict B) = 0 :=
        visitTimeQuadratic_outgoing_integral_zero
      have hs := integral_add_compl (measurableSet_visitBoundary s T (visitActiveInterval c) J) hiE
      grind) (hd lam Lam hlam hLam A c J s T b mu inferInstance))

/-- The actual short-time counting inequality sums over any finite number of visits. -/
theorem visitTimeQuadratic_partial_mass_bound : ∃ D , 0 ≤ D ∧
    ∀
      lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
      c J s T b P
      (_hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N,
      let mu := enlargedVisitEntrance A c J s T P
      let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
      let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
      let B := visitBoundary s T (visitActiveInterval c) J
      5 * c.r ^ 2 / 16 *
        (∑ n ∈ Finset.range N, (mu n {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal) ≤
        9 * c.r ^ 2 / 16 *
          (∑ n ∈ Finset.range N, (((E ∘ₘ mu n).restrict Bᶜ) univ).toReal) +
        (9 * D / 16 + 2 * Lam) *
          (∑ n ∈ Finset.range N,
            ((G ∘ₘ mu n) {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal) := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_entrance_mass_bound
  refine ⟨D, hD, ?_⟩
  intro lam Lam hlam hLam A c J s T b P hP N
  simpa [Finset.mul_sum, Finset.sum_add_distrib] using Finset.sum_le_sum
    (fun n _ => hd lam Lam hlam hLam A c J s T b P hP n)

/-- The literal source half-open short-time window satisfies the same uniform count bound. -/
theorem visit_short_time_mass {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C , 0 < C ∧
      ∀
        (A : SmoothAutonomous lam Lam) c Z0 R hR
        P hP b,
        visitStartsQ A c Z0 R hR P hP
          {p | p.time ∈ Icc b (b + c.r ^ 2)} ≤ ENNReal.ofReal C := by
  -- A closed time window includes an initial visit even when it is at the lower endpoint.
  obtain ⟨C, hC, hc⟩ : ∃ C : ℝ, 0 < C ∧
        ∀
          (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ) (_hT : s < T)
          (P : Point) (_hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier),
          Measure.sum (enlargedVisitEntrance A c J s T P)
            {p | p.time ∈ Icc b (b + c.r ^ 2)} ≤ ENNReal.ofReal C := by
    -- The short-time counting constant is uniform in the coefficient, clock, and outer strip.
    have exists_visitTime_partial_constant : ∃ C , 0 < C ∧
          ∀
            (A : SmoothAutonomous lam Lam) c J s T b (_hT : s < T)
            P (_hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N,
            (∑ n ∈ Finset.range N,
              (enlargedVisitEntrance A c J s T P n
                {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal) ≤ C := by
      obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_partial_mass_bound
      let M := 9 * D / 16 + 2 * Lam
      have hM : 0 ≤ M := by dsimp only [M]; linarith
      refine ⟨9 / 5 + 48 * M / 5, by positivity, ?_⟩
      intro A c J s T b hT P hP N
      have h := hd lam Lam hlam hLam A c J s T b P hP N
      have he := visitRetainedExit_partial_real_mass_le_one A c J s T hT P hP N
      -- Active occupation in the cutoff window has total partial mass at most its time length.
      have hg := by
        let W : Set Point := {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}
        have hm := visitActiveGreen_partial_le A c J s T hT P hP N W
        rw [visitOuterGreen_eq_strip A J T P hP.2] at hm
        have ht := stripGreen_timeMarginal A J T
          ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩
          (Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)) isClosed_Icc.measurableSet
        rw [Real.volume_Icc] at ht
        have hw : b + 2 * c.r ^ 2 - (b - c.r ^ 2) = 3 * c.r ^ 2 := by ring
        rw [hw] at ht
        have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans ht)
        rwa [ENNReal.toReal_ofReal (by positivity), visit_partial_real_mass _ N W (isClosed_Icc.measurableSet.preimage continuous_time.measurable)] at hh
      have hh := h.trans (add_le_add
        (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left hg hM))
      have hr : 0 < c.r ^ 2 := pow_pos c.positive _
      change 5 * c.r ^ 2 / 16 * _ ≤ 9 * c.r ^ 2 / 16 * 1 + M * (3 * c.r ^ 2) at hh
      nlinarith only [hh, hr]
    obtain ⟨C, hC, hc⟩ := exists_visitTime_partial_constant
    refine ⟨C, hC, ?_⟩
    intro A c J s T b hT P hP
    let W : Set Point := {p | p.time ∈ Icc b (b + c.r ^ 2)}
    have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
    rw [Measure.sum_apply _ hW]
    apply ENNReal.tsum_le_of_sum_range_le
    intro N
    rw [← Measure.finsetSum_apply]
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ W) hC.le).mpr
    rw [visit_partial_real_mass _ N W hW]
    exact hc A c J s T b hT P hP N
  exact ⟨C, hC, fun A c Z0 R hR P hP b => hc A c (capacityCylinderInterval Z0 R hR) Z0.time
    (Z0.time + R ^ 2) b (by nlinarith) P ((visitCylinderStart_mem Z0 R hR P hP).imp_left le_of_lt)⟩

/-- The original cylinder strip Green is dominated on the core by the actual visit Green measure. -/
theorem core_green_le_visitGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R) (P : Point) (hP : P ∈ forwardCylinder Z0 R hR):
    (stripGreen A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP)).restrict
        {q | q.velocity 0 ∈ c.core} ≤
    (enlargedActiveGreen A c
      (visitStartsQ A c Z0 R hR P hP)).restrict
        {q | q.velocity 0 ∈ c.core} := by
  have hp := visitCylinderStart_mem Z0 R hR P hP
  have := enlargedVisitStarts_finite_of_outer_pole A c _ _ _ P (hp.imp_left le_of_lt)
  have hd := enlargedOuterGreen_core_domination_of_finite_count A c
    (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2)
    (by nlinarith [sq_pos_of_pos hR]) P (hp.imp_left le_of_lt)
  rwa [visitOuterGreen_eq_strip A _ _ P hp.2] at hd

/-- The actual cylinder Green measure lies inside its literal observation strip. -/
theorem entrance_cylinderGreen_ae_observation {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (Z0 : Point) (R : ℝ) (hR : 0 < R) (P : Point) (hP : P ∈ forwardCylinder Z0 R hR):
    ∀ᵐ p ∂stripGreen A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP),
      p ∈ densityObservationStrip Z0 R hR := by
  let H := capacityCylinderInterval Z0 R hR
  let ep := capacityCylinderPole Z0 P R hR hP
  let K := (stripEvolution A H).2
  filter_upwards [reconstruction_green_ae_time_gt H K (Z0.time + R ^ 2) ep,
    stripGreenOfKernel_ae_mem_stripPast H K (Z0.time + R ^ 2) ep] with p hp hq
  exact ⟨hP.1.trans hp, hq.1, hq.2⟩

end KineticAleksandrovChallenge
