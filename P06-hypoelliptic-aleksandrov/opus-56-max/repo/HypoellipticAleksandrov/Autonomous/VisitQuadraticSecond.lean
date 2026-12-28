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
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.EnlargedActiveGreenMixtureLeAllTime
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Connected.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Classical CompactlySupported

namespace KineticAleksandrovChallenge

/-- Core occupation is dominated by the actual all-time Green measure of the full visit count. -/
theorem enlargedOuterGreen_core_domination_of_finite_count {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) [IsFiniteMeasure (enlargedVisitStarts A c J s T P)]:
    (enlargedVisitGreenKernel A J.toFiniteUnion T P).restrict
      {q | q.velocity 0 ∈ c.core} ≤
    (enlargedActiveGreen A c
      (Measure.sum (enlargedVisitEntrance A c J s T P))).restrict
        {q | q.velocity 0 ∈ c.core} := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  have hC : MeasurableSet C :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  rw [enlargedOuterGreen_core_identity_of_finite_count A c J s T hT P hP]
  unfold enlargedActiveGreen
  rw [Measure.bind_sum _ _ (Kernel.aemeasurable _), Measure.restrict_sum _ hC]
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_tsum
  intro n
  exact Measure.restrict_mono_measure
    (enlargedActiveGreenMixture_le_allTime A c J T
      (enlargedVisitEntrance A c J s T P n)) C B

/-- A uniform mass bound on finite partial sums bounds the full positive measure sum. -/
theorem visit_sum_mass_le_of_partial_mass_le {X : Type*} [MeasurableSpace X]
    (mu : ℕ → Measure X) (C : ℝ≥0∞)
    (hC : ∀ N, (∑ n ∈ Finset.range N, mu n) univ ≤ C) :
    Measure.sum mu univ ≤ C := by
  rw [Measure.sum_apply _ MeasurableSet.univ]
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  simpa only [Measure.finsetSum_apply, MeasurableSet.univ] using hC N

/-- A uniform constant depending only on ellipticity controls the resulting count bound. -/
theorem exists_visit_mass_arithmetic_constant {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C , 0 < C ∧ ∀ R r M, 0 < R → 0 < r →
      (5 / 16 * r ^ 2 * M ≤ 9 / 16 * r ^ 2 + 6 * Lam / lam * R * r) →
      M ≤ C * (1 + R / r) := by
  let K := 96 * Lam / (5 * lam)
  have hK : 0 < K := div_pos (mul_pos (by norm_num) (hlam.trans_le hLam)) (by positivity)
  refine ⟨9 / 5 + K, by linarith, ?_⟩
  intro R r M hR hr h
  -- Cancel the positive quadratic scale in the exact source estimate.
  have visit_mass_quadratic_bound : M ≤ 9 / 5 + 96 * Lam / (5 * lam) * (R / r) := by
    have hp : 0 < 5 / 16 * r ^ 2 := by positivity
    have he : (5 / 16 * r ^ 2) * (9 / 5 + 96 * Lam / (5 * lam) * (R / r)) =
        9 / 16 * r ^ 2 + 6 * Lam / lam * R * r := by
      grind
    nlinarith
  have hb := visit_mass_quadratic_bound
  have hp := div_pos hR hr
  linarith

/-- Finite sums of finite measures evaluate in real mass by summing their real masses. -/
theorem visit_partial_real_mass (mu : ℕ → Measure Point) [∀ n, IsFiniteMeasure (mu n)]
    (N : ℕ) (B : Set Point) (_hB : MeasurableSet B) :
    ((∑ n ∈ Finset.range N, mu n) B).toReal = ∑ n ∈ Finset.range N, (mu n B).toReal := by
  rw [Measure.finsetSum_apply]
  exact ENNReal.toReal_sum (fun n _ => measure_ne_top (mu n) B)

/-- The internal restart boundary is part of the smaller strip's prescribed exit. -/
theorem finiteUnionInternalExit_subset_exit (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) :
    finiteUnionInternalExit H1 H2 sMinus T ⊆ finiteUnionExitSet H1 sMinus T :=
  fun _ hp => Or.inr ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- The lifted source keeps its lower time bound. -/
theorem visitUnionPoleMeasure_ae_time_ge (H : FiniteIntervalUnion) (s T : ℝ) (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, s ≤ p.time ∧ p ∈ enlargedVisitPoleSet H T) :
    ∀ᵐ e ∂visitUnionPoleMeasure H T mu, s ≤ e.1.time := by
  have ht := hmu.mono fun p hp => hp.1
  rw [← enlargedUnionPoleMeasure_map H T mu (hmu.mono fun _ h => h.2)] at ht
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H T)).ae_map_iff).mp ht

/-- Positive terms of a finite alternating identity are bounded by the original measure. -/
theorem visit_positive_partial_le (mu initial remainder : Measure Point)
    (active waiting : ℕ → Measure Point) (N : ℕ)
    (h : mu = initial + ∑ n ∈ Finset.range N, (active n + waiting n) + remainder) :
    ∑ n ∈ Finset.range N, active n ≤ mu := by
  intro B
  rw [h]
  simp
  calc
    _ ≤ ∑ n ∈ Finset.range N, (active n B + waiting n B) :=
      Finset.sum_le_sum (fun n _ => le_add_of_nonneg_right zero_le)
    _ ≤ _ :=
      le_add_of_nonneg_left zero_le
    _ ≤ _ := le_add_of_nonneg_right zero_le

/-- The finite alternating exit identity under the exact consumed AU-06 exit splits. -/
theorem alternating_exit_of_nested_splitting
    (P : Point) (I : Interval) (Sin Sout outer : Set Point)
    (exitActive exitWaiting exitOuter : Kernel Point Point)
    (hinitial : exitOuter P = visitInitialExit P I outer exitWaiting +
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting 0)
    (hactive : ∀ n,
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n =
        (exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict outer +
          exitOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n)
    (hwaiting : ∀ n,
      exitOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n =
        (exitWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n).restrict outer +
          exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting (n + 1))
    (N : ℕ) :
    exitOuter P = visitInitialExit P I outer exitWaiting +
      ∑ n ∈ Finset.range N,
        ((exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict outer +
          (exitWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n).restrict outer) +
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting N := by
  apply alternating_measure_telescope _ _ _ _ hinitial
  intro n
  rw [hactive n, hwaiting n]
  ac_rfl

/-- The real masses of all retained active exits in a finite visit sum add to at most one. -/
theorem visitRetainedExit_partial_real_mass_le_one {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ):
    ∑ n ∈ Finset.range N,
      (((enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ
        enlargedVisitEntrance A c J s T P n).restrict
          (visitBoundary s T (visitActiveInterval c) J)ᶜ) univ).toReal ≤ 1 := by
  -- Every actual zero-extended exit kernel has mass at most one.
  have visitUnionExitKernel_mass_le_one : enlargedVisitExitKernel A J.toFiniteUnion T P univ ≤ 1 := by
    classical
    change (if hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion T then
      finiteUnionExit A J.toFiniteUnion T
        (enlargedVisitPole J.toFiniteUnion T ⟨P, hp⟩) else 0) univ ≤ 1
    split
    · simp
    · exact zero_le
  -- Active outer-face exits in any finite visit sum are dominated by the outer exit.
  have visitActiveExit_partial_le : ∑ n ∈ Finset.range N,
        (enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ
          enlargedVisitEntrance A c J s T P n).restrict
            (finiteUnionExitSet J.toFiniteUnion s T) ≤
              enlargedVisitExitKernel A J.toFiniteUnion T P := visit_positive_partial_le _ _ _ _ _ N
      (by
          apply alternating_exit_of_nested_splitting
          · exact (enlargedInitial_nested A c J s T hT P hP).2
          · intro n
            exact (enlargedEntrance_nested A c J s T hT P hP n).2
          · intro n
            exact (enlargedOutgoing_nested A c J s T hT P n).2)
  have hr := ENNReal.toReal_mono (by simp) (((visitActiveExit_partial_le) univ).trans
    (visitUnionExitKernel_mass_le_one))
  rw [ENNReal.toReal_one, visit_partial_real_mass _ N univ MeasurableSet.univ] at hr
  convert hr using 1
  apply Finset.sum_congr rfl
  intro n _
  -- The retained active exit term of the counting proof is exactly the actual outer exit term.
  have visitActiveExitKernel_retained_eq_outer : let O := enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ (enlargedVisitEntrance A c J s T P n)
      O.restrict (visitBoundary s T (visitActiveInterval c) J)ᶜ =
        O.restrict (finiteUnionExitSet J.toFiniteUnion s T) := by
    rw [← visitActive_internalExit c J s T]
    have hsub : (visitActiveUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
      rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
      exact inter_subset_right
    -- Retaining everything except internal restarts is precisely restriction to actual outer exits.
    apply Measure.restrict_congr_set
    -- An actual supported physical exit mixture lies on its prescribed finite-union exit set.
    have visitUnionExitKernel_comp_ae_exit : ∀ᵐ p ∂(enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ (enlargedVisitEntrance A c J s T P n)),
          p ∈ finiteUnionExitSet (visitActiveUnion c J) s T := by
      rw [ae_iff, enlargedExitKernel_comp_poles A (visitActiveUnion c J) T (enlargedVisitEntrance A c J s T P n) ((enlargedEntrance_ae_activePole A c J s T P hP n).mono fun _ h => h.2)]
      -- With the source support restored, the whole exit mixture sits on the prescribed exit.
      show finiteUnionExitMixture A (visitActiveUnion c J) T (visitUnionPoleMeasure (visitActiveUnion c J) T (enlargedVisitEntrance A c J s T P n)) (finiteUnionExitSet (visitActiveUnion c J) s T)ᶜ = 0
      unfold finiteUnionExitMixture
      rw [Measure.bind_apply
        (measurableSet_finiteUnionExitSet (visitActiveUnion c J) s T).compl
        (finiteUnionExit_measurable A (visitActiveUnion c J) T).aemeasurable]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [visitUnionPoleMeasure_ae_time_ge (visitActiveUnion c J) s T _
        (enlargedEntrance_ae_activePole A c J s T P hP n)] with e he
      exact finiteUnionExit_compl_exit A (visitActiveUnion c J) s T e he
    filter_upwards [visitUnionExitKernel_comp_ae_exit]
      with p hp
    apply propext
    constructor
    · intro hn
      -- The smaller exit is exactly the outer exit part plus the internal restart part.
      have finiteUnionExitSet_nested_split : finiteUnionExitSet (visitActiveUnion c J) s T =
            (finiteUnionExitSet (visitActiveUnion c J) s T ∩ finiteUnionExitSet (J.toFiniteUnion) s T) ∪
              finiteUnionInternalExit (visitActiveUnion c J) (J.toFiniteUnion) s T := by
        ext p
        constructor
        · intro hp
          rcases hp with hp | hp
          · exact Or.inl ⟨Or.inl hp, Or.inl ⟨hp.1, closure_mono hsub hp.2⟩⟩
          · by_cases hv : p.velocity 0 ∈ (J.toFiniteUnion).carrier
            · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2, hv⟩
            · refine Or.inl ⟨Or.inr hp, Or.inr ⟨hp.1, hp.2.1, ?_⟩⟩
              rw [frontier, (J.toFiniteUnion).isOpen_carrier.interior_eq]
              exact ⟨closure_mono hsub (frontier_subset_closure hp.2.2), hv⟩
        · rintro (hp | hp)
          · grind
          · exact finiteUnionInternalExit_subset_exit (visitActiveUnion c J) (J.toFiniteUnion) s T hp
      have hh := (congrArg (fun S => p ∈ S)
        (finiteUnionExitSet_nested_split)).mp hp
      grind
    · intro ho hi
      -- Outer prescribed exits and internal restart exits are disjoint.
      exact Set.disjoint_left.mp (by
          apply Set.disjoint_left.mpr
          intro p hp hs
          rcases hp with hp | hp
          · exact (ne_of_lt hs.2.1) hp.1
          · exact Set.disjoint_left.mp
              (disjoint_frontier_iff_isOpen.mpr (J.toFiniteUnion).isOpen_carrier) hp.2.2 hs.2.2.2) ho hi
  rw [visitActiveExitKernel_retained_eq_outer]

/-- The actual active Green occupations in any finite visit sum are dominated by the outer Green. -/
theorem visitActiveGreen_partial_le {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ):
    ∑ n ∈ Finset.range N,
      enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ
        enlargedVisitEntrance A c J s T P n ≤
          enlargedVisitGreenKernel A J.toFiniteUnion T P :=
  visit_positive_partial_le _ _ _ _ _ N
    (enlargedAlternating_green A c J s T hT P hP N)

/-- On an interior pole, the single-interval union kernel is the original strip Green measure. -/
theorem visitOuterGreen_eq_strip {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (J : Interval) (T : ℝ)
    (P : Point) (hP : P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    enlargedVisitGreenKernel A J.toFiniteUnion T P =
      stripGreen A J T ⟨P, WithTop.coe_lt_coe.mpr hP.1, hP.2⟩ := by
  classical
  have hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion T :=
    ⟨hP.1, by simpa [Interval.toFiniteUnion_carrier] using hP.2⟩
  change (if ht : P ∈ enlargedVisitPoleSet J.toFiniteUnion T then
    finiteUnionGreen A J.toFiniteUnion T (enlargedVisitPole _ T ⟨P, ht⟩) else 0) = _
  aesop

/-- Actual active Green mixtures are supported in the open active velocity interval. -/
theorem visitActiveGreenMixture_ae_active {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (mu : Measure Point):
    ∀ᵐ q ∂(enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ mu),
      q.velocity 0 ∈ c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
    finiteUnionGreen A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
  split
  · rename_i hp
    exact (visitUnionGreen_ae_velocity A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)).mono fun q hq =>
        ((visitActiveUnion_carrier c J).le hq).1
  · simp

/-- The partial sum of actual active Green masses has the source's velocity capacity bound. -/
theorem visitActiveGreen_partial_capacity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ):
    ∑ n ∈ Finset.range N,
      ((enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ
        enlargedVisitEntrance A c J s T P n) univ).toReal ≤
          (J.hi - J.lo) / lam * (3 * c.r / 2) := by
  let gm := fun n => enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ
    enlargedVisitEntrance A c J s T P n
  let U : Set Point := {p | p.velocity 0 ∈ c.active}
  have heq : ∀ n, gm n univ = gm n U := by
    intro n
    have hh := congrArg (fun m => m univ) (Measure.restrict_eq_self_of_ae_mem
      (visitActiveGreenMixture_ae_active A c J T
        (enlargedVisitEntrance A c J s T P n)))
    change (gm n).restrict U univ = gm n univ at hh
    simp_all
  have hm := visitActiveGreen_partial_le A c J s T hT P hP N U
  rw [visitOuterGreen_eq_strip A J T P hP.2] at hm
  have hc := strip_capacity A J T
    ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩ (visitActiveInterval c)
  have hw : (visitActiveInterval c).hi - (visitActiveInterval c).lo = 3 * c.r / 2 := by
    dsimp only [visitActiveInterval]
    ring
  rw [hw] at hc
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans hc)
  rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (sub_pos.mpr J.ordered).le A.hlam.le)
      (div_nonneg (mul_nonneg (by norm_num) c.positive.le) (by norm_num))), visit_partial_real_mass _ N U (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)] at hb
  grind

/-- The physical autonomous coefficient is continuous in native kinetic coordinates. -/
theorem visitCoefficient_continuous {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    Continuous (fun p : Point => A.a (p.position 0) (p.velocity 0)) :=
  A.smooth.continuous.comp
    (((continuous_apply 0).comp continuous_position).prodMk
      ((continuous_apply 0).comp continuous_velocity))

/-- The quadratic Green integrand is integrable against every finite physical measure. -/
theorem visitCoefficient_integrable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (mu : Measure Point) [IsFiniteMeasure mu]:
    Integrable (fun p => 2 * A.a (p.position 0) (p.velocity 0)) mu := by
  have hlam := A.hlam
  have hLam := A.hLam
  apply Integrable.mono' (integrable_const (2 * Lam))
    ((continuous_const.mul (visitCoefficient_continuous A)).measurable.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro p
  change ‖2 * A.a (p.position 0) (p.velocity 0)‖ ≤ 2 * Lam
  rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1])]
  nlinarith [(A.bounds (p.position 0) (p.velocity 0)).2]

/-- Ellipticity bounds the actual quadratic Green term by twice Lam times occupation mass. -/
theorem visitCoefficient_integral_le {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (mu : Measure Point) [IsFiniteMeasure mu]:
    (∫ p, 2 * A.a (p.position 0) (p.velocity 0) ∂mu) ≤ 2 * Lam * (mu univ).toReal := by
  have hi := integral_mono_ae (visitCoefficient_integrable A mu)
    (integrable_const (2 * Lam))
    (Filter.Eventually.of_forall (fun p =>
      mul_le_mul_of_nonneg_left (A.bounds (p.position 0) (p.velocity 0)).2 (by norm_num)))
  simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using hi

/-- Smoothness of the quadratic test. -/
theorem visitQuadratic_smooth (c : Clock) : ContDiff ℝ (⊤ : ℕ∞) (visitQuadratic c) :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)

/-- Nonnegativity on the closed active interval. -/
theorem visitQuadratic_nonneg (c : Clock) {v : ℝ} (hv : v ∈ closure c.active) :
    0 ≤ visitQuadratic c v := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    linarith [c.positive]
  rw [Clock.active, closure_Ioo ho.ne] at hv
  exact mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)

/-- Actual union exits remain in the closure of the physical union velocity carrier. -/
theorem visitUnionExit_ae_velocity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (p : FiniteUnionPole H T):
    ∀ᵐ q ∂finiteUnionExit A H T p,
      q.velocity 0 ∈ closure H.carrier := by
  let I := H.component (finiteUnionPoleIndex H T p)
  filter_upwards [stripExitOfRealization_ae_closed_future A I
    (stripEvolution A I)
    (stripEvolution_spec A I) T (finiteUnionComponentPole H T p)] with q hq
  apply closure_mono (H.component_subset (finiteUnionPoleIndex H T p))
  change q.velocity 0 ∈ closure I.carrier
  simpa [Interval.carrier, closure_Ioo I.ordered.ne] using hq.2.2

/-- Every active exit kernel is concentrated on the closed active interval. -/
theorem visitActiveExitKernel_ae_velocity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (p : Point):
    ∀ᵐ q ∂enlargedVisitExitKernel A (visitActiveUnion c J) T p,
      q.velocity 0 ∈ closure c.active := by
  classical
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
    finiteUnionExit A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    apply (visitUnionExit_ae_velocity A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)).mono
    intro q hq
    apply closure_mono _ hq
    rw [visitActiveUnion_carrier]
    exact inter_subset_left
  · simp

/-- Integrating the active exit family preserves its closed physical velocity support. -/
theorem visitActiveExitMixture_ae_velocity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (mu : Measure Point):
    ∀ᵐ q ∂(enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  exact Filter.Eventually.of_forall
    (visitActiveExitKernel_ae_velocity A c J T)

/-- The source quadratic is integrable against each finite actual active exit mixture. -/
theorem visitQuadratic_integrable_activeExitMixture {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (mu : Measure Point) [IsFiniteMeasure mu]:
    Integrable (fun q => visitQuadratic c (q.velocity 0))
      (enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ mu) := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    (((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable)
  filter_upwards [visitActiveExitMixture_ae_velocity A c J T mu] with q hq
  change ‖visitQuadratic c (q.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
  rw [Real.norm_eq_abs, abs_of_nonneg (visitQuadratic_nonneg c hq)]
  exact visitQuadratic_le c _

/-- The exact lower bound on the closed entrance interval. -/
theorem visitQuadratic_entrance_lower (c : Clock) {v : ℝ}
    (hv : v ∈ closure c.entrance) : 5 * c.r ^ 2 / 16 ≤ visitQuadratic c v := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne] at hv
  rw [visitQuadratic_centered]
  have hp : 0 ≤ (v - c.vbar + c.r / 2) * (c.r / 2 - (v - c.vbar)) :=
    mul_nonneg (by grind) (by grind)
  linarith

/-- Every entrance, including the possible initial atom, lies in the closed entrance interval. -/
theorem visitGamma_ae_closedEntrance (P : Point) (c : Clock) (J : Interval) (s T : ℝ)
    (exitActive exitWaiting : Kernel Point Point) (n : ℕ) :
    ∀ᵐ p ∂visitGamma P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J)
      (visitBoundary s T (visitActiveInterval c) J) exitActive exitWaiting n,
      p.velocity 0 ∈ closure c.entrance := by
  cases n with
  | zero =>
    change ∀ᵐ p ∂visitInitial P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J) exitWaiting,
      p.velocity 0 ∈ closure c.entrance
    unfold visitInitial
    split
    · aesop
    · exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (fun _ hp => frontier_subset_closure hp.2.2.1)
  | succ n =>
    exact (ae_restrict_mem
      (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => frontier_subset_closure hp.2.2.1)

/-- The exact five-sixteenths lower bound survives integration, with the initial atom included. -/
theorem visitQuadratic_entrance_integral_lower {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ):
    5 * c.r ^ 2 / 16 * (enlargedVisitEntrance A c J s T P n univ).toReal ≤
      ∫ p, visitQuadratic c (p.velocity 0)
        ∂enlargedVisitEntrance A c J s T P n := by
  -- The physical quadratic is integrable against every actual finite entrance piece.
  have visitQuadratic_integrable_entrance : Integrable (fun p => visitQuadratic c (p.velocity 0))
        (enlargedVisitEntrance A c J s T P n) := by
    apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16)) ((visitQuadratic_smooth c).continuous.comp ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
    filter_upwards [visitGamma_ae_closedEntrance P c J s T
      (enlargedVisitExitKernel A (visitActiveUnion c J) T)
      (enlargedVisitExitKernel A (visitWaitingUnion c J) T) n] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact visitQuadratic_le c _
    · exact (by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
        (visitQuadratic_entrance_lower c hp)
  have hi := visitQuadratic_integrable_entrance
  have hb := integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16)) hi (by
    filter_upwards [visitGamma_ae_closedEntrance P c J s T
      (enlargedVisitExitKernel A (visitActiveUnion c J) T)
      (enlargedVisitExitKernel A (visitWaitingUnion c J) T) n] with p hp
    exact visitQuadratic_entrance_lower c hp)
  simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using hb

/-- Vanishing at both active endpoints. -/
theorem visitQuadratic_endpoints (c : Clock) :
    visitQuadratic c (c.vbar - 3 * c.r / 4) = 0 ∧
      visitQuadratic c (c.vbar + 3 * c.r / 4) = 0 := by
  simp [visitQuadratic, mul_zero]

/-- The source quadratic vanishes on both physical active endpoints. -/
theorem visitQuadratic_frontier_zero (c : Clock) {v : ℝ} (hv : v ∈ frontier c.active) :
    visitQuadratic c v = 0 := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    nlinarith [c.positive]
  rw [Clock.active, frontier_Ioo ho] at hv
  rcases hv with hv | hv
  · exact hv ▸ (visitQuadratic_endpoints c).1
  · exact hv ▸ (visitQuadratic_endpoints c).2

/-- Every outgoing visit is concentrated on the zero set of the physical quadratic. -/
theorem visitQuadratic_ae_zero_outgoing {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ):
    ∀ᵐ p ∂enlargedVisitOutgoing A c J s T P n,
      visitQuadratic c (p.velocity 0) = 0 := by
  apply (ae_restrict_mem
    (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
  intro p hp
  apply visitQuadratic_frontier_zero c
  exact hp.2.2.1

/-- The outgoing contribution to the summed quadratic identity is exactly zero. -/
theorem visitQuadratic_outgoing_integral_zero {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ):
    (∫ p, visitQuadratic c (p.velocity 0)
      ∂enlargedVisitOutgoing A c J s T P n) = 0 := by
  rw [integral_congr_ae (visitQuadratic_ae_zero_outgoing A c J s T P n)]
  exact integral_zero _ _

/-- First derivative of the source quadratic. -/
theorem visitQuadratic_deriv (c : Clock) :
    deriv (visitQuadratic c) = fun v => -2 * (v - c.vbar) := by
  funext v
  have hd := ((hasDerivAt_id v).sub_const (c.vbar - 3 * c.r / 4)).mul
    ((hasDerivAt_const v (c.vbar + 3 * c.r / 4)).sub (hasDerivAt_id v))
  change HasDerivAt (visitQuadratic c) _ v at hd
  rw [hd.deriv]
  simp
  ring

/-- The second derivative is the constant minus two. -/
theorem visitQuadratic_second (c : Clock) (v : ℝ) :
    deriv (deriv (visitQuadratic c)) v = -2 := by
  rw [visitQuadratic_deriv]
  simp

end KineticAleksandrovChallenge
