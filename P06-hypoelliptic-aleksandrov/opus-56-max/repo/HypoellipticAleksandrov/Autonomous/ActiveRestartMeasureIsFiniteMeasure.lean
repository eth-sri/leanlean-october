module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import HypoellipticAleksandrov.Autonomous.IntervalExtensionCovariance
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import HypoellipticAleksandrov.Maximum.AffineMemEuclideanClosedBallIffOfPos
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.Prod
public import HypoellipticAleksandrov.Green.AeEnormLeOfSetIntegralEnormLe
public import HypoellipticAleksandrov.Autonomous.ReconstructionGreenPotentialError
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Classical Topology MatrixOrder NNReal

namespace KineticAleksandrovChallenge

/-- A chosen positive density has no greater norm than any nonnegative representative. -/
theorem positionPositiveNorm_of_density_le {X : Type*} [MeasurableSpace X]
    (m : Measure X) [SigmaFinite m] (F : X → ℝ≥0∞) (hF : Measurable F)
    (S E : Set X) (hS : MeasurableSet S) (G : X → ℝ)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hd : m.withDensity F = (m.restrict S).withDensity (fun x => ENNReal.ofReal (G x)))
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (hp : MemLp G (ENNReal.ofReal q) (m.restrict E))
    (hn : (eLpNorm G (ENNReal.ofReal q) (m.restrict E)).toReal ≤ K) :
    positionPositiveNorm (m.restrict E) q F ≤ ENNReal.ofReal K := by
  have heq : m.withDensity F =
      m.withDensity (S.indicator (fun x => ENNReal.ofReal (G x))) := by
    rwa [withDensity_indicator hS]
  have he := (withDensity_eq_iff_of_sigmaFinite hF.aemeasurable
    (hG.ennreal_ofReal.indicator hS).aemeasurable).mp heq
  have hle : ∀ᵐ x ∂m.restrict E, F x ≤ ENNReal.ofReal (G x) := by
    filter_upwards [ae_restrict_of_ae he] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp_all
    simp_all
  have hnorm : positionPositiveNorm (m.restrict E) q F ≤
      eLpNorm G (ENNReal.ofReal q) (m.restrict E) := by
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top
      hp.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      eLpNorm'_eq_lintegral_enorm]
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
    apply lintegral_mono_ae
    filter_upwards [hle] with x hx
    have he : ‖G x‖ₑ = ENNReal.ofReal (G x) := by
      simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hG0 x)]
    rw [he]
    gcongr
  exact hnorm.trans ((ENNReal.le_ofReal_iff_toReal_le hp.ne hK).2 hn)

/-- Exponential all-time density tails for every active starting velocity. -/
def RestartTailStatement : Prop :=
  ∀
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (q : ℝ),
    (1 < q ∧ q < 3 / 2) →
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active),
      ∃ G : Point → ℝ,
        enlargedIsDensityOn
          (stripGreen A c.activeInterval ⊤ (densityClockPole c e he))
          (densityClockStrip c e) G ∧
        ∀ t : ℝ, 0 ≤ t →
          MemLp G (ENNReal.ofReal q)
            (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) ∧
          (eLpNorm G (ENNReal.ofReal q)
            (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active})).toReal ≤
            C * Real.exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4)

/-- Remaining mass of the actual killed evolution between two ordered absolute times. -/
def stripSurvivingMass (H : Interval) (E : StripEvolution H) (s t : ℝ) (hst : s ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) : ℝ :=
  E.1 s t hst 1 z

/-- The literal remaining killed mass from an interior active pole at nonnegative elapsed time. -/
def activeSurvivingMass {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t): ℝ :=
  stripSurvivingMass c.activeInterval (stripEvolution A c.activeInterval)
    e.time (e.time + t) (le_add_of_nonneg_right ht)
    (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)

/-- Put a native terminal state on its physical absolute-time slice. -/
def activeRestartPoint (H : Interval) (s : ℝ)
    (w : EvolutionState (intervalDomain H) (fun _ => 0) s) : Point :=
  ⟨s, w.1.2, w.1.1⟩

/-- The surviving terminal measure, restored to the source's physical spacetime coordinates. -/
def activeRestartMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t): Measure Point :=
  ((stripEvolution A c.activeInterval).2.fiberKernel
    (intervalDomain_measurable c.activeInterval) e.time (e.time + t)
    (le_add_of_nonneg_right ht)
    (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)).map
      (activeRestartPoint c.activeInterval (e.time + t))

/-- Twice the uniform quadratic occupation time of the clock's active interval. -/
def activeHalfMassTime (lam : ℝ) (c : Clock) : ℝ := 9 * c.r ^ 2 / (16 * lam)

/-- Every active pole has the same uniform upper bound on quadratic occupation. -/
theorem active_quadratic_occupation_le {lam : ℝ} (hlam : 0 < lam) (c : Clock)
    (v : ℝ) :
    (v - c.activeInterval.lo) * (c.activeInterval.hi - v) / (2 * lam) ≤
      activeHalfMassTime lam c / 2 := by
  apply (div_le_iff₀ (by positivity)).mpr
  have he : activeHalfMassTime lam c / 2 * (2 * lam) = 9 * c.r ^ 2 / 16 := by
    unfold activeHalfMassTime
    field_simp
  rw [he]
  change (v - (c.vbar - 3 * c.r / 4)) * (c.vbar + 3 * c.r / 4 - v) ≤ _
  nlinarith only [sq_nonneg (v - c.vbar)]

/-- The all-time active Green kernel is uniformly finite by the quadratic occupation bound. -/
theorem mixtureActiveGreenKernel_isFiniteKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock):
    IsFiniteKernel (enlargedActiveGreenKernel A c) := by
  classical
  refine ⟨ENNReal.ofReal (activeHalfMassTime lam c / 2), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  change (if he : e.velocity 0 ∈ c.active then
    stripGreen A c.activeInterval ⊤ (densityClockPole c e he)
      else 0) univ ≤ _
  split
  · rename_i he
    exact (stripGreen_quadratic_mass A c.activeInterval ⊤
      (densityClockPole c e he)).trans
        (ENNReal.ofReal_le_ofReal (active_quadratic_occupation_le A.hlam c (e.velocity 0)))
  · exact zero_le

/-- A finite starting measure gives a finite all-time Green mixture. -/
theorem enlargedActiveGreen_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) [IsFiniteMeasure nu]:
    IsFiniteMeasure (enlargedActiveGreen A c nu) := by
  unfold enlargedActiveGreen
  have := mixtureActiveGreenKernel_isFiniteKernel A c
  infer_instance

/-- A measurable coordinate map commutes with multiplication by a pulled-back density. -/
theorem mixture_map_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (f : X → Y) (hf : Measurable f) (w : Y → ℝ≥0∞)
    (hw : Measurable w) :
    (m.withDensity (w ∘ f)).map f = (m.map f).withDensity w := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hf]
  change (∫⁻ x, (g ∘ f) x ∂m.withDensity (w ∘ f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul m (hw.comp hf) (hg.comp hf),
    lintegral_withDensity_eq_lintegral_mul (m.map f) hw hg,
    lintegral_map (hw.mul hg) hf]
  rfl

/-- Bounded conjugate tests on kinetic points yield their actual-volume density estimate. -/
theorem mixture_point_density_of_tests (mu : Measure (KineticPoint 1))
    [IsFiniteMeasure mu] (q C : ℝ) (hq : 1 < q) (hC : 0 ≤ C)
    (htest : ∀ f : BoundedBorel (KineticPoint 1),
      MemLp f (ENNReal.ofReal (q / (q - 1))) volume → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂mu) ≤ C *
        (eLpNorm f (ENNReal.ofReal (q / (q - 1))) volume).toReal) :
    ∃ g , Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      mu = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g (ENNReal.ofReal q) volume ∧
      (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤ C := by
  let F := KineticPoint.equivProd 1
  have hm := KineticPoint.measurable_equivProd 1
  have hp : MeasurePreserving F volume volume :=
    KineticPoint.measurePreserving_equivProd 1
  have he : MeasurableEmbedding F := (KineticPoint.homeomorphProd 1).measurableEmbedding
  have : (volume : Measure (Vec 1 × Vec 1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : (volume : Measure (ℝ × (Vec 1 × Vec 1))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have ht : ∀ f : BoundedBorel (ℝ × (Vec 1 × Vec 1)),
      MemLp f (ENNReal.ofReal (q / (q - 1))) volume → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂mu.map F) ≤ C *
        (eLpNorm f (ENNReal.ofReal (q / (q - 1))) volume).toReal := by
    intro f hfp hfn
    have hh := htest (f.pullback F hm) (hfp.comp_measurePreserving hp)
      (fun x => hfn (F x))
    change (∫ x, f (F x) ∂mu) ≤ C *
      (eLpNorm ((↑f) ∘ F) (ENNReal.ofReal (q / (q - 1))) volume).toReal at hh
    rw [he.integral_map f]
    simpa [eLpNorm_comp_measurePreserving hfp.aestronglyMeasurable hp] using hh
  -- Bounded conjugate tests give a sharp measurable nonnegative density with its Lq norm.
  obtain ⟨g, hgm, hgn, hgd, hgp, hgb⟩ : ∃ g : (ℝ × Vec 1 × Vec 1) → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
          (mu.map F) = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
          MemLp g (ENNReal.ofReal q) volume ∧ (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤ C := by
      have hs : ∀ f , ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
          tsupport f ⊆ univ → (∀ x, 0 ≤ f x) →
          (∫ x, f x ∂(mu.map F)) ≤ C *
            (eLpNorm f (ENNReal.ofReal (q / (q - 1))) (volume.restrict univ)).toReal := by
        intro f hf hfc _ hfn
        obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
        let F : BoundedBorel (ℝ × Vec 1 × Vec 1) := ⟨f, hf.continuous.measurable, max M 0,
          le_max_right _ _, fun x => by
            simp_all⟩
        simpa using
          ht F (hf.continuous.memLp_of_hasCompactSupport hfc) hfn
      obtain ⟨g, hgm, hgn, hgi, hgp, hgb, _, hpair⟩ :=
        exists_density_of_smooth_tests volume (mu.map F) isOpen_univ (by simp) hq hC hs
      simp at hgi hgp hgb hpair
      -- Pairing against every real test identifies an integrable nonnegative density exactly.
      exact ⟨g, hgm, hgn, (by
          ext B hB
          have he : (∫ x in B, g x ∂volume) = ((mu.map F) B).toReal := by
            have hh := hpair (B.indicator (fun _ => 1))
            have hi : (fun x => B.indicator (fun _ => 1) x * g x) = B.indicator g := by
              funext x
              by_cases hx : x ∈ B
              · simp_all
              simp_all
            rw [hi] at hh
            simpa [integral_indicator hB,
              Measure.real, univ_inter] using hh
          calc
            (mu.map F) B = ENNReal.ofReal ((mu.map F) B).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top (mu.map F) B)).symm
            _ = _ := congrArg ENNReal.ofReal he.symm
            _ = _ :=
              ofReal_integral_eq_lintegral_ofReal hgi.restrict
                (Filter.Eventually.of_forall hgn)
            _ = _ := (withDensity_apply (fun x => ENNReal.ofReal (g x)) hB).symm), hgp, hgb⟩
  refine ⟨g ∘ F, hgm.comp hm, fun x => hgn (F x), ?_,
    hgp.comp_measurePreserving hp, ?_⟩
  · apply he.map_injective
    change mu.map F = (volume.withDensity ((fun x => ENNReal.ofReal (g x)) ∘ F)).map F
    rw [mixture_map_withDensity volume F hm _ hgm.ennreal_ofReal, hp.map_eq]
    exact hgd
  · simpa [eLpNorm_comp_measurePreserving hgp.aestronglyMeasurable hp] using hgb

/-- Integrating the actual one-pole Green family preserves its uniform Lq estimate. -/
theorem enlargedActiveGreen_density
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (nu : Measure Point) [IsFiniteMeasure nu],
      ∃ g : Point → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
        enlargedActiveGreen A c nu =
          volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
        MemLp g (ENNReal.ofReal q) volume ∧
        (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤
          C * c.r ^ (6 / q - 4) * (nu Set.univ).toReal := by
  have hpq : q.HolderConjugate (q / (q - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  -- The one-pole density estimate bounds every positive bounded conjugate test uniformly.
  obtain ⟨C, hC, ht⟩ : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c
          nu [IsFiniteMeasure nu] (f : BoundedBorel Point),
          MemLp f (ENNReal.ofReal (q / (q - 1))) volume → (∀ z, 0 ≤ f z) →
          (∫ z, f z ∂enlargedActiveGreen A c nu) ≤
            C * c.r ^ (6 / q - 4) * (eLpNorm f (ENNReal.ofReal (q / (q - 1))) volume).toReal *
              (nu univ).toReal := by
      obtain ⟨C, hC, hc⟩ := one_sign_pole_density hlam hLam q hpq.lt hq2
      refine ⟨C, hC, ?_⟩
      intro A c nu _ f hfp hfn
      classical
      let K := enlargedActiveGreenKernel A c
      let L := C * c.r ^ (6 / q - 4) * (eLpNorm f (ENNReal.ofReal (q / (q - 1))) volume).toReal
      have hL : 0 ≤ L := mul_nonneg
        (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)) ENNReal.toReal_nonneg
      have := mixtureActiveGreenKernel_isFiniteKernel A c
      have hpoint : ∀ e, (∫ z, f z ∂K e) ≤ L := by
        intro e
        by_cases he : e.velocity 0 ∈ c.active
        · obtain ⟨g, hgm, hgn, hgd, hgb, _⟩ := hc A c e he
          change (∫ z, f z ∂(if hv : e.velocity 0 ∈ c.active then
            stripGreen A c.activeInterval ⊤ (densityClockPole c e hv)
              else 0)) ≤ L
          rw [dite_eq_left he]
          exact abp_potential_holder volume _ g f hpq hgm hgn
            (Filter.Eventually.of_forall hfn) hgd (hgb.trans_lt ENNReal.ofReal_lt_top) hfp ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hgb).trans_eq
              (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))))
        · change (∫ z, f z ∂(if hv : e.velocity 0 ∈ c.active then
            stripGreen A c.activeInterval ⊤ (densityClockPole c e hv)
              else 0)) ≤ L
          rw [dite_eq_right he, integral_zero_measure]
          exact hL
      have hfi : Integrable f (K ∘ₘ nu) := boundedBorel_integrable f _
      have hi : Integrable (fun e => ∫ z, f z ∂K e) nu := by
        rw [Measure.comp_eq_comp_const_apply] at hfi
        simpa using hfi.integral_comp
      change (∫ z, f z ∂K ∘ₘ nu) ≤ L * (nu univ).toReal
      rw [nested_integral_bind nu K K.measurable f hfi]
      simpa [Measure.real, mul_comm] using integral_mono hi (integrable_const L) hpoint
  refine ⟨C, hC, ?_⟩
  intro A c nu _
  let mu := enlargedActiveGreen A c nu
  have : IsFiniteMeasure mu := enlargedActiveGreen_isFiniteMeasure A c nu
  apply mixture_point_density_of_tests mu q
    (C * c.r ^ (6 / q - 4) * (nu Set.univ).toReal) hq
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))
      ENNReal.toReal_nonneg)
  intro f hfp hfn
  simpa only [mul_assoc, mul_comm, mul_left_comm] using ht A c nu f hfp hfn

/-- Remaining mass is the real mass of the native killed terminal kernel. -/
theorem stripSurvivingMass_eq_kernel_mass {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (s t : ℝ) (hst : s ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s t hst z =
      (E.2.fiberKernel (intervalDomain_measurable H) s t hst z univ).toReal := by
  rw [stripSurvivingMass, hE.2.1 s t hst z 1]
  simp [BoundedBorel.one_apply, integral_const, smul_eq_mul, mul_one,
    measureReal_def]

/-- Restoring physical coordinates on a fixed time slice is measurable. -/
theorem measurable_activeRestartPoint (H : Interval) (s : ℝ) :
    Measurable (activeRestartPoint H s) := (KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk
      ((measurable_snd.comp measurable_subtype_coe).prodMk
        (measurable_fst.comp measurable_subtype_coe)))

/-- The mass of the remaining terminal measure is exactly the surviving killed mass. -/
theorem activeRestartMeasure_mass {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t):
    activeRestartMeasure A c e he t ht univ =
      ENNReal.ofReal (activeSurvivingMass A c e he t ht) := by
  let E := stripEvolution A c.activeInterval
  let z := stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩
  change (Measure.map (activeRestartPoint c.activeInterval (e.time + t))
    (E.2.fiberKernel (intervalDomain_measurable c.activeInterval)
      e.time (e.time + t) (le_add_of_nonneg_right ht) z)) univ =
    ENNReal.ofReal (stripSurvivingMass c.activeInterval E
      e.time (e.time + t) (le_add_of_nonneg_right ht) z)
  rw [Measure.map_apply (measurable_activeRestartPoint _ _) MeasurableSet.univ,
    preimage_univ, stripSurvivingMass_eq_kernel_mass A c.activeInterval E
    (stripEvolution_spec A c.activeInterval)
    e.time (e.time + t) (le_add_of_nonneg_right ht) z]
  exact (ENNReal.ofReal_toReal
    ((E.2.fiberKernel_mass_le_one (intervalDomain_measurable c.activeInterval)
      e.time (e.time + t) (le_add_of_nonneg_right ht) z).trans_lt
        ENNReal.one_lt_top).ne).symm

/-- Positive ellipticity and radius give a strictly positive half-mass time. -/
theorem activeHalfMassTime_pos {lam : ℝ} (hlam : 0 < lam) (c : Clock) :
    0 < activeHalfMassTime lam c := by
  unfold activeHalfMassTime
  have hr := c.positive
  positivity

/-- Sub-Markov positivity bounds every killed survival mass between zero and one. -/
theorem stripSurvivingMass_bounds {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (s t : ℝ) (hst : s ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    0 ≤ stripSurvivingMass H E s t hst z ∧ stripSurvivingMass H E s t hst z ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [stripSurvivingMass_eq_kernel_mass A H E hE]
    exact ENNReal.toReal_nonneg
  · exact realizes_contraction (intervalDomain_measurable H)
      (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t hst z

/-- Composition and contraction make remaining mass nonincreasing in the terminal time. -/
theorem stripSurvivingMass_antitone {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (s t u : ℝ) (hst : s ≤ t) (htu : t ≤ u)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s u (hst.trans htu) z ≤
      stripSurvivingMass H E s t hst z := by
  change E.1 s u (hst.trans htu) 1 z ≤ E.1 s t hst 1 z
  rw [realizes_composition (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t u hst htu]
  -- Killed evolution preserves pointwise order of bounded Borel terminal data.
  have stripEvolution_apply_mono : E.1 s t hst (E.1 t u htu 1) ≤ E.1 s t hst 1 := by
    intro z
    have : IsFiniteMeasure (E.2.fiberKernel (intervalDomain_measurable H) s t hst z) :=
      ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H) s t hst z).trans_lt
        ENNReal.one_lt_top⟩
    rw [hE.2.1 s t hst z (E.1 t u htu 1), hE.2.1 s t hst z 1]
    exact integral_mono (boundedBorel_integrable (E.1 t u htu 1) _) (boundedBorel_integrable 1 _) (realizes_contraction (intervalDomain_measurable H)
        (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE t u htu)
  exact (stripEvolution_apply_mono) z

/-- The actual killed kernel has lost at least half its mass at this common elapsed time. -/
theorem active_survival_half_mass {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (s : ℝ) (z : EvolutionState (intervalDomain c.activeInterval) (fun _ => 0) s):
    let D := activeHalfMassTime lam c
    stripSurvivingMass c.activeInterval (stripEvolution A c.activeInterval)
      s (s + D) (le_add_of_nonneg_right (activeHalfMassTime_pos A.hlam c).le) z ≤ 1 / 2 := by
  let D := activeHalfMassTime lam c
  have hD := activeHalfMassTime_pos A.hlam c
  let E := stripEvolution A c.activeInterval
  have hE := stripEvolution_spec A c.activeInterval
  let p : Point := ⟨s, z.1.2, z.1.1⟩
  have hv : p.velocity 0 ∈ c.activeInterval.carrier := by
    have hh := z.2.1
    apply mem_translateSet_iff_sub_mem.mp at hh
    aesop
  let e : StripPole c.activeInterval ((s + D : ℝ) : WithTop ℝ) :=
    ⟨p, WithTop.coe_lt_coe.mpr (lt_add_of_pos_right s hD), hv⟩
  have hz : stripPoleState c.activeInterval (s + D) e = z := Subtype.ext rfl
  -- Green occupation over a finite interval dominates its length times the final mass.
  have stripSurvivingMass_mul_time_le_green : ENNReal.ofReal ((s + D) - e.1.time) *
        ENNReal.ofReal (stripSurvivingMass c.activeInterval E e.1.time (s + D)
          (WithTop.coe_lt_coe.mp e.2.1).le (stripPoleState c.activeInterval (s + D) e)) ≤
        stripGreenOfKernel c.activeInterval E.2 (s + D) e univ := by
    let dt := (s + D) - e.1.time
    have hdt := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
    let z := stripPoleState c.activeInterval (s + D) e
    let m := stripSurvivingMass c.activeInterval E e.1.time (s + D) (WithTop.coe_lt_coe.mp e.2.1).le z
    have hact := stripGreenOfKernel_spec c.activeInterval E.2 (s + D) e (fun _ => 1) measurable_const
    simp at hact
    rw [hact]
    have hc : ENNReal.ofReal dt * ENNReal.ofReal m =
        ∫⁻ _tau , ENNReal.ofReal m
          ∂elapsedVolume (ENNReal.ofReal dt) := by
      rw [lintegral_const, elapsedVolume_univ dt hdt, mul_comm]
    rw [hc]
    apply lintegral_mono
    intro tau
    have htau := (ENNReal.ofReal_lt_ofReal_iff hdt).mp tau.2.2
    have hst : e.1.time ≤ e.1.time + tau.1 := le_add_of_nonneg_right tau.2.1.le
    have hun := congrArg (fun mu => mu univ) (E.2.map_fiberKernel_eq_master (intervalDomain_measurable c.activeInterval)
      e.1.time (e.1.time + tau.1) hst z)
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hun
    apply (ENNReal.ofReal_le_ofReal (stripSurvivingMass_antitone A c.activeInterval E hE e.1.time
      (e.1.time + tau.1) (s + D) hst (by linarith) z)).trans
    rw [stripSurvivingMass_eq_kernel_mass A c.activeInterval E hE e.1.time
      (e.1.time + tau.1) hst z, ENNReal.ofReal_toReal
      ((E.2.fiberKernel_mass_le_one (intervalDomain_measurable c.activeInterval)
        e.1.time (e.1.time + tau.1) hst z).trans_lt ENNReal.one_lt_top).ne]
    exact hun.le
  have hb := (stripSurvivingMass_mul_time_le_green).trans ((stripGreen_finite_quadratic_mass A c.activeInterval
    (s + D) e).trans
    (ENNReal.ofReal_le_ofReal (active_quadratic_occupation_le A.hlam c (p.velocity 0))))
  change ENNReal.ofReal ((s + D) - s) *
      ENNReal.ofReal (stripSurvivingMass c.activeInterval E s (s + D) _
        (stripPoleState c.activeInterval (s + D) e)) ≤ ENNReal.ofReal (D / 2) at hb
  rw [hz, add_sub_cancel_left] at hb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal (stripSurvivingMass_bounds A c.activeInterval E hE s (s + D)
    (le_add_of_nonneg_right hD.le) z).1, ENNReal.toReal_ofReal (by positivity)] at hr
  nlinarith only [hr, hD]

/-- A uniform later survival bound multiplies the surviving mass at the restart time. -/
theorem stripSurvivingMass_le_mul_of_later_bound {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (s t u k : ℝ) (hst : s ≤ t) (htu : t ≤ u)
    (hk : ∀ w, E.1 t u htu 1 w ≤ k)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s u (hst.trans htu) z ≤
      k * stripSurvivingMass H E s t hst z := by
  have : IsFiniteMeasure (E.2.fiberKernel (intervalDomain_measurable H) s t hst z) :=
    ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H) s t hst z).trans_lt
      ENNReal.one_lt_top⟩
  change E.1 s u (hst.trans htu) 1 z ≤ k * E.1 s t hst 1 z
  rw [realizes_composition (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t u hst htu]
  change E.1 s t hst (E.1 t u htu 1) z ≤ k * E.1 s t hst 1 z
  rw [hE.2.1 s t hst z (E.1 t u htu 1), hE.2.1 s t hst z 1]
  simpa [one_mul, mul_comm] using integral_mono (boundedBorel_integrable (E.1 t u htu 1) _)
    (integrable_const k) hk

/-- A geometric bound at half-mass times gives the source exponential estimate at every time. -/
theorem stripSurvivingMass_exp_of_half_mass {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (D : ℝ) (hD : 0 < D)
    (hhalf : ∀ s z, stripSurvivingMass H E s (s + D)
      (le_add_of_nonneg_right hD.le) z ≤ 1 / 2)
    (s t : ℝ) (ht : 0 ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s (s + t) (le_add_of_nonneg_right ht) z ≤
      2 * Real.exp (-Real.log 2 * t / D) := by
  let n := Nat.floor (t / D)
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have he : (1 / 2) ^ n = Real.exp (-Real.log 2 * n) := by
    rw [mul_comm (-Real.log 2) n, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (by norm_num)]
    simp
  have hx : -Real.log 2 * n ≤ Real.log 2 + (-Real.log 2 * t / D) := by
    have hh := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (t / D)).le hlog.le
    grind
  -- A uniform half-mass estimate iterates through actual killed-kernel composition.
  calc
    _ ≤ (1 / 2) ^ n := (stripSurvivingMass_antitone A H E hE s (s + n * D) (s + t)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)) (add_le_add_right ((le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg ht hD.le))) s) z).trans (by
        induction n with
        | zero =>
          simpa using
            (stripSurvivingMass_bounds A H E hE s s le_rfl z).2
        | succ n ih =>
          have htu : s + n * D ≤ s + (n + 1 : ℕ) * D := by
            grind
          have ht : s + (n + 1 : ℕ) * D = (s + n * D) + D := by
            grind
          have hh : ∀ w, E.1 (s + n * D) (s + (n + 1 : ℕ) * D) htu 1 w ≤ 1 / 2 := by
            intro w
            rw [congrArg (fun u =>
                E.1 (s + n * D) u.1 u.2 1 w)
                (show (⟨s + (n + 1 : ℕ) * D, htu⟩ : {u : ℝ // s + n * D ≤ u}) =
                  ⟨(s + n * D) + D, le_add_of_nonneg_right hD.le⟩ from Subtype.ext ht)]
            exact hhalf (s + n * D) w
          have hm := stripSurvivingMass_le_mul_of_later_bound A H E hE s
            (s + n * D) (s + (n + 1 : ℕ) * D) (1 / 2) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)) htu hh z
          exact hm.trans (by simpa only [pow_succ, mul_comm] using
            mul_le_mul_of_nonneg_left ih (by norm_num)))
    _ = _ := he
    _ ≤ _ := Real.exp_le_exp.mpr hx
    _ = 2 * Real.exp (-Real.log 2 * t / D) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]

/-- Remaining terminal mass obeys the source uniform exponential decay. -/
theorem activeRestartMeasure_mass_exp
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C c₀ , 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam) c
      e he t ht,
      activeRestartMeasure A c e he t ht univ ≤
        ENNReal.ofReal (C * Real.exp (-c₀ * t / c.r ^ 2)) := by
  -- Uniform exponential decay of surviving killed mass, with constants depending only on
  -- ellipticity and with every pole in the whole active interval allowed.
  obtain ⟨C, c₀, hC, hc₀, hb⟩ : ∃ C c₀ , 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam) c
        e he t ht,
        activeSurvivingMass A c e he t ht ≤
          C * Real.exp (-c₀ * t / c.r ^ 2) := by
    refine ⟨2, 16 * lam * Real.log 2 / 9, by norm_num, by positivity, ?_⟩
    intro A c e he t ht
    let E := stripEvolution A c.activeInterval
    have hE := stripEvolution_spec A c.activeInterval
    have hb := stripSurvivingMass_exp_of_half_mass A c.activeInterval E hE
      (activeHalfMassTime lam c) (activeHalfMassTime_pos hlam c)
      (active_survival_half_mass A c) e.time t ht
      (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)
    have heq : -Real.log 2 * t / activeHalfMassTime lam c =
        -(16 * lam * Real.log 2 / 9) * t / c.r ^ 2 := by
      unfold activeHalfMassTime
      field_simp
    rwa [heq] at hb
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c e he t ht
  rw [activeRestartMeasure_mass]
  exact ENNReal.ofReal_le_ofReal (hb A c e he t ht)

/-- Restore a native state as a valid infinite-horizon pole. -/
def tailRestartPole (H : Interval) (r : ℝ)
    (a : EvolutionState (intervalDomain H) (fun _ => 0) r) : StripPole H ⊤ :=
  ⟨activeRestartPoint H r a, WithTop.coe_lt_top _, by
    have ha := mem_translateSet_iff_sub_mem.mp a.2.1
    aesop⟩

/-- Shift a positive elapsed time by a nonnegative restart delay. -/
def tailElapsedShift (t : ℝ) (ht : 0 ≤ t) (tau : ElapsedTime ⊤) : ElapsedTime ⊤ :=
  ⟨t + tau.1, add_pos_of_nonneg_of_pos ht tau.2.1, ENNReal.ofReal_lt_top⟩

/-- The restart translation is Borel. -/
theorem measurable_tailElapsedShift (t : ℝ) (ht : 0 ≤ t) :
    Measurable (tailElapsedShift t ht) :=
  (measurable_const.add measurable_subtype_coe).subtype_mk

/-- The restarted master query is jointly measurable in elapsed time and state. -/
def tailRestartQuery (H : Interval) (r : ℝ)
    (q : ElapsedTime ⊤ × EvolutionState (intervalDomain H) (fun _ => 0) r) :
    EvolutionQuery (intervalDomain H) (fun _ => 0) :=
  ⟨(r, r + q.1.1, q.2.1), le_add_of_nonneg_right q.1.2.1.le, q.2.2⟩

/-- Native terminal states recover their unchanged coordinates as physical poles. -/
theorem tailRestartPole_state (H : Interval) (r : ℝ)
    (a : EvolutionState (intervalDomain H) (fun _ => 0) r) :
    stripPoleState H ⊤ (tailRestartPole H r a) = a := by
  rfl

/-- The canonical autonomous strip Green measure has the exact constant-one time bound. -/
theorem stripGreen_timeMarginal {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T) (J : Set ℝ) (hJ : MeasurableSet J):
    stripGreen A H T e {p | p.time ∈ J} ≤ volume J :=
  stripGreenOfKernel_timeMarginal H _ T e J hJ

/-- Including the restart-time endpoint does not change the Green restart identity. -/
theorem active_tail_restart_identity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t):
    (stripGreen A c.activeInterval ⊤ (densityClockPole c e he)).restrict
      {p | e.time + t ≤ p.time} =
        enlargedActiveGreen A c
          (activeRestartMeasure A c e he t ht) := by
  -- The strict one-pole tail is exactly the enlarged Green mixture of surviving terminal mass.
  have active_tail_restart_identity_strict : (stripGreen A c.activeInterval ⊤ (densityClockPole c e he)).restrict
        {p | e.time + t < p.time} =
          enlargedActiveGreen A c
            (activeRestartMeasure A c e he t ht) := by
    classical
    let H := c.activeInterval
    let E := stripEvolution A H
    let ep := densityClockPole c e he
    let nu := E.2.fiberKernel (intervalDomain_measurable H) e.time (e.time + t)
      (le_add_of_nonneg_right ht) (stripPoleState H ⊤ ep)
    let K := enlargedActiveGreenKernel A c
    change (stripGreenOfKernel H E.2 ⊤ ep).restrict {p | e.time + t < p.time} =
      (nu.map (activeRestartPoint H (e.time + t))).bind K
    rw [nested_bind_map nu _ (measurable_activeRestartPoint H (e.time + t)) K K.measurable]
    -- Every strict Green tail equals the actual native terminal mixture of restarted Greens.
    have tailRestart_green_identity : (stripGreenOfKernel H E.2 ⊤ ep).restrict {p | ep.1.time + t < p.time} =
          (E.2.fiberKernel (intervalDomain_measurable H) ep.1.time (ep.1.time + t)
            (le_add_of_nonneg_right ht) (stripPoleState H ⊤ ep)).bind
              (fun a => stripGreenOfKernel H E.2 ⊤ (tailRestartPole H (ep.1.time + t) a)) := by
      let r := ep.1.time + t
      let z := stripPoleState H ⊤ ep
      let nu := E.2.fiberKernel (intervalDomain_measurable H) ep.1.time r
        (le_add_of_nonneg_right ht) z
      have : IsFiniteMeasure nu :=
        ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H)
          ep.1.time r (le_add_of_nonneg_right ht) z).trans_lt ENNReal.one_lt_top⟩
      apply Measure.ext_of_lintegral
      intro F hF
      have hL : MeasurableSet {p : Point | ep.1.time + t < p.time} :=
        continuous_time.measurable measurableSet_Ioi
      rw [← lintegral_indicator hL,
        stripGreenOfKernel_spec H E.2 ⊤ ep _ (hF.indicator hL)]
      have heq : (fun tau => ∫⁻ w,
          {p | ep.1.time + t < p.time}.indicator F
            (elapsedPhysicalPoint ep.1.time (tau, w))
            ∂E.2.master (elapsedQuery ep.1.time z tau)) =
          {tau : ElapsedTime ⊤ | t < tau.1}.indicator
            (fun tau => ∫⁻ w, F (elapsedPhysicalPoint ep.1.time (tau, w))
              ∂E.2.master (elapsedQuery ep.1.time z tau)) := by
        funext tau
        by_cases hh : t < tau.1
        · have hh' : ep.1.time + t < ep.1.time + tau.1 := by linarith
          simp [Set.indicator, Set.mem_ofPred_eq, elapsedPhysicalPoint, hh, ite_true]
        · have hh' : ¬ep.1.time + t < ep.1.time + tau.1 := by simp_all
          simp [Set.indicator, Set.mem_ofPred_eq, elapsedPhysicalPoint,
            hh, hh', ite_false, lintegral_zero]
      change (∫⁻ tau, (fun tau => ∫⁻ w,
        {p | ep.1.time + t < p.time}.indicator F
          (elapsedPhysicalPoint ep.1.time (tau, w))
          ∂E.2.master (elapsedQuery ep.1.time z tau)) tau ∂elapsedVolume ⊤) = _
      -- The physical Green integrand is Borel in positive elapsed time.
      -- Translation gives precisely the strict later-time restriction of elapsed Lebesgue measure.
      have tailElapsedShift_map : (elapsedVolume ⊤).map (tailElapsedShift t ht) =
            (elapsedVolume ⊤).restrict {tau | t < tau.1} := by
        ext B hB
        have hm : MeasurableSet {tau : ElapsedTime ⊤ | t < tau.1} :=
          measurable_subtype_coe measurableSet_Ioi
        rw [Measure.map_apply (measurable_tailElapsedShift t ht) hB,
          elapsedVolume_apply _ _,
          Measure.restrict_apply hB, elapsedVolume_apply _ _]
        have he : Subtype.val '' (B ∩ {tau | t < tau.1}) =
            (fun x => t + x) ''
              (Subtype.val '' ((tailElapsedShift t ht) ⁻¹' B)) := by
          ext x
          constructor
          · rintro ⟨tau, ⟨hBtau, httau⟩, rfl⟩
            let a : ElapsedTime ⊤ := ⟨tau.1 - t, sub_pos.mpr httau, ENNReal.ofReal_lt_top⟩
            have ha : tailElapsedShift t ht a = tau := Subtype.ext (by
              dsimp [a, tailElapsedShift]
              ring)
            have hb : a ∈ (tailElapsedShift t ht) ⁻¹' B := by
              grind
            grind
          · rintro ⟨x, ⟨tau, hBtau, rfl⟩, rfl⟩
            exact ⟨tailElapsedShift t ht tau, ⟨hBtau, by
              change t < t + tau.1; grind⟩, rfl⟩
        simp_all
      rw [heq, lintegral_indicator (show MeasurableSet {tau : ElapsedTime ⊤ | t < tau.1}
          from measurable_subtype_coe measurableSet_Ioi),
        ← tailElapsedShift_map, lintegral_map (by
            let k := elapsedKernel E.2 ep.1.time ⊤
            have : IsFiniteKernel k := by dsimp [k, elapsedKernel]; infer_instance
            exact ((hF.comp ((measurable_elapsedPhysicalPoint ep.1.time ⊤).comp
                (measurable_fst.snd.prodMk measurable_snd))).lintegral_kernel_prod_right' (κ := k)).comp
              (measurable_const.prodMk measurable_id)) (measurable_tailElapsedShift t ht)]
      have hc : (∫⁻ tau , ∫⁻ w,
          F (elapsedPhysicalPoint ep.1.time (tailElapsedShift t ht tau, w))
          ∂E.2.master (elapsedQuery ep.1.time z (tailElapsedShift t ht tau))
          ∂elapsedVolume ⊤) =
          ∫⁻ tau , ∫⁻ a, ∫⁻ w, F ⟨r + tau.1, w.2, w.1⟩
            ∂E.2.master (tailRestartQuery H r (tau, a)) ∂nu ∂elapsedVolume ⊤ := by
        apply lintegral_congr
        intro tau
        have htau : ep.1.time + (t + tau.1) = r + tau.1 := by ring
        -- Killed-kernel composition restarts every measurable nonnegative physical terminal test.
        simpa [elapsedPhysicalPoint, tailElapsedShift, elapsedQuery, htau,
          tailRestartQuery, nu] using (by
              have hG : Measurable (fun w : EvolutionAmbientState 1 => F ⟨(r + tau.1), w.2, w.1⟩) :=
                hF.comp ((KineticPoint.measurable_equivProd_symm 1).comp
                  (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
              change (∫⁻ w, F ⟨(r + tau.1), w.2, w.1⟩ ∂E.2.master
                (evolutionQueryOfState (intervalDomain H) (fun _ => 0) ep.1.time (r + tau.1) ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right tau.2.1.le)) z)) = _
              rw [← E.2.map_fiberKernel_eq_master (intervalDomain_measurable H)
                ep.1.time (r + tau.1) ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right tau.2.1.le)) z, lintegral_map hG measurable_subtype_coe,
                (stripEvolution_spec A H).2.2.2 ep.1.time r (r + tau.1) (le_add_of_nonneg_right ht) (le_add_of_nonneg_right tau.2.1.le)]
              refine (Kernel.lintegral_comp _ _ z
                (g := fun a : EvolutionState (intervalDomain H) (fun _ => 0) (r + tau.1) =>
                  F ⟨(r + tau.1), a.1.2, a.1.1⟩)
                (hG.comp measurable_subtype_coe)).trans ?_
              apply lintegral_congr
              intro a
              change _ = (∫⁻ w, F ⟨(r + tau.1), w.2, w.1⟩ ∂E.2.master
                (evolutionQueryOfState (intervalDomain H) (fun _ => 0) r (r + tau.1) (le_add_of_nonneg_right tau.2.1.le) a))
              rw [← E.2.map_fiberKernel_eq_master (intervalDomain_measurable H) r (r + tau.1) (le_add_of_nonneg_right tau.2.1.le) a, lintegral_map hG measurable_subtype_coe])
      -- Fubini for the actual restarted master action requires no selected density family.
      have tailRestart_action_swap : (∫⁻ tau, ∫⁻ a, ∫⁻ w, F ⟨r + tau.1, w.2, w.1⟩
            ∂E.2.master (tailRestartQuery H r (tau, a)) ∂nu ∂elapsedVolume ⊤) =
            ∫⁻ a, ∫⁻ p, F p ∂stripGreenOfKernel H E.2 ⊤ (tailRestartPole H r a) ∂nu := by
        -- The jointly varying restart query uses the already fixed Borel master kernel.
        have measurable_tailRestartQuery : Measurable (tailRestartQuery H r) := by
          apply Measurable.subtype_mk
          fun_prop
        let k := E.2.master.comap (tailRestartQuery H r) (measurable_tailRestartQuery)
        have : IsFiniteKernel k := by infer_instance
        have hm : Measurable (fun q :
            (ElapsedTime ⊤ × EvolutionState (intervalDomain H) (fun _ => 0) r) ×
              EvolutionAmbientState 1 => F ⟨r + q.1.1.1, q.2.2, q.2.1⟩) :=
          hF.comp ((KineticPoint.measurable_equivProd_symm 1).comp
            ((measurable_const.add
              (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_snd.snd.prodMk measurable_snd.fst)))
        have hi := hm.lintegral_kernel_prod_right' (κ := k)
        rw [lintegral_lintegral_swap hi.aemeasurable]
        apply lintegral_congr
        intro a
        rw [stripGreenOfKernel_spec H E.2 ⊤ (tailRestartPole H r a) F hF,
          tailRestartPole_state]
        rfl
      rw [hc, tailRestart_action_swap]
      -- The physical restarted pole is Borel in its native state.
      exact (Measure.lintegral_bind ((Measure.measurable_measure.mpr (fun B hB =>
          stripGreenOfKernel_infinite_measurable_apply H E.2 B hB)).comp
            ((measurable_activeRestartPoint H r).subtype_mk)).aemeasurable hF.aemeasurable).symm
    refine (tailRestart_green_identity).trans ?_
    congr 1
    funext a
    change _ = (if hv : (activeRestartPoint H (e.time + t) a).velocity 0 ∈ c.active then
      stripGreen A H ⊤
        (densityClockPole c (activeRestartPoint H (e.time + t) a) hv) else 0)
    split
    · rfl
    · rename_i hn
      exact (hn (tailRestartPole H (e.time + t) a).2.2).elim
  rw [← active_tail_restart_identity_strict]
  apply Measure.restrict_congr_set
  have hn : ∀ᵐ p ∂stripGreen A c.activeInterval ⊤
      (densityClockPole c e he), p.time ≠ e.time + t := by
    rw [ae_iff]
    -- A one-pole Green measure assigns zero mass to each exact physical time slice.
    simpa using
      (by
          simpa using stripGreen_timeMarginal A c.activeInterval ⊤
            (densityClockPole c e he) {(e.time + t)} (measurableSet_singleton (e.time + t)))
  filter_upwards [hn] with p hp
  grind

/-- A restarted density bounds the restriction of the original density, independently of choices. -/
theorem mixture_density_restrict_bound {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (L : Set X)
    (hL : MeasurableSet L) (p : ℝ≥0∞) (hgp : MemLp g p m)
    (he : (m.withDensity (fun x => ENNReal.ofReal (f x))).restrict L =
      m.withDensity (fun x => ENNReal.ofReal (g x))) :
    MemLp f p (m.restrict L) ∧ eLpNorm f p (m.restrict L) ≤ eLpNorm g p m := by
  have hh := congrArg (fun mu => mu.restrict L) he
  rw [Measure.restrict_restrict hL, inter_self,
    restrict_withDensity hL, restrict_withDensity hL] at hh
  -- Equal nonnegative density measures have equal real densities almost everywhere.
  have mixture_density_unique : f =ᵐ[(m.restrict L)] g := by
    filter_upwards [((withDensity_eq_iff_of_sigmaFinite
      hf.ennreal_ofReal.aemeasurable hg.ennreal_ofReal.aemeasurable).mp hh)] with x hx
    simp_all
  have ha := mixture_density_unique
  exact ⟨(eLpNorm_congr_ae ha).trans_lt (hgp.restrict L),
    (eLpNorm_congr_ae ha).le.trans (eLpNorm_restrict_le g p m L)⟩

/-- The actual surviving terminal measure is finite. -/
theorem activeRestartMeasure_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t):
    IsFiniteMeasure (activeRestartMeasure A c e he t ht) := by
  constructor
  rw [activeRestartMeasure_mass A c e he t ht]
  exact ENNReal.ofReal_lt_top

end KineticAleksandrovChallenge
