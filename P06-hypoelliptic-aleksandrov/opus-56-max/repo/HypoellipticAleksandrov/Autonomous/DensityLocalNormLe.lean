module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import HypoellipticAleksandrov.Autonomous.IntervalExtensionCovariance
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import HypoellipticAleksandrov.Interval.ClockMapInverseVolume
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HypoellipticAleksandrov.Holder.IsComparable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Order.Monotone

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Classical ProbabilityTheory MatrixOrder CompactlySupported

namespace KineticAleksandrovChallenge

/-- In the forward direction the source volume formula has factor `r^6`. -/
theorem Clock.map_volume (c : Clock) (e : Point) :
    Measure.map (c.map e) volume = ENNReal.ofReal (c.r ^ 6) •
      volume := by
  have hr := pow_pos c.positive 6
  have hs : ENNReal.ofReal (c.r ^ 6) • Measure.map (c.inverse e) volume =
      volume := by
    rw [c.map_inverse_volume, smul_smul, ← ENNReal.ofReal_mul hr.le,
      mul_inv_cancel₀ (ne_of_gt hr), ENNReal.ofReal_one, one_smul]
  have heq : c.map e ∘ c.inverse e = id := funext (c.map_inverse e)
  calc
    Measure.map (c.map e) volume =
        Measure.map (c.map e) (ENNReal.ofReal (c.r ^ 6) •
          Measure.map (c.inverse e) volume) := congrArg (Measure.map (c.map e)) hs.symm
    _ = ENNReal.ofReal (c.r ^ 6) • volume := by
      rw [Measure.map_smul _ (c.continuous_map e).measurable.aemeasurable,
        Measure.map_map (c.continuous_map e).measurable
          (c.continuous_inverse e).measurable, heq, Measure.map_id]

/-- The exact pole density formula has the source norm bound with exponent `6/q - 4`. -/
theorem polePhysicalDensity_eLpNorm_bound (c : Clock) (e : Point) (F : Point → ℝ) (hF : Measurable F) (hFn : ∀ p, 0 ≤ F p) (q C : ℝ) (hq : 0 < q) (hn : eLpNorm F (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C):
    eLpNorm (polePhysicalDensity c e F) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (2 * C * c.r ^ (6 / q - 4)) := by
  have hnorm : eLpNorm (fun p => (2 / c.r ^ 4) * F (c.map e p)) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (2 / c.r ^ 4) * ENNReal.ofReal (c.r ^ (6 / q)) *
        eLpNorm F (ENNReal.ofReal q) volume := by
    have hs := eLpNorm_const_smul (2 / c.r ^ 4) (F ∘ c.map e) (ENNReal.ofReal q)
      volume
    exact hs.trans (by -- The clock pullback changes a full physical Lebesgue norm by the exact volume factor.
                       have poleDensity_clock_eLpNorm : eLpNorm (F ∘ c.map e) (ENNReal.ofReal q) volume =
                             ENNReal.ofReal (c.r ^ (6 / q)) * eLpNorm F (ENNReal.ofReal q) volume := by
                         refine (eLpNorm_map_measure
                            hF.aestronglyMeasurable (c.continuous_map e).measurable.aemeasurable).symm.trans ((congrArg (fun μ : Measure Point => eLpNorm F (ENNReal.ofReal q) μ) (c.map_volume e)).trans ((eLpNorm_smul_measure_of_ne_zero_of_ne_top
                            (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal (c.r ^ 6))).trans ?_))
                         rw [smul_eq_mul]
                         congr 1
                         rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
                           ENNReal.ofReal_rpow_of_pos (pow_pos c.positive 6)]
                         apply congrArg ENNReal.ofReal
                         rw [← Real.rpow_natCast c.r 6, ← Real.rpow_mul c.positive.le]
                         ring
                       rw [Real.enorm_of_nonneg (by positivity),
      poleDensity_clock_eLpNorm, mul_assoc])
  apply (eLpNorm_mono_ae
    
    (polePhysicalDensity_measurable c e F hF).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => by
      -- Removing the velocity weight costs at most `2/r⁴` pointwise, independently of the clock
      -- centre.
      simpa only [Real.norm_eq_abs] using (by
          have hb : ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹) * poleInverseVelocity c p ≤
              2 / c.r ^ 4 := by
            -- The active strip bounds the inverse velocity uniformly by twice the inverse centre speed.
            have poleInverseVelocity_le : poleInverseVelocity c p ≤ 2 / |c.vbar| := by
              have hc := abs_pos.mpr c.nonzero
              unfold poleInverseVelocity
              split
              next hp =>
                have hb := (c.active_abs_bounds hp).1
                apply (div_le_div_iff₀ (lt_of_lt_of_le (by linarith) hb) hc).mpr
                nlinarith
              positivity
            apply (mul_le_mul_of_nonneg_left (poleInverseVelocity_le) (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
              (inv_nonneg.mpr (pow_nonneg c.positive.le _)))).trans_eq
            field_simp [c.nonzero]
          rw [abs_of_nonneg (polePhysicalDensity_nonneg c e F hFn p),
            abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) (pow_nonneg c.positive.le _)) (hFn _))]
          exact (show polePhysicalDensity c e F p =
            (((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹) * poleInverseVelocity c p) * F (c.map e p)
              from by unfold polePhysicalDensity; ring).le.trans
            (mul_le_mul_of_nonneg_right hb (hFn _)))))).trans (hnorm.le.trans ((mul_le_mul_of_nonneg_left hn zero_le).trans_eq ?_))
  have hk : 0 ≤ 2 / c.r ^ 4 := div_nonneg (by norm_num) (pow_nonneg c.positive.le _)
  rw [← ENNReal.ofReal_mul hk,
    ← ENNReal.ofReal_mul (mul_nonneg hk (Real.rpow_nonneg c.positive.le _))]
  apply congrArg ENNReal.ofReal
  rw [Real.rpow_sub c.positive]
  rw [show c.r ^ (4 : ℝ) = c.r ^ (4 : ℕ) from Real.rpow_natCast c.r 4]
  ring

/-- The actual one-sign infinite physical Green measure has a nonnegative Lebesgue density
with the exact `r^(6/q-4)` norm bound. The constant is uniform in coefficient derivatives,
clock centres, radii and starting points. The analytic classical inputs remain explicit. -/
theorem one_sign_pole_density
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
      (he : e.velocity 0 ∈ c.active), ∃ g : Point → ℝ,
      Measurable g ∧ (∀ p, 0 ≤ g p) ∧
      stripGreen A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩ =
        volume.withDensity (fun p => ENNReal.ofReal (g p)) ∧
      eLpNorm g (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4 : ℝ)) ∧
      (∀ᵐ p ∂stripGreen A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩, e.time < p.time ∧ p.velocity 0 ∈ c.active) := by
  obtain ⟨C, hC, hc⟩ := clockGreen_real_density hlam hLam q hq hq2
  refine ⟨2 * C, by positivity, ?_⟩
  intro A c e he
  obtain ⟨F, hFm, hFn, hFd, hFN⟩ := hc A c e he
  -- The actual physical Green has exactly the density computed from the actual normalized one.
  exact ⟨polePhysicalDensity c e F, polePhysicalDensity_measurable c e F hFm,
    polePhysicalDensity_nonneg c e F hFn,
    (by
        let μ := stripGreen A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩
        have hi : (μ.withDensity (fun p => ENNReal.ofReal |p.velocity 0|)).withDensity
            (fun p => ENNReal.ofReal (poleInverseVelocity c p)) = μ := by
          rw [← withDensity_mul μ clock_velocity_weight_measurable
            (poleInverseVelocity_measurable c).ennreal_ofReal]
          have hh : ((fun p => ENNReal.ofReal |p.velocity 0|) *
              fun p => ENNReal.ofReal (poleInverseVelocity c p)) =ᵐ[μ] 1 := by
            filter_upwards [stripGreen_infinite_ae_future_carrier A c.activeInterval
              ⟨e, WithTop.coe_lt_top _, he⟩] with p hp
            have hc := abs_pos.mpr c.nonzero
            have hpactive : p.velocity 0 ∈ c.active := hp.2
            change ENNReal.ofReal |p.velocity 0| * ENNReal.ofReal (poleInverseVelocity c p) = 1
            rw [poleInverseVelocity, ite_eq_left hpactive, ← ENNReal.ofReal_mul (abs_nonneg _),
              mul_one_div_cancel (lt_of_lt_of_le (by linarith) (c.active_abs_bounds hp.2).1).ne', ENNReal.ofReal_one]
          exact (withDensity_congr_ae hh).trans withDensity_one
        -- A proved real normalized density yields the exact weighted physical density with the clock
        -- Jacobian factor; no density bridge is assumed.
        have clock_weightedGreen_density : (stripGreen A c.activeInterval ⊤
              ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|) =
              volume.withDensity (fun p => ENNReal.ofReal
                ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) := by
          have hD : 0 ≤ |c.vbar| * c.r ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
          -- Inverse mapping the actual pushforward recovers the original weighted physical Green.
          have clock_weightedGreen_inverse : (stripGreen A c.activeInterval ⊤
                ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|) =
                ENNReal.ofReal (|c.vbar| * c.r ^ 2) •
                  (clockGreen A c e he).map (c.inverse e) := by
            have hi (μ : Measure Point) : (μ.map (c.map e)).map (c.inverse e) = μ := by
              rw [Measure.map_map (c.continuous_inverse e).measurable (c.continuous_map e).measurable]
              have heq : c.inverse e ∘ c.map e = id := funext (c.inverse_map e)
              simp_all
            exact (hi _).symm.trans ((congrArg (fun μ => μ.map (c.inverse e))
              (clock_green_pushforward A c e he)).trans (Measure.map_smul _ (c.continuous_inverse
              e).measurable.aemeasurable))
          refine (clock_weightedGreen_inverse).trans ((congrArg (fun μ =>
            ENNReal.ofReal (|c.vbar| * c.r ^ 2) • μ.map (c.inverse e)) hFd).trans ?_)
          -- The inverse clock pulls a physical Lebesgue density back using the literal Jacobian map.
          have poleDensity_clock_map_withDensity : (volume.withDensity (fun p => ENNReal.ofReal (F p))).map (c.inverse e) =
                (volume.map (c.inverse e)).withDensity
                  (fun p => ENNReal.ofReal (F (c.map e p))) := by
            apply Measure.ext
            intro S hS
            rw [Measure.map_apply (c.continuous_inverse e).measurable hS,
              withDensity_apply _ ((c.continuous_inverse e).measurable hS), withDensity_apply _ hS]
            exact (lintegral_congr (fun p => congrArg (fun q => ENNReal.ofReal (F q)) (c.map_inverse e p).symm)).trans (setLIntegral_map
               hS
              (hFm.comp (c.continuous_map e).measurable).ennreal_ofReal
              (c.continuous_inverse e).measurable).symm
          rw [poleDensity_clock_map_withDensity, c.map_inverse_volume e, withDensity_smul_measure, smul_smul]
          refine (withDensity_smul'
            (ENNReal.ofReal (|c.vbar| * c.r ^ 2) * ENNReal.ofReal ((c.r ^ 6)⁻¹))
            (fun p => ENNReal.ofReal (F (c.map e p)))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm.trans ?_
          apply congrArg (volume.withDensity)
          funext p
          simp only [Pi.smul_apply]
          exact ((ENNReal.ofReal_mul (mul_nonneg hD (inv_nonneg.mpr (pow_nonneg c.positive.le _)))).trans
            (congrArg (fun x => x * ENNReal.ofReal (F (c.map e p)))
              (ENNReal.ofReal_mul hD))).symm
        have hw := clock_weightedGreen_density
        have hm : Measurable (fun p => ENNReal.ofReal
            ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) := (measurable_const.mul (hFm.comp
              (c.continuous_map e).measurable)).ennreal_ofReal
        have hp := withDensity_mul volume hm
          (poleInverseVelocity_measurable c).ennreal_ofReal
        have hg : ((fun p => ENNReal.ofReal
            ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) *
            fun p => ENNReal.ofReal (poleInverseVelocity c p)) =
            fun p => ENNReal.ofReal (polePhysicalDensity c e F p) := by
          funext p
          exact (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
            (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg c.positive.le _)))
            (hFn _))).symm
        grind),
    polePhysicalDensity_eLpNorm_bound c e F hFm hFn q C (by linarith) hFN,
    stripGreen_infinite_ae_future_carrier A c.activeInterval
      ⟨e, WithTop.coe_lt_top _, he⟩⟩

/-- The clock proposition follows from the interval density estimate, with the Dirichlet
solvability hypothesis kept explicit rather than hidden in the proposition. -/
theorem pushforwardStatement_holds :
    PushforwardStatement := by
  intro lam Lam hlam hLam q hq
  obtain ⟨C, hC, hc⟩ := one_sign_pole_density hlam hLam q hq.1 hq.2
  refine ⟨C, hC, ?_⟩
  intro A c e he
  obtain ⟨G, hGm, hGn, hGE, hGN, hGs⟩ := hc A c e he
  have hS : MeasurableSet (densityClockStrip c e) :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have hbound := (eLpNorm_mono_measure G
    (Measure.restrict_le_self
      (s := densityClockStrip c e))).trans hGN
  have hfinite := hbound.trans_lt (ENNReal.ofReal_lt_top)
  refine ⟨G, hGm, hGn, ?_, hfinite, ?_⟩
  · calc
      _ = (stripGreen A c.activeInterval ⊤
          (densityClockPole c e he)).restrict (densityClockStrip c e) :=
        (Measure.restrict_eq_self_of_ae_mem hGs).symm
      _ = _ := (congrArg (fun μ =>
        μ.restrict (densityClockStrip c e)) hGE).trans
          (restrict_withDensity hS _)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)))

/-- The source's single clock, with centre v₀ and radius 4R. -/
def farVelocityClock (Z₀ : Point) (R : ℝ) (hR : 0 < R)
    (hfar : 8 * R < |Z₀.velocity 0|) : Clock where
  vbar := Z₀.velocity 0
  r := 4 * R
  nonzero := by intro h; rw [h, abs_zero] at hfar; linarith
  positive := by positivity
  radius := by linarith

/-- The source nonnegative density predicate, on an explicitly specified reference set. -/
def enlargedIsDensityOn (mu : Measure Point) (S : Set Point) (G : Point → ℝ) : Prop :=
  Measurable G ∧ (∀ p, 0 ≤ G p) ∧
    mu = (volume.restrict S).withDensity (fun p => ENNReal.ofReal (G p))

/-- The source `D` predicate, including its real norm bound. -/
def enlargedDensityBound (mu : Measure Point) (S : Set Point) (q K : ℝ) : Prop :=
  ∃ G : Point → ℝ, enlargedIsDensityOn mu S G ∧
    MemLp G (ENNReal.ofReal q) (volume.restrict S) ∧
    (eLpNorm G (ENNReal.ofReal q) (volume.restrict S)).toReal ≤ K

/-- The source far-velocity density estimate, conditional only on p:pushforward. -/
theorem cylinder_density_far
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C , ∀ (A : SmoothAutonomous lam Lam)
      Z₀ R hR P
      hP,
      8 * R < |Z₀.velocity 0| →
      enlargedDensityBound ((stripGreen A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict (forwardCylinder Z₀ R hR))
        (forwardCylinder Z₀ R hR) q (C * R ^ (6 / q - 4)) := by
  obtain ⟨C, hC, hc⟩ := pushforwardStatement_holds lam Lam hlam hLam q hq
  refine ⟨C * 4 ^ (6 / q - 4), ?_⟩
  intro A Z₀ R hR P hP hfar
  let c := farVelocityClock Z₀ R hR hfar
  -- The cylinder velocity interval is contained in the single clock's active interval.
  have farVelocityClock_contains : (capacityCylinderInterval Z₀ R hR).carrier ⊆
        (farVelocityClock Z₀ R hR hfar).active := by
    intro v hv
    change Z₀.velocity 0 - R < v ∧ v < Z₀.velocity 0 + R at hv
    change Z₀.velocity 0 - 3 * (4 * R) / 4 < v ∧
      v < Z₀.velocity 0 + 3 * (4 * R) / 4
    grind
  have hsub := farVelocityClock_contains
  let e := capacityCylinderPole Z₀ P R hR hP
  have he := hsub e.2.2
  obtain ⟨f, hfm, hf0, hfd, hfp, hfn⟩ := hc A c P he
  have hm := stripGreen_mono A
    (capacityCylinderInterval Z₀ R hR) c.activeInterval hsub
    (Z₀.time + R ^ 2) ⊤ le_top e
  have hep : stripEnlargePole (capacityCylinderInterval Z₀ R hR) c.activeInterval hsub
      (Z₀.time + R ^ 2) ⊤ le_top e = densityClockPole c P he := Subtype.ext rfl
  rw [hep, hfd] at hm
  have hD : MeasurableSet (densityClockStrip c P) :=
    (isOpen_Ioi.preimage continuous_time).measurableSet.inter
      (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have := density_volume_sigmaFinite
  -- A restricted dominated measure inherits the local norm of the dominating density.
  obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ : ∃ g : Point → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
        (stripGreen A (capacityCylinderInterval Z₀ R hR)
        (Z₀.time + R ^ 2) e).restrict (forwardCylinder Z₀ R hR) = (volume.restrict (forwardCylinder Z₀ R hR)).withDensity (fun x => ENNReal.ofReal (g x)) ∧
        MemLp g (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ∧
        eLpNorm g (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ≤ eLpNorm f (ENNReal.ofReal q) (volume.restrict (densityClockStrip c P)) := by
    let F := (densityClockStrip c P).indicator f
    have hFm := hfm.indicator hD
    have hF0 : ∀ x, 0 ≤ F x := indicator_nonneg (fun _ _ => hf0 _)
    have hFp := (memLp_indicator_iff_restrict hD).2 hfp
    have hd : volume.withDensity (fun x => ENNReal.ofReal (F x)) =
        (volume.restrict (densityClockStrip c P)).withDensity (fun x => ENNReal.ofReal (f x)) := by
      rw [← withDensity_indicator hD]
      congr 1
      ext x
      by_cases hx : x ∈ (densityClockStrip c P) <;> simp [F, hx]
    obtain ⟨g, hgm, hg0, hgd, hgn, -⟩ :=
      density_of_le_withDensity volume (stripGreen A (capacityCylinderInterval Z₀ R hR)
        (Z₀.time + R ^ 2) e) F hF0 (hd.symm ▸ hm)
    have hgp := hFp.mono hgm.aestronglyMeasurable hgn
    replace hgn := eLpNorm_mono_ae (p := ENNReal.ofReal q) hgm.aestronglyMeasurable hgn
    refine ⟨g, hgm, hg0, ?_, hgp.restrict (forwardCylinder Z₀ R hR), ?_⟩
    · rw [hgd, restrict_withDensity (isOpen_forwardCylinder Z₀ R hR).measurableSet]
    · exact (eLpNorm_restrict_le g (ENNReal.ofReal q) volume (forwardCylinder Z₀ R hR)).trans
        (hgn.trans_eq (eLpNorm_indicator_eq_eLpNorm_restrict hD))
  refine ⟨g, ⟨hgm, hg0, hgd⟩, hgp, ?_⟩
  have hn := (ENNReal.toReal_mono hfp.ne hgn).trans hfn
  have hr : c.r ^ (6 / q - 4) = (4 : ℝ) ^ (6 / q - 4) * R ^ (6 / q - 4) :=
    Real.mul_rpow (by norm_num) hR.le
  rw [hr] at hn
  simpa only [mul_assoc] using hn

/-- A smooth real function has a smooth integral primitive. -/
theorem capacity_primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun v => ∫ x in a..v, f x) := by
  have hd (v : ℝ) : HasDerivAt (fun v => ∫ x in a..v, f x) (f v) v :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a v)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun v => (hd v).differentiableAt, ?_⟩
  have he : deriv (fun v => ∫ x in a..v, f x) = f := funext fun v => (hd v).deriv
  rw [he]
  exact hf

/-- The forward operator on a velocity-only test has only its diffusion term. -/
theorem capacity_velocity_operator (a : ℝ → ℝ → ℝ) (Phi : ℝ → ℝ) (p : Point) :
    forwardScalarOperator a (fun q => Phi (q.velocity 0)) p =
      a (p.position 0) (p.velocity 0) * deriv (deriv Phi) (p.velocity 0) := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp [kineticTimeDerivative, mul_zero]

/-- Raw physical smoothness of a smooth velocity-only test. -/
theorem capacity_velocity_smooth {Phi : ℝ → ℝ} (hPhi : ContDiff ℝ (⊤ : ℕ∞) Phi) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => Phi (q.velocity 0)) ∘ (KineticPoint.equivProd 1).symm) :=
  hPhi.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.snd)

/-- The source's canonical bounded smooth identity in raw physical coordinates. -/
theorem strip_identity_bounded_smooth {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H T) (phi : Point → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ (KineticPoint.equivProd 1).symm)) (hb : ∃ M , ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    phi e.1 = (∫ p, phi p ∂stripExit A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreen A H T e :=
  strip_identity_bounded_smooth_of_realization A H _
    (stripEvolution_spec A H) T e phi
    (by
        exact hphi.comp ((evolutionProdCLE 1).contDiff.fst.prodMk
            ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst))) hb

/-- A derivative bound controls differences of the convex test on the closed strip. -/
theorem capacity_test_difference {Phi : ℝ → ℝ} (hPhi : ContDiff ℝ (⊤ : ℕ∞) Phi)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ v, |deriv Phi v| ≤ D)
    (H : Interval) {x y : ℝ} (hx : x ∈ Icc H.lo H.hi) (hy : y ∈ Icc H.lo H.hi) :
    |Phi y - Phi x| ≤ D * (H.hi - H.lo) := by
  have hb : |y - x| ≤ H.hi - H.lo := by
    grind
  simpa using (Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v _ => hPhi.differentiable (by norm_num) v)
    (fun v _ => by simpa using hd v)
    convex_univ (mem_univ x) (mem_univ y)).trans (mul_le_mul_of_nonneg_left hb hD)

/-- Velocity occupation is bounded by strip width times interval length over ellipticity. -/
theorem strip_capacity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H T) (E : Interval):
    stripGreen A H T e {p | p.velocity 0 ∈ E.carrier} ≤
      ENNReal.ofReal ((H.hi - H.lo) / lam * (E.hi - E.lo)) := by
  have hlam := A.hlam
  have hLam := A.hLam
  -- A smooth convex test with second derivative twice a compact interval majorant.
  obtain ⟨chi, Phi, hchi, _hc, hn, h1, _hm, hPhi, hsecond, hd⟩ : ∃ chi Phi , ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
          (∀ v, 0 ≤ chi v ∧ chi v ≤ 1) ∧ (∀ v ∈ Icc E.lo E.hi, chi v = 1) ∧
          (∫ v, chi v) ≤ 2 * (E.hi - E.lo) ∧ ContDiff ℝ (⊤ : ℕ∞) Phi ∧
          (∀ v, deriv (deriv Phi) v = 2 * chi v) ∧
          (∀ v, |deriv Phi v| ≤ 2 * (E.hi - E.lo)) := by
      -- A compact smooth majorant with integral at most twice the interval length.
      obtain ⟨chi, hs, hc, hsup, hn, h1, hm⟩ : ∃ chi , ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
            tsupport chi ⊆ Ioo (E.lo - (E.hi - E.lo) / 2) (E.hi + (E.hi - E.lo) / 2) ∧
            (∀ v, 0 ≤ chi v ∧ chi v ≤ 1) ∧ (∀ v ∈ Icc E.lo E.hi, chi v = 1) ∧
            (∫ v, chi v) ≤ 2 * (E.hi - E.lo) := by
        let a := E.lo - (E.hi - E.lo) / 2
        let b := E.hi + (E.hi - E.lo) / 2
        have hsub : Icc E.lo E.hi ⊆ Ioo a b := by
          intro v hv
          dsimp only [a, b]
          constructor <;> linarith [E.ordered, hv.1, hv.2]
        obtain ⟨chi, hs, hc, hsup, h01, h1⟩ :=
          exists_smooth_bump_of_isCompact_subset_isOpen isCompact_Icc
            isOpen_Ioo hsub
        refine ⟨chi, hs, hc, hsup, h01, h1, ?_⟩
        have hi : Integrable chi volume := hs.continuous.integrable_of_hasCompactSupport hc
        rw [(setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun v hv => image_eq_zero_of_notMem_tsupport (fun ht => hv (hsup ht)))).symm]
        have hm := integral_mono (hi.restrict (s := Ioo a b)) (integrable_const 1)
          (fun v => (h01 v).2)
        have hab : 0 ≤ b - a := by dsimp only [a, b]; linarith [E.ordered]
        have hv : (∫ _v in Ioo a b, 1) = b - a := by
          simp_all
        grind
      let a := E.lo - (E.hi - E.lo) / 2
      let F := fun v => 2 * (∫ x in a..v, chi x) - ∫ x, chi x
      let Phi := fun v => ∫ x in 0..v, F x
      have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
        (contDiff_const.mul (capacity_primitive_smooth hs a)).sub contDiff_const
      have hdF (v : ℝ) : HasDerivAt F (2 * chi v) v := by
        have hd := intervalIntegral.integral_hasDerivAt_right
          (hs.continuous.intervalIntegrable a v)
          hs.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
        exact (hd.const_mul 2).sub_const _
      have hdPhi (v : ℝ) :=
        intervalIntegral.integral_hasDerivAt_right (hF.continuous.intervalIntegrable 0 v)
          hF.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuous.continuousAt
      have he := funext fun v => (hdPhi v).deriv
      refine ⟨chi, Phi, hs, hc, hn, h1, hm, capacity_primitive_smooth hF 0, ?_, ?_⟩
      · intro v
        rw [he]
        exact (hdF v).deriv
      · intro v
        rw [he]
        have hi : Integrable chi volume := hs.continuous.integrable_of_hasCompactSupport hc
        have hsupport : tsupport chi ⊆ Ioi a := fun x hx => (hsup hx).1
        -- The cumulative integral of a nonnegative compactly supported function is bounded
        -- by its total integral when its support lies to the right of the starting point.
        obtain ⟨hlo, hhi⟩ : 0 ≤ (∫ x in a..v, chi x) ∧ (∫ x in a..v, chi x) ≤ ∫ x, chi x := by
          by_cases hav : a ≤ v
          · rw [intervalIntegral.integral_of_le hav]
            exact ⟨integral_nonneg (fun x => (fun x => (hn x).1) x),
              setIntegral_le_integral hi (Filter.Eventually.of_forall (fun x => (hn x).1))⟩
          · have hva : v ≤ a := (not_le.mp hav).le
            have hz : (∫ x in v..a, chi x) = 0 := by
              rw [intervalIntegral.integral_of_le hva]
              apply integral_eq_zero_of_ae
              apply (ae_restrict_iff' measurableSet_Ioc).mpr
              exact Filter.Eventually.of_forall fun x hx =>
                image_eq_zero_of_notMem_tsupport (fun ht => (not_lt_of_ge hx.2) (hsupport ht))
            rw [intervalIntegral.integral_symm, hz, neg_zero]
            exact ⟨le_rfl, integral_nonneg (fun x => (hn x).1)⟩
        apply abs_le.mpr
        constructor <;> linarith
  let Γ := stripGreen A H T e
  let U : Set Point := {p | p.velocity 0 ∈ E.carrier}
  have hU : MeasurableSet U :=
    isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have hfin : IsFiniteMeasure Γ := by dsimp only [Γ, stripGreen]; infer_instance
  let g : Point → ℝ := fun p => 2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0)
  have hgc : Continuous g := (continuous_const.mul (A.smooth.continuous.comp
      (((continuous_apply 0).comp continuous_position).prodMk
        ((continuous_apply 0).comp continuous_velocity)))).mul
      (hchi.continuous.comp ((continuous_apply 0).comp continuous_velocity))
  have hgn (p : Point) : 0 ≤ g p :=
    mul_nonneg (mul_nonneg (by norm_num)
      (A.hlam.trans_le (A.bounds _ _).1).le) (hn _).1
  have hgb (p : Point) : |g p| ≤ 2 * Lam := by
    rw [abs_of_nonneg (hgn p)]
    nlinarith [(A.bounds (p.position 0) (p.velocity 0)).2, (hn (p.velocity 0)).1,
      (hn (p.velocity 0)).2]
  have hi : Integrable g Γ := by
    apply Integrable.mono' (integrable_const (2 * Lam)) hgc.measurable.aestronglyMeasurable
    simp_all
  have hlow : 2 * lam * (Γ U).toReal ≤ ∫ p, g p ∂Γ := by
    calc
      _ = ∫ p, U.indicator (fun _p => (2 * lam)) p ∂Γ := by
        rw [integral_indicator_const _ hU, Measure.real, smul_eq_mul]
        ring
      _ ≤ _ := integral_mono ((integrable_const _).indicator hU) hi (fun p => by
        by_cases hp : p ∈ U
        · dsimp only [g]
          rw [indicator_of_mem hp, h1 _ ⟨hp.1.le, hp.2.le⟩]
          nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1]
        simp_all)
  -- The integral of a velocity diffusion test is bounded by its oscillation on the strip.
  have capacity_diffusion_integral_le : (∫ p, 2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0)
        ∂stripGreen A H T e) ≤ (2 * (E.hi - E.lo)) * (H.hi - H.lo) := by
    let phi : Point → ℝ := fun p => Phi (p.velocity 0)
    let Ω := stripExit A H T e
    have hdiff (v : ℝ) (hv : v ∈ Icc H.lo H.hi) :=
      capacity_test_difference hPhi (by linarith [E.ordered]) hd H ⟨e.2.2.1.le, e.2.2.2.le⟩ hv
    have hbound (v : ℝ) (hv : v ∈ Icc H.lo H.hi) :
        |Phi v| ≤ |Phi (e.1.velocity 0)| + (2 * (E.hi - E.lo)) * (H.hi - H.lo) := by
      grind
    have hop (p : Point) : forwardScalarOperator A.a phi p =
        2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0) := by
      rw [capacity_velocity_operator, hsecond]
      ring
    have hsrc (p : Point) :
        |forwardScalarOperator A.a phi p| ≤ 2 * Lam := by
      rw [hop, abs_of_nonneg]
      · nlinarith [(A.bounds (p.position 0) (p.velocity 0)).2,
          (hn (p.velocity 0)).1,
          (hn (p.velocity 0)).2]
      · exact mul_nonneg (mul_nonneg (by norm_num)
          (A.hlam.trans_le (A.bounds (p.position 0) (p.velocity 0)).1).le)
          (hn (p.velocity 0)).1
    have hid := strip_identity_bounded_smooth A H T e phi
      (capacity_velocity_smooth hPhi) (by
        refine ⟨|Phi (e.1.velocity 0)| + (2 * (E.hi - E.lo)) * (H.hi - H.lo) + 2 * Lam, ?_⟩
        intro p hv
        have hv' : p.velocity 0 ∈ Icc H.lo H.hi := ⟨hv.1.le, hv.2.le⟩
        grind)
    have hΩ : ∀ᵐ p ∂Ω, p.velocity 0 ∈ Icc H.lo H.hi := by
      filter_upwards [stripExitOfRealization_ae_closed_future A H _
        (stripEvolution_spec A H) T e] with p hp'
      exact hp'.2.2
    have hi : Integrable phi Ω := by
      apply Integrable.mono' (integrable_const
        (|Phi (e.1.velocity 0)| + (2 * (E.hi - E.lo)) * (H.hi - H.lo)))
        (hPhi.continuous.comp ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
      filter_upwards [hΩ] with p hp'
      simpa using hbound _ hp'
    have hupper : (∫ p, phi p ∂Ω) ≤ Phi (e.1.velocity 0) + (2 * (E.hi - E.lo)) * (H.hi - H.lo) := by
      calc
        _ ≤ ∫ _p, Phi (e.1.velocity 0) + (2 * (E.hi - E.lo)) * (H.hi - H.lo) ∂Ω :=
          integral_mono_ae hi (integrable_const _) (by
            filter_upwards [hΩ] with p hp'
            grind)
        _ = _ := by simp
    rw [funext hop] at hid
    linarith
  have hupper := capacity_diffusion_integral_le
  have hr : (Γ U).toReal ≤ (H.hi - H.lo) / lam * (E.hi - E.lo) := by
    have heq : ((H.hi - H.lo) / lam * (E.hi - E.lo)) * lam =
        (H.hi - H.lo) * (E.hi - E.lo) := by field_simp
    nlinarith
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top Γ U) (mul_nonneg (div_nonneg (sub_pos.mpr H.ordered).le A.hlam.le)
      (sub_pos.mpr E.ordered).le)).mpr hr

/-- Capacity implies that every exact velocity slice has zero occupation mass. -/
theorem stripGreen_velocity_slice_zero {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H T) (v : ℝ):
    stripGreen A H T e {p | p.velocity 0 = v} = 0 := by
  let Γ := stripGreen A H T e
  have hfin : IsFiniteMeasure Γ := by dsimp only [Γ, stripGreen]; infer_instance
  let S : Set Point := {p | p.velocity 0 = v}
  let C := (H.hi - H.lo) / lam
  have hC : 0 < C := div_pos (sub_pos.mpr H.ordered) A.hlam
  by_contra hz
  have hm :=
    ENNReal.toReal_pos (by positivity) (measure_ne_top Γ S)
  let d := (Γ S).toReal / (4 * C)
  have hd : 0 < d := div_pos hm (by positivity)
  let E : Interval := ⟨v - d, v + d, by linarith⟩
  have hsub : S ⊆ {p | p.velocity 0 ∈ E.carrier} := by
    intro p hp
    change v - d < p.velocity 0 ∧ p.velocity 0 < v + d
    aesop
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans (strip_capacity A H T e E))
  rw [ENNReal.toReal_ofReal (by
    nlinarith)] at hr
  have he : C * ((v + d) - (v - d)) = (Γ S).toReal / 2 := by
    dsimp only [d]
    field_simp
    ring
  rw [he] at hr
  linarith

/-- Exact velocity slices have zero mass in the forward-cylinder velocity strip. -/
theorem cylinder_strip_velocity_slice_zero {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (Z0 P : Point) (R : ℝ) (hR : 0 < R) (hP : P ∈ forwardCylinder Z0 R hR) (v : ℝ):
    stripGreen A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP) {p | p.velocity 0 = v} = 0 :=
  stripGreen_velocity_slice_zero A (capacityCylinderInterval Z0 R hR)
    (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP) v

/-- The observation strip with the source's lower and upper time endpoints. -/
def densityObservationStrip (Z₀ : Point) (R : ℝ) (hR : 0 < R) : Set Point :=
  {z | Z₀.time < z.time ∧ z.time < Z₀.time + R ^ 2 ∧
    z.velocity 0 ∈ (capacityCylinderInterval Z₀ R hR).carrier}

/-- Every forward cylinder lies inside its literal observation strip. -/
theorem cylinder_subset_density_strip (Z₀ : Point) (R : ℝ) (hR : 0 < R) :
    forwardCylinder Z₀ R hR ⊆
      {z | Z₀.time < z.time ∧ z.time < Z₀.time + R ^ 2 ∧
        z.velocity 0 ∈ (capacityCylinderInterval Z₀ R hR).carrier} := fun z hz => ⟨hz.1, hz.2.1, (capacityCylinderPole Z₀ z R hR hz).2.2⟩

/-- The source geometric centre magnitudes, 8R(7/8)^j. -/
def geometricCoreScale (R : ℝ) (j : ℕ) : ℝ := 8 * R * (7 / 8) ^ j

/-- Every source centre magnitude is positive. -/
theorem geometricCoreScale_pos (R : ℝ) (hR : 0 < R) (j : ℕ) :
    0 < geometricCoreScale R j := by unfold geometricCoreScale; positivity

/-- The source positive and negative clock data have radius half the centre magnitude. -/
def geometricCoreClock (R : ℝ) (hR : 0 < R) (j : ℕ) (positive : Bool) : Clock where
  vbar := if positive then geometricCoreScale R j else -geometricCoreScale R j
  r := geometricCoreScale R j / 2
  nonzero := by split <;> have h := geometricCoreScale_pos R hR j <;> linarith
  positive := by have h := geometricCoreScale_pos R hR j; positivity
  radius := by
    have h := geometricCoreScale_pos R hR j
    split <;> simp [abs_of_pos h, abs_neg] <;> linarith

/-- Every geometric band radius is at most 4R, hence within the allowed 6R. -/
theorem geometricCoreClock_radius (R : ℝ) (hR : 0 < R) (j : ℕ) (s : Bool) :
    (geometricCoreClock R hR j s).r ≤ 6 * R := by
  have hj : (7 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change 8 * R * (7 / 8) ^ j / 2 ≤ 6 * R
  nlinarith

/-- Geometric annuli cover every positive magnitude up to 9R, including endpoints. -/
theorem geometricCoreScale_covers (R v : ℝ) (hR : 0 < R) (hv : 0 < v)
    (hupper : v ≤ 9 * R) :
    ∃ j , geometricCoreScale R j * (7 / 8) ≤ v ∧
      v ≤ geometricCoreScale R j * (9 / 8) := by
  have hex : ∃ j , geometricCoreScale R j * (7 / 8) ≤ v := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < v / (8 * R) by positivity)
      (show (7 / 8 : ℝ) < 1 by norm_num)
    refine ⟨j, ?_⟩
    have hj' : 8 * R * (7 / 8) ^ j < v :=
      by
      simpa [mul_comm] using
        (lt_div_iff₀ (by positivity)).mp hj
    unfold geometricCoreScale
    nlinarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hn : Nat.find hex with
  | zero => simp [geometricCoreScale, mul_one]; linarith
  | succ j =>
    have hj : ¬geometricCoreScale R j * (7 / 8) ≤ v :=
      Nat.find_min hex (by omega)
    have he : geometricCoreScale R (j + 1) = geometricCoreScale R j * (7 / 8) := by
      simp [geometricCoreScale]; ring
    linarith

/-- The actual closed cores cover both signs of every nonzero velocity up to 9R. -/
theorem geometricCoreClock_covers (R v : ℝ) (hR : 0 < R) (hv : v ≠ 0)
    (hupper : |v| ≤ 9 * R) :
    ∃ j , ∃ s , v ∈ (geometricCoreClock R hR j s).core := by
  obtain ⟨j, hl, hu⟩ := geometricCoreScale_covers R |v| hR (abs_pos.mpr hv) hupper
  refine ⟨j, ?_⟩
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · refine ⟨false, ?_⟩
    rw [abs_of_neg hneg] at hl hu
    change -geometricCoreScale R j - (geometricCoreScale R j / 2) / 4 ≤ v ∧
      v ≤ -geometricCoreScale R j + (geometricCoreScale R j / 2) / 4
    constructor <;> linarith
  · refine ⟨true, ?_⟩
    rw [abs_of_pos hpos] at hl hu
    change geometricCoreScale R j - (geometricCoreScale R j / 2) / 4 ≤ v ∧
      v ≤ geometricCoreScale R j + (geometricCoreScale R j / 2) / 4
    constructor <;> linarith

/-- A source real norm bound gives the equivalent bound for its q-power integral. -/
theorem density_power_integral_le {X : Type*} [MeasurableSpace X]
    (m : Measure X) (f : X → ℝ) (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (hf : MemLp f (ENNReal.ofReal q) m)
    (hn : (eLpNorm f (ENNReal.ofReal q) m).toReal ≤ K ^ (1 / q)) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂m ≤ ENNReal.ofReal K := by
  have he : ∫⁻ x, ‖f x‖ₑ ^ q ∂m = eLpNorm f (ENNReal.ofReal q) m ^ q := by
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    exact lintegral_rpow_enorm_eq_rpow_eLpNorm' hq
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (K ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow ((ENNReal.le_ofReal_iff_toReal_le hf.ne (Real.rpow_nonneg hK _)).2 hn) hq.le
    _ = ENNReal.ofReal K := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK _) hq.le,
        ← Real.rpow_mul hK, one_div_mul_cancel hq.ne', Real.rpow_one]

/-- A finite absolutely continuous measure has a nonnegative measurable real density. -/
theorem density_of_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν] (hac : ν ≪ m) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let g := fun x => (ν.rnDeriv m x).toReal
  refine ⟨g,
    (Measure.measurable_rnDeriv ν m).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  rw [← Measure.withDensity_rnDeriv_eq ν m hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

/-- A local density dominates the same restriction of any global nonnegative density. -/
theorem density_local_norm_le {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m] (g f : X → ℝ) (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hf0 : ∀ x, 0 ≤ f x) (S : Set X) (hS : MeasurableSet S) (p : ℝ≥0∞) (hle : (m.withDensity (fun x => ENNReal.ofReal (g x))).restrict S ≤
      m.withDensity (fun x => ENNReal.ofReal (f x))):
    eLpNorm g p (m.restrict S) ≤ eLpNorm f p m := by
  have hle' : (m.restrict S).withDensity (fun x => ENNReal.ofReal (g x)) ≤
      (m.restrict S).withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← restrict_withDensity hS, ← restrict_withDensity hS]
    simpa [Measure.restrict_restrict hS, inter_self] using
      Measure.restrict_mono_measure hle S
  have hgf : ∀ᵐ x ∂m.restrict S, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (f x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      hgm.ennreal_ofReal.aemeasurable.restrict
    intro E hE _
    have h := Measure.le_iff.1 hle' E hE
    simp_all
  have hn : ∀ᵐ x ∂m.restrict S, ‖g x‖ ≤ ‖f x‖ := by
    filter_upwards [hgf] with x hx
    simpa [abs_of_nonneg (hg0 x), abs_of_nonneg (hf0 x)]
      using (ENNReal.ofReal_le_ofReal_iff (hf0 x)).mp hx
  exact (eLpNorm_mono_ae hgm.aestronglyMeasurable.restrict hn).trans
    (eLpNorm_restrict_le f p m S)

end KineticAleksandrovChallenge
