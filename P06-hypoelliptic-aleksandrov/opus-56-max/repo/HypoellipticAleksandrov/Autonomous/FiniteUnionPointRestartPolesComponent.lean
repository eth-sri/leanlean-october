module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.NestedIntervalDomainFrontierOfEndpoint
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Autonomous.IntervalExtensionCovariance
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Classical MatrixOrder CompactlySupported

namespace KineticAleksandrovChallenge

/-- Local densities on a countable cover glue, with a bound by the sum of power integrals. -/
theorem density_of_countable_cover {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]
    (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hcover : ν (⋃ i, S i)ᶜ = 0)
    (f : ι → X → ℝ) (hfm : ∀ i, Measurable (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (q : ℝ) (hq : 0 < q)
    (hle : ∀ i, ν.restrict (S i) ≤ m.withDensity (fun x => ENNReal.ofReal (f i x))) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      (∫⁻ x, ‖g x‖ₑ ^ q ∂m) ≤ ∑' i, ∫⁻ x, ‖f i x‖ₑ ^ q ∂m := by
  have hac : ν ≪ m := by
    intro E hE
    have hz : ∀ i, ν (E ∩ S i) = 0 := by
      intro i
      have hi0 := ((hle i).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)) hE
      simp_all
    have hu : ν (E ∩ ⋃ i, S i) = 0 := by
      rw [inter_iUnion]
      exact measure_iUnion_null hz
    apply measure_mono_null (t := (E ∩ ⋃ i, S i) ∪ (⋃ i, S i)ᶜ)
    · grind
    · exact measure_union_null hu hcover
  obtain ⟨g, hgm, hg0, hgd⟩ := density_of_absolutelyContinuous m ν hac
  have hout : ∀ᵐ x ∂m.restrict (⋃ i, S i)ᶜ, g x = 0 := by
    have hz : ∫⁻ x in (⋃ i, S i)ᶜ, ENNReal.ofReal (g x) ∂m = 0 := by
      rw [← withDensity_apply _ (MeasurableSet.iUnion hS).compl, ← hgd, hcover]
    filter_upwards [((lintegral_eq_zero_iff' hgm.ennreal_ofReal.aemeasurable.restrict).mp hz)] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hg0 x)
  have hpout : ∫⁻ x in (⋃ i, S i)ᶜ, ‖g x‖ₑ ^ q ∂m = 0 := by
    rw [← lintegral_zero ]
    apply lintegral_congr_ae
    filter_upwards [hout] with x hx
    simp_all
  refine ⟨g, hgm, hg0, hgd, ?_⟩
  have hint : ∫⁻ x, ‖g x‖ₑ ^ q ∂m = ∫⁻ x in ⋃ i, S i, ‖g x‖ₑ ^ q ∂m := by
    rw [← lintegral_add_compl _ (MeasurableSet.iUnion hS), hpout, add_zero]
  rw [hint]
  apply (lintegral_iUnion_le S _).trans
  apply ENNReal.tsum_le_tsum
  intro i
  have hn := density_local_norm_le m g (f i) hgm hg0 (hf0 i)
    (S i) (hS i) (ENNReal.ofReal q) (hgd ▸ hle i)
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hq,
    lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
  have he (u : X → ℝ) (μ : Measure X) (hu : AEStronglyMeasurable u μ) :
      eLpNorm u (ENNReal.ofReal q) μ = eLpNorm' u q μ := by
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hu,
      ENNReal.toReal_ofReal hq.le]
  rw [he g _ (hgm.aestronglyMeasurable ), he (f i) _ ((hfm i).aestronglyMeasurable )] at hn
  gcongr

/-- The positive geometric power appearing in the source cover. -/
def geometricBandPower (delta : ℝ) (j : ℕ) : ℝ :=
  (4 * (7 / 8) ^ j) ^ delta

/-- The geometric band powers are summable exactly in the positive-exponent regime. -/
theorem geometricBandPower_summable (delta : ℝ) (hd : 0 < delta) :
    Summable (geometricBandPower delta) := by
  have he (j : ℕ) : geometricBandPower delta j =
      4 ^ delta * ((7 / 8) ^ delta) ^ j := by
    unfold geometricBandPower
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) delta,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [funext he]
  apply Summable.mul_left
  apply summable_geometric_of_lt_one
  · positivity
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) hd

/-- The geometric band sum is strictly positive. -/
theorem geometricBandPower_tsum_pos (delta : ℝ) (hd : 0 < delta) :
    0 < ∑' j, geometricBandPower delta j := (geometricBandPower_summable delta hd).tsum_pos
    (fun j => by unfold geometricBandPower; positivity) 0
    (by unfold geometricBandPower; positivity)

/-- Sum both velocity signs, retaining the source uniform power of R. -/
theorem geometricBandPower_sum (C R delta k : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hd : 0 < delta) :
    (∑' i : Bool × ℕ, ENNReal.ofReal (C * R ^ k * geometricBandPower delta i.2)) =
      ENNReal.ofReal (2 * C * (∑' j, geometricBandPower delta j) * R ^ k) := by
  have hn (j : ℕ) : 0 ≤ C * R ^ k * geometricBandPower delta j := by
    unfold geometricBandPower; positivity
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn ((geometricBandPower_summable delta hd).mul_left (C * R ^ k)), ← ENNReal.ofReal_add (tsum_nonneg hn)
    (tsum_nonneg hn), tsum_mul_left]
  congr 1
  ring

/-- A finite q-power integral bound yields the source real Lq norm bound. -/
theorem density_norm_of_power_bound {X : Type*} [MeasurableSpace X]
    (m : Measure X) (g : X → ℝ) (hgm : Measurable g)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (hint : ∫⁻ x, ‖g x‖ₑ ^ q ∂m ≤ ENNReal.ofReal K) :
    MemLp g (ENNReal.ofReal q) m ∧
      (eLpNorm g (ENNReal.ofReal q) m).toReal ≤ K ^ (1 / q) := by
  have he : eLpNorm g (ENNReal.ofReal q) m =
      (∫⁻ x, ‖g x‖ₑ ^ q ∂m) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hgm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  have hn : eLpNorm g (ENNReal.ofReal q) m ≤ ENNReal.ofReal (K ^ (1 / q)) := by
    rw [he]
    exact (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hK (by positivity))
  exact ⟨hn.trans_lt ENNReal.ofReal_lt_top, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hK _))⟩

/-- The source signed geometric clocks satisfy the band-centre relation. -/
theorem geometricCoreClock_center (R : ℝ) (hR : 0 < R) (j : ℕ) (s : Bool) :
    |(geometricCoreClock R hR j s).vbar| = 2 * (geometricCoreClock R hR j s).r := by
  cases s <;> simp [geometricCoreClock, abs_neg, abs_of_pos (geometricCoreScale_pos R hR j)] <;> ring

/-- Taking the q-th root gives exactly the homogeneous source power 6/q-4. -/
theorem geometricBandPower_root (C R delta q : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hd : 0 < delta) (hq : 0 < q) :
    (2 * C * (∑' j, geometricBandPower delta j) * R ^ (6 - 4 * q)) ^ (1 / q) =
      (2 * C * (∑' j, geometricBandPower delta j)) ^ (1 / q) * R ^ (6 / q - 4) := by
  have hs := (geometricBandPower_tsum_pos delta hd).le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le]
  congr 2
  field_simp

/-- The enlarged-strip counting measure, including the initial atom exactly once. -/
def enlargedVisitStarts {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point): Measure Point :=
  Measure.sum (enlargedVisitEntrance A c J s T P)

/-- Integrate the actual all-time active Green family against physical starting points. -/
def enlargedActiveGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point): Measure Point :=
  enlargedActiveGreenKernel A c ∘ₘ nu

/-- The physical Green kernel before a finite horizon, including initial poles. -/
def enlargedVisitGreenKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ):
    Kernel Point Point :=
  visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => finiteUnionGreen A H T (enlargedVisitPole H T p))
    ((finiteUnionGreen_measurable A H T).comp
      (measurable_enlargedVisitPole H T))

instance enlargedVisitGreenKernel_isFiniteKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (H : FiniteIntervalUnion) (T : ℝ) : IsFiniteKernel (enlargedVisitGreenKernel A H T) := by
  refine ⟨finiteUnionGreenMassBound lam H, ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top,
    fun p => ?_⟩
  change (if hp : p ∈ enlargedVisitPoleSet H T then
    finiteUnionGreen A H T (enlargedVisitPole H T ⟨p, hp⟩) else 0) univ ≤ _
  split
  · exact finiteUnionGreen_mass_le A H T _
  · exact zero_le

/-- The occupation measure of active piece number `n+1`. -/
def enlargedActivePiece {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ): Measure Point :=
  enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ
    enlargedVisitEntrance A c J s T P n

/-- The singleton representation has exactly the original scalar carrier. -/
theorem Interval.toFiniteUnion_carrier (H : Interval) : H.toFiniteUnion.carrier = H.carrier := by
  ext v
  simp only [FiniteIntervalUnion.carrier, Interval.toFiniteUnion]
  simp

/-- The occupation exponent selected from the barrier degree. -/
def gamma (alpha : ℝ) : ℝ := 2-alpha

/-- Active pieces exhaust the core and are dominated by their all-time extensions. -/
def CoreDominationStatement : Prop :=
  ∀
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (hP : P.time < T ∧ P.velocity 0 ∈ J.carrier),
    |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → s ≤ P.time →
    let mu := stripGreen A J T
      ⟨P, WithTop.coe_lt_coe.mpr hP.1, hP.2⟩
    let nu := enlargedVisitStarts A c J s T P
    mu.restrict {p | p.velocity 0 ∈ c.core} =
      Measure.sum (fun n =>
        (enlargedActivePiece A c J s T P n).restrict
          {p | p.velocity 0 ∈ c.core}) ∧
      mu.restrict {p | p.velocity 0 ∈ c.core} ≤
        (enlargedActiveGreen A c nu).restrict
          {p | p.velocity 0 ∈ c.core}

/-- Occupation before the first entrance; zero if the initial point is already inside. -/
def visitInitialGreen (P : Point) (I : Interval)
    (greenWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then 0 else greenWaiting P

/-- The prescribed physical union exit has the true velocity frontier. -/
def finiteUnionExitSet (H : FiniteIntervalUnion) (sMinus T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ closure H.carrier} ∪
    {p | sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H.carrier}

/-- Finite telescoping retains the genuine continuation measure after the last visit. -/
theorem alternating_measure_telescope (total initial : Measure Point)
    (charge remainder : ℕ → Measure Point)
    (hzero : total = initial + remainder 0)
    (hstep : ∀ n, remainder n = charge n + remainder (n + 1)) (N : ℕ) :
    total = initial + ∑ n ∈ Finset.range N, charge n + remainder N := by
  induction N with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hzero
  | succ N ih =>
    calc
      total = initial + ∑ n ∈ Finset.range N, charge n + remainder N := ih
      _ = initial + ∑ n ∈ Finset.range (N + 1), charge n + remainder (N + 1) := by
        rw [hstep N, Finset.sum_range_succ]
        ac_rfl

/-- The finite alternating identity under the exact three consumed AU-06 Green splits.
Index `N` in the remainder is the source's entrance number `N + 1`. -/
theorem alternating_green_of_nested_splitting
    (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting greenActive greenWaiting greenOuter : Kernel Point Point)
    (hinitial : greenOuter P = visitInitialGreen P I greenWaiting +
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting 0)
    (hactive : ∀ n,
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n =
        greenActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n +
          greenOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n)
    (hwaiting : ∀ n,
      greenOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n =
        greenWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n +
          greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting (n + 1))
    (N : ℕ) :
    greenOuter P = visitInitialGreen P I greenWaiting +
      ∑ n ∈ Finset.range N,
        (greenActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n +
          greenWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n) +
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting N := by
  apply alternating_measure_telescope _ _ _ _ hinitial
  intro n
  rw [hactive n, hwaiting n]
  ac_rfl

/-- Exit onto the outer face before the first entrance, with zero for an initial visit. -/
def visitInitialExit (P : Point) (I : Interval) (outer : Set Point)
    (exitWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then 0 else (exitWaiting P).restrict outer

/-- The empty representation has empty physical carrier. -/
theorem visitEmptyUnion_carrier : visitEmptyUnion.carrier = ∅ := by
  ext v
  simp only [FiniteIntervalUnion.carrier, visitEmptyUnion]
  simp

/-- The clipped representation has exactly the scalar open-interval carrier. -/
theorem visitIntervalUnion_carrier (lo hi : ℝ) :
    (visitIntervalUnion lo hi).carrier = Ioo lo hi := by
  unfold visitIntervalUnion
  split
  · rw [Interval.toFiniteUnion_carrier]
    rfl
  · rename_i h
    rw [visitEmptyUnion_carrier, Ioo_eq_empty_of_le (not_lt.mp h)]

/-- Exact active-domain geometry, with emptiness handled by the existing union carrier. -/
theorem visitActiveUnion_carrier (c : Clock) (J : Interval) :
    (visitActiveUnion c J).carrier = c.active ∩ J.carrier := by
  rw [visitActiveUnion, visitIntervalUnion_carrier]
  ext v
  simp [Clock.active, Interval.carrier, lt_min_iff]
  tauto

/-- Clipping the active interval by the outer interval leaves the same internal exit face. -/
theorem visitActive_internalExit (c : Clock) (J : Interval) (s T : ℝ) :
    finiteUnionInternalExit (visitActiveUnion c J) J.toFiniteUnion s T =
      visitBoundary s T (visitActiveInterval c) J := by
  unfold finiteUnionInternalExit visitBoundary
  rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier,
    frontier_inter_open_inter (show IsOpen J.carrier from isOpen_Ioo)]
  rfl

/-- The componentwise union Green mixture is the actual measurable measure integral. -/
def finiteUnionGreenMixture {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ) (nu : Measure (FiniteUnionPole H T)): Measure Point :=
  nu.bind (finiteUnionGreen A H T)

/-- The componentwise union exit mixture is the same measurable integral of actual exits. -/
def finiteUnionExitMixture {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (nu : Measure (FiniteUnionPole H (T : WithTop ℝ))): Measure Point :=
  nu.bind (finiteUnionExit A H T)

/-- Include a smaller-union pole into the larger union at the identical physical point. -/
def finiteUnionNestedPoleInclusion (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (T : WithTop ℝ)
    (e : FiniteUnionPole H1 T) : FiniteUnionPole H2 T :=
  ⟨e.1, e.2.1, hsub e.2.2⟩

/-- The internal restart measure is precisely the actual smaller exit restricted to Sigma. -/
def finiteUnionRestartMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))): Measure Point :=
  (finiteUnionExitMixture A H1 T nu).restrict
    (finiteUnionInternalExit H1 H2 sMinus T)

/-- The internal restart set is Borel in physical coordinates. -/
theorem measurableSet_finiteUnionInternalExit (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) :
    MeasurableSet (finiteUnionInternalExit H1 H2 sMinus T) := by
  unfold finiteUnionInternalExit
  convert ((isOpen_lt continuous_const continuous_time).measurableSet.inter
    (isOpen_lt continuous_time continuous_const).measurableSet).inter
    ((isClosed_frontier.measurableSet.inter H2.isOpen_carrier.measurableSet).preimage
      (((continuous_apply 0).comp continuous_velocity).measurable)) using 1
  ext p
  simp
  tauto

/-- Every restart occurs strictly after the common lower time and inside the larger velocity set. -/
theorem finiteUnionRestartMeasure_ae_valid {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))):
    ∀ᵐ p ∂finiteUnionRestartMeasure A H1 H2 sMinus T nu,
      sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H2.carrier := by
  unfold finiteUnionRestartMeasure
  filter_upwards [ae_restrict_mem
    (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)] with p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.2⟩

/-- The restart measure on valid larger-strip poles is the actual subtype pullback. -/
def finiteUnionRestartPoleMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))):
    Measure (FiniteUnionPole H2 (T : WithTop ℝ)) :=
  (finiteUnionRestartMeasure A H1 H2 sMinus T nu).comap Subtype.val

/-- The genuine union exit is Borel. -/
theorem measurableSet_finiteUnionExitSet (H : FiniteIntervalUnion) (sMinus T : ℝ) :
    MeasurableSet (finiteUnionExitSet H sMinus T) := by
  apply MeasurableSet.union
  · exact (isClosed_eq continuous_time continuous_const).measurableSet.inter
      (isClosed_closure.measurableSet.preimage
        (((continuous_apply 0).comp continuous_velocity).measurable))
  · convert ((isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isOpen_lt continuous_time continuous_const).measurableSet).inter
      (isClosed_frontier.measurableSet.preimage
        (((continuous_apply 0).comp continuous_velocity).measurable)) using 1
    ext p
    simp
    tauto

/-- The pole inclusion is Borel; it does not alter time, position or velocity. -/
theorem measurable_finiteUnionNestedPoleInclusion (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (T : WithTop ℝ) :
    Measurable (finiteUnionNestedPoleInclusion H1 H2 hsub T) :=
  measurable_subtype_coe.subtype_mk

/-- Mapping starting points before an actual measurable mixture equals precomposing its family. -/
theorem nested_bind_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (nu : Measure X) (f : X → Y) (hf : Measurable f)
    (k : Y → Measure Z) (hk : Measurable k) :
    (nu.map f).bind k = nu.bind (k ∘ f) := by
  ext B hB
  rw [Measure.bind_apply hB hk.aemeasurable,
    Measure.bind_apply hB (hk.comp hf).aemeasurable]
  exact lintegral_map' ((Measure.measurable_coe hB).comp hk).aemeasurable hf.aemeasurable

/-- Restriction commutes with the actual measurable measure integral. -/
theorem nested_bind_restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) (k : X → Measure Y) (hk : Measurable k)
    (S : Set Y) (hS : MeasurableSet S) :
    (nu.bind k).restrict S = nu.bind (fun x => (k x).restrict S) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply (hB.inter hS) hk.aemeasurable,
    Measure.bind_apply hB (nested_measurable_family_restrict k hk S hS).aemeasurable]
  simp_all

/-- Actual measure mixtures distribute over sums of measurable measure families. -/
theorem nested_bind_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) (k l : X → Measure Y) (hk : Measurable k) (hl : Measurable l) :
    nu.bind (fun x => k x + l x) = nu.bind k + nu.bind l := by
  ext B hB
  -- Sums of actual measurable measure families are measurable.
  rw [Measure.bind_apply hB ((by fun_prop : Measurable (fun x => k x + l x))).aemeasurable,
    Measure.add_apply, Measure.bind_apply hB hk.aemeasurable,
    Measure.bind_apply hB hl.aemeasurable]
  simp
  exact lintegral_add_left ((Measure.measurable_coe hB).comp hk) _

/-- The finite-horizon pole predicate is Borel in physical coordinates. -/
theorem measurableSet_finiteUnionPole (H : FiniteIntervalUnion) (T : ℝ) :
    MeasurableSet {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} := by
  have ht : {p : Point | (p.time : WithTop ℝ) < T} = {p | p.time < T} := by
    ext p
    exact WithTop.coe_lt_coe
  rw [show {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} =
    {p | (p.time : WithTop ℝ) < T} ∩ {p | p.velocity 0 ∈ H.carrier} from rfl, ht]
  exact (measurableSet_lt continuous_time.measurable measurable_const).inter
    (H.isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Subtype pullback of a measurable physical family remains measurable on a Borel carrier. -/
theorem nested_measurable_family_comap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (k : X → Measure Y) (hk : Measurable k) (S : Set Y) (hS : MeasurableSet S) :
    Measurable (fun x => (k x).comap (Subtype.val : S → Y)) := by
  apply Measure.measurable_measure.mpr
  intro B hB
  rw [funext (fun x =>
        (MeasurableEmbedding.subtype_coe hS).comap_apply (k x) B)]
  exact (Measure.measurable_coe
    ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB)).comp hk

/-- The actual point restart family is Borel, by restriction and subtype pullback. -/
theorem finiteUnionPointRestartPoles_measurable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ):
    Measurable (finiteUnionPointRestartPoles A H1 H2 sMinus T) := nested_measurable_family_comap _
    (nested_measurable_family_restrict _ (finiteUnionExit_measurable A H1 T)
      _ (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)) _
        (measurableSet_finiteUnionPole H2 T)

/-- Subtype pullback commutes with genuine measurable mixtures on a Borel carrier. -/
theorem nested_comap_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) (k : X → Measure Y) (hk : Measurable k)
    (S : Set Y) (hS : MeasurableSet S) :
    (nu.bind k).comap Subtype.val =
      nu.bind (fun x => (k x).comap (Subtype.val : S → Y)) := by
  ext B hB
  rw [(MeasurableEmbedding.subtype_coe hS).comap_apply]
  rw [Measure.bind_apply ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB)
    hk.aemeasurable, Measure.bind_apply hB
      (nested_measurable_family_comap k hk S hS).aemeasurable]
  exact lintegral_congr_ae (Filter.Eventually.of_forall (fun x =>
    ((MeasurableEmbedding.subtype_coe hS).comap_apply (k x) B).symm))

/-- The finite-source restart is exactly the actual measurable integral of point restarts. -/
theorem finiteUnionRestartPoleMeasure_disintegration {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) (nu : Measure (FiniteUnionPole H1 T)):
    finiteUnionRestartPoleMeasure A H1 H2 sMinus T nu =
      nu.bind (finiteUnionPointRestartPoles A H1 H2 sMinus T) := (congrArg (fun μ => μ.comap
    (Subtype.val : FiniteUnionPole H2 (T : WithTop ℝ) → Point)) (nested_bind_restrict nu (finiteUnionExit A H1 T)
    (finiteUnionExit_measurable A H1 T)
    (finiteUnionInternalExit H1 H2 sMinus T)
    (measurableSet_finiteUnionInternalExit H1 H2 sMinus T))).trans (nested_comap_bind nu _
    (nested_measurable_family_restrict _ (finiteUnionExit_measurable A H1 T)
      _ (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)) _
        (measurableSet_finiteUnionPole H2 T))

/-- Component face points remain boundary points of the entire open union. -/
theorem FiniteIntervalUnion.frontier_component_subset (H : FiniteIntervalUnion)
    (i : Fin H.count) : frontier (H.component i).carrier ⊆ frontier H.carrier := by
  intro v hv
  rw [frontier, Set.mem_sdiff, H.isOpen_carrier.interior_eq]
  refine ⟨closure_mono (H.component_subset i) (frontier_subset_closure hv), ?_⟩
  intro hmem
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  by_cases hji : j = i
  · subst j
    exact Set.disjoint_left.mp
      (disjoint_frontier_iff_isOpen.mpr (isOpen_Ioo)) hv hj
  · exact Set.disjoint_left.mp ((H.disjoint (Ne.symm hji)).closure_left (isOpen_Ioo)) (frontier_subset_closure hv) hj

/-- Each interval exit lies on the union's prescribed exit. -/
theorem reconstructionExit_subset_finiteUnionExitSet (H : FiniteIntervalUnion)
    (i : Fin H.count) (sMinus T : ℝ) :
    reconstructionExit (H.component i) sMinus T ⊆ finiteUnionExitSet H sMinus T := by
  intro p hp
  rcases hp with hp | hp
  · refine Or.inl ⟨hp.1, closure_mono (H.component_subset i) ?_⟩
    change p.velocity 0 ∈ closure (Ioo (H.component i).lo (H.component i).hi)
    rw [closure_Ioo (H.component i).ordered.ne]
    exact hp.2
  · refine Or.inr ⟨hp.1, hp.2.1, H.frontier_component_subset i ?_⟩
    change p.velocity 0 ∈ frontier (Ioo (H.component i).lo (H.component i).hi)
    rw [frontier_Ioo (H.component i).ordered]
    simpa using hp.2.2

/-- The componentwise exit is supported on the actual union exit, with no lower-time defect. -/
theorem finiteUnionExit_compl_exit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (sMinus T : ℝ) (e : FiniteUnionPole H T) (he : sMinus ≤ e.1.time):
    finiteUnionExit A H T e (finiteUnionExitSet H sMinus T)ᶜ = 0 := by
  apply le_antisymm _ (zero_le)
  apply (measure_mono (compl_subset_compl.mpr
    (reconstructionExit_subset_finiteUnionExitSet H _ sMinus T))).trans
  exact le_of_eq (strip_exit_probability A
    (H.component (finiteUnionPoleIndex H T e)) sMinus T
    (finiteUnionComponentPole H T e) he).2.1

/-- An interval included in a finite disjoint interval union lies in one component. -/
theorem Interval.exists_component_containing (I : Interval) (H : FiniteIntervalUnion)
    (hsub : I.carrier ⊆ H.carrier) : ∃ j, I.carrier ⊆ (H.component j).carrier := by
  let v := (I.lo + I.hi) / 2
  have hv : v ∈ I.carrier := by
    change I.lo < v ∧ v < I.hi
    dsimp only [v]
    constructor <;> linarith [I.ordered]
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub hv)
  let V : Set ℝ := ⋃ k, ⋃ (_ : k ≠ j), (H.component k).carrier
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo))
  have hd : Disjoint (H.component j).carrier V := by
    apply Set.disjoint_left.mpr
    intro x hx hxV
    obtain ⟨k, hk, hxk⟩ := mem_iUnion.mp hxV |>.imp fun _ h => mem_iUnion.mp h
    exact Set.disjoint_left.mp (H.disjoint hk.symm) hx hxk
  have hc : I.carrier ⊆ (H.component j).carrier ∪ V := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsub hx)
    by_cases hkj : k = j
    · exact Or.inl (hkj ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkj, hk⟩⟩)
  exact ⟨j, IsPreconnected.subset_left_of_subset_union isOpen_Ioo hV hd hc
    ⟨v, hv, hj⟩ isPreconnected_Ioo⟩

/-- Every component of a nested finite union lies in a component of the larger union. -/
theorem FiniteIntervalUnion.component_contained (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (i : Fin H1.count) :
    ∃ j, (H1.component i).carrier ⊆ (H2.component j).carrier :=
  (H1.component i).exists_component_containing H2 ((H1.component_subset i).trans hsub)

/-- Exit measures do not depend on a component representation once membership is certified. -/
theorem finiteUnionExit_component {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (i : Fin H.count) (T : ℝ) (e : StripPole (H.component i) T):
    finiteUnionExit A H T (componentPoleInclusion H i T e) =
      stripExit A (H.component i) T e := by
  unfold finiteUnionExit
  congr 1
  · rw [finiteUnionPoleIndex_inclusion]
  · exact (Subtype.heq_iff_coe_eq
      (fun p => by rw [finiteUnionPoleIndex_inclusion])).2 rfl

/-- Smaller exits lie in the genuine larger closed future slab. -/
theorem nested_exit_ae_larger_slab {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) (e : StripPole H1 T) (he : sMinus ≤ e.1.time):
    ∀ᵐ p ∂stripExit A H1 T e,
      p ∈ reconstructionClosedSlab H2 sMinus T := by
  have hcl : Icc H1.lo H1.hi ⊆ Icc H2.lo H2.hi := by
    have h := closure_mono hsub
    change closure (Ioo H1.lo H1.hi) ⊆ closure (Ioo H2.lo H2.hi) at h
    rwa [closure_Ioo H1.ordered.ne, closure_Ioo H2.ordered.ne] at h
  filter_upwards [stripExitOfRealization_ae_closed_future A H1 _
    (stripEvolution_spec A H1) T e] with p hp
  exact ⟨he.trans hp.1, hp.2.1, hcl hp.2.2⟩

/-- The literal interval exit boundary is Borel in physical coordinates. -/
theorem measurableSet_nestedIntervalExit (H : Interval) (sMinus T : ℝ) :
    MeasurableSet (reconstructionExit H sMinus T) := by
  have hv : Measurable (fun p : Point => p.velocity 0) :=
    ((continuous_apply 0).comp continuous_velocity).measurable
  exact ((measurableSet_eq_fun continuous_time.measurable measurable_const).inter
    (measurableSet_Icc.preimage hv)).union
    ((measurableSet_lt measurable_const continuous_time.measurable).inter
      ((measurableSet_lt continuous_time.measurable measurable_const).inter
        ((measurableSet_eq_fun hv measurable_const).union
          (measurableSet_eq_fun hv measurable_const))))

/-- The actual larger exit measure is the smaller outer exit plus its actual internal restart. -/
theorem nestedIntervalExit_identity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time):
    stripExit A H2 T (nestedPoleInclusion H1 H2 hsub T e) =
      (stripExit A H1 T e).restrict (reconstructionExit H2 sMinus T) +
        nestedIntervalRestartExit A H1 H2 sMinus T e := by
  apply nested_physical_measure_eq univ isOpen_univ
    (Filter.Eventually.of_forall (fun _ => mem_univ _))
    (Filter.Eventually.of_forall (fun _ => mem_univ _))
  intro f _ _
  rw [integral_add_measure (nestedProbe_integrable A f _)
    (nestedProbe_integrable A f _)]
  -- Every compact probe satisfies the literal larger-exit equals outer-exit plus restart
  -- identity.
  -- The larger strip's genuine homogeneous exit potential restricts to the smaller equation.
  -- The potential and all its regularity and bounds are produced internally from reconstruction.
  obtain ⟨u, hc, hb, htrace, hrep, hid⟩ : ∃ u ,
        ContinuousOn u (reconstructionClosedSlab H2 sMinus T) ∧
        (∃ C , 0 ≤ C ∧ ∀ p ∈ reconstructionClosedSlab H2 sMinus T, |u p| ≤ C) ∧
        EqOn u (exitProbePhysical f) (reconstructionExit H2 (sMinus - 1) T) ∧
        (∀ ep , sMinus ≤ ep.1.time →
          u ep.1 = ∫ p, exitProbePhysical f p ∂stripExit A H2 T ep) ∧
        (∫ p, exitProbePhysical f p ∂stripExit A H2 T
          (nestedPoleInclusion H1 H2 hsub T e)) =
            ∫ p, u p ∂stripExit A H1 T e := by
    have ht := WithTop.coe_lt_coe.mp e.2.1
    -- The actual reconstruction of a compact probe has a uniform closed-slab bound and
    -- the actual exit representation at every pole in that slab.
    obtain ⟨u, hu, hop, hc, ⟨C, hC, hb⟩, htrace, hrep⟩ : ∃ u : Point → ℝ,
            IsKineticC112On u (reconstructionStrip H2 (sMinus - 1) T) ∧
            (∀ p ∈ reconstructionStrip H2 (sMinus - 1) T, forwardScalarOperator A.a u p = 0) ∧
            ContinuousOn u (reconstructionClosedSlab H2 sMinus T) ∧
            (∃ C , 0 ≤ C ∧ ∀ p ∈ reconstructionClosedSlab H2 sMinus T, |u p| ≤ C) ∧
            EqOn u (exitProbePhysical f) (reconstructionExit H2 (sMinus - 1) T) ∧
            (∀ e , sMinus ≤ e.1.time →
              u e.1 = ∫ p, exitProbePhysical f p ∂stripExit A H2 T e) := by
        let E := stripEvolution A H2
        have hE := stripEvolution_spec A H2
        have hphi := exitProbePhysical_isKineticC112On f
          (reconstructionStrip H2 (sMinus - 1) T) (isOpen_reconstructionStrip H2 _ T)
        obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
        have hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H2 (sMinus - 1) T,
            |exitProbePhysical f p| ≤ M ∧
              |forwardScalarOperator A.a (exitProbePhysical f) p| ≤ M := ⟨M, fun p _ => hM p⟩
        obtain ⟨u, hform, hu, hop, hc, htrace⟩ := strip_bounded_source_reconstruction A H2 E hE (sMinus - 1) T (exitProbePhysical f) hphi
            (exitProbePhysical_continuous_compact f).1.continuousOn hb
        let p : Point := ⟨sMinus, 0, fun _ => (H2.lo + H2.hi) / 2⟩
        have hv : p.velocity 0 ∈ H2.carrier := by
          change H2.lo < (H2.lo + H2.hi) / 2 ∧ (H2.lo + H2.hi) / 2 < H2.hi
          constructor <;> linarith [H2.ordered]
        let e : StripPole H2 (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr (he.trans ht), hv⟩
        have he : sMinus - 1 < e.1.time := by linarith
        refine ⟨u, nested_raw_isKineticC112On (isOpen_reconstructionStrip H2 _ T) hu,
          hop, hc.mono (reconstructionClosedSlab_subset_strip_union_exit H2 he),
          reconstruction_uniform_bound H2 E A (sMinus - 1) T e he
          (exitProbePhysical f) u hphi hb hform hc, htrace, ?_⟩
        intro ep hep
        have hvalue := stripExitOfRealization_probe_integral A H2 E hE T ep f
        have hformula := hform ep (by linarith)
        rw [integral_neg] at hformula
        change (∫ p, exitProbePhysical f p ∂stripExit A H2 T ep) =
          exitProbePhysical f ep.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
            ∂stripGreenOfKernel H2 E.2 T ep at hvalue
        linarith
    have hi : reconstructionStrip H1 sMinus T ⊆ reconstructionStrip H2 (sMinus - 1) T := fun p hp => ⟨by linarith [hp.1], hp.2.1, hsub hp.2.2⟩
    have hclosed : reconstructionStrip H1 sMinus T ∪ reconstructionExit H1 sMinus T ⊆
        reconstructionClosedSlab H2 sMinus T := by
      intro p hp
      refine ⟨?_, nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T hp⟩
      rcases hp with hp | hp
      · exact hp.1.le
      · rcases hp with hp | hp
        · rw [hp.1]; exact (he.trans ht).le
        · exact hp.1.le
    have hbound : ∃ M , ∀ p ∈ reconstructionStrip H1 sMinus T,
        |u p| ≤ M ∧ |forwardScalarOperator A.a u p| ≤ M := by
      refine ⟨C, fun p hp => ⟨hb p (hclosed (Or.inl hp)), ?_⟩⟩
      grind
    have hid := strip_identity_C112 A H1 sMinus T
      e he u ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
        fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
        hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
        hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩ (hc.mono hclosed) hbound
    have hz : (forwardScalarOperator A.a u) =ᵐ[
        stripGreen A H1 T e] fun _ => 0 := by
      filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
        (stripEvolution A H1).2 T e,
        reconstruction_green_ae_time_gt H1 (stripEvolution A H1).2 T e]
        with p hp hpt
      apply hop
      exact hi ⟨he.trans hpt, hp⟩
    rw [integral_congr_ae hz, integral_zero, sub_zero] at hid
    refine ⟨u, hc, ⟨C, hC, hb⟩, htrace, hrep, ?_⟩
    rw [← hrep (nestedPoleInclusion H1 H2 hsub T e) he.le]
    exact hid
  let μ := stripExit A H1 T e
  let τ := nestedIntervalRestartPoles A H1 H2 sMinus T e
  -- Continuity and a proved uniform bound on the actual supporting slab imply integrability.
  have nestedSlab_integrable : Integrable u μ := by
    obtain ⟨C, -, hC⟩ := hb
    -- The literal finite physical slab is closed.
    have hm := hc.aestronglyMeasurable ((isClosed_le continuous_const continuous_time).inter
          ((isClosed_le continuous_time continuous_const).inter (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity)))).measurableSet
      (μ := μ)
    rw [Measure.restrict_eq_self_of_ae_mem (nested_exit_ae_larger_slab A H1 H2 hsub sMinus T e he.le)] at hm
    apply Integrable.mono' (integrable_const C) hm
    filter_upwards [(nested_exit_ae_larger_slab A H1 H2 hsub sMinus T e he.le)] with p hp
    simp_all
  have hi := nestedSlab_integrable
  have houter : (∫ p, u p ∂μ.restrict (reconstructionExit H2 sMinus T)) =
      ∫ p, exitProbePhysical f p ∂μ.restrict (reconstructionExit H2 sMinus T) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_nestedIntervalExit H2 sMinus T)] with p hp
    apply htrace
    rcases hp with hp | hp
    · tauto
    · exact Or.inr ⟨by linarith [hp.1], hp.2⟩
  have hmap : (∫ p, u p ∂μ.restrict (nestedIntervalInternalExit H1 H2 sMinus T)) =
      ∫ ep, u ep.1 ∂τ := by
    rw [← nestedIntervalRestartPoles_map A H1 H2 sMinus T e]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H2 T)).integral_map u
  have hvalues : (∫ ep, u ep.1 ∂τ) = ∫ ep,
      ∫ p, exitProbePhysical f p ∂stripExit A H2 T ep ∂τ := by
    apply integral_congr_ae
    -- Genuine restart poles retain the strict lower-time support of the internal face.
    filter_upwards [(by
        have ht : ∀ᵐ p ∂(stripExit A H1 T e).restrict
            (nestedIntervalInternalExit H1 H2 sMinus T), sMinus < p.time := by
          filter_upwards [ae_restrict_mem
            (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] with p hp
          exact hp.1
        rw [← nestedIntervalRestartPoles_map A H1 H2 sMinus T e] at ht
        exact ((MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H2 T)).ae_map_iff).mp ht)] with ep hep
    exact hrep ep hep.le
  -- With strict open-strip pole support the actual smaller exit splits into outer and internal
  -- exits.
  exact hid.trans ((congrArg (fun ρ => ∫ p, u p ∂ρ)
    (by
        let μ := stripExit A H1 T e
        have hm : ∀ᵐ p ∂μ, p ∈ reconstructionExit H1 sMinus T := by
          rw [ae_iff]
          exact (strip_exit_probability A H1 sMinus T e he.le).2.1
        have heq : (reconstructionExit H2 sMinus T)ᶜ =ᵐ[μ]
            nestedIntervalInternalExit H1 H2 sMinus T := by
          filter_upwards [hm] with p hp
          -- On a smaller interval exit, being outside the larger exit is exactly being internal.
          exact propext (by
              have hc := nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T (Or.inr hp)
              constructor
              · intro hn
                rcases hp with hp | hp
                · exact False.elim (hn (Or.inl ⟨hp.1, hc.2⟩))
                · refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
                  have hl : p.velocity 0 ≠ H2.lo := fun hl => hn (Or.inr ⟨hp.1, hp.2.1, Or.inl hl⟩)
                  exact ⟨lt_of_le_of_ne hc.2.1 hl.symm, lt_of_le_of_ne hc.2.2 (fun hh => hn (Or.inr ⟨hp.1, hp.2.1, Or.inr hh⟩))⟩
              · intro hs hn
                rcases hn with hn | hn
                · exact (ne_of_lt hs.2.1) hn.1
                · rcases hn.2.2 with hv | hv
                  · exact (ne_of_gt hs.2.2.2.1) hv
                  · exact (ne_of_lt hs.2.2.2.2) hv)
        have hs := μ.restrict_add_restrict_compl (measurableSet_nestedIntervalExit H2 sMinus T)
        rw [Measure.restrict_congr_set heq] at hs
        exact hs.symm)).trans ((integral_add_measure
    (hi.restrict )
    (hi.restrict )).trans (congrArg₂ (· + ·) houter
    (hmap.trans (hvalues.trans (nested_integral_bind τ (stripExit A H2 T)
    (stripExit_measurable A H2 T) (exitProbePhysical f)
    (nestedProbe_integrable A f
      (nestedIntervalRestartExit A H1 H2 sMinus T e))).symm)))))

/-- The certified component pole inclusion is measurable in the existing subtype carrier. -/
theorem measurable_componentPoleInclusion (H : FiniteIntervalUnion) (i : Fin H.count)
    (T : WithTop ℝ) : Measurable (componentPoleInclusion H i T) :=
  measurable_subtype_coe.subtype_mk

/-- On the closure of a component, union interior membership is precisely component membership. -/
theorem FiniteIntervalUnion.mem_carrier_on_component_closure (H : FiniteIntervalUnion)
    (i : Fin H.count) {v : ℝ} (hv : v ∈ closure (H.component i).carrier) :
    v ∈ H.carrier ↔ v ∈ (H.component i).carrier := by
  constructor
  · intro hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    by_cases hji : j = i
    · grind
    · exact False.elim (Set.disjoint_left.mp
        ((H.disjoint (Ne.symm hji)).closure_left (isOpen_Ioo)) hv hj)
  · intro hm
    exact H.component_subset i hm

/-- The actual union restart on a component is the image of that component's actual restart. -/
theorem finiteUnionPointRestartPoles_component {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (i : Fin H1.count) (j : Fin H2.count) (hsub : (H1.component i).carrier ⊆ (H2.component j).carrier) (sMinus T : ℝ) (e : StripPole (H1.component i) T) (he : sMinus < e.1.time):
    finiteUnionPointRestartPoles A H1 H2 sMinus T
      (componentPoleInclusion H1 i T e) =
      (nestedIntervalRestartPoles A
        (H1.component i) (H2.component j) sMinus T e).map (componentPoleInclusion H2 j T) := by
  apply MeasurableEmbedding.map_injective (MeasurableEmbedding.subtype_coe
    (measurableSet_finiteUnionPole H2 T))
  have hback : ((nestedIntervalRestartPoles A
      (H1.component i) (H2.component j) sMinus T e).map
        (componentPoleInclusion H2 j T)).map Subtype.val =
      (stripExit A (H1.component i) T e).restrict
        (nestedIntervalInternalExit (H1.component i) (H2.component j) sMinus T) := by
    rw [Measure.map_map measurable_subtype_coe (measurable_componentPoleInclusion H2 j T)]
    exact nestedIntervalRestartPoles_map A
      (H1.component i) (H2.component j) sMinus T e
  have hrestrict : (stripExit A (H1.component i) T e).restrict
      (finiteUnionInternalExit H1 H2 sMinus T) =
      (stripExit A (H1.component i) T e).restrict
        (nestedIntervalInternalExit (H1.component i) (H2.component j) sMinus T) := by
    apply Measure.restrict_congr_set
    have hp : ∀ᵐ p ∂stripExit A (H1.component i) T e,
        p ∈ reconstructionExit (H1.component i) sMinus T := by
      rw [ae_iff]
      exact (strip_exit_probability A (H1.component i) sMinus T e he.le).2.1
    filter_upwards [hp] with p hp
    -- At a smaller component exit, the union internal boundary is the same interval internal face.
    exact propext (by
        have hv := (nested_strip_union_exit_subset_closed (H1.component i) (H2.component j)
          hsub sMinus T (Or.inr hp)).2
        have hcl : p.velocity 0 ∈ closure (H2.component j).carrier := by
          change p.velocity 0 ∈ closure (Ioo (H2.component j).lo (H2.component j).hi)
          rwa [closure_Ioo (H2.component j).ordered.ne]
        have hm := H2.mem_carrier_on_component_closure j hcl
        rcases hp with hp | hp
        · constructor <;> intro hs <;> exact False.elim ((ne_of_lt hs.2.1) hp.1)
        · constructor
          · intro hs
            exact ⟨hs.1, hs.2.1, hp.2.2, hm.mp hs.2.2.2⟩
          · intro hs
            refine ⟨hs.1, hs.2.1, ?_, hm.mpr hs.2.2.2⟩
            apply H1.frontier_component_subset i
            change p.velocity 0 ∈ frontier (Ioo (H1.component i).lo (H1.component i).hi)
            rw [frontier_Ioo (H1.component i).ordered]
            simpa using hs.2.2.1)
  -- Returning point restart poles to physical coordinates recovers the literal restricted exit.
  have finiteUnionPointRestartPoles_map : (finiteUnionPointRestartPoles A H1 H2 sMinus T (componentPoleInclusion H1 i T e)).map Subtype.val =
        (finiteUnionExit A H1 T (componentPoleInclusion H1 i T e)).restrict
          (finiteUnionInternalExit H1 H2 sMinus T) := by
    refine (map_comap_subtype_coe (measurableSet_finiteUnionPole H2 T) _).trans ?_
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ae_restrict_mem
      (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)] with p hp
    exact ⟨WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2.2⟩
  exact (finiteUnionPointRestartPoles_map).trans
      ((congrArg (fun μ => μ.restrict
        (finiteUnionInternalExit H1 H2 sMinus T)) (finiteUnionExit_component A H1 i T e)).trans (hrestrict.trans hback.symm))

end KineticAleksandrovChallenge
