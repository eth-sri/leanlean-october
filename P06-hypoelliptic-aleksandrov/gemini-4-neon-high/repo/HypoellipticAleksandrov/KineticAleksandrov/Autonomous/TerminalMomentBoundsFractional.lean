module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsPhysicalOperator
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusDirectional
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE

variable (E : FullSpaceEvolution) (z : Z) (T : ℝ) (g : Z → ℝ)

section
open HypoellipticAleksandrov Parabolic SectionTwo Evolution MeasureTheory Set Filter
section
variable (hg : Measurable g)
include hg

/-- On the open source time interval, the stationary source integral is the physical kernel
  action. -/
theorem duhamelIntegrand_physical {s : ℝ} (hs : 0 < s) (hsT : s < T) :
    duhamelIntegrand E.2
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => g (nativeToXV (q.position, q.velocity))))
      ⟨0, fun _ => z.2, fun _ => z.1⟩ s =
      ∫ w, g w ∂kernelXV E (Real.toNNReal s) z := by
  rw [duhamelIntegrand, dite_eq_left ⟨hs.le, by simp [movingDomain, autonomousWholeDomain,
    translateSet]⟩, duhamelSourceIntegral]
  rw [kernelXV, integral_map nativeToXV_measurable.aemeasurable hg.aestronglyMeasurable]
  have hq : (⟨(0, (s, ((fun _ : Fin 1 => z.2), (fun _ : Fin 1 => z.1)))),
      hs.le, by simp [movingDomain, autonomousWholeDomain, translateSet], by trivial⟩ :
        EvolutionQuery autonomousWholeDomain (fun _ => 0)) =
      wholeQuery (Real.toNNReal s) z := by
    apply Subtype.ext
    simp only [wholeQuery, wholeSpaceQuery, Real.coe_toNNReal s hs.le]
  rw [← hq]
  apply integral_congr_ae
  filter_upwards with w
  rw [indicator_of_mem]
  exact ⟨hsT, by simp [movingDomain, autonomousWholeDomain, translateSet]⟩

/-- Stationary Duhamel potentials are literal iterated physical kernel integrals. -/
theorem duhamelPotential_physical :
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => g (nativeToXV (q.position, q.velocity))))
      ⟨0, fun _ => z.2, fun _ => z.1⟩ =
      ∫ t in Ioc 0 T, ∫ w, g w ∂kernelXV E (Real.toNNReal t) z := by
  unfold duhamelPotential
  apply setIntegral_congr_ae measurableSet_Ioc
  filter_upwards [volume.ae_ne T] with t ht hmem
  exact duhamelIntegrand_physical E z T g hg hmem.1 (lt_of_le_of_ne hmem.2 ht)

/-- An integrable stationary test has the actual occupation measure as its Duhamel integral. -/
theorem duhamelPotential_physical_occupation
    (hgi : Integrable g (physicalOccupationMeasure E z T)) :
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => g (nativeToXV (q.position, q.velocity))))
      ⟨0, fun _ => z.2, fun _ => z.1⟩ =
      ∫ w, g w ∂physicalOccupationMeasure E z T := by
  rw [duhamelPotential_physical E z T g hg,
    ← physicalOccupationMeasure_integral E z T g hgi]
end

end

section
open HypoellipticAleksandrov Parabolic SectionTwo Evolution MeasureTheory Set
/-- Compact physical C² tests satisfy the actual occupation Green identity.
The source term and terminal kernel use the same explicit native-to-physical exchange. -/
theorem fullspace_physical_green_compact_c2
    (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (f : Z → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (z : Z) (T : NNReal) (hT : 0 < (T : ℝ)) :
    (∫ w, physicalSpatialOperator A.a f w ∂physicalOccupationMeasure E z T) =
      (∫ w, f w ∂kernelXV E T z) - f z := by
  let F := physicalCompactDatum f hf.continuous hc
  have hh := fullspace_green_spatial_compact_c2 hH hlam hLam A E hE T F
    (physicalCompactDatum_contDiff f hf hc) (physicalCompactDatum_hasCompactSupport f _ hc)
    ⟨0, fun _ => z.2, fun _ => z.1⟩ hT
  have hL := physicalSpatialOperator_continuous_compact A f hf hc
  have hLi := physicalSpatialOperator_occupation_integrable A f hf hc E z T
  have heSource :
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) (fun q => F (q.position, q.velocity)) q)) =
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -physicalSpatialOperator A.a f (nativeToXV (q.position, q.velocity)))) := by
    congr 1
    funext q
    exact congrArg Neg.neg (physicalSpatialOperator_eq_native A.a f q)
  rw [heSource, duhamelPotential_physical_occupation E z T
    (fun w => -physicalSpatialOperator A.a f w) hL.1.measurable.neg hLi.neg,
    integral_neg] at hh
  have heTerminal := integral_map nativeToXV_measurable.aemeasurable
    (hf.continuous.measurable.aestronglyMeasurable (μ := kernelXV E T z))
  change (∫ w, f w ∂kernelXV E T z) =
    ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery T z) at heTerminal
  change -(∫ w, physicalSpatialOperator A.a f w ∂physicalOccupationMeasure E z T) =
    f z - ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery T z) at hh
  rw [← heTerminal] at hh
  linarith only [hh]
end

section
open HypoellipticAleksandrov.Parabolic
/-- Quadratic velocity moment with its sharp diffusion correction. -/
def velocitySecondBarrier (Lam v0 tau : ℝ) (p : Point) : ℝ :=
  (p.velocity 0-v0)^2+2*Lam*(tau-p.time)

/-- Quadratic transported position moment with its integrated diffusion correction. -/
def positionSecondBarrier (Lam X0 tau : ℝ) (p : Point) : ℝ :=
  (p.position 0-X0+(tau-p.time)*p.velocity 0)^2+
    (2/3 : ℝ)*Lam*(tau-p.time)^3

/-- Terminal velocity data of the quadratic polynomial. -/
theorem velocitySecondBarrier_terminal (Lam v0 : ℝ) (p : Point) :
    velocitySecondBarrier Lam v0 p.time p = (p.velocity 0-v0)^2 := by
  simp only [velocitySecondBarrier, sub_self, mul_zero, add_zero]

/-- Terminal position data of the quadratic polynomial. -/
theorem positionSecondBarrier_terminal (Lam X0 : ℝ) (p : Point) :
    positionSecondBarrier Lam X0 p.time p = (p.position 0-X0)^2 := by
  simp only [positionSecondBarrier, sub_self, zero_mul, add_zero, zero_pow
    (by norm_num : (3 : ℕ) ≠ 0), mul_zero]

section
variable (a : ℝ → ℝ → ℝ)

/-- Exact quadratic velocity computation for the physical kinetic operator. -/
theorem velocitySecondBarrier_operator (Lam v0 tau : ℝ)
    (p : Point) :
    forwardScalarOperator a (velocitySecondBarrier Lam v0 tau) p =
      -2*(Lam-a (p.position 0) (p.velocity 0)) := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  have ht : deriv (fun s => velocitySecondBarrier Lam v0 tau
      ⟨s, p.position, p.velocity⟩) p.time = -2*Lam := by
    apply HasDerivAt.deriv
    convert (hasDerivAt_const p.time ((p.velocity 0-v0)^2)).add
      (((hasDerivAt_const p.time tau).sub (hasDerivAt_id p.time)).const_mul
        (2*Lam)) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  have hx : deriv (fun x => velocitySecondBarrier Lam v0 tau
      ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) = 0 := by
    change deriv (fun _ : ℝ => (p.velocity 0-v0)^2+2*Lam*(tau-p.time)) _ = 0
    exact deriv_const _ _
  have hv : deriv (fun v => velocitySecondBarrier Lam v0 tau
      ⟨p.time, p.position, fun _ => v⟩) = fun v => 2*(v-v0) := by
    funext v
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id v).sub_const v0).fun_pow 2).add_const
      (2*Lam*(tau-p.time)) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  rw [kineticTimeDerivative, ht, hx, hv]
  have hvv : deriv (fun v : ℝ => 2*(v-v0)) (p.velocity 0) = 2 := by
    simpa using
      (((hasDerivAt_id (p.velocity 0)).sub_const v0).const_mul 2).deriv
  rw [hvv]
  ring

/-- Exact quadratic position computation; transport cancels the time derivative. -/
theorem positionSecondBarrier_operator (Lam X0 tau : ℝ)
    (p : Point) :
    forwardScalarOperator a (positionSecondBarrier Lam X0 tau) p =
      -2*(Lam-a (p.position 0) (p.velocity 0))*(tau-p.time)^2 := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  have ht : deriv (fun s => positionSecondBarrier Lam X0 tau
      ⟨s, p.position, p.velocity⟩) p.time =
      -2*(p.position 0-X0+(tau-p.time)*p.velocity 0)*p.velocity 0-
        2*Lam*(tau-p.time)^2 := by
    have hs := (hasDerivAt_const p.time tau).sub (hasDerivAt_id p.time)
    apply HasDerivAt.deriv
    convert ((hs.mul_const (p.velocity 0)).const_add (p.position 0-X0)).fun_pow 2 |>.add
      ((hs.fun_pow 3).const_mul ((2/3 : ℝ)*Lam)) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  have hx : deriv (fun x => positionSecondBarrier Lam X0 tau
      ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) =
      2*(p.position 0-X0+(tau-p.time)*p.velocity 0) := by
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id (p.position 0)).sub_const X0).add_const
      ((tau-p.time)*p.velocity 0)).fun_pow 2 |>.add_const
        ((2/3 : ℝ)*Lam*(tau-p.time)^3) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  have hv : deriv (fun v => positionSecondBarrier Lam X0 tau
      ⟨p.time, p.position, fun _ => v⟩) =
      fun v => 2*(p.position 0-X0+(tau-p.time)*v)*(tau-p.time) := by
    funext v
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id v).const_mul (tau-p.time)).const_add
      (p.position 0-X0)).fun_pow 2 |>.add_const
        ((2/3 : ℝ)*Lam*(tau-p.time)^3) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  have hvv : deriv (fun v => 2*(p.position 0-X0+(tau-p.time)*v)*(tau-p.time))
      (p.velocity 0) = 2*(tau-p.time)^2 := by
    apply HasDerivAt.deriv
    convert ((((hasDerivAt_id (p.velocity 0)).const_mul (tau-p.time)).const_add
      (p.position 0-X0)).const_mul 2).mul_const (tau-p.time) using 1 <;>
      ((try funext s); (try dsimp [velocitySecondBarrier, positionSecondBarrier]); all_goals ring)
  rw [kineticTimeDerivative, ht, hx, hv, hvv]
  ring

/-- The velocity polynomial is a supersolution under the pointwise upper bound. -/
theorem velocitySecondBarrier_operator_nonpos
    (Lam v0 tau : ℝ) (p : Point) (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (velocitySecondBarrier Lam v0 tau) p ≤ 0 := by
  rw [velocitySecondBarrier_operator]
  nlinarith only [ha]

/-- The position polynomial is a supersolution under the same upper bound. -/
theorem positionSecondBarrier_operator_nonpos
    (Lam X0 tau : ℝ) (p : Point) (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (positionSecondBarrier Lam X0 tau) p ≤ 0 := by
  rw [positionSecondBarrier_operator]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

end

/-- Starting-point quadratic velocity value has the exact source constant. -/
theorem velocitySecondBarrier_start (Lam X0 v0 T : ℝ) :
    velocitySecondBarrier Lam v0 T ⟨0, fun _ => X0, fun _ => v0⟩ = 2*Lam*T := by
  simp only [velocitySecondBarrier, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_add, sub_zero]

/-- Starting-point quadratic position value has the integrated diffusion time power. -/
theorem positionSecondBarrier_start (Lam X0 v0 T : ℝ) :
    positionSecondBarrier Lam X0 T ⟨0, fun _ => X0, fun _ => v0⟩ =
      v0^2*T^2+(2/3 : ℝ)*Lam*T^3 := by
  simp only [positionSecondBarrier, sub_self, zero_add, sub_zero]
  ring

section
variable {Lam : ℝ} (hLam : 0 ≤ Lam)
include hLam

/-- Velocity second-moment barrier is nonnegative on its terminal past. -/
theorem velocitySecondBarrier_nonneg
    (v0 tau : ℝ) (p : Point) (ht : p.time ≤ tau) :
    0 ≤ velocitySecondBarrier Lam v0 tau p := by
  dsimp [velocitySecondBarrier]
  have hs := sub_nonneg.mpr ht
  positivity

/-- Position second-moment barrier is nonnegative on the same past. -/
theorem positionSecondBarrier_nonneg
    (X0 tau : ℝ) (p : Point) (ht : p.time ≤ tau) :
    0 ≤ positionSecondBarrier Lam X0 tau p := by
  dsimp [positionSecondBarrier]
  have hs := sub_nonneg.mpr ht
  positivity
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- Raw coordinate smoothness of the quadratic velocity barrier. -/
theorem velocitySecondBarrier_raw_smooth (Lam v0 tau : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (velocitySecondBarrier Lam v0 tau ∘ terminalPhysicalPoint)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Vec 1 × Vec 1) =>
    (q.2.1 0-v0)^2+2*Lam*(tau-q.1))
  fun_prop

/-- Raw coordinate smoothness of the quadratic position barrier. -/
theorem positionSecondBarrier_raw_smooth (Lam X0 tau : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (positionSecondBarrier Lam X0 tau ∘ terminalPhysicalPoint)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Vec 1 × Vec 1) =>
    (q.2.2 0-X0+(tau-q.1)*q.2.1 0)^2+(2/3:ℝ)*Lam*(tau-q.1)^3)
  fun_prop

section
variable (W : Point → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) (rawLift W))
include hW

/-- Raw smoothness supplies global continuity on the native point carrier. -/
theorem terminal_raw_continuous : Continuous W :=
  hW.continuous.comp (KineticPoint.homeomorphProd 1).continuous_toFun

/-- Raw smoothness supplies all comparison slices. -/
theorem terminal_raw_regular (p : Point) : IsSliceRegularAt W p := by
  apply IsSliceRegularAt.of_contDiffAt
  exact (hW.of_le (by norm_num)).contDiffAt
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set MeasureTheory Filter HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal Topology
section
variable (g : EvolutionAmbientState 1 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (N : ℕ)
include hg N

/-- A smooth polynomial times the conservation cutoff is an actual bounded datum. -/
def momentCutoff : BoundedBorel (EvolutionAmbientState 1) := by
  have hs := hg.mul (conservationDatum_smoothCompact N 0).1
  have hc : HasCompactSupport (fun x => g x * conservationDatum N x) :=
    (conservationDatum_smoothCompact N 0).2.1.mul_left
  refine ⟨fun x => g x * conservationDatum N x, hs.continuous.measurable, ?_⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs.continuous
  exact ⟨max C 0, le_max_right _ _, fun x =>
    (show |g x * conservationDatum N x| ≤ C from
      by simpa only [Real.norm_eq_abs] using hC x).trans (le_max_left _ _)⟩

/-- The compact polynomial truncation is admitted by the realization. -/
theorem momentCutoff_smoothCompact (tau : ℝ) :
    IsSmoothCompactTerminalDatum autonomousWholeDomain (fun _ => 0) tau
      (momentCutoff g hg N) := by
  refine ⟨hg.mul (conservationDatum_smoothCompact N tau).1,
    (conservationDatum_smoothCompact N tau).2.1.mul_left, ?_⟩
  exact tsupport_mul_subset_right.trans (conservationDatum_smoothCompact N tau).2.2

end

/-- Each fixed point eventually lies in the unit region of both coordinate cutoffs. -/
theorem conservationDatum_eventually_one (x : EvolutionAmbientState 1) :
    ∀ᶠ N : ℕ in atTop, conservationDatum N x = 1 := by
  have h1 : ∀ᶠ N : ℕ in atTop, ‖x.1‖ ≤ (N : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x.1‖).mono fun N h => by linarith
  have h2 : ∀ᶠ N : ℕ in atTop, ‖x.2‖ ≤ (N : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x.2‖).mono fun N h => by linarith
  filter_upwards [h1, h2] with N hN1 hN2
  change zCutoffN 1 N x.1 * zCutoffN 1 N x.2 = 1
  rw [zCutoffN_eq_one hN1, zCutoffN_eq_one hN2, one_mul]

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
include Lam hlam hE

/-- Comparison bounds the integral of every actual compact polynomial test. -/
theorem momentCutoff_integral_le
    (g : EvolutionAmbientState 1 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (W : Point → ℝ) (hc : Continuous W) (hr : ∀ p, IsSliceRegularAt W p)
    (tau : ℝ) (hn : ∀ p, p.time ≤ tau → 0 ≤ W p)
    (hop : ∀ p, p.time ≤ tau →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) W p ≤ 0)
    (ht : ∀ p, p.time = tau → g (p.position, p.velocity) = W p)
    (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) (hq : q.1.2.1 = tau) (N : ℕ) :
    ∫ x, momentCutoff g hg N x ∂E.2.master q ≤
      W ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ := by
  obtain ⟨u, hu, hrep, -⟩ := hE.1 tau (momentCutoff g hg N)
    (momentCutoff_smoothCompact g hg N tau)
  let state : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
    ⟨q.1.2.2, q.2.2⟩
  have horder := hq ▸ q.2.1
  have he := integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
    q.1.1 tau horder state (momentCutoff g hg N) (momentCutoff g hg N).measurable
  have hi := hE.2.1 q.1.1 tau horder state (terminalStateDatum (momentCutoff g hg N))
  have huq : u ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ =
      ∫ x, momentCutoff g hg N x ∂E.2.master q := by
    have hquery : evolutionQueryOfState autonomousWholeDomain (fun _ => 0)
        q.1.1 tau horder state = q := by
      apply Subtype.ext
      change (q.1.1, tau, q.1.2.2) = q.1
      rw [← hq]
    rw [hquery] at he
    exact (hrep q.1.1 horder state).trans (hi.trans he.symm)
  rw [← huq]
  apply terminal_polynomial_comparison hlam A tau _ u W hu hc hr hn hop
    (fun p hp => ?_) _ horder
  change g (p.position, p.velocity) * conservationDatum N (p.position, p.velocity) ≤ W p
  rw [ht p hp]
  exact (mul_le_mul_of_nonneg_left (conservationDatum_bounds N _).2 (hn p hp.le)).trans
    (by rw [mul_one])

/-- Fatou transfers compact polynomial comparison to the unbounded terminal moment. -/
theorem terminal_polynomial_lintegral_le
    (g : EvolutionAmbientState 1 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : ∀ x, 0 ≤ g x)
    (W : Point → ℝ) (hc : Continuous W) (hr : ∀ p, IsSliceRegularAt W p)
    (tau : ℝ) (hn : ∀ p, p.time ≤ tau → 0 ≤ W p)
    (hop : ∀ p, p.time ≤ tau →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) W p ≤ 0)
    (ht : ∀ p, p.time = tau → g (p.position, p.velocity) = W p)
    (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) (hq : q.1.2.1 = tau) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂E.2.master q) ≤
      ENNReal.ofReal (W ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩) := by
  let f := fun N x => ENNReal.ofReal (momentCutoff g hg N x)
  have hlim (x) : liminf (fun N => f N x) atTop = ENNReal.ofReal (g x) := by
    have he : (fun N => f N x) =ᶠ[atTop] fun _ => ENNReal.ofReal (g x) := by
      filter_upwards [conservationDatum_eventually_one x] with N hN
      change ENNReal.ofReal (g x * conservationDatum N x) = _
      rw [hN, mul_one]
    rw [Filter.liminf_congr he, liminf_const]
  rw [← lintegral_congr hlim]
  apply (lintegral_liminf_le (fun N => (momentCutoff g hg N).measurable.ennreal_ofReal)).trans
  refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
  apply (Filter.Eventually.of_forall (fun N => ?_)).frequently
  let : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  have hfi : Integrable (momentCutoff g hg N) (E.2.master q) :=
    boundedBorel_integrable (momentCutoff g hg N) _
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall
    (fun x => by
      exact mul_nonneg (hg0 x) (conservationDatum_bounds N x).1))]
  exact ENNReal.ofReal_le_ofReal (momentCutoff_integral_le hlam A E hE g hg W hc hr
    tau hn hop ht q hq N)

/-- The actual velocity terminal moment, with the polynomial's sharp start value. -/
theorem kernelXV_velocity_2_moment
    (z : Z) (T : NNReal) :
    (∫⁻ w, ENNReal.ofReal ((w.2-z.2)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*Lam*(T : ℝ)) := by
  have hLam := (hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2
  let W := velocitySecondBarrier Lam z.2 T ∘ terminalPhysicalPoint
  let g := fun x : EvolutionAmbientState 1 => (x.1 0-z.2)^2
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by dsimp only [g]; fun_prop
  have hw := velocitySecondBarrier_raw_smooth Lam z.2 T
  have h := terminal_polynomial_lintegral_le hlam A E hE g hg
    (fun x => sq_nonneg _) W (terminal_raw_continuous W hw)
    (terminal_raw_regular W hw) T
    (fun p hp => velocitySecondBarrier_nonneg hLam z.2 T (terminalPhysicalPoint p) hp)
    (fun p hp => by
      rw [terminalPhysicalPoint_operator]
      exact velocitySecondBarrier_operator_nonpos A.a Lam z.2 T (terminalPhysicalPoint p)
        (A.bounds _ _).2)
    (fun p hp => by
      dsimp only [g, W, Function.comp_apply, terminalPhysicalPoint]
      rw [← hp]
      exact (velocitySecondBarrier_terminal Lam z.2 (terminalPhysicalPoint p)).symm)
    (wholeQuery T z) rfl
  rw [kernelXV, lintegral_map (by fun_prop) nativeToXV_measurable]
  simpa only [g, W, wholeQuery, wholeSpaceQuery, terminalPhysicalPoint,
    Function.comp_apply, nativeToXV, velocitySecondBarrier_start] using h

/-- The actual position terminal moment, with the polynomial's sharp start value. -/
theorem kernelXV_position_2_moment
    (z : Z) (T : NNReal) :
    (∫⁻ w, ENNReal.ofReal ((w.1-z.1)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (z.2^2*(T : ℝ)^2+(2/3 : ℝ)*Lam*(T : ℝ)^3) := by
  have hLam := (hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2
  let W := positionSecondBarrier Lam z.1 T ∘ terminalPhysicalPoint
  let g := fun x : EvolutionAmbientState 1 => (x.2 0-z.1)^2
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by dsimp only [g]; fun_prop
  have hw := positionSecondBarrier_raw_smooth Lam z.1 T
  have h := terminal_polynomial_lintegral_le hlam A E hE g hg
    (fun x => sq_nonneg _) W (terminal_raw_continuous W hw)
    (terminal_raw_regular W hw) T
    (fun p hp => positionSecondBarrier_nonneg hLam z.1 T (terminalPhysicalPoint p) hp)
    (fun p hp => by
      rw [terminalPhysicalPoint_operator]
      exact positionSecondBarrier_operator_nonpos A.a Lam z.1 T (terminalPhysicalPoint p)
        (A.bounds _ _).2)
    (fun p hp => by
      dsimp only [g, W, Function.comp_apply, terminalPhysicalPoint]
      rw [← hp]
      exact (positionSecondBarrier_terminal Lam z.1 (terminalPhysicalPoint p)).symm)
    (wholeQuery T z) rfl
  rw [kernelXV, lintegral_map (by fun_prop) nativeToXV_measurable]
  simpa only [g, W, wholeQuery, wholeSpaceQuery, terminalPhysicalPoint,
    Function.comp_apply, nativeToXV, positionSecondBarrier_start] using h
end

end

section
open HypoellipticAleksandrov MeasureTheory
open scoped ENNReal
/-- The exact deterministic second-moment conditions, with constants 2 and 4/3. -/
theorem terminal_second_moments
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    (∫⁻ w, ENNReal.ofReal ((w.2-z.2)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*Lam*(T : ℝ)) ∧
    (∫⁻ w, ENNReal.ofReal ((w.1-z.1)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*z.2^2*(T : ℝ)^2+4/3*Lam*(T : ℝ)^3) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  have hE := fullSpaceEvolution_spec hH hLE hlam hLam A
  refine ⟨kernelXV_velocity_2_moment hlam A E hE z T, ?_⟩
  apply (kernelXV_position_2_moment hlam A E hE z T).trans
  apply ENNReal.ofReal_le_ofReal
  have hL := hlam.le.trans hLam
  have hT := T.property
  have hh : 0 ≤ z.2^2*(T : ℝ)^2+(2/3 : ℝ)*Lam*(T : ℝ)^3 := by positivity
  linarith only [hh]

/-- Both actual real second moments are integrable, rather than merely total integrals. -/
theorem terminal_second_moments_integrable
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    Integrable (fun w : Z => (w.2-z.2)^2) (kernelXV E T z) ∧
      Integrable (fun w : Z => (w.1-z.1)^2) (kernelXV E T z) := by
  have h := terminal_second_moments hH hLE hlam hLam A z T
  constructor
  · apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.2-z.2)))).mp
    exact ne_of_lt (h.1.trans_lt ENNReal.ofReal_lt_top)
  · apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.1-z.1)))).mp
    exact ne_of_lt (h.2.trans_lt ENNReal.ofReal_lt_top)
end

section
open HypoellipticAleksandrov MeasureTheory Set Filter
open scoped ENNReal
/-- Subunit nonnegative powers are bounded by one plus their argument. -/
theorem subunit_rpow_le_one_add {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    x ^ p ≤ 1+x := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 hp0).trans (by linarith)
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hp1
    rw [Real.rpow_one] at h
    linarith

/-- Jensen's inequality for a fractional power, with integrability proved from the first moment. -/
theorem integral_subunit_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (f : Ω → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f mu)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun x => (f x)^p) mu ∧
      (∫ x, (f x)^p ∂mu) ≤ (∫ x, f x ∂mu)^p := by
  have hpow : Integrable (fun x => (f x)^p) mu := by
    apply Integrable.mono' ((integrable_const (1 : ℝ)).add hfi)
      ((Real.continuous_rpow_const hp0).measurable.comp hf).aestronglyMeasurable
    filter_upwards with x
    change ‖(f x)^p‖ ≤ 1+f x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
    exact subunit_rpow_le_one_add hp0 hp1 (hf0 x)
  refine ⟨hpow, ?_⟩
  exact (Real.concaveOn_rpow hp0 hp1).le_map_integral
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (Eventually.of_forall hf0) hfi hpow

/-- Fractional powers of displacement are controlled by their second moment. -/
theorem integral_abs_rpow_le_second {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (f : Ω → ℝ) (hf : Measurable f)
    (hfi : Integrable (fun x => (f x)^2) mu) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    Integrable (fun x => |f x|^a) mu ∧
      (∫ x, |f x|^a ∂mu) ≤ (∫ x, (f x)^2 ∂mu)^(a/2) := by
  have hp0 : 0 ≤ a/2 := by linarith
  have hp1 : a/2 ≤ 1 := by linarith
  have he (x : Ω) : ((f x)^2)^(a/2) = |f x|^a := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1
    ring
  simpa only [he] using integral_subunit_rpow_le mu (fun x => (f x)^2)
    (hf.pow_const 2) (fun _ => sq_nonneg _) hfi hp0 hp1

/-- Actual canonical velocity fractional moments, with no moment hypothesis. -/
theorem terminal_velocity_fractional_moment
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal)
    {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    Integrable (fun w : Z => |w.2-z.2|^a) (kernelXV E T z) ∧
      (∫ w, |w.2-z.2|^a ∂kernelXV E T z) ≤ (2*Lam*(T : ℝ))^(a/2) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let : IsProbabilityMeasure (kernelXV E T z) :=
    ⟨kernelXV_mass_one hlam A E (fullSpaceEvolution_spec hH hLE hlam hLam A) T z⟩
  have hi := (terminal_second_moments_integrable hH hLE hlam hLam A z T).1
  obtain ⟨hfi, hle⟩ := integral_abs_rpow_le_second (kernelXV E T z)
    (fun w : Z => w.2-z.2) (by fun_prop) hi ha0 ha2
  refine ⟨hfi, hle.trans ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) ?_ (by linarith)
  have h := (terminal_second_moments hH hLE hlam hLam A z T).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun w : Z => sq_nonneg (w.2-z.2)))] at h
  have hL := hlam.le.trans hLam
  have hT := T.property
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Actual canonical position fractional moments, with no moment hypothesis. -/
theorem terminal_position_fractional_moment
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal)
    {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    Integrable (fun w : Z => |w.1-z.1|^a) (kernelXV E T z) ∧
      (∫ w, |w.1-z.1|^a ∂kernelXV E T z) ≤
        (2*z.2^2*(T : ℝ)^2+4/3*Lam*(T : ℝ)^3)^(a/2) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let : IsProbabilityMeasure (kernelXV E T z) :=
    ⟨kernelXV_mass_one hlam A E (fullSpaceEvolution_spec hH hLE hlam hLam A) T z⟩
  have hi := (terminal_second_moments_integrable hH hLE hlam hLam A z T).2
  obtain ⟨hfi, hle⟩ := integral_abs_rpow_le_second (kernelXV E T z)
    (fun w : Z => w.1-z.1) (by fun_prop) hi ha0 ha2
  refine ⟨hfi, hle.trans ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) ?_ (by linarith)
  have h := (terminal_second_moments hH hLE hlam hLam A z T).2
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun w : Z => sq_nonneg (w.1-z.1)))] at h
  have hL := hlam.le.trans hLam
  have hT := T.property
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
