module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real ENNReal
open HypoellipticAleksandrov

variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)

section
open Set MeasureTheory Filter
open scoped Topology ENNReal
/-- Every finite-horizon physical Green measure is finite by its proved time bound. -/
instance stripGreenOfKernel_isFiniteMeasure (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) :
    IsFiniteMeasure (stripGreenOfKernel H K T e) :=
  ⟨lt_of_le_of_lt (stripGreenOfKernel_finite_time_mass H K T e) ofReal_lt_top⟩

section
variable (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
include K

/-- A bounded Borel source is integrable against every finite strip Green measure. -/
theorem stripGreen_integrable_boundedBorel
    (e : StripPole H (T : WithTop ℝ)) (g : BoundedBorel Point) :
    Integrable g (stripGreenOfKernel H K T e) := by
  obtain ⟨C, -, hg⟩ := g.exists_bound
  apply (integrable_const C).mono' g.measurable.aestronglyMeasurable
  exact Eventually.of_forall fun p => by simpa only [norm_eq_abs] using hg p

/-- The bounded-source potential is the integral against the actual physical Green measure. -/
def stripPotentialOfKernel
    (g : BoundedBorel Point) (e : StripPole H (T : WithTop ℝ)) : ℝ :=
  ∫ p, g p ∂stripGreenOfKernel H K T e

/-- A uniform source bound yields the exact finite-time potential estimate. -/
theorem stripPotentialOfKernel_abs_le
    (g : BoundedBorel Point) (e : StripPole H (T : WithTop ℝ))
    (C : ℝ) (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) :
    |stripPotentialOfKernel H K T g e| ≤ C * (T - e.1.time) := by
  have hb := norm_integral_le_of_norm_le_const (f := (g : Point → ℝ))
    (μ := stripGreenOfKernel H K T e) (C := C)
    (Eventually.of_forall fun p => by simpa only [norm_eq_abs] using hg p)
  have hm : (stripGreenOfKernel H K T e).real univ ≤ T - e.1.time := by
    have hT := (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)).le
    simpa only [Measure.real, toReal_ofReal hT] using
      toReal_mono ofReal_ne_top (stripGreenOfKernel_finite_time_mass H K T e)
  have hb' : |stripPotentialOfKernel H K T g e| ≤
      C * (stripGreenOfKernel H K T e).real univ := by
    simpa only [stripPotentialOfKernel, norm_eq_abs] using hb
  exact hb'.trans (mul_le_mul_of_nonneg_left hm hC)

/-- Uniformly bounded pointwise-convergent Borel sources pass to their Green potentials. -/
theorem stripPotentialOfKernel_tendsto
    (e : StripPole H (T : WithTop ℝ)) (g : ℕ → BoundedBorel Point)
    (f : BoundedBorel Point) (C : ℝ) (hg : ∀ n p, |g n p| ≤ C)
    (hlim : ∀ᵐ p ∂stripGreenOfKernel H K T e,
      Tendsto (fun n => g n p) atTop (𝓝 (f p))) :
    Tendsto (fun n => stripPotentialOfKernel H K T (g n) e) atTop
      (𝓝 (stripPotentialOfKernel H K T f e)) := by
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (g n).measurable.aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall fun p => by
      simpa using hg n p) hlim
end

end

section
open Set MeasureTheory HypoellipticAleksandrov.Parabolic
/-- Midpoint vector of the velocity interval. -/
def intervalMidpoint (H : Interval) : Vec 1 := fun _ => (H.lo + H.hi) / 2

/-- The quadratic barrier, written as an affine function of squared midpoint distance. -/
def stripQuadraticBarrier (H : Interval) (lam : ℝ) (p : Point) : ℝ :=
  (-1 / (2 * lam)) *
    (-(H.hi - H.lo) ^ 2 / 4 + vecNormSq (p.position - intervalMidpoint H))

/-- The midpoint expression is exactly `(v-lo)(hi-v)/(2 lambda)`. -/
theorem stripQuadraticBarrier_eq (H : Interval) (lam : ℝ) (p : Point) :
    stripQuadraticBarrier H lam p =
      (p.position 0 - H.lo) * (H.hi - p.position 0) / (2 * lam) := by
  simp only [stripQuadraticBarrier, vecNormSq_eq_sum_sq, Fin.sum_univ_one,
    Pi.sub_apply, intervalMidpoint]
  ring

/-- The interval barrier is nonnegative on the closed velocity interval. -/
theorem stripQuadraticBarrier_nonneg (H : Interval) {lam : ℝ} (hlam : 0 < lam)
    (p : Point) (hp : H.lo ≤ p.position 0 ∧ p.position 0 ≤ H.hi) :
    0 ≤ stripQuadraticBarrier H lam p := by
  rw [stripQuadraticBarrier_eq]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2))
    (by positivity)

/-- The barrier has the regularity needed by the growth comparison theorem. -/
theorem stripQuadraticBarrier_regular (H : Interval) (lam : ℝ) (p : Point) :
    IsSliceRegularAt (stripQuadraticBarrier H lam) p := by
  unfold stripQuadraticBarrier
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun _ : ℝ =>
      (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 +
        vecNormSq (p.position - intervalMidpoint H))) p.time
    exact differentiableAt_const _
  · exact (contDiff_const.mul
      (contDiff_const.add (contDiff_vecNormSq_sub (intervalMidpoint H)))).contDiffAt
  · change ContDiffAt ℝ 2 (fun _ : Vec 1 =>
      (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 +
        vecNormSq (p.position - intervalMidpoint H))) p.velocity
    exact contDiffAt_const

/-- The transported forward operator of the barrier is exactly `-a/lambda`. -/
theorem stripQuadraticBarrier_operator (a : ℝ → ℝ → ℝ) (H : Interval)
    (lam : ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (SectionTwo.identityDrift 1)
      (stripQuadraticBarrier H lam) p = -a (p.velocity 0) (p.position 0) / lam := by
  have hslice : (fun y : Vec 1 => stripQuadraticBarrier H lam
      ⟨p.time, y, p.velocity⟩) = fun y =>
      (fun s : ℝ => (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 + s))
        (vecNormSq (y - intervalMidpoint H)) := rfl
  have hd := matrixContraction_sliceHessian_comp_vecNormSq_sub
    (m := intervalMidpoint H) (x := p.position)
    (contDiffAt_affine_weight (-1 / (2 * lam)) (-(H.hi - H.lo) ^ 2 / 4) _)
    (evolutionCoefficient a p.time p.position p.velocity)
  rw [transportedForwardOperator_apply]
  unfold fullKineticCoefficientAt
  rw [diffusedHessian_eq_sliceHessian, hslice, hd]
  have hgrad : kineticVelocityGradient (stripQuadraticBarrier H lam) p = 0 := by
    ext i
    change fderiv ℝ (fun _ : Vec 1 =>
      (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 +
        vecNormSq (p.position - intervalMidpoint H))) p.velocity (basisVec i) = 0
    rw [(hasFDerivAt_const
      ((-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 +
        vecNormSq (p.position - intervalMidpoint H))) p.velocity).fderiv]
    rfl
  rw [hgrad]
  simp only [kineticTimeDerivative, stripQuadraticBarrier, deriv_const,
    deriv_affine_weight, zero_mul, zero_add, vecDot, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Matrix.trace, Matrix.diag, Fin.sum_univ_one,
    evolutionCoefficient, add_zero]
  by_cases hl : lam = 0
  · simp [hl]
  · field_simp
end

section
open Parabolic Evolution
/-- A scalar velocity profile, written in the native diffused coordinate. -/
def reconstructionProfile (f : ℝ → ℝ) (p : Point) : ℝ := f (p.position 0)

section
variable {f : ℝ → ℝ}

/-- A twice smooth scalar profile has the required native slice regularity. -/
theorem reconstructionProfile_regular (hf : ContDiff ℝ 2 f) (p : Point) :
    IsSliceRegularAt (reconstructionProfile f) p := by
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun _ : ℝ => f (p.position 0)) p.time
    exact differentiableAt_const _
  · exact (hf.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contDiffAt
  · change ContDiffAt ℝ 2 (fun _ : Vec 1 => f (p.position 0)) p.velocity
    exact contDiffAt_const

/-- A continuous scalar profile is continuous on native spacetime. -/
theorem reconstructionProfile_continuous (hf : Continuous f) :
    Continuous (reconstructionProfile f) :=
  hf.comp ((continuous_apply 0).comp continuous_position)

private theorem profile_gradient (hf : Differentiable ℝ f) (y : Vec 1) :
    classicalGradient (fun z : Vec 1 => f (z 0)) y =
      fun _ => deriv f (y 0) := by
  ext i
  have h := (hf (y 0)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) 0 y)
  change fderiv ℝ (fun z : Vec 1 => f (z 0)) y (basisVec i) = _
  have hd : fderiv ℝ (fun z : Vec 1 => f (z 0)) y =
      deriv f (y 0) • ContinuousLinearMap.proj 0 := by
    simpa using! h.fderiv
  rw [hd]
  fin_cases i
  simp [basisVec]

private theorem profile_hessian (hf : ContDiff ℝ 2 f) (y : Vec 1) :
    sliceHessian (fun z : Vec 1 => f (z 0)) y 0 0 = deriv (deriv f) (y 0) := by
  have hg : (fun z => classicalGradient (fun w : Vec 1 => f (w 0)) z) =
      fun z _ => deriv f (z 0) :=
    funext (profile_gradient (hf.differentiable (by norm_num)))
  have h := (hf.differentiable_deriv_two (y 0)).hasDerivAt.comp_hasFDerivAt y
    (hasFDerivAt_apply (𝕜 := ℝ) 0 y)
  have hp := hasFDerivAt_pi.mpr (fun _ : Fin 1 => h)
  unfold sliceHessian
  rw [hg]
  have hd : fderiv ℝ (fun z : Vec 1 => fun _ : Fin 1 => deriv f (z 0)) y =
      ContinuousLinearMap.pi (fun _ : Fin 1 =>
        deriv (deriv f) (y 0) • ContinuousLinearMap.proj 0) := by
    simpa using! hp.fderiv
  rw [hd]
  simp [basisVec]

end

/-- The scalar profile operator is exactly the coefficient times its second derivative. -/
theorem reconstructionProfile_operator (a : ℝ → ℝ → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (SectionTwo.identityDrift 1)
      (reconstructionProfile f) p = a (p.velocity 0) (p.position 0) *
        deriv (deriv f) (p.position 0) := by
  have hg : kineticVelocityGradient (reconstructionProfile f) p = 0 := by
    ext i
    change fderiv ℝ (fun _ : Vec 1 => f (p.position 0)) p.velocity (basisVec i) = 0
    rw [(hasFDerivAt_const (f (p.position 0)) p.velocity).fderiv]
    rfl
  rw [transportedForwardOperator_apply, hg]
  simp only [kineticTimeDerivative, reconstructionProfile, deriv_const,
    vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  rw [diffusedHessian_eq_sliceHessian]
  simp only [fullKineticCoefficientAt, evolutionCoefficient, matrixContraction,
    Fin.sum_univ_one, reconstructionProfile]
  rw [profile_hessian hf]
end

section
open Set MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
/-- Restricting elapsed times can only decrease the Lebesgue mass of an absolute-time set. -/
theorem elapsedVolume_absoluteTime_le (R : ℝ≥0∞) (s : ℝ) (J : Set ℝ)
    (hJ : MeasurableSet J) :
    elapsedVolume R {τ | s + τ.1 ∈ J} ≤ volume J := by
  have hm : Measurable (fun τ : ElapsedTime R => s + τ.1) :=
    measurable_const.add measurable_subtype_coe
  rw [elapsedVolume_apply R _
    (show MeasurableSet {τ : ElapsedTime R | s + τ.1 ∈ J} from hm hJ)]
  calc
    _ ≤ volume ((fun t : ℝ => s + t) ⁻¹' J) := by
      apply measure_mono
      rintro t ⟨τ, hτ, rfl⟩
      exact hτ
    _ = volume J := by
      rw [← Measure.map_apply
        (show Measurable (fun t : ℝ => s + t) from measurable_const.add measurable_id) hJ,
        map_add_left_eq_self]

/-- The literal killed kernel has physical-time marginal at most Lebesgue measure. -/
theorem stripGreenOfKernel_timeMarginal (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) (J : Set ℝ) (hJ : MeasurableSet J) :
    stripGreenOfKernel H K T e {p | p.time ∈ J} ≤ volume J := by
  have hm : Measurable (fun τ : ElapsedTime (stripHorizon T e.1.time) =>
      e.1.time + τ.1) := measurable_const.add measurable_subtype_coe
  rw [stripGreenOfKernel, Measure.map_apply (measurable_elapsedPhysicalPoint _ _)
    (show MeasurableSet {p : Point | p.time ∈ J} from
      hJ.preimage continuous_time.measurable)]
  change greenMeasure K e.1.time _ _ (Measure.dirac (stripPoleState H T e))
    (Prod.fst ⁻¹' {τ | e.1.time + τ.1 ∈ J}) ≤ volume J
  calc
    _ ≤ (Measure.dirac (stripPoleState H T e)) univ *
        elapsedVolume (stripHorizon T e.1.time) {τ | e.1.time + τ.1 ∈ J} :=
      greenMeasure_timeMarginal_le K e.1.time _ _ _
        (greenMeasure_spec K _ _ _ _) _ (hm hJ)
    _ = elapsedVolume (stripHorizon T e.1.time) {τ | e.1.time + τ.1 ∈ J} := by
      simp
    _ ≤ volume J := elapsedVolume_absoluteTime_le _ _ J hJ

/-- The canonical autonomous strip Green measure has the exact constant-one time bound. -/
theorem stripGreen_timeMarginal
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ)
    (e : StripPole H T) (J : Set ℝ) (hJ : MeasurableSet J) :
    stripGreen hH hLE hlam hLam A H T e {p | p.time ∈ J} ≤ volume J :=
  stripGreenOfKernel_timeMarginal H _ T e J hJ
end

section
open Set MeasureTheory SectionTwo
/-- Remaining mass of the actual killed evolution between two ordered absolute times. -/
def stripSurvivingMass (H : Interval) (E : StripEvolution H) (s t : ℝ) (hst : s ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) : ℝ :=
  E.1 s t hst 1 z

section
variable (hE : IsStripEvolution A H E)
include hE

/-- Remaining mass is the real mass of the native killed terminal kernel. -/
theorem stripSurvivingMass_eq_kernel_mass (s t : ℝ) (hst : s ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s t hst z =
      (E.2.fiberKernel (intervalDomain_measurable H) s t hst z univ).toReal := by
  rw [stripSurvivingMass, hE.2.1 s t hst z 1]
  simp only [BoundedBorel.one_apply, integral_const, smul_eq_mul, mul_one,
    measureReal_def]

/-- Sub-Markov positivity bounds every killed survival mass between zero and one. -/
theorem stripSurvivingMass_bounds (s t : ℝ) (hst : s ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    0 ≤ stripSurvivingMass H E s t hst z ∧ stripSurvivingMass H E s t hst z ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [stripSurvivingMass_eq_kernel_mass A H E hE]
    exact toReal_nonneg
  · exact realizes_contraction (intervalDomain_measurable H)
      (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t hst z

/-- Killed evolution preserves pointwise order of bounded Borel terminal data. -/
theorem stripEvolution_apply_mono (s t : ℝ) (hst : s ≤ t)
    (f g : BoundedBorel (EvolutionState (intervalDomain H) (fun _ => 0) t))
    (hfg : f ≤ g) : E.1 s t hst f ≤ E.1 s t hst g := by
  intro z
  have : IsFiniteMeasure (E.2.fiberKernel (intervalDomain_measurable H) s t hst z) :=
    ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H) s t hst z).trans_lt
      one_lt_top⟩
  rw [hE.2.1 s t hst z f, hE.2.1 s t hst z g]
  exact integral_mono (boundedBorel_integrable f _) (boundedBorel_integrable g _) hfg

/-- Composition and contraction make remaining mass nonincreasing in the terminal time. -/
theorem stripSurvivingMass_antitone (s t u : ℝ) (hst : s ≤ t) (htu : t ≤ u)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s u (hst.trans htu) z ≤
      stripSurvivingMass H E s t hst z := by
  have hc := realizes_composition (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t u hst htu
  have hm := stripEvolution_apply_mono A H E hE s t hst (E.1 t u htu 1) 1
    (realizes_contraction (intervalDomain_measurable H)
      (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE t u htu)
  change E.1 s u (hst.trans htu) 1 z ≤ E.1 s t hst 1 z
  rw [hc]
  exact hm z

/-- A uniform later survival bound multiplies the surviving mass at the restart time. -/
theorem stripSurvivingMass_le_mul_of_later_bound (s t u k : ℝ) (hst : s ≤ t) (htu : t ≤ u)
    (hk : ∀ w, E.1 t u htu 1 w ≤ k)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s u (hst.trans htu) z ≤
      k * stripSurvivingMass H E s t hst z := by
  have : IsFiniteMeasure (E.2.fiberKernel (intervalDomain_measurable H) s t hst z) :=
    ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H) s t hst z).trans_lt
      one_lt_top⟩
  have hc := realizes_composition (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t u hst htu
  change E.1 s u (hst.trans htu) 1 z ≤ k * E.1 s t hst 1 z
  rw [hc]
  change E.1 s t hst (E.1 t u htu 1) z ≤ k * E.1 s t hst 1 z
  rw [hE.2.1 s t hst z (E.1 t u htu 1), hE.2.1 s t hst z 1]
  have hm := integral_mono (boundedBorel_integrable (E.1 t u htu 1) _)
    (integrable_const (μ := E.2.fiberKernel (intervalDomain_measurable H) s t hst z) k) hk
  simpa only [BoundedBorel.one_apply, integral_const, smul_eq_mul,
    mul_one, one_mul, mul_comm] using hm

/-- A uniform half-mass estimate iterates through actual killed-kernel composition. -/
theorem stripSurvivingMass_geometric_of_half_mass (D : ℝ) (hD : 0 < D)
    (hhalf : ∀ s z, stripSurvivingMass H E s (s + D)
      (le_add_of_nonneg_right hD.le) z ≤ 1 / 2)
    (s : ℝ) (z : EvolutionState (intervalDomain H) (fun _ => 0) s) (n : ℕ) :
    stripSurvivingMass H E s (s + n * D)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)) z ≤
        (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, add_zero, pow_zero] using
      (stripSurvivingMass_bounds A H E hE s s le_rfl z).2
  | succ n ih =>
    have hst : s ≤ s + n * D :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)
    have htu : s + n * D ≤ s + (n + 1 : ℕ) * D := by
      rw [Nat.cast_add, Nat.cast_one, add_mul]
      linarith
    have ht : s + (n + 1 : ℕ) * D = (s + n * D) + D := by
      push_cast
      ring
    have hh : ∀ w, E.1 (s + n * D) (s + (n + 1 : ℕ) * D) htu 1 w ≤ 1 / 2 := by
      intro w
      have hs := hhalf (s + n * D) w
      change E.1 (s + n * D) ((s + n * D) + D) _ 1 w ≤ 1 / 2 at hs
      have heq : E.1 (s + n * D) (s + (n + 1 : ℕ) * D) htu 1 w =
          E.1 (s + n * D) ((s + n * D) + D) (le_add_of_nonneg_right hD.le) 1 w := by
        exact congrArg (fun u : {u : ℝ // s + n * D ≤ u} =>
          E.1 (s + n * D) u.1 u.2 1 w)
          (show (⟨s + (n + 1 : ℕ) * D, htu⟩ : {u : ℝ // s + n * D ≤ u}) =
            ⟨(s + n * D) + D, le_add_of_nonneg_right hD.le⟩ from Subtype.ext ht)
      rwa [heq]
    have hm := stripSurvivingMass_le_mul_of_later_bound A H E hE s
      (s + n * D) (s + (n + 1 : ℕ) * D) (1 / 2) hst htu hh z
    exact hm.trans (by simpa only [pow_succ, mul_comm] using
      mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2))

/-- A geometric bound at half-mass times gives the source exponential estimate at every time. -/
theorem stripSurvivingMass_exp_of_half_mass (D : ℝ) (hD : 0 < D)
    (hhalf : ∀ s z, stripSurvivingMass H E s (s + D)
      (le_add_of_nonneg_right hD.le) z ≤ 1 / 2)
    (s t : ℝ) (ht : 0 ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) :
    stripSurvivingMass H E s (s + t) (le_add_of_nonneg_right ht) z ≤
      2 * exp (-log 2 * t / D) := by
  let n := Nat.floor (t / D)
  have hn := Nat.floor_le (div_nonneg ht hD.le)
  have hn' := Nat.lt_floor_add_one (t / D)
  have htime :=
    add_le_add_right ((le_div_iff₀ hD).mp hn) s
  have hm := stripSurvivingMass_antitone A H E hE s (s + n * D) (s + t)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)) htime z
  have hg := stripSurvivingMass_geometric_of_half_mass A H E hE D hD hhalf s z n
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have he : (1 / 2 : ℝ) ^ n = exp (-log 2 * n) := by
    rw [mul_comm (-log 2) (n : ℝ), exp_nat_mul,
      exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [one_div]
  have hx : -log 2 * (n : ℝ) ≤ log 2 + (-log 2 * t / D) := by
    have hh := mul_le_mul_of_nonneg_left hn'.le hlog.le
    have heq : log 2 * (t / D) = log 2 * t / D := by ring
    rw [heq] at hh
    rw [mul_add, mul_one] at hh
    rw [neg_mul, neg_mul, neg_div]
    linarith only [hh]
  calc
    _ ≤ (1 / 2 : ℝ) ^ n := hm.trans hg
    _ = exp (-log 2 * n) := he
    _ ≤ exp (log 2 + (-log 2 * t / D)) := exp_le_exp.mpr hx
    _ = 2 * exp (-log 2 * t / D) := by
      rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
