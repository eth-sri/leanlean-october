module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionWeak

/-! # Physical strip Green measures

Poles have valid time order and interior velocity. The measure is the physical-coordinate
image of the uniquely characterized Green measure, for finite or infinite horizons.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal

/-- A valid physical pole; no value is assigned to an invalid source point. -/
abbrev StripPole (H : Interval) (T : WithTop ℝ) :=
  {e : Point // (e.time : WithTop ℝ) < T ∧ e.velocity 0 ∈ H.carrier}

/-- The elapsed horizon of a valid pole. -/
def stripHorizon (T : WithTop ℝ) (s : ℝ) : ℝ≥0∞ :=
  match T with
  | ⊤ => ⊤
  | (t : ℝ) => ENNReal.ofReal (t - s)

section
variable (H : Interval) (T : WithTop ℝ) (e : StripPole H T)

/-- Valid poles have strictly positive elapsed horizons. -/
theorem stripHorizon_pos :
    0 < stripHorizon T e.1.time := by
  cases T with
  | top => exact ENNReal.zero_lt_top
  | coe t =>
    apply ENNReal.ofReal_pos.mpr
    exact sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)

/-- The pole's native state, with physical velocity first. -/
def stripPoleState :
    EvolutionState (intervalDomain H) (fun _ => 0) e.1.time :=
  ⟨(e.1.velocity, e.1.position), by
    refine ⟨?_, mem_univ _⟩
    apply PDE.mem_translateSet_iff_sub_mem.mpr
    simpa only [sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff,
      Interval.carrier, mem_Ioo, PDE.vecOneCoordinate] using e.2.2⟩

end

/-- Restore absolute time and physical position-velocity order. -/
def elapsedPhysicalPoint (s : ℝ) {R : ℝ≥0∞}
    (q : ElapsedTime R × EvolutionAmbientState 1) : Point :=
  ⟨s + q.1.1, q.2.2, q.2.1⟩

/-- The elapsed-to-physical coordinate map is Borel. -/
theorem measurable_elapsedPhysicalPoint s R :
    Measurable (elapsedPhysicalPoint s (R := R)) := (KineticPoint.measurable_equivProd_symm 1).comp
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))

/-- The physical Green measure of a supplied killed kernel, uniquely fixed by its action. -/
def stripGreenOfKernel (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) : Measure Point :=
  (greenMeasure K e.1.time (stripHorizon T e.1.time) (stripHorizon_pos H T e)
    (Measure.dirac (stripPoleState H T e))).map (elapsedPhysicalPoint e.1.time)

/-- The canonical autonomous Green measure uses the unique autonomous evolution. -/
def stripGreen
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ)
    (e : StripPole H T) : Measure Point :=
  stripGreenOfKernel H (stripEvolution hlam hLam A H).2 T e

/-! # Unique characterization of the physical Green measure

The elapsed-time action is literal time integration of the killed kernel. This formulation
keeps every query valid and applies to finite and infinite terminal horizons.
-/

/-- The physical Green action, stated with positive elapsed times and absolute-time points. -/
def IsStripGreen (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) (Γ : Measure Point) : Prop :=
  ∀ F : Point → ℝ≥0∞, Measurable F →
    (∫⁻ p, F p ∂Γ) = ∫⁻ τ, ∫⁻ w, F (elapsedPhysicalPoint e.1.time (τ, w))
      ∂K.master (elapsedQuery e.1.time (stripPoleState H T e) τ)
      ∂elapsedVolume (stripHorizon T e.1.time)

/-- The coordinate image of the unique Green measure has the exact Green action. -/
theorem stripGreenOfKernel_spec H
    K
    T e :
    IsStripGreen H K T e (stripGreenOfKernel H K T e) := by
  intro F hF
  rw [stripGreenOfKernel, lintegral_map hF (measurable_elapsedPhysicalPoint _ _)]
  refine (greenMeasure_spec K e.1.time (stripHorizon T e.1.time)
    (stripHorizon_pos H T e) (Measure.dirac (stripPoleState H T e))
    (fun q => F (elapsedPhysicalPoint e.1.time q))
    (hF.comp (measurable_elapsedPhysicalPoint _ _))).trans ?_
  have : ProbabilityTheory.IsFiniteKernel
      (elapsedKernel K e.1.time (stripHorizon T e.1.time)) := by
    unfold elapsedKernel
    infer_instance
  refine lintegral_dirac' _ ?_
  exact ((hF.comp ((measurable_elapsedPhysicalPoint _ _).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_kernel_prod_right'
    (κ := elapsedKernel K e.1.time (stripHorizon T e.1.time))).lintegral_prod_right

open Filter

/-! # Open-domain support of the physical killed Green measure -/

/-- The physical open past strip, without an artificial lower time endpoint. -/
def stripPast (H : Interval) (T : ℝ) : Set Point :=
  {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The physical past strip is open in the native topology. -/
theorem isOpen_stripPast H T : IsOpen (stripPast H T) :=
  (isOpen_Iio.preimage continuous_time).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))

/-- Killing and elapsed-time truncation support the actual measure on the open past strip. -/
theorem stripGreenOfKernel_compl_stripPast H
    K (T : ℝ)
    e :
    stripGreenOfKernel H K T e (stripPast H T)ᶜ = 0 := by
  have hD := (isOpen_stripPast H T).measurableSet
  rw [← lintegral_indicator_one hD.compl]
  rw [stripGreenOfKernel_spec H K T e _ (measurable_one.indicator hD.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Eventually.of_forall
  intro τ
  dsimp only
  rw [← K.terminal_support]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem
    (measurableSet_evolutionStateSet (intervalDomain_measurable H) (e.1.time + τ.1))]
    with w hw
  exact indicator_of_notMem (not_not.mpr (by
      refine ⟨?_, ?_⟩
      · have hτ := (ENNReal.ofReal_lt_ofReal_iff
          (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1))).mp τ.2.2
        change e.1.time + τ.1 < T
        linarith
      · have hv := by
          simpa [movingDomain] using hw.1
        exact PDE.mem_oneDimensionalAxisBox_iff.mp hv)) _

/-- Green almost every physical point lies in the open past strip. -/
theorem stripGreenOfKernel_ae_mem_stripPast H
    K T
    e :
    ∀ᵐ p ∂stripGreenOfKernel H K T e, p ∈ stripPast H T := stripGreenOfKernel_compl_stripPast H K T e

/-! # Physical-time marginals of the killed strip Green measure

The constant is exactly one and the statement covers every measurable time set and both
finite and infinite horizons. No source-time lower endpoint enters the construction.
-/

/-- Restricting elapsed times can only decrease the Lebesgue mass of an absolute-time set. -/
theorem elapsedVolume_absoluteTime_le R s J
    (hJ : MeasurableSet J) :
    elapsedVolume R {τ | s + τ.1 ∈ J} ≤ volume J := by
  rw [elapsedVolume_apply R _
    (show MeasurableSet {τ : ElapsedTime R | s + τ.1 ∈ J} from
      (measurable_const.add measurable_subtype_coe) hJ)]
  calc
    _ ≤ volume ((s + ·) ⁻¹' J) := by
      apply measure_mono
      rintro t ⟨τ, hτ, rfl⟩
      exact hτ
    _ = volume J := by simp

/-- The literal killed kernel has physical-time marginal at most Lebesgue measure. -/
theorem stripGreenOfKernel_timeMarginal H
    K
    T e J (hJ : MeasurableSet J) :
    stripGreenOfKernel H K T e {p | p.time ∈ J} ≤ volume J := by
  have hm : Measurable (fun τ : ElapsedTime (stripHorizon T e.1.time) =>
      e.1.time + τ.1) := measurable_const.add measurable_subtype_coe
  rw [stripGreenOfKernel, Measure.map_apply (measurable_elapsedPhysicalPoint _ _)
    (show MeasurableSet {p : Point | p.time ∈ J} from
      hJ.preimage continuous_time.measurable)]
  calc
    _ ≤ (Measure.dirac (stripPoleState H T e)) univ *
        elapsedVolume (stripHorizon T e.1.time) {τ | e.1.time + τ.1 ∈ J} :=
      greenMeasure_timeMarginal_le K e.1.time _ _ _
        (greenMeasure_spec K _ _ _ _) _ (hm hJ)
    _ = elapsedVolume (stripHorizon T e.1.time) {τ | e.1.time + τ.1 ∈ J} := by simp
    _ ≤ volume J := elapsedVolume_absoluteTime_le _ _ J hJ

/-- The canonical autonomous strip Green measure has the exact constant-one time bound. -/
theorem stripGreen_timeMarginal
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T
    e J (hJ : MeasurableSet J) :
    stripGreen hlam hLam A H T e {p | p.time ∈ J} ≤ volume J :=
  stripGreenOfKernel_timeMarginal H _ T e J hJ

/-! # Finite-horizon mass of the physical killed Green measure -/

/-- Finite time bounds the actual killed Green measure, without a normalization factor. -/
theorem stripGreenOfKernel_finite_time_mass H
    K
    (T : ℝ) e :
    stripGreenOfKernel H K T e univ ≤ ENNReal.ofReal (T - e.1.time) := by
  rw [stripGreenOfKernel, Measure.map_apply (measurable_elapsedPhysicalPoint _ _)
    MeasurableSet.univ, preimage_univ]
  have h := greenMeasure_mass_le K e.1.time (T - e.1.time) (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1))
    (Measure.dirac (stripPoleState H T e)) _
    (greenMeasure_spec K e.1.time _ (stripHorizon_pos H T e) _)
  simpa only [Measure.dirac_apply_of_mem (mem_univ _), one_mul] using! h

open scoped Topology

/-! # Bounded-source integration and dominated limits for finite strip Green measures

These lemmas concern the actual unique Green measure. They do not assert smoothness for
Borel sources. Source approximation and its weak equation are separate steps.
-/

/-- Every finite-horizon physical Green measure is finite by its proved time bound. -/
instance stripGreenOfKernel_isFiniteMeasure (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) :
    IsFiniteMeasure (stripGreenOfKernel H K T e) :=
  ⟨lt_of_le_of_lt (stripGreenOfKernel_finite_time_mass H K T e) ENNReal.ofReal_lt_top⟩

/-- A bounded Borel source is integrable against every finite strip Green measure. -/
theorem stripGreen_integrable_boundedBorel H
    K (T : ℝ)
    e (g : BoundedBorel Point) :
    Integrable g (stripGreenOfKernel H K T e) := by
  obtain ⟨C, -, hg⟩ := g.exists_bound
  apply (integrable_const C).mono' g.measurable.aestronglyMeasurable
  exact Eventually.of_forall hg

/-- The bounded-source potential is the integral against the actual physical Green measure. -/
def stripPotentialOfKernel (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (g : BoundedBorel Point) (e : StripPole H (T : WithTop ℝ)) : ℝ :=
  ∫ p, g p ∂stripGreenOfKernel H K T e

/-- Uniformly bounded pointwise-convergent Borel sources pass to their Green potentials. -/
theorem stripPotentialOfKernel_tendsto H
    K (T : ℝ)
    e (g : ℕ → BoundedBorel Point)
    f C (hg : ∀ n p, |g n p| ≤ C)
    (hlim : ∀ᵐ p ∂stripGreenOfKernel H K T e,
      Tendsto (fun n => g n p) atTop (𝓝 (f p))) :
    Tendsto (fun n => stripPotentialOfKernel H K T (g n) e) atTop
      (𝓝 (stripPotentialOfKernel H K T f e)) :=
        tendsto_integral_of_dominated_convergence (fun _ => C)
          (fun n => (g n).measurable.aestronglyMeasurable) (integrable_const C)
          (fun n => Eventually.of_forall (hg n)) hlim

open HypoellipticAleksandrov.Parabolic

/-! # The literal quadratic interval barrier in evolution coordinates -/

/-- Midpoint vector of the velocity interval. -/
def intervalMidpoint (H : Interval) : PDE.Vec 1 := fun _ => (H.lo + H.hi) / 2

/-- The quadratic barrier, written as an affine function of squared midpoint distance. -/
def stripQuadraticBarrier (H : Interval) (lam : ℝ) (p : Point) : ℝ :=
  (-1 / (2 * lam)) *
    (-(H.hi - H.lo) ^ 2 / 4 + PDE.vecNormSq (p.position - intervalMidpoint H))

/-- The midpoint expression is exactly `(v-lo)(hi-v)/(2 lambda)`. -/
theorem stripQuadraticBarrier_eq H lam p :
    stripQuadraticBarrier H lam p =
      (p.position 0 - H.lo) * (H.hi - p.position 0) / (2 * lam) := by
  simp [stripQuadraticBarrier, PDE.vecNormSq_eq_sum_sq, Fin.sum_univ_one, Pi.sub_apply,
    intervalMidpoint]
  ring

/-- The barrier has the regularity needed by the growth comparison theorem. -/
theorem stripQuadraticBarrier_regular H lam (p : Point) :
    IsSliceRegularAt (stripQuadraticBarrier H lam) p := by
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun _ =>
      -1 / (2 * lam) * (-(H.hi - H.lo) ^ 2 / 4 +
        PDE.vecNormSq (p.position - intervalMidpoint H))) p.time
    exact differentiableAt_const _
  · exact (contDiff_const.mul
      (contDiff_const.add (contDiff_vecNormSq_sub (intervalMidpoint H)))).contDiffAt
  · change ContDiffAt ℝ 2 (fun _ =>
      -1 / (2 * lam) * (-(H.hi - H.lo) ^ 2 / 4 +
        PDE.vecNormSq (p.position - intervalMidpoint H))) p.velocity
    exact contDiffAt_const

/-- The transported forward operator of the barrier is exactly `-a/lambda`. -/
theorem stripQuadraticBarrier_operator a H
    lam (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (SectionTwo.identityDrift 1)
      (stripQuadraticBarrier H lam) p = -a (p.velocity 0) (p.position 0) / lam := by
  have hslice : (fun y : PDE.Vec 1 => stripQuadraticBarrier H lam
      ⟨p.time, y, p.velocity⟩) = fun y =>
      (fun s => -1 / (2 * lam) * (-(H.hi - H.lo) ^ 2 / 4 + s))
        (PDE.vecNormSq (y - intervalMidpoint H)) := rfl
  have hd := matrixContraction_sliceHessian_comp_vecNormSq_sub
    (m := intervalMidpoint H) (x := p.position)
    (contDiffAt_affine_weight (-1 / (2 * lam)) (-(H.hi - H.lo) ^ 2 / 4) _)
    (evolutionCoefficient a p.time p.position p.velocity)
  rw [transportedForwardOperator_apply]
  unfold fullKineticCoefficientAt
  rw [diffusedHessian_eq_sliceHessian, hslice, hd]
  have hgrad : kineticVelocityGradient (stripQuadraticBarrier H lam) p = 0 := by
    ext i
    change fderiv ℝ (fun _ =>
      -1 / (2 * lam) * (-(H.hi - H.lo) ^ 2 / 4 +
        PDE.vecNormSq (p.position - intervalMidpoint H))) p.velocity (PDE.basisVec i) = 0
    simp
  rw [hgrad]
  simp only [kineticTimeDerivative, stripQuadraticBarrier, deriv_const,
    deriv_affine_weight, zero_mul, zero_add, PDE.vecDot, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Matrix.trace, Matrix.diag, Fin.sum_univ_one,
    evolutionCoefficient, add_zero]
  by_cases hl : lam = 0
  · simp [hl]
  · field_simp

open Evolution Occupation

/-! # Quadratic comparison for compact interior source potentials -/

/-- Closing the native interval gives precisely the scalar endpoint inequalities. -/
theorem intervalDomain_closure_bounds H {v}
    (hv : v ∈ closure (intervalDomain H)) : H.lo ≤ v 0 ∧ v 0 ≤ H.hi := by
  constructor
  · exact closure_minimal (fun y hy =>
      (PDE.mem_oneDimensionalAxisBox_iff.mp hy).1.le)
      (isClosed_le continuous_const (continuous_apply 0)) hv
  · exact closure_minimal (fun y hy =>
      (PDE.mem_oneDimensionalAxisBox_iff.mp hy).2.le)
      (isClosed_le (continuous_apply 0) continuous_const) hv

/-- The literal interval barrier is continuous on spacetime. -/
theorem stripQuadraticBarrier_continuous H lam :
    Continuous (stripQuadraticBarrier H lam) := by
  rw [funext (stripQuadraticBarrier_eq H lam)]
  have hv : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  exact ((hv.sub continuous_const).mul (continuous_const.sub hv)).div_const _

theorem reconstruction_slice_regular_of_contDiffOn {u : Point → ℝ} {D : Set Point}
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) p (hp : p ∈ D) :
    IsSliceRegularAt u p := by
  have hx : (evolutionHomeomorph 1).symm p ∈ evolutionHomeomorph 1 ⁻¹' D := by
    simpa using hp
  have h := ((hu.contDiffAt
    ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      (p.time, p.position, p.velocity) (evolutionProdCLE 1).symm.contDiff.contDiffAt
  apply IsSliceRegularAt.of_contDiffAt
  have heq : (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q)) =
      rawLift u := by
    funext q
    change u ((KineticPoint.homeomorphProd 1).symm (evolutionProdCLE 1 ((evolutionProdCLE 1).symm q))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  change ContDiffAt ℝ 2
    (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q))
    _ at h
  rwa [heq] at h

/-- The exact `1/(2 lambda)` barrier bounds each nonnegative compact interior unit source. -/
theorem strip_duhamel_le_quadratic
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) T (g : Point → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T)
    (p₀ : Point) (hp₀ : p₀ ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    duhamelPotential E.2 T g p₀ ≤ stripQuadraticBarrier H lam p₀ := by
  obtain ⟨⟨-, C, -, hCb⟩, -, hsm, -, heq, hc, ht, hl, -⟩ :=
    kinetic_duhamel (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T g hgn hgs hgc hgU
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)
  have hs : ∀ a, movingClosedSlab (intervalDomain H) (fun _ => 0) a T ⊆
      evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ _ hp => ⟨hp.2.1, hp.2.2⟩
  have ha : ∀ a, movingActiveSlab (intervalDomain H) (fun _ => 0) a T ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ _ hp => ⟨hp.2.1, hp.2.2⟩
  have hq : ∀ a, ∀ p ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T,
      0 ≤ stripQuadraticBarrier H lam p := by
    intro a p hp
    suffices hp : H.lo ≤ p.position 0 ∧ p.position 0 ≤ H.hi by
      rw [stripQuadraticBarrier_eq]
      bound
    apply intervalDomain_closure_bounds H
    simpa [mem_closure_movingDomain_iff, sub_zero] using hp.2.2
  have hreg := fun p hp => reconstruction_slice_regular_of_contDiffOn
    (isOpen_duhamelCylinder hΩ continuous_const T) hsm p (ha p₀.time hp)
  have hmax := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one
    (a := p₀.time) (T := T) (u := fun p => duhamelPotential E.2 T g p -
      stripQuadraticBarrier H lam p)
    ⟨C, fun p hp => by
      have h1 := le_abs_self (duhamelPotential E.2 T g p)
      have h2 := hCb p
      have h3 := hq p₀.time p hp
      linarith⟩
    ((hc.mono (hs p₀.time)).sub (stripQuadraticBarrier_continuous H lam).continuousOn)
    (fun p hp => (hreg p hp).sub (stripQuadraticBarrier_regular H lam p))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (stripQuadraticBarrier_regular H lam p),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        heq p (ha p₀.time hp), stripQuadraticBarrier_operator]
      have hv : 1 ≤ A.a (p.velocity 0) (p.position 0) / lam :=
        (le_div_iff₀ hlam).2 (by simpa using (A.bounds (p.velocity 0) (p.position 0)).1)
      rw [neg_div]
      linarith [hg1 p])
    (fun p hp hpt => by rw [ht p hpt]; linarith [hq p₀.time p hp])
    (fun p hp hpf => by rw [hl p hpf]; linarith [hq p₀.time p hp])
  exact sub_nonpos.mp (hmax p₀ ⟨le_rfl, hp₀.1.le, subset_closure hp₀.2⟩)

open Parabolic
open SectionTwo

/-! # Smooth supersolution comparison for actual compact-source potentials

This is the comparison step used by the collar localization estimate. The source
potential is the existing actual Duhamel integral, not a separately supplied solution.
-/

/-- A nonnegative supersolution bounds the actual compact interior source potential. -/
theorem reconstruction_duhamel_le_barrier
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) T (g q : Point → ℝ)
    (hgn : ∀ p, 0 ≤ g p)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T)
    (hqc : Continuous q) (hqr : ∀ p, IsSliceRegularAt q p)
    (hqn : ∀ p ∈ evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ -g p)
    (p₀ : Point) (hp₀ : p₀ ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    duhamelPotential E.2 T g p₀ ≤ q p₀ := by
  obtain ⟨⟨-, C, -, hCb⟩, -, hsm, -, heq, hc, ht, hl, -⟩ :=
    kinetic_duhamel (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T g hgn hgs hgc hgU
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)
  have hs : movingClosedSlab (intervalDomain H) (fun _ => 0) p₀.time T ⊆
      evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have ha : movingActiveSlab (intervalDomain H) (fun _ => 0) p₀.time T ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hreg := fun p hp => reconstruction_slice_regular_of_contDiffOn
    (isOpen_duhamelCylinder hΩ continuous_const T) hsm p (ha hp)
  have hmax := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one (u := fun p => duhamelPotential E.2 T g p - q p)
    ⟨C, fun p hp => by
      linarith only [(le_abs_self (duhamelPotential E.2 T g p)).trans (hCb p), hqn p (hs hp)]⟩
    ((hc.mono hs).sub hqc.continuousOn)
    (fun p hp => (hreg p hp).sub (hqr p))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (hqr p),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero, heq p (ha hp)]
      linarith only [hqo p (ha hp)])
    (fun p hp hpt => by rw [ht p hpt]; linarith only [hqn p (hs hp)])
    (fun p hp hpf => by rw [hl p hpf]; linarith only [hqn p (hs hp)])
  exact sub_nonpos.mp (hmax p₀ ⟨le_rfl, hp₀.1.le, subset_closure hp₀.2⟩)

/-! # Exact restriction from infinite to finite physical time -/

/-- A finite valid pole is also valid for the infinite terminal horizon. -/
def stripPoleInfinite (H : Interval) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    StripPole H ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩

/-- Truncating the actual infinite-horizon Green measure gives the finite-horizon measure. -/
theorem stripGreenOfKernel_horizonRestriction H
    K (T : ℝ)
    e :
    stripGreenOfKernel H K T e =
      (stripGreenOfKernel H K ⊤ (stripPoleInfinite H T e)).restrict {p | p.time < T} := by
  let R := ENNReal.ofReal (T - e.1.time)
  have hh := greenMeasure_horizonRestriction K e.1.time R ⊤ le_top
    (Measure.dirac (stripPoleState H T e))
    (greenMeasure K e.1.time R (stripHorizon_pos H T e) _)
    (greenMeasure K e.1.time ⊤ ENNReal.zero_lt_top _)
    (greenMeasure_spec K _ _ _ _) (greenMeasure_spec K _ _ _ _)
  have hm : Measurable (fun q : ElapsedTime R × EvolutionAmbientState 1 =>
      (elapsedInclusion (show R ≤ ⊤ from le_top) q.1, q.2)) :=
    ((measurable_elapsedInclusion le_top).comp measurable_fst).prodMk measurable_snd
  have hs : {q : ElapsedTime ⊤ × EvolutionAmbientState 1 | ENNReal.ofReal q.1.1 < R} =
      elapsedPhysicalPoint e.1.time ⁻¹' {p : Point | p.time < T} := by
    ext q
    change ENNReal.ofReal q.1.1 < ENNReal.ofReal (T - e.1.time) ↔ e.1.time + q.1.1 < T
    rw [ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1))]
    constructor <;> intro h <;> linarith
  have hh' := congrArg (·.map (elapsedPhysicalPoint e.1.time)) hh
  rw [Measure.map_map (measurable_elapsedPhysicalPoint _ _) hm, hs,
    ← Measure.restrict_map (measurable_elapsedPhysicalPoint _ _)
      (show MeasurableSet {p : Point | p.time < T} from
        (isOpen_Iio.preimage continuous_time).measurableSet)] at hh'
  exact hh'

open scoped ProbabilityTheory

/-! # Borel dependence of the actual Green measure on its physical pole -/

private def infinitePoleQuery (H : Interval) (q : StripPole H ⊤ × ElapsedTime ⊤) :
    EvolutionQuery (intervalDomain H) (fun _ => 0) :=
  ⟨(q.1.1.time, (q.1.1.time + q.2.1, (q.1.1.velocity, q.1.1.position))),
    le_add_of_nonneg_right q.2.2.1.le, (stripPoleState H ⊤ q.1).2⟩

private theorem measurable_infinitePoleQuery H :
    Measurable (infinitePoleQuery H) := by
  have ht : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.1.1.time) :=
    (continuous_time.measurable.comp measurable_subtype_coe).comp measurable_fst
  apply Measurable.subtype_mk
  exact ht.prodMk ((ht.add (measurable_subtype_coe.comp measurable_snd)).prodMk (((continuous_velocity.measurable.comp measurable_subtype_coe).comp measurable_fst).prodMk
    ((continuous_position.measurable.comp measurable_subtype_coe).comp measurable_fst)))

/-- Set evaluations of the infinite-horizon measure are Borel in the actual valid pole. -/
theorem stripGreenOfKernel_infinite_measurable_apply H
    K E
    (hE : MeasurableSet E) :
    Measurable (fun e => stripGreenOfKernel H K ⊤ e E) := by
  let κ := K.master.comap (infinitePoleQuery H) (measurable_infinitePoleQuery H)
  have : ProbabilityTheory.IsFiniteKernel κ := by infer_instance
  have he : (stripGreenOfKernel H K ⊤ · E) =
      fun e => ∫⁻ τ, ∫⁻ w, E.indicator 1 (elapsedPhysicalPoint e.1.time (τ, w))
        ∂κ (e, τ) ∂elapsedVolume ⊤ := by
    funext e
    rw [← lintegral_indicator_one hE]
    exact stripGreenOfKernel_spec H K ⊤ e _ (measurable_one.indicator hE)
  rw [he]
  exact (((measurable_one.indicator hE).comp ((KineticPoint.measurable_equivProd_symm 1).comp
            ((((continuous_time.measurable.comp measurable_subtype_coe).comp measurable_fst.fst).add
              (measurable_subtype_coe.comp measurable_fst.snd)).prodMk (measurable_snd.snd.prodMk measurable_snd.fst)))).lintegral_kernel_prod_right' (κ := κ)).lintegral_prod_right

/-- Every admitted terminal horizon gives Borel pole dependence, without invalid query branches. -/
theorem stripGreenOfKernel_measurable_apply H
    K T
    E (hE : MeasurableSet E) :
    Measurable (fun e => stripGreenOfKernel H K T e E) := by
  cases T with
  | top => exact stripGreenOfKernel_infinite_measurable_apply H K E hE
  | coe t =>
    have he : (stripGreenOfKernel H K t · E) =
        fun e => stripGreenOfKernel H K ⊤ (stripPoleInfinite H t e)
          (E ∩ {p | p.time < t}) := by
      funext e
      rw [stripGreenOfKernel_horizonRestriction, Measure.restrict_apply hE]
    rw [he]
    exact (stripGreenOfKernel_infinite_measurable_apply H K _
      (hE.inter (isOpen_Iio.preimage continuous_time).measurableSet)).comp measurable_subtype_coe.subtype_mk

/-- The unique autonomous killed family has the source-required Borel pole dependence. -/
theorem stripGreen_measurable_apply
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T
    E (hE : MeasurableSet E) :
    Measurable (fun e => stripGreen hlam hLam A H T e E) :=
  stripGreenOfKernel_measurable_apply H _ T E hE

open TheoremA

/-! # Quadratic mass by interior smooth exhaustion and bounded comparison -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
include hlam hLam

/-- Finite-horizon quadratic mass follows from actual compact interior sources by exhaustion. -/
theorem stripGreenOfRealization_quadratic_mass H E
    (hE : IsStripEvolution A H E) (T : ℝ) e :
    stripGreenOfKernel H E.2 T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  obtain ⟨χ, hχ, hb, -, hcover⟩ := exists_increasing_smooth_interior_cutoffs ((isOpen_duhamelCylinder
    (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T).preimage (KineticPoint.homeomorphProd 1).symm.continuous)
  let g n := χ n ∘ KineticPoint.equivProd 1
  have hgc n :=
    (hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)
  have hgs n := (hχ n).1
  have hgcont n :=
    (hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous
  have hgD n : tsupport (g n) ⊆ D := by
    intro p hp
    exact (hχ n).2.2 ((tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) hp)
  let F n : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable,
      ⟨1, zero_le_one, fun p => by
        grind⟩⟩
  have hlim : ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      Tendsto (F · p) atTop (𝓝 ((1 : BoundedBorel Point) p)) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply PDE.mem_translateSet_iff_sub_mem.mpr
      simpa [sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate,
        sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := by
      simpa only [U, mem_preimage, Equiv.symm_apply_apply] using hnp
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hN n hn).symm
  have hI := stripPotentialOfKernel_tendsto H E.2 T e F 1 1
    (fun n p => by
      change |χ n (KineticPoint.equivProd 1 (sectionTwoPoint p))| ≤ 1
      rw [abs_of_nonneg (hb n _).1]
      exact (hb n _).2) hlim
  let q := (e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)
  have hbound n : stripPotentialOfKernel H E.2 T (F n) e ≤ q := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hcmp := strip_duhamel_le_quadratic hlam hLam A H E hE T (g n)
      (fun p => (hb n _).1) (fun p => (hb n _).2) (hgs n) (hgc n) (hgD n) p
        ⟨heT, (stripPoleState H T e).2.1⟩
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact (duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
        continuous_const T (g n) (fun p => (hb n _).1) (hgcont n) (hgc n)
        e.1.time heT (stripPoleState H T e)).symm
    rw [hIeq]
    simpa [stripQuadraticBarrier_eq, q, p, sectionTwoPoint] using hcmp
  rw [← ENNReal.ofReal_toReal (measure_ne_top (stripGreenOfKernel H E.2 T e) univ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : stripPotentialOfKernel H E.2 T 1 e =
      (stripGreenOfKernel H E.2 T e).real univ := by
    simp [stripPotentialOfKernel]
  rw [hc] at hI
  exact le_of_tendsto hI (Eventually.of_forall hbound)

/-- The canonical autonomous measure obeys the exact finite-horizon quadratic bound. -/
theorem stripGreen_finite_quadratic_mass H (T : ℝ)
    e :
    stripGreen hlam hLam A H T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) :=
  stripGreenOfRealization_quadratic_mass hlam hLam A H _
    (stripEvolution_spec hlam hLam A H) T e

end

/-! # Infinite-horizon quadratic Green mass and its finite-horizon specialization -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
include hlam hLam

/-- The quadratic barrier controls total Green mass even at the infinite horizon. -/
theorem stripGreenOfRealization_infinite_quadratic_mass H E
    (hE : IsStripEvolution A H E) e :
    stripGreenOfKernel H E.2 ⊤ e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  let T (n : ℕ) := e.1.time + n + 1
  have ht n : e.1.time < T n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let pole n : StripPole H (T n) :=
    ⟨e.1, WithTop.coe_lt_coe.mpr (ht n), e.2.2⟩
  let B n : Set Point := {p | p.time < T n}
  have hm : Monotone B := by
    intro n m hnm p hp
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    change p.time < e.1.time + m + 1
    change p.time < e.1.time + n + 1 at hp
    linarith
  have hun : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    change p.time < _
    linarith
  rw [← hun, hm.measure_iUnion]
  apply iSup_le
  intro n
  have hh := stripGreenOfKernel_horizonRestriction H E.2 (T n) (pole n)
  have he : stripPoleInfinite H (T n) (pole n) = e := rfl
  rw [he] at hh
  have hm := congrArg (· univ) hh
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  rw [← hm]
  exact stripGreenOfRealization_quadratic_mass hlam hLam A H E hE (T n) (pole n)

/-- The canonical Green measure has the exact quadratic bound at every admitted horizon. -/
theorem stripGreen_quadratic_mass H T
    e :
    stripGreen hlam hLam A H T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  cases T with
  | top =>
    exact stripGreenOfRealization_infinite_quadratic_mass hlam hLam A H _
      (stripEvolution_spec hlam hLam A H) e
  | coe t => exact stripGreen_finite_quadratic_mass hlam hLam A H t e

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
