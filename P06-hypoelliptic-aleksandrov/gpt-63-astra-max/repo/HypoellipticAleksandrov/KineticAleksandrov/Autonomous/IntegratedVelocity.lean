module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsWeightLimit

/-! # Smooth convex velocity test

The regularized absolute value has a positive second derivative on the velocity band.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

/-- Regularized absolute value with squared regularization parameter. -/
def velocityConvexProfile (R v : ℝ) : ℝ := Real.sqrt (R + v ^ 2)

section
variable {R : ℝ} (hR : 0 < R)
include hR

/-- First derivative of the convex profile. -/
theorem velocityConvexProfile_hasDerivAt v :
    HasDerivAt (velocityConvexProfile R) (v / Real.sqrt (R + v ^ 2)) v := by
  have hd := by
    have hpow := by
      simpa using hasDerivAt_pow 2 v
    exact hpow.const_add R
  have h := hd.sqrt
    (ne_of_gt (add_pos_of_pos_of_nonneg hR (sq_nonneg v)))
  convert h using 1
  · rfl
  · field_simp

/-- The total first derivative agrees with the explicit smooth formula. -/
theorem velocityConvexProfile_deriv :
    deriv (velocityConvexProfile R) = fun v => v / Real.sqrt (R + v ^ 2) := by
  funext v
  exact (velocityConvexProfile_hasDerivAt hR v).deriv

/-- Second derivative of the convex profile. -/
theorem velocityConvexProfile_second_deriv v :
    deriv (deriv (velocityConvexProfile R)) v =
      R / Real.sqrt (R + v ^ 2) ^ 3 := by
  rw [velocityConvexProfile_deriv hR]
  have hp := add_pos_of_pos_of_nonneg hR (sq_nonneg v)
  change deriv (id / velocityConvexProfile R) v = _
  rw [((hasDerivAt_id v).div (velocityConvexProfile_hasDerivAt hR v) (ne_of_gt (Real.sqrt_pos.2 hp))).deriv]
  dsimp only [velocityConvexProfile, id_eq]
  have hsq := Real.sq_sqrt hp.le
  field_simp
  nlinarith

end

/-- Increasing the squared regularization by `h` changes the profile by at most `sqrt h`.
This bound is independent of the velocity. -/
theorem velocityConvexProfile_increment {R h} (hR : 0 ≤ R) (hh : 0 ≤ h)
    v :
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
  · nlinarith [mul_nonneg hs hu]

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open SectionTwo

/-! # Bounded convex-difference occupation barrier

The difference cancels the linear growth of the two regularized absolute values.
-/

/-- Time-dependent regularized absolute value in physical coordinates. -/
def velocityHeatProfile (R Lam T : ℝ) (p : Point) : ℝ :=
  velocityConvexProfile (R + 2 * Lam * (T - p.time)) (p.velocity 0)

/-- Bounded cancellation of two convex profiles, in evolution coordinates. -/
def velocityOccupationBarrier (r Lam T : ℝ) (p : Point) : ℝ :=
  velocityHeatProfile (r ^ 2) Lam T (terminalPhysicalPoint p) -
    velocityHeatProfile (r ^ 2) 0 T (terminalPhysicalPoint p)

/-- The cancellation barrier is continuous, including the terminal slice. -/
theorem velocityOccupationBarrier_continuous r Lam T :
    Continuous (velocityOccupationBarrier r Lam T) := by
  apply Continuous.sub <;> apply Real.continuous_sqrt.comp <;>
    exact (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_time))).add
        ((continuous_apply 0).comp continuous_position |>.pow 2)

/-- Slice regularity holds throughout the past when the regularization is positive. -/
theorem velocityOccupationBarrier_regular {r Lam} (hr : 0 < r) (hLam : 0 ≤ Lam)
    T (p : Point) (hp : p.time ≤ T) :
    IsSliceRegularAt (velocityOccupationBarrier r Lam T) p := by
  apply IsSliceRegularAt.of_contDiffAt
  change ContDiffAt ℝ 2 (fun q : ℝ × (PDE.Vec 1 × PDE.Vec 1) =>
    Real.sqrt (r ^ 2 + 2 * Lam * (T - q.1) + q.2.1 0 ^ 2) -
      Real.sqrt (r ^ 2 + 2 * 0 * (T - q.1) + q.2.1 0 ^ 2)) _
  apply ContDiffAt.sub
  · apply ContDiffAt.sqrt (by fun_prop)
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg (p.position 0)])
  · apply ContDiffAt.sqrt (by fun_prop)
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg (p.position 0)])

/-- The cancellation is nonnegative and uniformly bounded by the square-root time scale. -/
theorem velocityOccupationBarrier_bounds {r Lam} (_hr : 0 < r) (hLam : 0 ≤ Lam)
    T p (hp : p.time ≤ T) :
    0 ≤ velocityOccupationBarrier r Lam T p ∧
      velocityOccupationBarrier r Lam T p ≤ Real.sqrt (2 * Lam * (T - p.time)) := by
  simpa [velocityOccupationBarrier, velocityHeatProfile, terminalPhysicalPoint] using velocityConvexProfile_increment (sq_nonneg r)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLam)
        (sub_nonneg.mpr hp)) (p.position 0)

/-- Exact operator of the expanding regularized absolute value. -/
theorem velocityHeatProfile_operator {R Lam T} p
    (hR : 0 < R + 2 * Lam * (T - p.time)) a :
    forwardScalarOperator a (velocityHeatProfile R Lam T) p =
      -Lam / Real.sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) +
        a (p.position 0) (p.velocity 0) *
          (R + 2 * Lam * (T - p.time)) /
            Real.sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) ^ 3 := by
  have ht : kineticTimeDerivative (velocityHeatProfile R Lam T) p =
      -Lam / Real.sqrt (R + 2 * Lam * (T - p.time) + p.velocity 0 ^ 2) := by
    have hd : HasDerivAt (fun t => R + 2 * Lam * (T - t) + p.velocity 0 ^ 2)
        (-2 * Lam) p.time := by
      convert ((hasDerivAt_const p.time T).sub (hasDerivAt_id p.time)).const_mul
        (2 * Lam) |>.const_add R |>.add_const (p.velocity 0 ^ 2) using 1
      · rfl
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
        Real.sqrt (R + 2 * Lam * (T - p.time) + p.velocity 0 ^ 2) ^ 3 := by
    rw [kineticVelocityHessian_scalar]
    exact velocityConvexProfile_second_deriv hR _
  rw [forwardScalarOperator, ht, hx, hv]
  ring

/-- Each expanding profile is slice regular on its positive-parameter region. -/
theorem velocityHeatProfile_native_regular R Lam T (p : Point)
    (hR : 0 < R + 2 * Lam * (T - p.time)) :
    IsSliceRegularAt (velocityHeatProfile R Lam T ∘ terminalPhysicalPoint) p := by
  apply IsSliceRegularAt.of_contDiffAt
  apply ContDiffAt.sqrt (by fun_prop)
  exact ne_of_gt (add_pos_of_pos_of_nonneg hR (sq_nonneg _))

/-- The expanding convex profile is a supersolution under the coefficient upper bound. -/
theorem velocityHeatProfile_operator_nonpos {R Lam T} p
    (hR : 0 < R + 2 * Lam * (T - p.time)) (hLam : 0 ≤ Lam)
    a (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (velocityHeatProfile R Lam T) p ≤ 0 := by
  rw [velocityHeatProfile_operator p hR]
  let Q := R + 2 * Lam * (T - p.time)
  have hp : 0 < Q + p.velocity 0 ^ 2 := add_pos_of_pos_of_nonneg hR (sq_nonneg _)
  have hsq := Real.sq_sqrt hp.le
  have he : -Lam / Real.sqrt (Q + p.velocity 0 ^ 2) +
      a (p.position 0) (p.velocity 0) * Q /
        Real.sqrt (Q + p.velocity 0 ^ 2) ^ 3 =
      (a (p.position 0) (p.velocity 0) * Q - Lam * (Q + p.velocity 0 ^ 2)) /
        Real.sqrt (Q + p.velocity 0 ^ 2) ^ 3 := by
    field_simp
    nlinarith
  rw [he]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [mul_nonneg hLam (sq_nonneg (p.velocity 0))]
  · positivity

/-- The bounded cancellation has a strictly negative forcing on the velocity band. -/
theorem velocityOccupationBarrier_operator {lam Lam r} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (hr : 0 < r) T (p : Point)
    (hp : p.time ≤ T) :
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (velocityOccupationBarrier r Lam T) p ≤
        -lam * (r ^ 2 / Real.sqrt (r ^ 2 + (p.position 0) ^ 2) ^ 3) := by
  have hLam := (hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2
  have hR : 0 < r ^ 2 + 2 * Lam * (T - p.time) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
      (mul_nonneg (mul_nonneg (by norm_num) hLam) (sub_nonneg.mpr hp))
  have h0 : 0 < r ^ 2 + 2 * 0 * (T - p.time) := by simpa using sq_pos_of_pos hr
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
  have hd : 0 ≤ r ^ 2 / Real.sqrt (r ^ 2 + p.position 0 ^ 2) ^ 3 := by positivity
  dsimp only [terminalPhysicalPoint] at hh ⊢
  simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_div, zero_add]
  rw [mul_div_assoc]
  have hm := mul_le_mul_of_nonneg_right (A.bounds (p.velocity 0) (p.position 0)).1 hd
  linarith

open Set MeasureTheory Parabolic
open Evolution Occupation

/-! # Full-space occupation supersolution comparison

The source
potential is the existing actual Duhamel integral, not a separately supplied solution.
-/

/-! # Actual compact convex-profile source tests -/

/-- Positive forcing density supplied by the convex velocity profile. -/
def velocityOccupationDensity (r v : ℝ) : ℝ :=
  r ^ 2 / Real.sqrt (r ^ 2 + v ^ 2) ^ 3

/-- The convex forcing density is smooth. -/
theorem velocityOccupationDensity_contDiff {r} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (velocityOccupationDensity r) := by
  apply contDiff_const.div
    (((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun v => ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg v]))).pow 3)
  intro v
  exact pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.2
    (by nlinarith [sq_pos_of_pos hr, sq_nonneg v])))

/-- The forcing density is nonnegative everywhere. -/
theorem velocityOccupationDensity_nonneg r v : 0 ≤ velocityOccupationDensity r v := by
  unfold velocityOccupationDensity
  positivity

/-- A smooth compact unit probe multiplied by the density is a valid compact source. -/
theorem velocity_profile_source_bound
    {lam Lam r} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) E (hE : IsFullSpaceEvolution A E)
    (hr : 0 < r) T
    (f : ℝ × EvolutionAmbientState 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ {q | q.1 < T})
    (hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (p : Point) (hp : p.time < T) :
    duhamelPotential E.2 T
      (fun q => f (q.time, q.position, q.velocity) *
        (lam * velocityOccupationDensity r (q.position 0))) p ≤
      Real.sqrt (2 * Lam * (T - p.time)) := by
  let g := fun q : Point => f (q.time, q.position, q.velocity) *
    (lam * velocityOccupationDensity r (q.position 0))
  have hLn := hlam.le.trans hLam
  have hb : duhamelPotential E.2 T g p ≤ (velocityOccupationBarrier r Lam T) p := by
    have hqn : ∀ p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T, 0 ≤ (velocityOccupationBarrier r Lam T) p := fun q hq => (velocityOccupationBarrier_bounds hr hLn T q hq.1).1
    have hqo : ∀ p ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T,
          transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) (velocityOccupationBarrier r Lam T) p ≤ -g p := fun q hq => by
      have he := velocityOccupationBarrier_operator hlam A hr T q hq.1.le
      have hm := mul_le_mul_of_nonneg_right (hf01 (q.time, q.position, q.velocity)).2
        (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r (q.position 0)))
      change _ ≤ -lam * velocityOccupationDensity r (q.position 0) at he
      linarith
    have hp₀ : p ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T := by
      refine ⟨hp, ?_⟩
      change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
      rw [movingDomain_wholeSpace]
      trivial
    obtain ⟨⟨-, C, -, hCb⟩, -, hsm, -, heq, hc, ht, hl, -⟩ :=
      kinetic_duhamel (by omega) autonomousWholeDomain_admissible (zeroCurve_piecewiseC1 1)
        hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
        (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
        (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
        E.1 E.2 hE T g (fun q => mul_nonneg (hf01 _).1 (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r _)))
          (hf.mul (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
            ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))) (hfc.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
          (by
            intro q hq
            refine ⟨hfU (tsupport_comp_subset_preimage f
              (KineticPoint.homeomorphProd 1).continuous (tsupport_mul_subset_left hq)), ?_⟩
            change q.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) q.time
            rw [movingDomain_wholeSpace]
            trivial)
    have hΩ := isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible
    have hs : movingClosedSlab autonomousWholeDomain (fun _ => 0) p.time T ⊆
        evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T :=
      fun _ hp => ⟨hp.2.1, hp.2.2⟩
    have ha : movingActiveSlab autonomousWholeDomain (fun _ => 0) p.time T ⊆
        evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T :=
      fun _ hp => ⟨hp.2.1, hp.2.2⟩
    have hreg := fun p hp => reconstruction_slice_regular_of_contDiffOn
      (isOpen_duhamelCylinder hΩ continuous_const T) hsm p (ha hp)
    have hmax := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
      (identityDrift_bounds 1).1 (le_refl 0) zero_le_one (u := fun p => duhamelPotential E.2 T g p - (velocityOccupationBarrier r Lam T) p)
      ⟨C, fun p hp => by
        linarith only [(le_abs_self (duhamelPotential E.2 T g p)).trans (hCb p), hqn p (hs hp)]⟩
      ((hc.mono hs).sub (velocityOccupationBarrier_continuous r Lam T).continuousOn)
      (fun p hp => (hreg p hp).sub ((velocityOccupationBarrier_regular hr hLn T) p hp.2.1.le))
      (fun p hp => by
        rw [viscousTransportedOperator_sub (hreg p hp) ((velocityOccupationBarrier_regular hr hLn T) p hp.2.1.le),
          viscousTransportedOperator_zero, viscousTransportedOperator_zero, heq p (ha hp)]
        linarith only [hqo p (ha hp)])
      (fun p hp hpt => by rw [ht p hpt]; linarith only [hqn p (hs hp)])
      (fun p hp hpf => by rw [hl p hpf]; linarith only [hqn p (hs hp)])
    exact sub_nonpos.mp (hmax p ⟨le_rfl, hp₀.1.le, subset_closure hp₀.2⟩)
  exact hb.trans (velocityOccupationBarrier_bounds hr hLn T p hp.le).2

open scoped ENNReal

/-! # Passing compact smooth source bounds to total occupation mass -/

/-- Inner regularity transfers a uniform bound on smooth compact unit tests to mass. -/
theorem measure_mass_le_of_smooth_unit_tests {E} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SigmaCompactSpace E]
    (mu : Measure E) [IsFiniteMeasure mu] {U} (hU : IsOpen U)
    (hs : mu.restrict U = mu) C
    (h : ∀ f, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ x, f x ∂mu ≤ C) :
    mu univ ≤ ENNReal.ofReal C := by
  have he : mu univ = mu U := by
    conv_lhs => rw [← hs]
    simp
  rw [he, hU.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f, hfs, hfc, hfU, hf01, hfK⟩ :=
    HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff hK hU hKU
  have hi : Integrable f mu := hfs.continuous.integrable_of_hasCompactSupport hfc
  calc
    mu K = ∫⁻ x, K.indicator 1 x ∂mu := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂mu := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · simp [indicator_of_mem hx, hfK x hx]
      · simp [indicator_of_notMem hx]
    _ = ENNReal.ofReal (∫ x, f x ∂mu) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun x => (hf01 x).1))).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (h f hfs hfc hfU hf01)

open Filter

/-! # Full-space Green measure in raw elapsed-time coordinates -/

/-- Actual native initial state corresponding to a physical point. -/
def velocityInitialState (z : Z) : EvolutionState autonomousWholeDomain (fun _ => 0) 0 :=
  ⟨(wholeQuery 0 z).1.2.2, (wholeQuery 0 z).2.2⟩

/-- Actual finite-horizon occupation measure. -/
def velocityGreen (E : FullSpaceEvolution) (T : ℝ) (hT : 0 < T) (z : Z) :
    Measure (ElapsedTime (ENNReal.ofReal T) × EvolutionAmbientState 1) :=
  greenMeasure E.2 0 (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)
    (Measure.dirac (velocityInitialState z))

/-- Finite-horizon occupation has mass at most the elapsed horizon. -/
theorem velocityGreen_mass_le E T hT z :
    velocityGreen E T hT z univ ≤ ENNReal.ofReal T := by
  simpa [preimage_univ, Measure.dirac_apply_of_mem, one_mul, elapsedVolume_univ T hT] using greenMeasure_timeMarginal_le E.2 0 (ENNReal.ofReal T)
      (Measure.dirac (velocityInitialState z)) (velocityGreen E T hT z)
      (greenMeasure_spec E.2 0 _ _ _) univ MeasurableSet.univ

/-- Finite-horizon occupation is a finite measure. -/
instance velocityGreen_isFiniteMeasure (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) : IsFiniteMeasure (velocityGreen E T hT z) :=
  ⟨(velocityGreen_mass_le E T hT z).trans_lt ENNReal.ofReal_lt_top⟩

/-- Remove only the elapsed-time subtype; spatial coordinates remain native. -/
def velocityElapsedRaw {T : ℝ}
    (q : ElapsedTime (ENNReal.ofReal T) × EvolutionAmbientState 1) :
    ℝ × EvolutionAmbientState 1 := (q.1.1, q.2)

/-- The raw elapsed-coordinate map is measurable. -/
theorem velocityElapsedRaw_measurable T :
    Measurable (velocityElapsedRaw (T := T)) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

/-- Occupation measure on the ambient finite-dimensional raw coordinates. -/
def velocityGreenRaw (E : FullSpaceEvolution) (T : ℝ) (hT : 0 < T) (z : Z) :
    Measure (ℝ × EvolutionAmbientState 1) :=
  (velocityGreen E T hT z).map velocityElapsedRaw

/-- Raw occupation is finite. -/
instance velocityGreenRaw_isFiniteMeasure (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) : IsFiniteMeasure (velocityGreenRaw E T hT z) := by
  unfold velocityGreenRaw
  infer_instance

/-- Every raw occupation point lies strictly before the terminal time. -/
theorem velocityGreenRaw_restrict_past E T
    hT z :
    (velocityGreenRaw E T hT z).restrict {q | q.1 < T} = velocityGreenRaw E T hT z := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (velocityElapsedRaw_measurable T).aemeasurable
    (measurableSet_lt measurable_fst measurable_const)).2
  exact Eventually.of_forall fun q => (ENNReal.ofReal_lt_ofReal_iff hT).mp q.1.2.2

/-! # Real quadratic velocity moments of the actual full-space evolution

The unbounded-test truncation and Fatou proof is reused from the deterministic G3 lane.
-/

/-- The sharp quadratic moment bound in the source's real-integral normalization. -/
theorem velocity_moment_le
    {lam Lam : ℝ} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    T z :
    (∫ w, (w.2 - z.2) ^ 2 ∂kernelXV E T z) ≤ 2 * Lam * T := by
  have h := kernelXV_velocity_2_moment hlam A E hE z T
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable (fun w => (w.2 - z.2) ^ 2) (kernelXV E T z) from by
        apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
          (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.2 - z.2)))).mp
        exact ne_of_lt ((kernelXV_velocity_2_moment hlam A E hE z T).trans_lt
          ENNReal.ofReal_lt_top))
    (Filter.Eventually.of_forall (fun w => sq_nonneg (w.2 - z.2)))] at h
  have hL := (hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-! # Measurable velocity-band occupation from smooth convex sources -/

/-- Velocity band in raw evolution spacetime coordinates. -/
def velocityRawBand (r : ℝ) : Set (ℝ × EvolutionAmbientState 1) :=
  {q | |q.2.1 0| ≤ 3 * r}

/-- The raw velocity band is measurable. -/
theorem velocityRawBand_measurable r : MeasurableSet (velocityRawBand r) := by
  apply measurableSet_le
  · fun_prop
  · exact measurable_const

section
variable {lam Lam r T : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (hr : 0 < r)
include hlam hLam hE hr

/-- A unit test of restricted band occupation is bounded by its actual convex source. -/
theorem velocityGreenRaw_band_test_le hT z
    f (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ {q | q.1 < T})
    (hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1) :
    (∫ q in velocityRawBand r, f q ∂velocityGreenRaw E T hT z) ≤
      (64 * r / lam) * Real.sqrt (2 * Lam * T) := by
  let mu := velocityGreenRaw E T hT z
  let g := fun q =>
    f q * (lam * velocityOccupationDensity r (q.2.1 0))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.mul
    (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))
  have hgc : HasCompactSupport g := hfc.mul_right
  have hc0 : 0 ≤ 64 * r / lam := by positivity
  have hm : (∫ q in velocityRawBand r, f q ∂mu) ≤
      64 * r / lam * ∫ q, g q ∂mu := by
    rw [← integral_indicator (velocityRawBand_measurable r), ← integral_const_mul]
    apply integral_mono ((hf.continuous.integrable_of_hasCompactSupport hfc).indicator (velocityRawBand_measurable r)) ((hg.continuous.integrable_of_hasCompactSupport hgc).const_mul _)
    intro q
    by_cases hq : q ∈ velocityRawBand r
    · rw [indicator_of_mem hq]
      have hl : 1 ≤ 64 * r / lam *
          (lam * velocityOccupationDensity r (q.2.1 0)) := by
        have he : 64 * r / lam * (lam * velocityOccupationDensity r (q.2.1 0)) =
            64 * r * velocityOccupationDensity r (q.2.1 0) := by
          field_simp
        rw [he]
        simpa [velocityOccupationDensity, mul_comm] using
          (div_le_iff₀ (by positivity : 0 < 64 * r)).mp (show 1 / (64 * r) ≤ r ^ 2 / Real.sqrt (r ^ 2 + q.2.1 0 ^ 2) ^ 3 from by
              let v := q.2.1 0
              have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
                (sq_nonneg v)
              have hsq := Real.sq_sqrt hp.le
              have hv2 : v ^ 2 ≤ 9 * r ^ 2 := by
                have h := pow_le_pow_left₀ (abs_nonneg v) hq 2
                rw [sq_abs] at h
                nlinarith only [h]
              have hb : Real.sqrt (r ^ 2 + v ^ 2) ≤ 4 * r := by
                nlinarith
              apply (div_le_div_iff₀ (by positivity) (by positivity)).2
              nlinarith)
      nlinarith only [mul_le_mul_of_nonneg_left hl (hf01 q).1]
    · rw [indicator_of_notMem hq]
      exact mul_nonneg hc0 (mul_nonneg (hf01 q).1
        (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r _)))
  exact hm.trans (mul_le_mul_of_nonneg_left
    (by
      let g := fun q : Point => f (q.time, q.position, q.velocity) *
        (lam * velocityOccupationDensity r (q.position 0))
      have hs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g) := hf.mul
        (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
          ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))
      have hrep := duhamelPotential_eq_greenMeasure E.2 autonomousWholeDomain_measurable
        continuous_const T g (fun q => mul_nonneg (hf01 _).1
          (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r _))) (hs.continuous.comp (KineticPoint.homeomorphProd 1).continuous) (hfc.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right 0 hT (velocityInitialState z)
      have hb := velocity_profile_source_bound hlam hLam A E hE hr T f hf hfc hfU hf01
        ⟨0, fun _ => z.2, fun _ => z.1⟩ hT
      change (∫ q, rawLift g q ∂(velocityGreen E T hT z).map velocityElapsedRaw) ≤ _
      rw [integral_map (velocityElapsedRaw_measurable T).aemeasurable
        hs.continuous.aestronglyMeasurable]
      have hI D hD (hDT : D = T) :
          (∫ q : ElapsedTime (ENNReal.ofReal D) × EvolutionAmbientState 1,
            g ⟨0 + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure E.2 0 (ENNReal.ofReal D)
              (ENNReal.ofReal_pos.mpr hD) (Measure.dirac (velocityInitialState z))) =
          ∫ q, rawLift g (velocityElapsedRaw q) ∂velocityGreen E T hT z := by
        subst D
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          change _ = g ⟨q.1.1, q.2.1, q.2.2⟩
          simp
      exact ((hI (T - 0) (sub_pos.mpr hT) (by ring)).symm.trans hrep.symm).trans_le (by simpa [velocityInitialState, wholeQuery, wholeSpaceQuery] using hb)) hc0)

/-- Uniform measurable-band occupation bound, with a constant depending only on ellipticity. -/
theorem velocityGreenRaw_band_mass_le hT z :
    velocityGreenRaw E T hT z (velocityRawBand r) ≤
      ENNReal.ofReal ((64 * r / lam) * Real.sqrt (2 * Lam * T)) := by
  let mu := (velocityGreenRaw E T hT z).restrict (velocityRawBand r)
  have h := measure_mass_le_of_smooth_unit_tests mu
    (isOpen_lt continuous_fst continuous_const) (by
      rw [Measure.restrict_comm, velocityGreenRaw_restrict_past]
      exact measurableSet_lt measurable_fst measurable_const)
    (64 * r / lam * Real.sqrt (2 * Lam * T))
    (velocityGreenRaw_band_test_le hlam hLam A E hE hr hT z)
  simpa [mu] using h

end

/-! # Time integration of actual velocity-band transition probabilities -/

/-- Velocity band on the native terminal state. -/
def velocityNativeBand (r : ℝ) : Set (EvolutionAmbientState 1) := {w | |w.1 0| ≤ 3 * r}

/-- Native terminal velocity bands are measurable. -/
theorem velocityNativeBand_measurable r : MeasurableSet (velocityNativeBand r) :=
  measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_fst))
    measurable_const

/-- Actual transition probability of the velocity band, extended to negative times by time zero. -/
def velocityBandProbability (E : FullSpaceEvolution) (r : ℝ) (z : Z) (t : ℝ) : ℝ≥0∞ :=
  E.2.master (wholeQuery (Real.toNNReal t) z) (velocityNativeBand r)

/-- Actual band probabilities depend measurably on elapsed time. -/
theorem velocityBandProbability_measurable E r z :
    Measurable (velocityBandProbability E r z) :=
  (E.2.master.measurable_coe (velocityNativeBand_measurable r)).comp
    (wholeQuery_realTime_measurable z)

/-- Band transition probabilities are bounded by one. -/
theorem velocityBandProbability_le_one E r z t :
    velocityBandProbability E r z t ≤ 1 :=
  (measure_mono (subset_univ _)).trans (E.2.mass_le_one _)

/-- Green band mass is the unnormalized elapsed-time integral of transition probabilities. -/
theorem velocityGreenRaw_band_eq_lintegral E
    {T} hT r z :
    velocityGreenRaw E T hT z (velocityRawBand r) =
      ∫⁻ t in Ioo 0 T, velocityBandProbability E r z t := by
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
  have hh : (∫⁻ t : ElapsedTime (ENNReal.ofReal T),
      ∫⁻ w, (velocityElapsedRaw (T := T) ⁻¹' velocityRawBand r).indicator 1 (t, w) ∂E.2.master (elapsedQuery 0 (velocityInitialState z) t)
        ∂elapsedVolume (ENNReal.ofReal T)) =
      ∫⁻ t : ElapsedTime (ENNReal.ofReal T), velocityBandProbability E r z t
        ∂elapsedVolume (ENNReal.ofReal T) := by
    apply lintegral_congr
    intro t
    rw [he]
    exact lintegral_indicator_one (velocityNativeBand_measurable r)
  rw [hh]
  apply (lintegral_subtype_comap (μ := volume)
    (measurableSet_elapsedTime (ENNReal.ofReal T)) (velocityBandProbability E r z)).trans
  have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal T} = Ioo 0 T := by
    ext t
    exact and_congr_right fun _ => ENNReal.ofReal_lt_ofReal_iff hT
  rw [hset]

/-! # The velocity band as a bounded Borel semigroup test -/

/-- The literal unit indicator of the physical velocity band. -/
def velocityBandDatum (r : ℝ) : BoundedBorel (EvolutionAmbientState 1) := by
  let B : Set (EvolutionAmbientState 1) := {w | |w.2 0| ≤ 3 * r}
  have hB : MeasurableSet B := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))
    measurable_const
  exact ⟨B.indicator (fun _ => 1), measurable_const.indicator hB,
    ⟨1, zero_le_one, fun w => by
      by_cases hw : |w.2 0| ≤ 3 * r <;> simp [B, Set.indicator, hw]⟩⟩

/-- The source band test evaluated by the actual physical semigroup. -/
def velocityBandAction (E : FullSpaceEvolution) (r t : ℝ) (z : Z) : ℝ :=
  fullSpacePhysicalSemigroup E (Real.toNNReal t) (velocityBandDatum r)
    (fun _ => z.1, fun _ => z.2)

/-- The semigroup band action is exactly the real transition probability. -/
theorem velocityBandAction_eq_probability {lam Lam} (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E) r t z :
    velocityBandAction E r t z = (velocityBandProbability E r z t).toReal := by
  rw [velocityBandAction, fullSpacePhysicalSemigroup_eq_action A E hE,
    fullSpaceAction_eq_zeroTime A E hE _ _ (Real.toNNReal t).property]
  have : IsFiniteMeasure (E.2.master (wholeQuery (Real.toNNReal t) z)) :=
    ⟨(E.2.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  change (∫ w, (velocityNativeBand r).indicator (fun _ => 1) w
    ∂E.2.master (wholeQuery (Real.toNNReal t) z)) = _
  rw [integral_indicator (velocityNativeBand_measurable r)]
  simp [integral_const, smul_eq_mul, mul_one, Measure.real, velocityBandProbability,
    Measure.restrict_apply, univ_inter]

/-- In physical scalar coordinates the same probability is the band mass of `kernelXV`. -/
theorem velocityBandProbability_eq_kernelXV E r t z :
    velocityBandProbability E r z t =
      kernelXV E (Real.toNNReal t) z {w | |w.2| ≤ 3 * r} := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable]
  · rfl
  · measurability

/-! # Uniform velocity occupation and quadratic moment

This is the source node `l:timed-entrance#integrated-velocity` for smooth autonomous
coefficients. The band test is the literal bounded Borel indicator under the actual semigroup.
-/

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
