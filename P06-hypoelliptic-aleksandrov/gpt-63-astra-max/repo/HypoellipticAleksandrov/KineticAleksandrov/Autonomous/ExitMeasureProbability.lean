module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitFunctional
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitMeasureRiesz

/-! # The uniquely characterized Riesz exit measure of the actual strip evolution -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov
open scoped CompactlySupported ENNReal

/-- The closed exit carrier inherits local compactness from kinetic spacetime. -/
instance stripClosedExit_locallyCompactSpace (H : Interval) (T : ℝ) :
    LocallyCompactSpace (stripClosedExit H T) := by
  let : LocallyCompactSpace Point :=
    (KineticPoint.homeomorphProd 1).isClosedEmbedding.locallyCompactSpace
  exact (isClosed_stripClosedExit H T).locallyCompactSpace

/-- The closed exit carrier has a countable topological basis. -/
instance stripClosedExit_secondCountableTopology (H : Interval) (T : ℝ) :
    SecondCountableTopology (stripClosedExit H T) := by
  let : SecondCountableTopology Point := (KineticPoint.homeomorphProd 1).secondCountableTopology
  infer_instance

section
variable {lam Lam : ℝ}

/-- There is exactly one subprobability measure with the full boundary-functional action. -/
theorem existsUnique_strip_exit hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e :
    ∃! μ : Measure (stripClosedExit H T), μ univ ≤ 1 ∧
      ∀ f, ∫ p, f p ∂μ =
        stripBoundaryFunctional hlam hLam A H E hE T e f :=
  existsUnique_boundaryFunctional_measure (stripBoundaryFunctional hlam hLam A H E hE T e)
    (stripBoundaryFunctional_spec hlam hLam A H E hE T e).1

/-- The exit measure is chosen only from the proved unique full compact-test characterization. -/
def stripExitMeasureOnBoundary (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    Measure (stripClosedExit H T) :=
  (existsUnique_strip_exit hlam hLam A H E hE T e).exists.choose

/-- Full characterization of the unique exit measure on its closed boundary carrier. -/
theorem stripExitMeasureOnBoundary_spec hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e :
    stripExitMeasureOnBoundary hlam hLam A H E hE T e univ ≤ 1 ∧
      ∀ f,
        ∫ p, f p ∂stripExitMeasureOnBoundary hlam hLam A H E hE T e =
          stripBoundaryFunctional hlam hLam A H E hE T e f :=
  (existsUnique_strip_exit hlam hLam A H E hE T e).exists.choose_spec

end

/-- Each uniquely characterized exit measure is finite. -/
instance stripExitMeasureOnBoundary_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    IsFiniteMeasure (stripExitMeasureOnBoundary hlam hLam A H E hE T e) :=
  ⟨lt_of_le_of_lt (stripExitMeasureOnBoundary_spec hlam hLam A H E hE T e).1 (by simp)⟩

/-- The physical exit measure is the image of that unique boundary measure. -/
def stripExitOfRealization
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) : Measure Point :=
  (stripExitMeasureOnBoundary hlam hLam A H E hE T e).map Subtype.val

/-- The physical exit measure is finite. -/
instance stripExitOfRealization_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    IsFiniteMeasure (stripExitOfRealization hlam hLam A H E hE T e) := by
  unfold stripExitOfRealization
  infer_instance

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The physical exit measure has mass at most one. -/
theorem stripExitOfRealization_mass_le_one H E
    hE T e :
    stripExitOfRealization hlam hLam A H E hE T e univ ≤ 1 := by
  unfold stripExitOfRealization
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ]
  exact (stripExitMeasureOnBoundary_spec hlam hLam A H E hE T e).1

/-- The physical measure is supported on the full closed terminal/lateral exit carrier. -/
theorem stripExitOfRealization_compl_closedExit H E
    hE T e :
    stripExitOfRealization hlam hLam A H E hE T e (stripClosedExit H T)ᶜ = 0 := by
  unfold stripExitOfRealization
  rw [Measure.map_apply measurable_subtype_coe
    (isClosed_stripClosedExit H T).measurableSet.compl]
  simp

/-- Actual homogeneous probe values are exactly the physical exit integrals. -/
theorem stripExitOfRealization_probe_integral H E
    hE T e
    f :
    ∫ p, exitProbePhysical f p ∂stripExitOfRealization hlam hLam A H E hE T e =
      exitProbeValue A H E T e f := by
  unfold stripExitOfRealization
  rw [integral_map measurable_subtype_coe.aemeasurable
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable]
  change (∫ p, exitProbeCcLinear H T f p
    ∂stripExitMeasureOnBoundary hlam hLam A H E hE T e) = _
  rw [(stripExitMeasureOnBoundary_spec hlam hLam A H E hE T e).2,
    (stripBoundaryFunctional_spec hlam hLam A H E hE T e).2]
  rfl

end

open SectionTwo TheoremA Evolution

/-! # Borel pole dependence of the actual unique exit family -/

/-- Fixed bounded Borel sources have Borel Green potentials as functions of the pole. -/
theorem reconstruction_green_potential_measurable H
    K T g :
    Measurable (fun e => stripPotentialOfKernel H K T g e) := by
  have hΓ :=
    Measure.measurable_measure.mpr (stripGreenOfKernel_measurable_apply H K T)
  have heq : (stripPotentialOfKernel H K T g) =
      fun e => (∫⁻ p, ENNReal.ofReal (g p) ∂stripGreenOfKernel H K T e).toReal -
        (∫⁻ p, ENNReal.ofReal (-g p) ∂stripGreenOfKernel H K T e).toReal := by
    funext e
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (stripGreen_integrable_boundedBorel H K T e g)
  rw [heq]
  exact ((Measure.measurable_lintegral g.measurable.ennreal_ofReal).comp hΓ).ennreal_toReal.sub ((Measure.measurable_lintegral g.measurable.neg.ennreal_ofReal).comp hΓ).ennreal_toReal

/-! # Canonical autonomous exit measures from the unique evolution and Riesz characterizations -/

/-- The canonical exit measure uses the independently characterized autonomous evolution. -/
def stripExit
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) : Measure Point :=
  stripExitOfRealization hlam hLam A H (stripEvolution hlam hLam A H)
    (stripEvolution_spec hlam hLam A H) T e

/-- Each canonical exit measure is finite. -/
instance stripExit_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) : IsFiniteMeasure (stripExit hlam hLam A H T e) := by
  unfold stripExit
  infer_instance

/-- The canonical family has Borel dependence on its valid pole. -/
theorem stripExit_measurable
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T :
    Measurable (stripExit hlam hLam A H T) :=
  by
    let E := stripEvolution hlam hLam A H
    let hE := stripEvolution_spec hlam hLam A H
    let Ω := stripExitOfRealization hlam hLam A H E hE T
    let ν e :=
      (Ω e).map reconstructionPhysicalHomeomorph.symm
    let (e : StripPole H T) : IsFiniteMeasure (ν e) := (fun e => by infer_instance) e
    have hv := measurable_measure_family_of_smooth_tests ν (fun e => by
      rw [Measure.map_apply reconstructionPhysicalHomeomorph.symm.continuous.measurable
        MeasurableSet.univ, preimage_univ]
      exact stripExitOfRealization_mass_le_one hlam hLam A H E hE T e)
      (fun f hf => by
        let F : exitProbeSubmodule := ⟨f, hf, f.hasCompactSupport⟩
        have heq : (∫ x, f x ∂ν ·) = fun e => exitProbeValue A H E T e F := by
          funext e
          rw [integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
            (show AEStronglyMeasurable f _ from
              f.continuous.measurable.aestronglyMeasurable)]
          exact stripExitOfRealization_probe_integral hlam hLam A H E hE T e F
        rw [heq]
        exact ((exitProbePhysical_continuous_compact F).1.measurable.comp measurable_subtype_coe).add
          (reconstruction_green_potential_measurable H E.2 T (exitProbeOperatorDatum A F)))
    have hh := (Measure.measurable_map reconstructionPhysicalHomeomorph
      reconstructionPhysicalHomeomorph.continuous.measurable).comp hv
    have heq : (fun e => (ν e).map reconstructionPhysicalHomeomorph) = Ω := by
      funext e
      rw [Measure.map_map reconstructionPhysicalHomeomorph.continuous.measurable
        reconstructionPhysicalHomeomorph.symm.continuous.measurable]
      simp
    change Measurable (fun e => (ν e).map reconstructionPhysicalHomeomorph) at hh
    rwa [heq] at hh

/-! # Exit times cannot precede the pole time -/

/-- Every derivative term in the packed operator vanishes outside the test's support. -/
theorem reconstruction_operator_zero_off_tsupport
    B b
    f (x : EvolutionVec 1) (hx : x ∉ tsupport f) :
    transportedOperator B b f x = 0 := by
  simp [transportedOperator, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx,
    fun j => fderiv_of_notMem_tsupport (𝕜 := ℝ)
    (fun h => hx (tsupport_fderiv_apply_subset ℝ (basisV j) h)),
    zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

/-- The actual unique exit measure charges no point strictly before its pole. -/
theorem stripExitOfRealization_before_pole
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e :
    stripExitOfRealization hlam hLam A H E hE T e {p | p.time < e.1.time} = 0 := by
  let Ω := stripExitOfRealization hlam hLam A H E hE T e
  let ν := Ω.map reconstructionPhysicalHomeomorph.symm
  let U := {x | timeCoord 1 x < e.1.time}
  have hU : IsOpen U := isOpen_lt (timeCoord 1).continuous continuous_const
  have hle : ν.restrict U ≤ 0 := by
    apply measure_le_of_smooth_integral_le hU (by rw [Measure.restrict_restrict
      hU.measurableSet, inter_self])
    intro f hf hc hs _
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    have he : f (reconstructionPhysicalHomeomorph.symm e.1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have ht := hs hx
      change e.1.time < e.1.time at ht
      exact lt_irrefl _ ht
    have hg : (forwardScalarOperator A.a (exitProbePhysical F)) =ᵐ[
        stripGreenOfKernel H E.2 T e] 0 := by
      filter_upwards [reconstruction_green_ae_time_gt H E.2 T e] with p hp
      rw [exitProbePhysical_operator]
      apply reconstruction_operator_zero_off_tsupport
      intro hx
      exact (not_lt_of_ge hp.le) (hs hx)
    have hm : (∫ x, f x ∂ν) = 0 := by
      rw [integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
        hf.continuous.measurable.aestronglyMeasurable]
      refine (stripExitOfRealization_probe_integral hlam hLam A H E hE T e F).trans ?_
      change f (reconstructionPhysicalHomeomorph.symm e.1) +
        (∫ p, forwardScalarOperator A.a (exitProbePhysical F) p
          ∂stripGreenOfKernel H E.2 T e) = 0
      rw [he, integral_congr_ae hg]
      simp
    rw [integral_zero_measure,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))), hm]
  have hm : ν U = Ω {p | p.time < e.1.time} := by
    rw [Measure.map_apply reconstructionPhysicalHomeomorph.symm.continuous.measurable
      hU.measurableSet]
    rfl
  exact hm.symm.trans (by
    simpa using Measure.le_iff.mp hle univ MeasurableSet.univ)

/-- Almost every actual exit point has future time and velocity in the closed interval. -/
theorem stripExitOfRealization_ae_closed_future
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e :
    ∀ᵐ p ∂stripExitOfRealization hlam hLam A H E hE T e,
      e.1.time ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi := by
  have ht : ∀ᵐ p ∂stripExitOfRealization hlam hLam A H E hE T e,
      e.1.time ≤ p.time := by
    rw [ae_iff]
    simpa using
      stripExitOfRealization_before_pole hlam hLam A H E hE T e
  filter_upwards [(stripExitOfRealization_compl_closedExit hlam hLam A H E hE T e), ht] with p hp ht
  refine ⟨ht, ?_⟩
  rcases hp with hp | hp
  · exact ⟨hp.1.le, hp.2⟩
  · refine ⟨hp.1, ?_⟩
    rcases hp.2 with hv | hv <;> rw [hv]
    · exact ⟨le_rfl, H.ordered.le⟩
    · exact ⟨H.ordered.le, le_rfl⟩

open Filter Metric
open scoped Topology

/-! # Compact product cutoffs for the bounded smooth Green identity -/

/-- A fixed smooth scalar cutoff equal to one on the unit interval. -/
def reconstructionUnitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Rescaled position cutoffs are globally smooth, between zero and one. -/
theorem reconstructionUnitBump_properties :
    ContDiff ℝ (⊤ : ℕ∞) reconstructionUnitBump ∧
      HasCompactSupport reconstructionUnitBump ∧
      (∀ x, 0 ≤ reconstructionUnitBump x ∧ reconstructionUnitBump x ≤ 1) ∧
      ∃ D, 0 ≤ D ∧ ∀ x, |deriv reconstructionUnitBump x| ≤ D := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) reconstructionUnitBump := reconstructionUnitBump.contDiff
  obtain ⟨D, hD⟩ := reconstructionUnitBump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  exact ⟨hs, reconstructionUnitBump.hasCompactSupport,
    fun x => ⟨reconstructionUnitBump.nonneg, reconstructionUnitBump.le_one⟩,
    max D 0, le_max_right _ _, fun x => (hD x).trans (le_max_left _ _)⟩

/-- A position cutoff with radius `R` and outer radius `2R`. -/
def reconstructionPositionBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) :=
  ⟨R, 2 * R, hR, by linarith⟩

/-- Radius rescaling agrees with the previously verified scalar cutoff calculus. -/
theorem reconstructionPositionBump_eq_scaled R hR :
    (reconstructionPositionBump R hR) =
      scaledScalarCutoff reconstructionUnitBump R := by
  funext x
  simp only [ContDiffBump.apply, reconstructionPositionBump, reconstructionUnitBump,
    scaledScalarCutoff, sub_zero, smul_eq_mul]
  congr 1
  · field_simp
  · ring

/-- The cutoff derivative has a uniform inverse-radius bound. -/
theorem reconstructionPositionBump_deriv_bound R hR D
    (hD : ∀ x, |deriv reconstructionUnitBump x| ≤ D) x :
    |deriv (reconstructionPositionBump R hR) x| ≤ D / R := by
  rw [reconstructionPositionBump_eq_scaled]
  exact scaledScalarCutoff_deriv_bound _
    (reconstructionUnitBump_properties.1.of_le (by simp)) hR D hD x

/-- Expanding position cutoffs eventually equal one at every fixed position. -/
theorem reconstructionPositionBump_tendsto x :
    Tendsto (fun n : ℕ => reconstructionPositionBump (n + 1) (by positivity) x)
      atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have hn := tendsto_natCast_atTop_atTop.eventually_ge_atTop (|x|)
  filter_upwards [hn] with n hn
  symm
  apply (reconstructionPositionBump (n + 1) (by positivity)).one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, sub_zero]
  change _ ≤ (n : ℝ) + 1
  linarith

/-- The expanding position cutoff derivative converges to zero. -/
theorem reconstructionPositionBump_deriv_tendsto x :
    Tendsto (fun n : ℕ => deriv
      (reconstructionPositionBump (n + 1) (by positivity)) x) atTop (𝓝 0) := by
  obtain ⟨D, _, hD⟩ := reconstructionUnitBump_properties.2.2.2
  apply squeeze_zero_norm (fun n => ?_)
    (show Tendsto (fun n : ℕ => D / ((n : ℝ) + 1)) atTop (𝓝 0) from by
      simpa [div_eq_mul_inv, one_mul, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D)
  exact reconstructionPositionBump_deriv_bound _ (by positivity) D hD x

/-! # Position cutoff calculus in the fixed packed kinetic coordinates -/

/-- Exact derivative of a scalar cutoff depending only on transported position. -/
theorem reconstruction_position_cutoff_fderiv chi
    (hchi : Differentiable ℝ chi) x w :
    fderiv ℝ (fun y => chi (transportedCoord 1 y 0)) x w =
      deriv chi (transportedCoord 1 x 0) * transportedCoord 1 w 0 := by
  let c :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0).comp (transportedCoord 1)
  have hh := congrArg (· w)
    ((hchi (c x)).hasDerivAt.comp_hasFDerivAt x c.hasFDerivAt).fderiv
  simpa only [c, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_apply, smul_eq_mul] using! hh

/-- Only the transport derivative contributes to a pure position cutoff product. -/
theorem reconstruction_position_cutoff_operator
    B b
    chi (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    f (hf : ContDiff ℝ (⊤ : ℕ∞) f) x :
    transportedOperator B b (fun y => chi (transportedCoord 1 y 0) * f y) x =
      chi (transportedCoord 1 x 0) * transportedOperator B b f x +
        b (diffusedCoord 1 x) 0 * deriv chi (transportedCoord 1 x 0) * f x := by
  let c := fun y => chi (transportedCoord 1 y 0)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c :=
    hchi.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (transportedCoord 1).contDiff)
  have hcd := hc.differentiable (by simp)
  have hfd := hf.differentiable (by simp)
  have hcv y : fderiv ℝ c y (basisV 0) = 0 := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisV, transportedCoord_packPoint, Pi.zero_apply, mul_zero]
  have hct : fderiv ℝ c x basisT = 0 := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisT, transportedCoord_packPoint, Pi.zero_apply, mul_zero]
  have hcz : fderiv ℝ c x (basisZ 0) = deriv chi (transportedCoord 1 x 0) := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisZ, transportedCoord_packPoint, Pi.single_eq_same, mul_one]
  have hv : (fun y => fderiv ℝ (fun z => c z * f z) y (basisV 0)) =
      fun y => c y * fderiv ℝ f y (basisV 0) := by
    funext y
    rw [fderiv_fun_mul (hcd y) (hfd y)]
    simp [hcv]
  have hfv : Differentiable ℝ (fderiv ℝ f · (basisV 0)) :=
    ((hf.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  change transportedOperator B b (fun y => c y * f y) x = _
  simp only [transportedOperator, Fin.sum_univ_one]
  rw [hv, fderiv_fun_mul (hcd x) (hfd x), fderiv_fun_mul (hcd x) (hfv x)]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hcv, hct, hcz, mul_zero, add_zero]
  ring

/-! # Compact probe realization of a position-cutoff test on the entire future closed slab -/

/-- An arbitrary smooth physical test becomes a compact probe, with no cutoff error
in time or velocity on the specified future closed slab. -/
theorem exists_reconstruction_position_probe {lam Lam}
    (A : SmoothAutonomous lam Lam) (H : Interval) a T
    phi
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
    (bx : ContDiffBump (0 : ℝ)) :
    ∃ F,
      (∀ p, a ≤ p.time → p.time ≤ T → p.velocity 0 ∈ Icc H.lo H.hi →
        exitProbePhysical F p = bx (p.position 0) * phi p) ∧
      ∀ p, a ≤ p.time → p.time ≤ T → p.velocity 0 ∈ Icc H.lo H.hi →
        forwardScalarOperator A.a (exitProbePhysical F) p =
          bx (p.position 0) * forwardScalarOperator A.a phi p +
            p.velocity 0 * deriv bx (p.position 0) * phi p := by
  let Rt := max |a| |T| + 1
  let Rv := max |H.lo| |H.hi| + 1
  let bt := reconstructionPositionBump Rt (by positivity)
  let bv := reconstructionPositionBump Rv (by positivity)
  let f := phi ∘ reconstructionPhysicalHomeomorph
  let g := fun x =>
    bt (timeCoord 1 x) * bv (diffusedCoord 1 x 0) * bx (transportedCoord 1 x 0) * f x
  let F : exitProbeSubmodule := ⟨g, ((bt.contDiff.comp (timeCoord 1).contDiff).mul
    (bv.contDiff.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
      (diffusedCoord 1).contDiff))).mul
    (bx.contDiff.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
      (transportedCoord 1).contDiff)) |>.mul hphi, (by
          apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 (max bt.rOut (max bv.rOut bx.rOut)))
            (isClosed_tsupport _)
          apply closure_minimal _ isClosed_closedBall
          intro x hx
          have hn : bt (timeCoord 1 x) ≠ 0 ∧ bv (diffusedCoord 1 x 0) ≠ 0 ∧
              bx (transportedCoord 1 x 0) ≠ 0 := by
            aesop
          have ht : |timeCoord 1 x| < bt.rOut := by
            have hh : timeCoord 1 x ∈ Function.support bt := hn.1
            rw [bt.support_eq] at hh
            simpa using hh
          have hv : |diffusedCoord 1 x 0| < bv.rOut := by
            have hh : diffusedCoord 1 x 0 ∈ Function.support bv := hn.2.1
            rw [bv.support_eq] at hh
            simpa only [mem_ball, Real.dist_eq, sub_zero] using hh
          have hz : |transportedCoord 1 x 0| < bx.rOut := by
            have hh : transportedCoord 1 x 0 ∈ Function.support bx := hn.2.2
            rw [bx.support_eq] at hh
            simpa only [mem_ball, Real.dist_eq, sub_zero] using hh
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (bt.rOut_pos.le.trans (le_max_left _ _))]
          intro i
          fin_cases i
          · exact ht.le.trans (le_max_left _ _)
          · exact hv.le.trans ((le_max_left _ _).trans (le_max_right _ _))
          · exact hz.le.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hloc (p : Point) (ha : a ≤ p.time) (hT : p.time ≤ T)
      (hv : p.velocity 0 ∈ Icc H.lo H.hi) :
      g =ᶠ[𝓝 (reconstructionPhysicalHomeomorph.symm p)]
        (fun x => bx (transportedCoord 1 x 0) * f x) := by
    have ht1 := bt.eventuallyEq_one_of_mem_ball
      (show timeCoord 1 (reconstructionPhysicalHomeomorph.symm p) ∈ ball 0 bt.rIn by
        rw [mem_ball, Real.dist_eq, sub_zero]
        change |p.time| < Rt
        have hh := abs_le.mpr
          ⟨(neg_abs_le a).trans ha |>.trans' (neg_le_neg (le_max_left _ _)),
            hT.trans ((le_abs_self T).trans (le_max_right _ _))⟩
        dsimp only [Rt]
        linarith)
    have hv1 := bv.eventuallyEq_one_of_mem_ball
      (show diffusedCoord 1 (reconstructionPhysicalHomeomorph.symm p) 0 ∈ ball 0 bv.rIn by
        rw [mem_ball, Real.dist_eq, sub_zero]
        change |p.velocity 0| < Rv
        have hh := abs_le.mpr
          ⟨(neg_abs_le H.lo).trans hv.1 |>.trans' (neg_le_neg (le_max_left _ _)),
            hv.2.trans ((le_abs_self H.hi).trans (le_max_right _ _))⟩
        dsimp only [Rv]
        linarith)
    filter_upwards [(ht1.comp_tendsto (timeCoord 1).continuous.continuousAt), (hv1.comp_tendsto
      (((continuous_apply 0).comp (diffusedCoord 1).continuous).continuousAt))] with x hx hy
    simp only [Function.comp_apply, Pi.one_apply] at hx hy
    dsimp only [g]
    rw [hx, hy]
    simp
  refine ⟨F, ?_, ?_⟩
  · intro p ha hT hv
    change g (reconstructionPhysicalHomeomorph.symm p) = _
    rw [((hloc p ha hT hv).eq_of_nhds)]
    simp only [f, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl
  · intro p ha hT hv
    rw [exitProbePhysical_operator]
    rw [reconstruction_transportedOperator_congr _ _ (hloc p ha hT hv),
      reconstruction_position_cutoff_operator _ _ bx bx.contDiff f hphi]
    rw [← (show forwardScalarOperator A.a phi p = transportedOperator (evolutionCoefficient A.a) (identityDrift 1) (phi ∘ reconstructionPhysicalHomeomorph) (reconstructionPhysicalHomeomorph.symm p) from by
        let x := reconstructionPhysicalHomeomorph.symm p
        have heq : (phi ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 =
            phi ∘ reconstructionPhysicalHomeomorph := rfl
        have hs : ContDiffAt ℝ 2 ((phi ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x := (hphi.of_le (by simp)).contDiffAt
        have hop := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hs
        rw [heq, reconstruction_scalar_operator_swap] at hop
        have hx : sectionTwoPoint (evolutionHomeomorph 1 x) = p :=
          reconstructionPhysicalHomeomorph.apply_symm_apply p
        rw [hx] at hop
        exact hop.symm)]
    simp only [f, Function.comp_apply, Homeomorph.apply_symm_apply, identityDrift]
    rfl

/-! # Closed-velocity bounds for smooth physical tests -/

/-- Smoothness in packed coordinates supplies physical continuity. -/
theorem reconstruction_smooth_physical_continuous (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph)) :
    Continuous phi := by
  have hh := hphi.continuous.comp reconstructionPhysicalHomeomorph.symm.continuous
  have heq : (phi ∘ reconstructionPhysicalHomeomorph) ∘
      reconstructionPhysicalHomeomorph.symm = phi := by
    funext p
    exact congrArg phi (reconstructionPhysicalHomeomorph.apply_symm_apply p)
  rwa [heq] at hh

/-- The same endpoint bound needs only the physical time and position slice at the point. -/
theorem reconstruction_closed_velocity_slice_bound
    (H : Interval) phi (hc : Continuous phi) (M : ℝ)
    (p : Point) (hp : p.velocity 0 ∈ Icc H.lo H.hi)
    (hb : ∀ v ∈ H.carrier, |phi ⟨p.time, p.position, fun _ => v⟩| ≤ M) :
    |phi p| ≤ M := by
  let f := fun v => |phi ⟨p.time, p.position, fun _ => v⟩|
  have hcl := hp
  rw [← closure_Ioo H.ordered.ne] at hcl
  have hh := le_on_closure hb
    ((hc.comp ((KineticPoint.homeomorphProd 1).symm.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_pi fun _ => continuous_id))))).abs).continuousOn continuousOn_const hcl
  have he : (fun _ : Fin 1 => p.velocity 0) = p.velocity := by
    ext i
    rw [Fin.eq_zero i]
  simpa [f, he] using hh

/-! # Removing the compact position cutoff in the actual Green identity -/

/-- The actual identity holds for every globally smooth test bounded, together with its
operator, on the open velocity strip. No derivative of the coefficient enters the bound. -/
theorem strip_identity_bounded_smooth_future_of_realization
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e
    phi
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
    (hb : ∃ M, ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization hlam hLam A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  obtain ⟨M, hM⟩ := hb
  let bx (n : ℕ) := reconstructionPositionBump (n + 1) (by positivity)
  choose F hF hK using fun n => exists_reconstruction_position_probe A H e.1.time T phi hphi
    (bx n)
  let Ω := stripExitOfRealization hlam hLam A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  have hΩ := stripExitOfRealization_ae_closed_future hlam hLam A H E hE T e
  have hΓ : ∀ᵐ p ∂Γ, e.1.time ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact ⟨ht.le, hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hval n : (exitProbePhysical (F n)) =ᵐ[Ω]
      fun p => bx n (p.position 0) * phi p := by
    filter_upwards [hΩ] with p hp
    exact hF n p hp.1 hp.2.1 hp.2.2
  have hsrc n : (forwardScalarOperator A.a (exitProbePhysical (F n))) =ᵐ[Γ]
      fun p => bx n (p.position 0) * forwardScalarOperator A.a phi p +
        p.velocity 0 * deriv (bx n) (p.position 0) * phi p := by
    filter_upwards [hΓ] with p hp
    exact hK n p hp.1 hp.2.1 hp.2.2
  have hvlim : Tendsto (fun n => ∫ p, exitProbePhysical (F n) p ∂Ω) atTop
      (𝓝 (∫ p, phi p ∂Ω)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · intro n
      exact (exitProbePhysical_continuous_compact (F n)).1.measurable.aestronglyMeasurable
    · exact integrable_const M
    · intro n
      filter_upwards [hval n, hΩ] with p hp hs
      rw [Real.norm_eq_abs, hp, abs_mul, abs_of_nonneg (bx n).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (bx n).le_one).trans
        (reconstruction_closed_velocity_slice_bound H phi
          (reconstruction_smooth_physical_continuous phi hphi) M p hs.2.2
          (fun v hv => (hM ⟨p.time, p.position, fun _ => v⟩ hs.1 hs.2.1 hv).1))
    · filter_upwards [hΩ] with p hp
      have hq := (reconstructionPositionBump_tendsto (p.position 0)).mul_const (phi p)
      simp only [one_mul] at hq
      exact hq.congr (fun n => (hF n p hp.1 hp.2.1 hp.2.2).symm)
  obtain ⟨D, hDn, hD⟩ := reconstructionUnitBump_properties.2.2.2
  let V := max |H.lo| |H.hi|
  have hV : 0 ≤ V := (abs_nonneg H.lo).trans (le_max_left _ _)
  have hvbd (p : Point) (hp : p.velocity 0 ∈ Icc H.lo H.hi) : |p.velocity 0| ≤ V := by
    apply abs_le.mpr
    constructor
    · grind
    · grind
  have hslim : Tendsto
      (fun n => ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ) atTop
      (𝓝 (∫ p, forwardScalarOperator A.a phi p ∂Γ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + V * D * M)
    · exact fun n => (exitProbeOperatorDatum A (F n)).measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hsrc n, stripGreenOfKernel_ae_mem_stripPast H E.2 T e, hΓ]
        with p hp hs ht
      have hh := hM p ht.1 ht.2.1 hs.2
      rw [Real.norm_eq_abs, hp]
      calc
        _ ≤ |bx n (p.position 0) * forwardScalarOperator A.a phi p| +
            |p.velocity 0 * deriv (bx n) (p.position 0) * phi p| := abs_add_le _ _
        _ ≤ M + V * D * M := by
          simp [abs_mul, abs_of_nonneg (bx n).nonneg]
          apply add_le_add
          · exact (mul_le_of_le_one_left (abs_nonneg _) (bx n).le_one).trans hh.2
          · exact mul_le_mul
              (mul_le_mul (hvbd p ⟨hs.2.1.le, hs.2.2.le⟩) ((reconstructionPositionBump_deriv_bound _ (by positivity) D hD _).trans (by
                bound)) (abs_nonneg _) hV) hh.1 (abs_nonneg _)
              (mul_nonneg hV hDn)
    · filter_upwards [hΓ] with p hp
      have hq := ((reconstructionPositionBump_tendsto (p.position 0)).mul_const
        (forwardScalarOperator A.a phi p)).add
        (((reconstructionPositionBump_deriv_tendsto (p.position 0)).const_mul
          (p.velocity 0)).mul_const (phi p))
      simp only [one_mul, mul_zero, zero_mul, add_zero] at hq
      exact hq.congr (fun n => (hK n p hp.1 hp.2.1 hp.2.2).symm)
  have hi n : exitProbePhysical (F n) e.1 =
      (∫ p, exitProbePhysical (F n) p ∂Ω) -
        ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ := by
    have hh := stripExitOfRealization_probe_integral hlam hLam A H E hE T e (F n)
    change _ =
      exitProbePhysical (F n) e.1 +
        ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ at hh
    linarith
  refine tendsto_nhds_unique ?_ ((hvlim.sub hslim).congr (fun n => (hi n).symm))
  have hh := (reconstructionPositionBump_tendsto (e.1.position 0)).mul_const (phi e.1)
  simp only [one_mul] at hh
  exact hh.congr (fun n => (hF n e.1 le_rfl (WithTop.coe_lt_coe.mp e.2.1).le ⟨e.2.2.1.le, e.2.2.2.le⟩).symm)

/-- The bounded smooth identity under the source's time-uniform open-velocity bounds. -/
theorem strip_identity_bounded_smooth_of_realization
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e
    phi
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
    (hb : ∃ M, ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization hlam hLam A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  apply strip_identity_bounded_smooth_future_of_realization hlam hLam A H E hE T e phi hphi
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun p _ _ ↦ hM p⟩

open Parabolic

/-! # The unique finite-horizon exit measure has total mass one -/

/-- The literal physical kinetic operator annihilates constant tests. -/
theorem reconstruction_forwardScalarOperator_const a c p :
    forwardScalarOperator a (fun _ => c) p = 0 := by
  simp [forwardScalarOperator, kineticTimeDerivative, kineticPositionGradient_scalar,
    kineticVelocityHessian_scalar]

/-- The actual finite-horizon exit measure is a probability measure. -/
theorem stripExitOfRealization_mass_one
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e :
    stripExitOfRealization hlam hLam A H E hE T e univ = 1 := by
  have hi := strip_identity_bounded_smooth_of_realization hlam hLam A H E hE T e
    (fun _ => 1) contDiff_const (by
      refine ⟨1, fun p _ => ?_⟩
      simp [abs_one, le_refl, reconstruction_forwardScalarOperator_const, abs_zero, zero_le_one,
        and_self])
  simp only [reconstruction_forwardScalarOperator_const, integral_zero, sub_zero,
    integral_const, smul_eq_mul, mul_one, Measure.real] at hi
  exact (ENNReal.toReal_eq_one_iff _).mp hi.symm

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
