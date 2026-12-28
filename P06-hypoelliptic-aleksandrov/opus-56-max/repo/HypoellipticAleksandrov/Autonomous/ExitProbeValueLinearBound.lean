module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.ReconstructionGreenPotentialError
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import HypoellipticAleksandrov.Green.GreenPotentials
public import HypoellipticAleksandrov.Autonomous.ReconstructionIntervalAbsLe
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import HypoellipticAleksandrov.Evolution.EventuallyJointTerminalProbeSliceAdmissible

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported ProbabilityTheory

namespace KineticAleksandrovChallenge

/-- Signed smooth compact interior sources have continuous actual Duhamel potentials.
A smooth positive shift reduces this to the nonnegative source theorem. -/
theorem reconstruction_compact_duhamel_continuousOn {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (g : Point → ℝ) (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T):
    ContinuousOn (duhamelPotential E.2 T g)
      (evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T) := by
  classical
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  have hD : IsOpen D := isOpen_duhamelCylinder
     (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  have hgcont : Continuous g := by
    have hh := hgs.continuous.comp (KineticPoint.homeomorphProd 1).continuous
    exact hh
  have hK := hgc.isCompact.image (KineticPoint.homeomorphProd 1).continuous
  obtain ⟨χ, hχ, hc, hs, hb, hone⟩ := exists_smooth_bump_of_isCompact_subset_isOpen hK hU
    (by
      rintro x ⟨p, hp, rfl⟩
      change (KineticPoint.equivProd 1).symm (KineticPoint.equivProd 1 p) ∈ D
      simpa using hgU hp)
  let c := χ ∘ KineticPoint.equivProd 1
  have hcc := hc.comp_homeomorph (KineticPoint.homeomorphProd 1)
  have hcs := hχ
  have hccont := hχ.continuous.comp (KineticPoint.homeomorphProd 1).continuous
  have hcD : tsupport c ⊆ D := by
    intro p hp
    have hh := hs ((tsupport_comp_subset_preimage χ
      (KineticPoint.homeomorphProd 1).continuous) hp)
    change (KineticPoint.equivProd 1).symm (KineticPoint.equivProd 1 p) ∈ D at hh
    simpa using hh
  obtain ⟨B, hB⟩ := hgcont.bounded_above_of_compact_support hgc
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hgb : ∀ p, |g p| ≤ C := by
    intro p
    have hh : |g p| ≤ B := by simpa using hB p
    exact hh.trans (le_max_left _ _)
  let f : BoundedBorel Point := ⟨g, hgcont.measurable, ⟨C, hC, hgb⟩⟩
  let b : BoundedBorel Point := ⟨fun p => C * c p,
    measurable_const.mul hccont.measurable, ⟨C, hC, fun p => by
      change |C * χ (KineticPoint.equivProd 1 p)| ≤ C
      rw [abs_mul, abs_of_nonneg hC, abs_of_nonneg (hb _).1]
      exact mul_le_of_le_one_right hC (hb _).2⟩⟩
  have hb0 : ∀ p, 0 ≤ b p := fun p => mul_nonneg hC (hb _).1
  have hfb0 : ∀ p, 0 ≤ (f + b) p := by
    intro p
    change 0 ≤ g p + C * c p
    by_cases hp : g p = 0
    · rw [hp, zero_add]
      exact hb0 p
    · have hcp : c p = 1 := hone _ ⟨p, subset_tsupport _ hp, rfl⟩
      rw [hcp, mul_one]
      linarith only [neg_abs_le (g p), hgb p]
  have hbs : ContDiff ℝ (⊤ : ℕ∞) (rawLift b) := contDiff_const.mul hcs
  have hbc : HasCompactSupport (b : Point → ℝ) := hcc.mul_left
  have hbD : tsupport (b : Point → ℝ) ⊆ D :=
    (tsupport_mul_subset_right).trans hcD
  have hfbs := hgs.add hbs
  have hfbc := hgc.add hbc
  have hfbD :=
    (tsupport_add _ _).trans (union_subset hgU hbD)
  have hcont (u : Point → ℝ) (hu0 : ∀ p, 0 ≤ u p)
      (hus : ContDiff ℝ (⊤ : ℕ∞) (rawLift u)) (huc : HasCompactSupport u)
      (huD : tsupport u ⊆ D) : ContinuousOn (duhamelPotential E.2 T u)
        (evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T) := by
    obtain ⟨-, -, -, hcont, -⟩ :=
      kinetic_duhamel (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
        A.hlam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
        (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
        (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
        E.1 E.2 hE T u hu0 hus huc huD
    exact hcont
  have hh := (hcont (f + b) hfb0 hfbs hfbc hfbD).sub (hcont b hb0 hbs hbc hbD)
  apply hh.congr
  intro p _
  have hs := strip_duhamel_sub H E.2 (f + b) b p T
  rw [add_sub_cancel_right] at hs
  exact hs

/-- Smooth compact native sources yield continuous physical potentials on the open strip. -/
theorem reconstruction_compact_potential_continuousOn {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) {sMinus : ℝ} (f : (ℝ × Vec 1 × Vec 1) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ reconstructionSourceDomain H sMinus T):
    ContinuousOn (fun p => duhamelPotential E.2 T (f ∘ KineticPoint.equivProd 1)
      (sectionTwoPoint p)) (stripPast H T) := by
  have hgs : tsupport (f ∘ KineticPoint.equivProd 1) ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
    intro p hp
    have hx := hs ((tsupport_comp_subset_preimage f
      (KineticPoint.homeomorphProd 1).continuous) hp)
    change sMinus < p.time ∧ p.time < T ∧ p.position 0 ∈ H.carrier at hx
    refine ⟨hx.2.1, ?_⟩
    apply mem_translateSet_iff_sub_mem.mpr
    simpa [intervalDomain, vecOneCoordinate, Interval.carrier] using hx.2.2
  apply (reconstruction_compact_duhamel_continuousOn A H E hE T
    (f ∘ KineticPoint.equivProd 1) hf (hc.comp_homeomorph (KineticPoint.homeomorphProd 1)) hgs).comp (continuous_sectionTwoPoint 1).continuousOn
  intro p hp
  refine ⟨hp.1.le, subset_closure ?_⟩
  apply mem_translateSet_iff_sub_mem.mpr
  simpa [intervalDomain, vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2

/-- The actual bounded-source potential is continuous at every strictly interior strip point.
Only continuity of the source on the open strip is required. -/
theorem reconstruction_source_potential_continuousOn {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (g : BoundedBorel Point) (hg : ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T)):
    ContinuousOn (stripSourcePotential H E.2 T g) (reconstructionStrip H sMinus T) := by
  intro p hp
  let a := (sMinus + p.time) / 2
  let R := |p.position 0| + 1
  have ha : sMinus < a := by dsimp only [a]; linarith only [hp.1]
  have hap : a < p.time := by grind
  have hR : |p.position 0| < R := by linarith
  -- Continuity on each bounded position window with a positive lower-time margin follows
  -- from explicit uniform compact-source approximation.
  have reconstruction_source_potential_continuousOn_window : ContinuousOn (stripSourcePotential H E.2 T g)
        {p | a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R} := by
    classical
    let r (n : ℕ) : ℝ := 1 / (n + 1)
    have hr (n : ℕ) : 0 < r n := by positivity
    have hR (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨C, hC, hgb⟩ := g.exists_bound
    choose f hf hc hs hclose using fun n => exists_reconstruction_compact_source_approx
      H sMinus a T ha (hr n) (hR n) (hr n)
      (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x))) hg C hC
      (fun x => hgb _)
    have hfc (n : ℕ) := (hf n).continuous
    have hfb (n : ℕ) : ∃ B , 0 ≤ B ∧ ∀ x, |f n x| ≤ B := by
      obtain ⟨B, hB⟩ := (hfc n).bounded_above_of_compact_support (hc n)
      refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
      simp_all
    let G (n : ℕ) : BoundedBorel Point :=
      ⟨fun p => f n (KineticPoint.equivProd 1 (sectionTwoPoint p)),
        (hfc n).measurable.comp
          ((KineticPoint.homeomorphProd 1).continuous.comp
            (continuous_sectionTwoPoint 1)).measurable, by
        obtain ⟨B, hB, hb⟩ := hfb n
        grind⟩
    let F (n : ℕ) (p : Point) :=
      duhamelPotential E.2 T (f n ∘ KineticPoint.equivProd 1) (sectionTwoPoint p)
    have hF (n : ℕ) :=
      reconstruction_compact_potential_continuousOn A H E hE T
        (f n) (hf n) (hc n) (hs n)
    have hFG (n : ℕ) (e : StripPole H T) :
        stripPotentialOfKernel H E.2 T (G n) e = F n e.1 := by
      rw [← stripSourcePotential_eq_green H E.2 T (G n) e]
      congr 1
    let Q := Real.exp ((max |H.lo| |H.hi| + 1) * (T - a)) * (2 * Real.exp R)
    let b (n : ℕ) := r n * (T - a) + C *
      (Real.exp 1 * (2 * (r n) ^ 2 / lam) + r n + Q * r n)
    have hbd (n : ℕ) (p : Point)
        (hp : a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R) :
        |stripSourcePotential H E.2 T g p - F n p| ≤ b n := by
      let e : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hp.2.1.1, hp.2.1.2⟩
      have herr := reconstruction_green_potential_error A H E hE T a e hp.1
        g (G n) C hC (hr n) (hR n) (hr n).le (fun z hz => by
          have hh := hclose n (KineticPoint.equivProd 1 (sectionTwoPoint z)) hz
          rw [Equiv.symm_apply_apply, sectionTwoPoint_involutive] at hh
          simpa [abs_sub_comm] using hh)
      rw [hFG] at herr
      rw [← stripSourcePotential_eq_green H E.2 T g e] at herr
      have hV : 0 ≤ max |H.lo| |H.hi| + 1 := by
        positivity
      have hx := abs_le.mp hp.2.2
      have hxp := Real.exp_le_exp.mpr hx.2
      have hxm := Real.exp_le_exp.mpr (neg_le.mp hx.1)
      have hw : reconstructionSpatialWeight (p.position 0) ≤ 2 * Real.exp R := by
        unfold reconstructionSpatialWeight
        linarith
      apply herr.trans
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp.1 T) (hr n).le
      · apply mul_le_mul_of_nonneg_left _ hC
        apply add_le_add (le_refl _)
        simpa [r, div_eq_mul_inv, one_mul] using
          div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left hp.1 T) hV)) hw (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (Real.exp_pos _).le) (hR n).le
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hb0 : Tendsto b atTop (𝓝 0) := by
      simpa using
        (hr0.mul_const (T - a)).add
          ((((hr0.pow 2).const_mul 2).div_const lam).const_mul (Real.exp 1) |>.add hr0 |>.add
            (hr0.const_mul Q) |>.const_mul C)
    have hu : TendstoUniformlyOn F (stripSourcePotential H E.2 T g) atTop
        {p | a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R} := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [hb0.eventually (gt_mem_nhds hε)] with n hn
      intro p hp
      simpa [Real.dist_eq] using (hbd n p hp).trans_lt hn
    exact hu.continuousOn (Eventually.of_forall fun n =>
      (hF n).mono (fun p hp => hp.2.1)).frequently
  have hc := reconstruction_source_potential_continuousOn_window
  have hn : {q | a ≤ q.time ∧ q ∈ stripPast H T ∧ |q.position 0| ≤ R} ∈ 𝓝 p := by
    have h := (((isOpen_lt continuous_const continuous_time).inter
      (isOpen_stripPast H T)).inter (isOpen_lt ((continuous_apply 0).comp continuous_position).abs continuous_const)).mem_nhds
        ⟨⟨hap, hp.2⟩, hR⟩
    exact Filter.mem_of_superset h (fun q hq => ⟨hq.1.1.le, hq.1.2, hq.2.le⟩)
  exact (hc.continuousAt hn).continuousWithinAt

/-- The actual negative-operator source is continuous in native product coordinates. -/
theorem reconstruction_source_continuousOn
    {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (g : BoundedBorel Point)
    (hg : ∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) :
    ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T) := by
  apply (((continuousOn_forwardScalarOperator A hphi).neg).congr (fun p hp => hg p hp)).comp ((continuous_sectionTwoPoint 1).comp
    (KineticPoint.homeomorphProd 1).symm.continuous).continuousOn
  tauto

/-- An actual bounded-source reconstruction has a smooth homogeneous representative with
pointwise equality at every strictly interior source point. -/
theorem exists_reconstruction_smooth_pointwise {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T)) (hb : ∃ M , ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    ∃ (g : BoundedBorel Point) (f : EvolutionVec 1 → ℝ),
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      EqOn (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      ∀ x ∈ reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T,
        transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨g, f, hg, hf, hae, heq⟩ :=
    exists_reconstruction_smooth_ae A H E hE sMinus T phi hphi hb
  -- The smooth homogeneous representative equals the literal candidate everywhere inside.
  exact ⟨g, f, hg, hf,
    (Measure.eqOn_open_of_ae_eq hae
          ((isOpen_reconstructionStrip H sMinus T).preimage continuous_reconstructionPhysicalPoint)
          ((hphi.continuousOn.sub (reconstruction_source_potential_continuousOn A H E hE
          sMinus T g (reconstruction_source_continuousOn A H sMinus T phi hphi g hg))).comp continuous_reconstructionPhysicalPoint.continuousOn (fun _ hx => hx)) hf.continuousOn), heq⟩

/-- The source potential is zero at every invalid open-strip pole. -/
theorem reconstruction_potential_zero_outside (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (g : BoundedBorel Point) (p : Point) (hp : p ∉ stripPast H T) :
    stripSourcePotential H K T g p = 0 := by
  by_cases ht : p.time < T
  · apply duhamelPotential_eq_zero_of_not_mem
    rw [movingDomain, mem_translateSet_iff_sub_mem, sub_zero]
    tauto
  · exact duhamelPotential_eq_zero_of_terminal_le K T (nativeStripSource g)
      (sectionTwoPoint p) (le_of_not_gt ht)

/-- The time barrier extends continuously to all ambient points. -/
theorem reconstruction_potential_abs_le_time (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (g : BoundedBorel Point) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) (p : Point) :
    |stripSourcePotential H K T g p| ≤ C * max (T - p.time) 0 := by
  by_cases hp : p ∈ stripPast H T
  · let e : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hp.1, hp.2⟩
    rw [stripSourcePotential_eq_green H K T g e,
      max_eq_left (sub_nonneg.mpr hp.1.le)]
    -- A uniform source bound yields the exact finite-time potential estimate.
    have hb := norm_integral_le_of_norm_le_const (f := (g : Point → ℝ))
      (μ := stripGreenOfKernel H K T e)
      (Eventually.of_forall fun p => by simpa using hg p)
    have hm : (stripGreenOfKernel H K T e).real univ ≤ T - e.1.time := by
      simpa [Measure.real, ENNReal.toReal_ofReal (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (stripGreenOfKernel_finite_time_mass H K T e)
    have hb' : |stripPotentialOfKernel H K T g e| ≤
        C * (stripGreenOfKernel H K T e).real univ := by
      simpa [stripPotentialOfKernel] using hb
    nlinarith
  · rw [reconstruction_potential_zero_outside H K T g p hp, abs_zero]
    positivity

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
  simp [stripQuadraticBarrier, vecNormSq_eq_sum_sq, Fin.sum_univ_one,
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
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun _ =>
      (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 +
        vecNormSq (p.position - intervalMidpoint H))) p.time
    exact differentiableAt_const _
  · exact (contDiff_const.mul
      (contDiff_const.add (contDiff_vecNormSq_sub (intervalMidpoint H)))).contDiffAt
  · change ContDiffAt ℝ 2 (fun _ =>
      (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 +
        vecNormSq (p.position - intervalMidpoint H))) p.velocity
    exact contDiffAt_const

/-- The transported forward operator of the barrier is exactly `-a/lambda`. -/
theorem stripQuadraticBarrier_operator (a : ℝ → ℝ → ℝ) (H : Interval)
    (lam : ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (stripQuadraticBarrier H lam) p = -a (p.velocity 0) (p.position 0) / lam := by
  have hslice : (fun y : Vec 1 => stripQuadraticBarrier H lam
      ⟨p.time, y, p.velocity⟩) = fun y =>
      (fun s : ℝ => (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 + s))
        (vecNormSq (y - intervalMidpoint H)) := rfl
  rw [transportedForwardOperator_apply]
  unfold fullKineticCoefficientAt
  rw [diffusedHessian_eq_sliceHessian, hslice, matrixContraction_sliceHessian_comp_vecNormSq_sub
     
    (contDiffAt_affine_weight (-1 / (2 * lam)) (-(H.hi - H.lo) ^ 2 / 4) _)
    (evolutionCoefficient a p.time p.position p.velocity)]
  have hgrad : kineticVelocityGradient (stripQuadraticBarrier H lam) p = 0 := by
    ext i
    change fderiv ℝ (fun _ =>
      (-1 / (2 * lam)) * (-(H.hi - H.lo) ^ 2 / 4 +
        vecNormSq (p.position - intervalMidpoint H))) p.velocity (basisVec i) = 0
    simp
  rw [hgrad]
  simp [kineticTimeDerivative, stripQuadraticBarrier, vecDot, Matrix.trace, Fin.sum_univ_one,
    evolutionCoefficient]
  ring

/-- The exact `1/(2 lambda)` barrier bounds each nonnegative compact interior unit source. -/
theorem strip_duhamel_le_quadratic {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (g : Point → ℝ) (hgn : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) (p₀ : Point) (hp₀ : p₀ ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T):
    duhamelPotential E.2 T g p₀ ≤ stripQuadraticBarrier H lam p₀ := by
  have hv : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  refine duhamel_le_barrier A (intervalDomain_admissible H) hE T g _ hgn hgs hgc hgU (by
    rw [funext (stripQuadraticBarrier_eq H lam)]; fun_prop)
    (fun p _ => stripQuadraticBarrier_regular H lam p) (fun p hp => ?_) (fun p _ => ?_) p₀ hp₀
  · apply stripQuadraticBarrier_nonneg H A.hlam p
    apply intervalDomain_closure_bounds H
    simpa [mem_closure_movingDomain_iff] using hp.2
  · have hb : 1 ≤ A.a (p.velocity 0) (p.position 0) / lam :=
      (le_div_iff₀ A.hlam).2 (by linarith [(A.bounds (p.velocity 0) (p.position 0)).1])
    rw [stripQuadraticBarrier_operator, neg_div]
    linarith [hg1 p]

/-- Finite-horizon quadratic mass follows from actual compact interior sources by exhaustion. -/
theorem stripGreenOfRealization_quadratic_mass {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    stripGreenOfKernel H E.2 T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  have hD : IsOpen D := isOpen_duhamelCylinder
     (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  obtain ⟨χ, hχ, hb, -, hcover⟩ := exists_increasing_smooth_interior_cutoffs hU
  let g (n : ℕ) := χ n ∘ KineticPoint.equivProd 1
  have hgc (n : ℕ) :=
    (hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)
  have hgs (n : ℕ) := (hχ n).1
  have hgcont (n : ℕ) :=
    (hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous
  have hgD (n : ℕ) : tsupport (g n) ⊆ D := by
    intro p hp
    have hu := (hχ n).2.2 ((tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) hp)
    assumption
  let F (n : ℕ) : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable,
      ⟨1, zero_le_one, fun p => by
        grind⟩⟩
  have hlim : ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      Tendsto (fun n => F n p) atTop (𝓝 ((1 : BoundedBorel Point) p)) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply mem_translateSet_iff_sub_mem.mpr
      simpa [intervalDomain, vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := by
      assumption
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hN n hn).symm
  have hI := stripPotentialOfKernel_tendsto H E.2 T e F 1 1
    (fun n p => by
      grind) hlim
  let q := (e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact (duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
      continuous_const T (g n) (fun p => (hb n _).1) (hgcont n) (hgc n)
      e.1.time heT (stripPoleState H T e)).symm
    rw [hIeq]
    simpa [stripQuadraticBarrier_eq, p, sectionTwoPoint] using strip_duhamel_le_quadratic A H E hE T (g n)
      (fun p => (hb n _).1) (fun p => (hb n _).2) (hgs n) (hgc n) (hgD n) p ⟨heT, (stripPoleState H T e).2.1⟩
  have hreal : (stripGreenOfKernel H E.2 T e).real univ ≤ q := by
    have hc : stripPotentialOfKernel H E.2 T 1 e =
        (stripGreenOfKernel H E.2 T e).real univ := by
      simp [stripPotentialOfKernel]
    rw [hc] at hI
    exact le_of_tendsto hI (Eventually.of_forall hbound)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (stripGreenOfKernel H E.2 T e) univ)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Bounded-source potentials are ambient continuous at either velocity face. -/
theorem reconstruction_potential_continuousAt_face {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (g : BoundedBorel Point) (p : Point) (hp : p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi):
    ContinuousAt (stripSourcePotential H E.2 T g) p := by
  have hlam := A.hlam
  have hLam := A.hLam
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  have hv : Continuous (fun q : Point => q.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  have hc : Continuous (fun q : Point => C *
      max ((q.velocity 0 - H.lo) * (H.hi - q.velocity 0) / (2 * lam)) 0) :=
    continuous_const.mul
    ((((hv.sub continuous_const).mul (continuous_const.sub hv)).div_const (2 * lam)).max
      continuous_const)
  have hb : Tendsto (fun q => C *
      max ((q.velocity 0 - H.lo) * (H.hi - q.velocity 0) / (2 * lam)) 0)
      (𝓝 p) (𝓝 0) := by
    rcases hp with hp | hp <;>
      simpa only [hp, sub_self, zero_mul, mul_zero, zero_div, max_self] using!
        (hc.continuousAt (x := p)).tendsto
  change Tendsto (stripSourcePotential H E.2 T g) (𝓝 p)
    (𝓝 (stripSourcePotential H E.2 T g p))
  have hn : p ∉ stripPast H T := by
    intro h
    rcases hp with hp | hp
    · exact (lt_irrefl _) (hp ▸ h.2.1)
    · exact (lt_irrefl _) (hp ▸ h.2.2)
  rw [reconstruction_potential_zero_outside H E.2 T g p hn]
  exact squeeze_zero_norm
    (fun q => by -- The quadratic face barrier extends continuously to all ambient points.
                 simpa using
      (by
          by_cases hp : q ∈ stripPast H T
          · let e : StripPole H (T : WithTop ℝ) := ⟨q, WithTop.coe_lt_coe.mpr hp.1, hp.2⟩
            rw [stripSourcePotential_eq_green H E.2 T g e, max_eq_left (div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.1.le) (sub_nonneg.mpr hp.2.2.le))
                (by positivity))]
            -- The actual finite-horizon source potential obeys the exact quadratic interval estimate.
            let q := (e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)
            have hq : 0 ≤ q :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr e.2.2.1.le) (sub_nonneg.mpr e.2.2.2.le))
                (by positivity)
            have hm : (stripGreenOfKernel H E.2 T e).real univ ≤ q := by
              have hmass := stripGreenOfRealization_quadratic_mass A H E hE T e
              change stripGreenOfKernel H E.2 T e univ ≤ ENNReal.ofReal q at hmass
              exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
                (ENNReal.toReal_ofReal hq)
            have hb : |stripPotentialOfKernel H E.2 T g e| ≤
                C * (stripGreenOfKernel H E.2 T e).real univ := by
              simpa only [stripPotentialOfKernel, Real.norm_eq_abs] using
                norm_integral_le_of_norm_le_const (f := (g : Point → ℝ)) (C := C)
                  (μ := stripGreenOfKernel H E.2 T e)
                  (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hg q)
            exact hb.trans (mul_le_mul_of_nonneg_left hm hC)
          · rw [reconstruction_potential_zero_outside H E.2 T g q hp, abs_zero]
            positivity)) hb

/-- Actual reconstruction is continuous on the interior together with its prescribed exit. -/
theorem reconstruction_candidate_continuousOn_exit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T)) (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T)) (g : BoundedBorel Point) (hg : ∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p):
    ContinuousOn (stripReconstructionCandidate H E.2 T phi g)
      (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) := by
  apply hc.sub
  apply ContinuousOn.union_continuousAt (isOpen_reconstructionStrip H sMinus T)
    (reconstruction_source_potential_continuousOn A H E hE sMinus T g
      (reconstruction_source_continuousOn A H sMinus T phi hphi g hg))
  intro p hp
  rcases hp with ht | hv
  · -- Bounded-source potentials are ambient continuous at the terminal face.
    obtain ⟨C, hC, hg⟩ := g.exists_bound
    have hc : Continuous (fun q : Point => C * max (T - q.time) 0) :=
      continuous_const.mul ((continuous_const.sub continuous_time).max continuous_const)
    have hb : Tendsto (fun q => C * max (T - q.time) 0) (𝓝 p) (𝓝 0) := by
      simpa only [ht.1, sub_self, max_self, mul_zero] using! (hc.continuousAt (x := p)).tendsto
    change Tendsto (stripSourcePotential H E.2 T g) (𝓝 p)
      (𝓝 (stripSourcePotential H E.2 T g p))
    rw [reconstruction_potential_zero_outside H E.2 T g p
      (fun h => (by simpa [ht.1] using h.1 : T < T).false)]
    exact squeeze_zero_norm
      (fun q => by simpa using
        reconstruction_potential_abs_le_time H E.2 T g C hC hg q) hb
  · exact reconstruction_potential_continuousAt_face A H E hE T g p hv.2.2

/-- The packed operator depends only on the function germ, including its second derivatives. -/
theorem reconstruction_transportedOperator_congr
    (B : FullKineticCoefficient 1) (b : Vec 1 → Vec 1)
    {u f : EvolutionVec 1 → ℝ} {x : EvolutionVec 1} (h : u =ᶠ[𝓝 x] f) :
    transportedOperator B b u x = transportedOperator B b f x := by
  have hh (j : Fin 1) :
      (fun y => fderiv ℝ u y (basisV j)) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ f y (basisV j)) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    grind
  unfold transportedOperator
  rw [h.fderiv_eq ]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(hh j).fderiv_eq ]

/-- Swapping a native closed slab gives interior or prescribed exit points on any lower strip. -/
theorem reconstruction_closedSlab_mapsTo (H : Interval) {sMinus a T : ℝ}
    (ha : sMinus < a) :
    MapsTo sectionTwoPoint (movingClosedSlab (intervalDomain H) (fun _ => 0) a T)
      (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) := by
  intro p hp
  have hv := intervalDomain_closure_bounds H (by
    simpa [mem_closure_movingDomain_iff] using hp.2.2)
  by_cases ht : p.time = T
  · exact Or.inr (Or.inl ⟨ht, hv⟩)
  · have htl := ha.trans_le hp.1
    have htu := lt_of_le_of_ne hp.2.1 ht
    by_cases hl : p.position 0 = H.lo
    · exact Or.inr (Or.inr ⟨htl, htu, Or.inl hl⟩)
    · by_cases hh : p.position 0 = H.hi
      · exact Or.inr (Or.inr ⟨htl, htu, Or.inr hh⟩)
      · exact Or.inl ⟨htl, htu, lt_of_le_of_ne hv.1 (Ne.symm hl), lt_of_le_of_ne hv.2 hh⟩

/-- The native interval frontier consists of exactly the two scalar endpoints. -/
theorem reconstruction_interval_frontier_eq (H : Interval) {v : Vec 1}
    (hv : v ∈ frontier (intervalDomain H)) : v 0 = H.lo ∨ v 0 = H.hi := by
  have hb := intervalDomain_closure_bounds H (frontier_subset_closure hv)
  have hn := hv.2
  rw [(isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)).interior_eq] at hn
  by_cases hl : v 0 = H.lo
  · grind
  · right
    by_contra hh
    apply hn
    exact mem_oneDimensionalAxisBox_iff.mpr ⟨lt_of_le_of_ne hb.1 (Ne.symm hl), lt_of_le_of_ne hb.2 hh⟩

/-- Bounded regular tests with ordered exit values have the same order at the actual
homogeneous reconstruction value. This uses the proved pointwise reconstruction. -/
theorem reconstruction_boundary_comparison {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (e : StripPole H T) (he : sMinus < e.1.time) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T)) (hc : Continuous phi) (hb : ∃ M , ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) (M : ℝ) (hM : ∀ p, |phi p| ≤ M) (c : ℝ) (hbd : ∀ p ∈ stripClosedExit H T, phi p ≤ c):
    phi e.1 - ∫ p, -forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e ≤ c := by
  obtain ⟨g, f, hg, hf, heq, hop⟩ :=
    exists_reconstruction_smooth_pointwise A H E hE sMinus T phi hphi hb
  let u := stripReconstructionCandidate H E.2 T phi g
  let D := sectionTwoPoint ⁻¹' reconstructionStrip H sMinus T
  let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
  have hD := (isOpen_reconstructionStrip H sMinus T).preimage
    (continuous_sectionTwoPoint 1)
  have hsm := hf.congr (fun x hx => heq hx)
  have hreg (p : Point) (hp : p ∈ D) : IsSliceRegularAt (u ∘ sectionTwoPoint) p :=
    reconstruction_slice_regular_of_contDiffOn hD hsm p hp
  have huop (p : Point) (hp : p ∈ D) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (u ∘ sectionTwoPoint) p = 0 := by
    let x := (evolutionHomeomorph 1).symm p
    have hx : x ∈ U := by
      assumption
    have hj : ContDiffAt ℝ 2 ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x :=
      (hsm.contDiffAt ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)).of_le
        (by simp)
    have ht := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hj
    change transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x = _ at ht
    rw [reconstruction_transportedOperator_congr _ _ (Filter.mem_of_superset (((isOpen_reconstructionStrip H sMinus T).preimage
    continuous_reconstructionPhysicalPoint).mem_nhds hx) (fun y hy => heq hy)), hop x hx] at ht
    simpa [x, Homeomorph.apply_symm_apply] using ht.symm
  let a := e.1.time
  have hactive : movingActiveSlab (intervalDomain H) (fun _ => 0) a T ⊆ D := by
    intro p hp
    refine ⟨he.trans_le hp.1, hp.2.1, ?_⟩
    simpa [mem_movingDomain_iff, intervalDomain, vecOneCoordinate,
        Interval.carrier, sectionTwoPoint]
        using hp.2.2
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  have hmax := growth_comparison
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)) continuous_const
    A.hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
    (le_refl 0) zero_le_one
    
    ⟨M + C * (T - a) + |c|, fun p hp => by
      have hv := reconstruction_potential_abs_le_time H E.2 T g C hC hgb (sectionTwoPoint p)
      have hb' := mul_le_mul_of_nonneg_left (max_le
        (sub_le_sub_left hp.1 T) (sub_nonneg.mpr (WithTop.coe_lt_coe.mp e.2.1).le)) hC
      have hφ := (le_abs_self (phi (sectionTwoPoint p))).trans (hM _)
      have hw := neg_le_abs (stripSourcePotential H E.2 T g (sectionTwoPoint p))
      have hcc := neg_le_abs c
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ _
      change |stripSourcePotential H E.2 T g (sectionTwoPoint p)| ≤ C * max (T - p.time) 0 at hv
      linarith⟩
    (((reconstruction_candidate_continuousOn_exit A H E hE
    sMinus T phi hphi hc.continuousOn g hg).comp (continuous_sectionTwoPoint 1).continuousOn (reconstruction_closedSlab_mapsTo H he)).sub continuousOn_const)
    (fun p hp => (hreg p (hactive hp)).sub (IsSliceRegularAt.const c p))
    (fun p hp => by
      change 0 ≤ viscousTransportedOperator (evolutionCoefficient A.a) (identityDrift 1) 0
        (fun q => (u ∘ sectionTwoPoint) q - (fun _ => c) q) p
      rw [viscousTransportedOperator_sub (hreg p (hactive hp)) (IsSliceRegularAt.const c p),
        viscousTransportedOperator_zero, huop p (hactive hp), viscousTransportedOperator_const]
      norm_num)
    (fun p hp hpt => by
      have hv := intervalDomain_closure_bounds H (by
        simpa [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ 0
      rw [reconstruction_potential_zero_outside H E.2 T g (sectionTwoPoint p) (fun hh =>
        (by simpa [sectionTwoPoint, hpt] using hh.1 : T < T).false), sub_zero]
      exact sub_nonpos.mpr (hbd _ (Or.inl ⟨hpt, hv⟩)))
    (fun p hp hpf => by
      have hf : p.position ∈ frontier (intervalDomain H) := by
        simpa [movingDomain, translateSet_zero] using hpf
      have hv := reconstruction_interval_frontier_eq H hf
      have hn : sectionTwoPoint p ∉ stripPast H T := by
        intro h
        rcases hv with hv | hv
        · exact (lt_irrefl H.lo) (hv ▸ h.2.1)
        · exact (lt_irrefl H.hi) (hv ▸ h.2.2)
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ 0
      rw [reconstruction_potential_zero_outside H E.2 T g (sectionTwoPoint p) hn, sub_zero]
      exact sub_nonpos.mpr (hbd _ (Or.inr ⟨hp.2.1, hv⟩)))
  have hp : sectionTwoPoint e.1 ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T :=
    ⟨le_rfl, (WithTop.coe_lt_coe.mp e.2.1).le, subset_closure (stripPoleState H T e).2.1⟩
  have hres := sub_nonpos.mp (hmax _ hp)
  have hgAE : g =ᵐ[stripGreenOfKernel H E.2 T e] fun p => -forwardScalarOperator A.a phi p := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact hg p ⟨he.trans ht, hp⟩
  change phi e.1 - stripSourcePotential H E.2 T g e.1 ≤ c at hres
  rwa [stripSourcePotential_eq_green H E.2 T g e, stripPotentialOfKernel,
    integral_congr_ae hgAE] at hres

/-- Boundary order bounds the actual homogeneous value of each smooth compact probe. -/
theorem exitProbeValue_le_of_boundary {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (f : exitProbeSubmodule) (c : ℝ) (hbd : ∀ p ∈ stripClosedExit H T, exitProbePhysical f p ≤ c):
    exitProbeValue A H E T e f ≤ c := by
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  simpa [exitProbeValue, integral_neg] using reconstruction_boundary_comparison A H E hE
    (e.1.time - 1) T e (by linarith) (exitProbePhysical f)
    (exitProbePhysical_isKineticC112On f _ (isOpen_reconstructionStrip H _ T))
    (exitProbePhysical_continuous_compact f).1
    ⟨M, fun p _ => hM p⟩ M (fun p => (hM p).1) c hbd

/-- The actual homogeneous probe value is bounded by its boundary supremum. -/
theorem exitProbeValueLinear_bound {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (f : exitProbeSubmodule) (c : ℝ) (_hc : 0 ≤ c) (hbd : ∀ p, |exitProbeCcLinear H T f p| ≤ c):
    |exitProbeValueLinear A H E T e f| ≤ c := by
  have hn := exitProbeValue_le_of_boundary A H E hE T e (-f) c
    (fun p hp => (neg_le_abs _).trans (hbd ⟨p, hp⟩))
  have heq := (exitProbeValueLinear A H E T e).map_neg f
  change exitProbeValue A H E T e (-f) = -exitProbeValue A H E T e f at heq
  rw [heq] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, exitProbeValue_le_of_boundary A H E hE T e f c
    (fun p hp => (le_abs_self _).trans (hbd ⟨p, hp⟩))⟩

end KineticAleksandrovChallenge
