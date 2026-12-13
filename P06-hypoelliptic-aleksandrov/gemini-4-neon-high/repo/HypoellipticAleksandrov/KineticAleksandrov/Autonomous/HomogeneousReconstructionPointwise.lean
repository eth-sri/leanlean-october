module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassQuadratic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE
open HypoellipticAleksandrov MeasureTheory SectionTwo Set

variable (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ) (e : StripPole H (T : WithTop ℝ))

section
open Filter TheoremA Evolution
open scoped Topology ENNReal
/-- Every Green source time is strictly later than its pole time. -/
theorem reconstruction_green_ae_time_gt :
    ∀ᵐ p ∂stripGreenOfKernel H K T e, e.1.time < p.time := by
  unfold stripGreenOfKernel
  apply (ae_map_iff (measurable_elapsedPhysicalPoint _ _).aemeasurable
    (measurableSet_lt measurable_const continuous_time.measurable)).2
  exact Eventually.of_forall fun q => by
    exact lt_add_of_pos_right _ q.1.2.1

section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
include hH hlam hLam hE

/-- The proper spatial weight is integrable against the actual finite Green measure. -/
theorem reconstruction_green_spatial_integrable :
    Integrable (fun p => reconstructionSpatialWeight (p.position 0))
      (stripGreenOfKernel H E.2 T e) := by
  have hm : Continuous (fun p : Point => reconstructionSpatialWeight (p.position 0)) :=
    reconstructionSpatialWeight_smooth.continuous.comp
      ((continuous_apply 0).comp continuous_position)
  refine ⟨hm.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr ?_⟩
  exact lt_of_le_of_lt
    (reconstruction_green_spatial_weight_bound hH hlam hLam A H E hE T e)
    ENNReal.ofReal_lt_top

/-- The spatial moment bound also holds for the ordinary integral. -/
theorem reconstruction_green_spatial_integral_bound :
    ∫ p, reconstructionSpatialWeight (p.position 0) ∂stripGreenOfKernel H E.2 T e ≤
      Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
        reconstructionSpatialWeight (e.1.position 0) := by
  have h := reconstruction_green_spatial_weight_bound hH hlam hLam A H E hE T e
  rw [← ofReal_integral_eq_lintegral_ofReal
    (reconstruction_green_spatial_integrable hH hlam hLam A H E hE T e)
    (Eventually.of_forall fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] at h
  have hr : 0 ≤ Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
      reconstructionSpatialWeight (e.1.position 0) := by
    unfold reconstructionSpatialWeight
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp h

end

/-- The exponential velocity collar is integrable even though its ambient extension grows. -/
theorem reconstruction_green_collar_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p => reconstructionCollarWeight H δ (p.velocity 0))
      (stripGreenOfKernel H K T e) := by
  have hm : Continuous (fun p : Point => reconstructionCollarWeight H δ (p.velocity 0)) :=
    (reconstructionCollarWeight_smooth H δ).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)
  apply (integrable_const (2 : ℝ)).mono' hm.measurable.aestronglyMeasurable
  filter_upwards [stripGreenOfKernel_ae_mem_stripPast H K T e] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (reconstructionCollarWeight_nonneg _ _ _)]
  exact reconstructionCollarWeight_le_two H hδ ⟨hp.2.1.le, hp.2.2.le⟩

/-- The terminal time layer has actual Green mass at most its thickness. -/
theorem reconstruction_green_terminal_layer {δ : ℝ} (hδ : 0 < δ) :
    ∫ p, (if T - δ < p.time then (1 : ℝ) else 0) ∂stripGreenOfKernel H K T e ≤ δ := by
  classical
  let J : Set Point := {p | p.time ∈ Ioo (T - δ) T}
  have hJ : MeasurableSet J := measurableSet_Ioo.preimage continuous_time.measurable
  have heq : (∫ p, (if T - δ < p.time then (1 : ℝ) else 0)
      ∂stripGreenOfKernel H K T e) = (stripGreenOfKernel H K T e).real J := by
    rw [← integral_indicator_one hJ]
    apply integral_congr_ae
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H K T e] with p hp
    simp only [J, indicator_apply, mem_ofPred, mem_Ioo, and_iff_left hp.1, Pi.one_apply]
  rw [heq]
  have hm := stripGreenOfKernel_timeMarginal H K T e (Ioo (T - δ) T) measurableSet_Ioo
  have hv : volume (Ioo (T - δ) T) = ENNReal.ofReal δ := by norm_num
  rw [hv] at hm
  simpa only [Measure.real, ENNReal.toReal_ofReal hδ.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hm

section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)
include hH hlam hLam hE

/-- The integrated collar error is finite for the actual Green measure. -/
theorem reconstruction_green_error_integrable (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    Integrable (fun p => reconstructionErrorWeight H T δ R
      (KineticPoint.equivProd 1 (sectionTwoPoint p))) (stripGreenOfKernel H E.2 T e) := by
  classical
  have ht : Integrable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0)
      (stripGreenOfKernel H E.2 T e) := by
    have hm : Measurable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0) :=
      measurable_const.piecewise (measurableSet_lt measurable_const continuous_time.measurable)
        measurable_const
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by split_ifs <;> norm_num
  exact (((reconstruction_green_collar_integrable H E.2 T e hδ).const_mul
    (Real.exp 1)).add ht).add
      ((reconstruction_green_spatial_integrable hH hlam hLam A H E hE T e).div_const R)

/-- Integrated localization error, with no unspecified analytic estimate. -/
theorem reconstruction_green_error_integral_bound (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∫ p, reconstructionErrorWeight H T δ R
        (KineticPoint.equivProd 1 (sectionTwoPoint p)) ∂stripGreenOfKernel H E.2 T e ≤
      Real.exp 1 * (2 * δ ^ 2 / lam) + δ +
        (Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
          reconstructionSpatialWeight (e.1.position 0)) / R := by
  classical
  have hc := reconstruction_green_collar_integrable H E.2 T e hδ
  have hs := reconstruction_green_spatial_integrable hH hlam hLam A H E hE T e
  have ht : Integrable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0)
      (stripGreenOfKernel H E.2 T e) := by
    have hm : Measurable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0) :=
      measurable_const.piecewise (measurableSet_lt measurable_const continuous_time.measurable)
        measurable_const
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by split_ifs <;> norm_num
  change (∫ p, Real.exp 1 * reconstructionCollarWeight H δ (p.velocity 0) +
    (if T - δ < p.time then (1 : ℝ) else 0) + reconstructionSpatialWeight (p.position 0) / R
      ∂stripGreenOfKernel H E.2 T e) ≤ _
  have hadd₁ := integral_add (hc.const_mul (Real.exp 1)) ht
  have hadd₂ := integral_add ((hc.const_mul (Real.exp 1)).add ht) (hs.div_const R)
  simp only [Pi.add_apply] at hadd₁ hadd₂
  rw [hadd₂, hadd₁, integral_const_mul, integral_div]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left
      (reconstruction_green_collar_bound hH hlam hLam A H E hE T e hδ) (Real.exp_pos _).le)
      (reconstruction_green_terminal_layer H E.2 T e hδ))
    (div_le_div_of_nonneg_right
      (reconstruction_green_spatial_integral_bound hH hlam hLam A H E hE T e) hR.le)

/-- A pointwise source approximation gives an explicit actual potential approximation. -/
theorem reconstruction_green_potential_error (T a : ℝ) (e : StripPole H (T : WithTop ℝ))
    (ha : a ≤ e.1.time) (g f : BoundedBorel Point) (C : ℝ) (hC : 0 ≤ C)
    {δ R ε : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hε : 0 ≤ ε)
    (hgf : ∀ p, a ≤ p.time → |g p - f p| ≤ ε + C * reconstructionErrorWeight H T δ R
      (KineticPoint.equivProd 1 (sectionTwoPoint p))) :
    |stripPotentialOfKernel H E.2 T g e - stripPotentialOfKernel H E.2 T f e| ≤
      ε * (T - e.1.time) + C * (Real.exp 1 * (2 * δ ^ 2 / lam) + δ +
        (Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
          reconstructionSpatialWeight (e.1.position 0)) / R) := by
  have hi := reconstruction_green_error_integrable hH hlam hLam A H E hE T e hδ R
  have hh := norm_integral_le_of_norm_le ((integrable_const ε).add (hi.const_mul C))
    (f := fun p => g p - f p) (by
      filter_upwards [reconstruction_green_ae_time_gt H E.2 T e] with p hp
      simpa only [Real.norm_eq_abs, Pi.add_apply] using! hgf p (ha.trans hp.le))
  rw [integral_sub (stripGreen_integrable_boundedBorel H E.2 T e g)
    (stripGreen_integrable_boundedBorel H E.2 T e f), Real.norm_eq_abs] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const ε) (hi.const_mul C), integral_const,
    integral_const_mul, smul_eq_mul] at hh
  have hm : (stripGreenOfKernel H E.2 T e).real univ ≤ T - e.1.time := by
    have hT := (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)).le
    simpa only [Measure.real, ENNReal.toReal_ofReal hT] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (stripGreenOfKernel_finite_time_mass H E.2 T e)
  exact hh.trans (add_le_add
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hm hε)
    (mul_le_mul_of_nonneg_left
      (reconstruction_green_error_integral_bound hH hlam hLam A H E hE T e hδ hR) hC))
end

end

section
open Filter TheoremA Evolution
open scoped Topology
section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)
include hH hlam hLam hE

/-- Smooth compact native sources yield continuous physical potentials on the open strip. -/
theorem reconstruction_compact_potential_continuousOn (T : ℝ) {sMinus : ℝ}
    (f : (ℝ × Vec 1 × Vec 1) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ reconstructionSourceDomain H sMinus T) :
    ContinuousOn (fun p => duhamelPotential E.2 T (f ∘ KineticPoint.equivProd 1)
      (sectionTwoPoint p)) (stripPast H T) := by
  have hg := hf
  have hgc := hc.comp_homeomorph (KineticPoint.homeomorphProd 1)
  have hgs : tsupport (f ∘ KineticPoint.equivProd 1) ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
    intro p hp
    have hx := hs ((tsupport_comp_subset_preimage f
      (KineticPoint.homeomorphProd 1).continuous) hp)
    change sMinus < p.time ∧ p.time < T ∧ p.position 0 ∈ H.carrier at hx
    refine ⟨hx.2.1, ?_⟩
    apply mem_translateSet_iff_sub_mem.mpr
    simpa only [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
      vecOneCoordinate, Interval.carrier] using hx.2.2
  have hcont := reconstruction_compact_duhamel_continuousOn hH hlam hLam A H E hE T
    (f ∘ KineticPoint.equivProd 1) hg hgc hgs
  apply hcont.comp (continuous_sectionTwoPoint 1).continuousOn
  intro p hp
  refine ⟨hp.1.le, subset_closure ?_⟩
  apply mem_translateSet_iff_sub_mem.mpr
  simpa only [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
    vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2

/-- Continuity on each bounded position window with a positive lower-time margin follows
from explicit uniform compact-source approximation. -/
theorem reconstruction_source_potential_continuousOn_window (sMinus a T R₀ : ℝ) (ha : sMinus < a)
    (g : BoundedBorel Point)
    (hg : ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T)) :
    ContinuousOn (stripSourcePotential H E.2 T g)
      {p | a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R₀} := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hR (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  choose f hf hc hs hclose using fun n => exists_reconstruction_compact_source_approx
    H sMinus a T ha (hr n) (hR n) (hr n)
    (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x))) hg C hC
    (fun x => hgb _)
  have hfc (n : ℕ) := (hf n).continuous
  have hfb (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f n x| ≤ B := by
    obtain ⟨B, hB⟩ := (hfc n).bounded_above_of_compact_support (hc n)
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    have hh : |f n x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
    exact hh.trans (le_max_left _ _)
  let G (n : ℕ) : BoundedBorel Point :=
    ⟨fun p => f n (KineticPoint.equivProd 1 (sectionTwoPoint p)),
      (hfc n).measurable.comp
        ((KineticPoint.homeomorphProd 1).continuous.comp
          (continuous_sectionTwoPoint 1)).measurable, by
      obtain ⟨B, hB, hb⟩ := hfb n
      exact ⟨B, hB, fun p => hb _⟩⟩
  let F (n : ℕ) (p : Point) :=
    duhamelPotential E.2 T (f n ∘ KineticPoint.equivProd 1) (sectionTwoPoint p)
  have hF (n : ℕ) :=
    reconstruction_compact_potential_continuousOn hH hlam hLam A H E hE T
      (f n) (hf n) (hc n) (hs n)
  have hFG (n : ℕ) (e : StripPole H (T : WithTop ℝ)) :
      stripPotentialOfKernel H E.2 T (G n) e = F n e.1 := by
    rw [← stripSourcePotential_eq_green H E.2 T (G n) e]
    unfold stripSourcePotential
    congr 1
  let Q := Real.exp ((max |H.lo| |H.hi| + 1) * (T - a)) * (2 * Real.exp R₀)
  let b (n : ℕ) := r n * (T - a) + C *
    (Real.exp 1 * (2 * (r n) ^ 2 / lam) + r n + Q * r n)
  have hbd (n : ℕ) (p : Point)
      (hp : a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R₀) :
      |stripSourcePotential H E.2 T g p - F n p| ≤ b n := by
    let e : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hp.2.1.1, hp.2.1.2⟩
    have herr := reconstruction_green_potential_error hH hlam hLam A H E hE T a e hp.1
      g (G n) C hC (hr n) (hR n) (hr n).le (fun z hz => by
        have hh := hclose n (KineticPoint.equivProd 1 (sectionTwoPoint z)) hz
        rw [Equiv.symm_apply_apply, sectionTwoPoint_involutive] at hh
        simpa only [G, abs_sub_comm] using hh)
    rw [hFG] at herr
    rw [← stripSourcePotential_eq_green H E.2 T g e] at herr
    have hV : 0 ≤ max |H.lo| |H.hi| + 1 := by
      have hv := (abs_nonneg H.lo).trans (le_max_left |H.lo| |H.hi|)
      linarith only [hv]
    have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hp.1 T) hV)
    have hx := abs_le.mp hp.2.2
    have hxp := Real.exp_le_exp.mpr hx.2
    have hxm := Real.exp_le_exp.mpr (neg_le.mp hx.1)
    have hw : reconstructionSpatialWeight (p.position 0) ≤ 2 * Real.exp R₀ := by
      unfold reconstructionSpatialWeight
      linarith only [hxp, hxm]
    have hQ :=
      mul_le_mul hex hw (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.exp_pos _).le
    apply herr.trans
    change _ ≤ b n
    dsimp only [b]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp.1 T) (hr n).le
    · apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add (le_refl _)
      simpa only [r, div_eq_mul_inv, one_mul] using
        div_le_div_of_nonneg_right hQ (hR n).le
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [b, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, add_zero] using
      (hr0.mul_const (T - a)).add
        ((((hr0.pow 2).const_mul 2).div_const lam).const_mul (Real.exp 1) |>.add hr0 |>.add
          (hr0.const_mul Q) |>.const_mul C)
  have hu : TendstoUniformlyOn F (stripSourcePotential H E.2 T g) atTop
      {p | a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R₀} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hb0.eventually (gt_mem_nhds hε)] with n hn
    intro p hp
    simpa only [Real.dist_eq] using (hbd n p hp).trans_lt hn
  exact hu.continuousOn (Eventually.of_forall fun n =>
    (hF n).mono (fun p hp => hp.2.1)).frequently

/-- The actual bounded-source potential is continuous at every strictly interior strip point.
Only continuity of the source on the open strip is required. -/
theorem reconstruction_source_potential_continuousOn (sMinus T : ℝ) (g : BoundedBorel Point)
    (hg : ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T)) :
    ContinuousOn (stripSourcePotential H E.2 T g) (reconstructionStrip H sMinus T) := by
  intro p hp
  let a := (sMinus + p.time) / 2
  let R := |p.position 0| + 1
  have ha : sMinus < a := by dsimp only [a]; linarith only [hp.1]
  have hap : a < p.time := by dsimp only [a]; linarith only [hp.1]
  have hR : |p.position 0| < R := by dsimp only [R]; linarith
  have hc := reconstruction_source_potential_continuousOn_window hH hlam hLam A H E hE
    sMinus a T R ha g hg
  have hpos : Continuous (fun q : Point => |q.position 0|) :=
    ((continuous_apply 0).comp continuous_position).abs
  have hn : {q : Point | a ≤ q.time ∧ q ∈ stripPast H T ∧ |q.position 0| ≤ R} ∈ 𝓝 p := by
    have h := (((isOpen_lt continuous_const continuous_time).inter
      (isOpen_stripPast H T)).inter (isOpen_lt hpos continuous_const)).mem_nhds
        ⟨⟨hap, hp.2⟩, hR⟩
    exact Filter.mem_of_superset h (fun q hq => ⟨hq.1.1.le, hq.1.2, hq.2.le⟩)
  exact (hc.continuousAt hn).continuousWithinAt
end

end

section
open Filter TheoremA
open scoped Topology

/-- The actual pointwise difference used in homogeneous reconstruction. -/
def stripReconstructionCandidate
    (T : ℝ) (phi : Point → ℝ) (g : BoundedBorel Point) (p : Point) : ℝ :=
  phi p - stripSourcePotential H K T g p

/-- The actual candidate equals its prescribed terminal/lateral exit value. -/
theorem stripReconstructionCandidate_eqOn_exit
    (sMinus T : ℝ) (phi : Point → ℝ) (g : BoundedBorel Point) :
    EqOn (stripReconstructionCandidate H K T phi g) phi
      (reconstructionExit H sMinus T) := by
  intro p hp
  have hz : stripSourcePotential H K T g p = 0 := by
    rcases hp with ht | hv
    · exact duhamelPotential_eq_zero_of_terminal_le K T (nativeStripSource g)
        (sectionTwoPoint p) (by change T ≤ p.time; exact ht.1.ge)
    · apply duhamelPotential_eq_zero_of_not_mem K T (nativeStripSource g)
        (sectionTwoPoint p)
      change p.velocity ∉ movingDomain (intervalDomain H) (fun _ => 0) p.time
      rw [movingDomain, mem_translateSet_iff_sub_mem, sub_zero]
      rw [intervalDomain, mem_oneDimensionalAxisBox_iff]
      change p.velocity 0 ∉ Set.Ioo H.lo H.hi
      rcases hv.2.2 with hl | hh
      · rw [hl]
        exact fun h => (lt_irrefl H.lo) h.1
      · rw [hh]
        exact fun h => (lt_irrefl H.hi) h.2
  change phi p - stripSourcePotential H K T g p = phi p
  rw [hz, sub_zero]

end

section
open Parabolic Evolution
section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

/-- A physical C112 test satisfies its actual weak equation in packed coordinates. -/
theorem reconstruction_test_isWeakTransportedSolution {D : Set Point} (hD : IsOpen D)
    {phi : Point → ℝ} (hphi : IsKineticC112On phi D) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1)
      (reconstructionPhysicalPoint ⁻¹' D) (phi ∘ reconstructionPhysicalPoint)
      (forwardScalarOperator A.a phi ∘ reconstructionPhysicalPoint) := by
  let U := reconstructionPhysicalPoint ⁻¹' D
  have hU := hD.preimage continuous_reconstructionPhysicalPoint
  have hc {f : Point → ℝ} (hf : ContinuousOn f D) :=
    hf.comp continuous_reconstructionPhysicalPoint.continuousOn (fun _ hx => hx)
  have hV (i : Fin 1) :=
    hc ((continuous_apply i).comp_continuousOn hphi.continuousOn_kineticVelocityGradient)
  have hZ (i : Fin 1) :=
    hc ((continuous_apply i).comp_continuousOn hphi.continuousOn_kineticPositionGradient)
  have hH (i j : Fin 1) :=
    hc ((continuous_apply i).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hphi.continuousOn_kineticVelocityHessian))
  refine ⟨(hc hphi.continuousOn).locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hcompact hs
  have h := integral_transportedAdjoint_of_anisotropic_jets
    (evolutionCoefficient A.a) (identityDrift 1) (evolutionCoefficient_smooth A)
    (identityDrift_smooth 1) (phi ∘ reconstructionPhysicalPoint)
    (kineticTimeDerivative phi ∘ reconstructionPhysicalPoint)
    (fun i x => kineticVelocityGradient phi (reconstructionPhysicalPoint x) i)
    (fun i x => kineticPositionGradient phi (reconstructionPhysicalPoint x) i)
    (fun i j x => kineticVelocityHessian phi (reconstructionPhysicalPoint x) j i)
    (hc hphi.continuousOn) (hc hphi.continuousOn_kineticTimeDerivative)
    hV hZ hH
    (fun _ hx => reconstruction_time_hasLineDerivAt hphi hx)
    (fun i _ hx => reconstruction_velocity_hasLineDerivAt hphi hx i)
    (fun i _ hx => reconstruction_position_hasLineDerivAt hphi hx i)
    (fun i j _ hx => reconstruction_hessian_hasLineDerivAt hphi hx i j)
    ψ hψ hcompact hs
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall ?_))
  intro x
  simp only [Fin.sum_univ_one, evolutionCoefficient, identityDrift,
    Function.comp_def, forwardScalarOperator, reconstructionPhysicalPoint, id_eq]
  ring

private theorem source_congr
    {U : Set (EvolutionVec 1)} (hU : IsOpen U) {u g f : EvolutionVec 1 → ℝ}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g)
    (hg : EqOn g f U) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u f := by
  refine ⟨hu.1, ?_⟩
  intro ψ hψ hc hs
  refine (hu.2 ψ hψ hc hs).trans (setIntegral_congr_fun hU.measurableSet ?_)
  intro x hx
  change g x * ψ x = f x * ψ x
  rw [hg hx]

private theorem candidate_weak
    (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)
    (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (g : BoundedBorel Point)
    (hg : ∀ p ∈ reconstructionStrip H sMinus T,
      g p = -forwardScalarOperator A.a phi p) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1)
      (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T)
      (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint)
      (fun _ => 0) := by
  let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
  have hU := (isOpen_reconstructionStrip H sMinus T).preimage
    continuous_reconstructionPhysicalPoint
  have htest := reconstruction_test_isWeakTransportedSolution A
    (isOpen_reconstructionStrip H sMinus T) hphi
  have hw := (isWeakTransportedSolution_comp_iff (evolutionCoefficient A.a)
    (identityDrift 1) _ _ _).mpr (stripSourcePotential_weak A H E hE T g)
  have hsub : U ⊆ evolutionHomeomorph 1 ⁻¹'
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
    intro x hx
    refine ⟨hx.2.1, ?_⟩
    change diffusedCoord 1 x ∈ movingDomain (intervalDomain H) (fun _ => 0) _
    rw [movingDomain, mem_translateSet_iff_sub_mem, sub_zero, intervalDomain,
      mem_oneDimensionalAxisBox_iff]
    exact hx.2.2
  have hwr := weak_solution_restrict A hsub hw
  have hsource : EqOn
      ((fun p => -nativeStripSource g p) ∘ evolutionHomeomorph 1)
      (forwardScalarOperator A.a phi ∘ reconstructionPhysicalPoint) U := by
    intro x hx
    change -g (reconstructionPhysicalPoint x) = _
    rw [hg _ hx, neg_neg]
    rfl
  have hws := source_congr A hU hwr hsource
  exact weak_same_source_sub A htest hws

end

/-- The literal reconstruction candidate has a homogeneous smooth AE representative.
The bounded Borel source is constructed from the test, rather than assumed. -/
theorem exists_reconstruction_smooth_ae
    (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ (g : BoundedBorel Point) (f : EvolutionVec 1 → ℝ),
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      (∀ p ∉ reconstructionStrip H sMinus T, g p = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint)
        =ᵐ[volume.restrict
          (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T)] f ∧
      ∀ x ∈ reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T,
        transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨g, hg, hg0⟩ := exists_bounded_reconstruction_source A H sMinus T phi hphi hb
  obtain ⟨f, hf, hae, heq⟩ := homogeneous_weak_smooth_solution hH hlam A
    ((isOpen_reconstructionStrip H sMinus T).preimage continuous_reconstructionPhysicalPoint)
    (candidate_weak A H E hE sMinus T phi hphi g hg)
  exact ⟨g, f, hg, hg0, hf, hae, heq⟩
end

section
open Parabolic TheoremA Evolution
/-- The actual negative-operator source is continuous in native product coordinates. -/
theorem reconstruction_source_continuousOn
    {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (g : BoundedBorel Point)
    (hg : ∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) :
    ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T) := by
  have hc :=
    ((continuousOn_forwardScalarOperator A hphi).neg).congr (fun p hp => hg p hp)
  apply hc.comp ((continuous_sectionTwoPoint 1).comp
    (KineticPoint.homeomorphProd 1).symm.continuous).continuousOn
  intro x hx
  exact hx

section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
include hH hlam hLam hE hphi

/-- The smooth homogeneous representative equals the literal candidate everywhere inside. -/
theorem reconstruction_candidate_eq_smooth
    (g : BoundedBorel Point)
    (hg : ∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p)
    (f : EvolutionVec 1 → ℝ)
    (hf : ContinuousOn f
      (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T))
    (hae : (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint)
      =ᵐ[volume.restrict
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T)] f) :
    EqOn (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint) f
      (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) := by
  have hp := reconstruction_source_potential_continuousOn hH hlam hLam A H E hE
    sMinus T g (reconstruction_source_continuousOn A H sMinus T phi hphi g hg)
  have hc := hphi.continuousOn.sub hp
  have hcp := hc.comp continuous_reconstructionPhysicalPoint.continuousOn (fun _ hx => hx)
  exact Measure.eqOn_open_of_ae_eq hae
    ((isOpen_reconstructionStrip H sMinus T).preimage continuous_reconstructionPhysicalPoint)
    hcp hf

/-- An actual bounded-source reconstruction has a smooth homogeneous representative with
pointwise equality at every strictly interior source point. -/
theorem exists_reconstruction_smooth_pointwise
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ (g : BoundedBorel Point) (f : EvolutionVec 1 → ℝ),
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      (∀ p ∉ reconstructionStrip H sMinus T, g p = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      EqOn (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      ∀ x ∈ reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T,
        transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨g, f, hg, hg0, hf, hae, heq⟩ :=
    exists_reconstruction_smooth_ae hH hlam A H E hE sMinus T phi hphi hb
  exact ⟨g, f, hg, hg0, hf,
    reconstruction_candidate_eq_smooth hH hlam hLam A H E hE sMinus T phi hphi g hg
      f hf.continuousOn hae, heq⟩
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
