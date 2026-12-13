module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FiniteUnionDomainsBorel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyGenerator
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripCoordinates
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

section
open Parabolic
/-- The larger strip's genuine homogeneous exit potential restricts to the smaller equation.
The potential and all its regularity and bounds are produced internally from reconstruction. -/
theorem exists_nested_exit_potential (H1 H2 : Interval)
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time)
    (f : exitProbeSubmodule) :
    ∃ u : Point → ℝ,
      ContinuousOn u (reconstructionClosedSlab H2 sMinus T) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ reconstructionClosedSlab H2 sMinus T, |u p| ≤ C) ∧
      EqOn u (exitProbePhysical f) (reconstructionExit H2 (sMinus - 1) T) ∧
      (∀ ep : StripPole H2 (T : WithTop ℝ), sMinus ≤ ep.1.time →
        u ep.1 = ∫ p, exitProbePhysical f p ∂stripExit hH hLE hlam hLam A H2 T ep) ∧
      (∫ p, exitProbePhysical f p ∂stripExit hH hLE hlam hLam A H2 T
        (nestedPoleInclusion H1 H2 hsub T e)) =
          ∫ p, u p ∂stripExit hH hLE hlam hLam A H1 T e := by
  have ht := WithTop.coe_lt_coe.mp e.2.1
  obtain ⟨u, hu, hop, hc, ⟨C, hC, hb⟩, htrace, hrep⟩ :=
    exists_nested_homogeneous_potential hH hLE hlam hLam A H2 sMinus T (he.trans ht) f
  have hi : reconstructionStrip H1 sMinus T ⊆ reconstructionStrip H2 (sMinus - 1) T := fun p hp =>
    ⟨by linarith [hp.1], hp.2.1, hsub hp.2.2⟩
  have hsmall : IsKineticC112On u (reconstructionStrip H1 sMinus T) :=
    ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
      fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
      hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
      hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩
  have hclosed : reconstructionStrip H1 sMinus T ∪ reconstructionExit H1 sMinus T ⊆
      reconstructionClosedSlab H2 sMinus T := by
    intro p hp
    have hh := nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T hp
    refine ⟨?_, hh⟩
    rcases hp with hp | hp
    · exact hp.1.le
    · rcases hp with hp | hp
      · rw [hp.1]; exact (he.trans ht).le
      · exact hp.1.le
  have hbound : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H1 sMinus T,
      |u p| ≤ M ∧ |forwardScalarOperator A.a u p| ≤ M := by
    refine ⟨C, fun p hp => ⟨hb p (hclosed (Or.inl hp)), ?_⟩⟩
    rwa [hop p (hi hp), abs_zero]
  have hid := strip_identity_C112 hH hLE hlam hLam A H1 sMinus T (he.trans ht)
    e he u hsmall (hc.mono hclosed) hbound
  have hz : (fun p => forwardScalarOperator A.a u p) =ᵐ[
      stripGreen hH hLE hlam hLam A H1 T e] fun _ => 0 := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
      (stripEvolution hH hLE hlam hLam A H1).2 T e,
      reconstruction_green_ae_time_gt H1 (stripEvolution hH hLE hlam hLam A H1).2 T e]
      with p hp hpt
    apply hop
    exact hi ⟨he.trans hpt, hp⟩
  rw [integral_congr_ae hz, integral_zero, sub_zero] at hid
  refine ⟨u, hc, ⟨C, hC, hb⟩, htrace, hrep, ?_⟩
  rwa [← hrep (nestedPoleInclusion H1 H2 hsub T e) he.le]
end

section
open Evolution
/-- Physical finite measures supported in an open set agree when all smooth interior tests agree. -/
theorem nested_physical_measure_eq {μ ν : Measure Point} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Set Point) (hD : IsOpen D) (hμ : ∀ᵐ p ∂μ, p ∈ D) (hν : ∀ᵐ p ∂ν, p ∈ D)
    (hprobe : ∀ f : exitProbeSubmodule, tsupport (exitProbePhysical f) ⊆ D →
      (∀ p, 0 ≤ exitProbePhysical f p) →
      (∫ p, exitProbePhysical f p ∂μ) = ∫ p, exitProbePhysical f p ∂ν) : μ = ν := by
  let e := reconstructionPhysicalHomeomorph
  let U := e ⁻¹' D
  let a := μ.map e.symm
  let b := ν.map e.symm
  have hU := hD.preimage e.continuous
  have hsupport (ρ : Measure Point) (hρ : ∀ᵐ p ∂ρ, p ∈ D) :
      (ρ.map e.symm).restrict U = ρ.map e.symm := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply e.symm.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hρ] with p hp
    change e (e.symm p) ∈ D
    rwa [e.apply_symm_apply]
  have htest (f : EvolutionVec 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) (hn : ∀ x, 0 ≤ f x) :
      (∫ x, f x ∂a) = ∫ x, f x ∂b := by
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    have hFs : tsupport (exitProbePhysical F) ⊆ D := by
      rw [exitProbePhysical, tsupport_comp_eq_preimage]
      intro p hp
      have h := hs hp
      change e (e.symm p) ∈ D at h
      simpa only [e.apply_symm_apply] using h
    have hi := hprobe F hFs (fun p => hn _)
    have hmap (ρ : Measure Point) : (∫ x, f x ∂ρ.map e.symm) =
        ∫ p, exitProbePhysical F p ∂ρ :=
      integral_map e.symm.continuous.measurable.aemeasurable
        hf.continuous.measurable.aestronglyMeasurable
    exact (hmap μ).trans (hi.trans (hmap ν).symm)
  have heq : a = b := by
    apply le_antisymm
    · apply measure_le_of_smooth_integral_le hU (hsupport μ hμ)
      intro f hf hc hs hn
      exact (htest f hf hc hs hn).le
    · apply measure_le_of_smooth_integral_le hU (hsupport ν hν)
      intro f hf hc hs hn
      exact (htest f hf hc hs hn).symm.le
  have hback (ρ : Measure Point) : (ρ.map e.symm).map e = ρ := by
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    have hid : e ∘ e.symm = (id : Point → Point) := funext e.apply_symm_apply
    rw [hid, Measure.map_id]
  exact (hback μ).symm.trans
    ((congrArg (fun ρ : Measure (EvolutionVec 1) => ρ.map e) heq).trans (hback ν))
end

section
open Filter SectionTwo TheoremA Evolution
open scoped Topology
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (e : StripPole H ⊤) (b : ℝ)

/-- The actual occupation measure has no mass on a fixed physical time slice. -/
theorem enlarged_stripGreen_time_slice_zero :
    stripGreen hH hLE hlam hLam A H ⊤ e {p | p.time = b} = 0 := by
  have h := stripGreen_timeMarginal hH hLE hlam hLam A H ⊤ e {b}
    (measurableSet_singleton b)
  simp only [Real.volume_singleton, mem_singleton_iff] at h
  exact le_antisymm h zero_le

/-- Every compact smooth probe has the correct right limit as its exit horizon decreases. -/
theorem enlarged_exit_probe_right_limit (hb : e.1.time < b) (f : exitProbeSubmodule) :
    let t := fun n : ℕ => b + 1 / ((n : ℝ) + 1)
    let ht := fun n : ℕ => hb.trans (show b < t n by
      dsimp [t]
      exact lt_add_of_pos_right b (by positivity))
    Tendsto (fun n => ∫ p, exitProbePhysical f p
      ∂stripExit hH hLE hlam hLam A H (t n) (stripPoleFinite H e (t n) (ht n)))
      atTop (𝓝 (∫ p, exitProbePhysical f p
        ∂stripExit hH hLE hlam hLam A H b (stripPoleFinite H e b hb))) := by
  dsimp only
  let t := fun n : ℕ => b + 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : e.1.time < t n := hb.trans (by
      dsimp [t]
      exact lt_add_of_pos_right b (by positivity))
  have htlim : Tendsto t atTop (𝓝 b) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add b
  let G := stripGreen hH hLE hlam hLam A H ⊤ e
  let g := forwardScalarOperator A.a (exitProbePhysical f)
  have hg :=
    stripGreen_integrable hH hLE hlam hLam A H ⊤ e (exitProbeOperatorDatum A f)
  let D := fun n : ℕ => {p : Point | p.time < t n}
  have hanti : Antitone D := by
    intro n m hnm p hp
    have hn : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    change p.time < b + 1 / ((m : ℝ) + 1) at hp
    change p.time < b + 1 / ((n : ℝ) + 1)
    linarith
  have hD : (⋂ n, D n) = {p : Point | p.time ≤ b} := by
    ext p
    constructor
    · intro hp
      exact ge_of_tendsto htlim
        (Eventually.of_forall fun n => (mem_iInter.mp hp n).le)
    · intro hp
      apply mem_iInter.mpr
      intro n
      change p.time < b + 1 / ((n : ℝ) + 1)
      exact hp.trans_lt (lt_add_of_pos_right b (by positivity))
  have hi := tendsto_setIntegral_of_antitone
    (fun n => (isOpen_lt continuous_time continuous_const).measurableSet) hanti
      (⟨0, hg.integrableOn⟩ : ∃ n, IntegrableOn g (D n) G)
  rw [hD] at hi
  have hae : {p : Point | p.time ≤ b} =ᵐ[G] {p | p.time < b} := by
    have hz := enlarged_stripGreen_time_slice_zero hH hLE hlam hLam A H e b
    have hn : ∀ᵐ p ∂G, p.time ≠ b := by
      rw [ae_iff]
      simpa only [not_not] using hz
    filter_upwards [hn] with p hp
    exact propext (lt_iff_le_and_ne.trans (and_iff_left hp)).symm
  rw [Measure.restrict_congr_set hae] at hi
  have hp (B : ℝ) (hB : e.1.time < B) :
      (∫ p, exitProbePhysical f p
        ∂stripExit hH hLE hlam hLam A H B (stripPoleFinite H e B hB)) =
        exitProbePhysical f e.1 + ∫ p in {p : Point | p.time < B}, g p ∂G := by
    have h := stripExitOfRealization_probe_integral hH hlam hLam A H
      (stripEvolution hH hLE hlam hLam A H)
      (stripEvolution_spec hH hLE hlam hLam A H) B (stripPoleFinite H e B hB) f
    change _ = exitProbePhysical f e.1 + ∫ p, g p
      ∂stripGreen hH hLE hlam hLam A H B (stripPoleFinite H e B hB) at h
    rw [stripGreen_finite_restrict_infinite] at h
    exact h
  have hf := hi.const_add (exitProbePhysical f e.1)
  rw [← hp b hb] at hf
  exact hf.congr (fun n => (hp (t n) (ht n)).symm)

end

/-- Nonnegative compact smooth physical probes determine order of finite measures. -/
theorem enlarged_physical_measure_le {mu nu : Measure Point}
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ f : exitProbeSubmodule, (∀ p, 0 ≤ exitProbePhysical f p) →
      (∫ p, exitProbePhysical f p ∂mu) ≤ ∫ p, exitProbePhysical f p ∂nu) : mu ≤ nu := by
  let e := reconstructionPhysicalHomeomorph
  have hm : mu.map e.symm ≤ nu.map e.symm := by
    apply measure_le_of_smooth_integral_le isOpen_univ (by simp)
    intro f hf hc _ hn
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    have hh := h F (fun p => hn _)
    have hi (rho : Measure Point) : (∫ x, f x ∂rho.map e.symm) =
        ∫ p, exitProbePhysical F p ∂rho :=
      integral_map e.symm.measurable.aemeasurable hf.continuous.measurable.aestronglyMeasurable
    rw [hi mu, hi nu]
    exact hh
  have hb (rho : Measure Point) : (rho.map e.symm).map e = rho := by
    rw [Measure.map_map e.measurable e.symm.measurable]
    have he : e ∘ e.symm = (id : Point → Point) := funext e.apply_symm_apply
    rw [he, Measure.map_id]
  have hmap := Measure.map_mono hm e.measurable
  rwa [hb mu, hb nu] at hmap

/-- Later-horizon exits up to a closed intermediate time are dominated by its stopped exit.
This retains possible endpoint mass rather than assuming temporal atomlessness. -/
theorem enlarged_stripExit_early_closed_le (H : Interval) (e : StripPole H ⊤)
    (b T : ℝ) (hb : e.1.time < b) (hBT : b < T) :
    (stripExit hH hLE hlam hLam A H T
      (stripPoleFinite H e T (hb.trans hBT))).restrict {p | p.time ≤ b} ≤
        stripExit hH hLE hlam hLam A H b (stripPoleFinite H e b hb) := by
  let t := fun n : ℕ => b + 1 / ((n : ℝ) + 1)
  have hbt (n : ℕ) : b < t n := by dsimp [t]; exact lt_add_of_pos_right b (by positivity)
  have ht (n : ℕ) := hb.trans (hbt n)
  have hlim : Tendsto t atTop (𝓝 b) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add b
  have hsmall : ∀ᶠ n in atTop, t n < T := hlim.eventually (gt_mem_nhds hBT)
  let S : Set Point := {p | p.time ≤ b}
  have hS : MeasurableSet S := (isClosed_le continuous_time continuous_const).measurableSet
  apply enlarged_physical_measure_le
  intro f hn
  have hconv := enlarged_exit_probe_right_limit hH hLE hlam hLam A H e b hb f
  apply ge_of_tendsto hconv
  filter_upwards [hsmall] with n hnT
  let R := (b + t n) / 2
  have hR : b < R := by dsimp [R]; linarith [hbt n]
  have hRt : R ≤ t n := by dsimp [R]; linarith [hbt n]
  have hRT := hRt.trans hnT.le
  have he := stripExit_horizon_consistency hH hLE hlam hLam A H e T (t n)
    (hb.trans hBT) (ht n) R hRT hRt
  have he' := congrArg (fun rho : Measure Point => rho.restrict S) he
  have hs : S ⊆ {p : Point | p.time < R} := fun p hp => hp.trans_lt hR
  simp only [Measure.restrict_restrict hS, inter_eq_left.mpr hs] at he'
  rw [he']
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hn)
    (nestedProbe_integrable A f _)
end

/-- Terminal occupation at `b` and any earlier exit subset together are bounded by the
actual stopped exit at `b`. The later recursion horizon `T` remains unchanged. -/
theorem enlarged_stripExit_cap_and_early_le (H : Interval) (e : StripPole H ⊤)
    (b T : ℝ) (hb : e.1.time < b) (hBT : b ≤ T)
    (B : Set Point) (hB : MeasurableSet B) (hsub : B ⊆ {p | p.time < b}) :
    (stripExit hH hLE hlam hLam A H b (stripPoleFinite H e b hb)).restrict
      {p | p.time = b} +
    (stripExit hH hLE hlam hLam A H T
      (stripPoleFinite H e T (hb.trans_le hBT))).restrict B ≤
        stripExit hH hLE hlam hLam A H b (stripPoleFinite H e b hb) := by
  let E := stripExit hH hLE hlam hLam A H b (stripPoleFinite H e b hb)
  have hpre : MeasurableSet {p : Point | p.time < b} :=
    (isOpen_lt continuous_time continuous_const).measurableSet
  have he := stripExit_horizon_consistency hH hLE hlam hLam A H e
    T b (hb.trans_le hBT) hb b hBT le_rfl
  have heB := congrArg (fun rho : Measure Point => rho.restrict B) he
  simp only [Measure.restrict_restrict hB, inter_eq_left.mpr hsub] at heB
  rw [heB]
  have hd : Disjoint {p : Point | p.time = b} {p | p.time < b} := by grind
  calc
    _ ≤ E.restrict {p | p.time = b} + E.restrict {p | p.time < b} :=
      add_le_add le_rfl (Measure.restrict_mono_set E hsub)
    _ = E.restrict ({p | p.time = b} ∪ {p | p.time < b}) :=
      (Measure.restrict_union hd hpre).symm
    _ ≤ E := Measure.restrict_le_self

section
open Filter Parabolic SectionTwo TheoremA Evolution
open scoped Classical
section
variable (b : ℝ) (u : Point → ℝ)

/-- Keep a homogeneous potential up to the observation time and set it to zero afterwards. -/
def enlargedStoppedPotential (p : Point) : ℝ :=
  if p.time ≤ b then u p else 0

/-- A continuous past potential has a measurable stopped extension. -/
theorem enlargedStoppedPotential_measurable
    (hc : ContinuousOn u {p | p.time ≤ b}) : Measurable (enlargedStoppedPotential b u) :=
  hc.measurable_piecewise continuousOn_const
    (isClosed_le continuous_time continuous_const).measurableSet

/-- A bounded past potential has integrable stopped action against every finite measure. -/
theorem enlargedStoppedPotential_integrable
    (hc : ContinuousOn u {p | p.time ≤ b}) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ p, p.time ≤ b → |u p| ≤ M) (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (enlargedStoppedPotential b u) mu := by
  apply Integrable.mono' (integrable_const M)
    (enlargedStoppedPotential_measurable b u hc).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [Real.norm_eq_abs]
  unfold enlargedStoppedPotential
  split
  · exact hb p ‹p.time ≤ b›
  · simpa only [abs_zero] using hM

end

/-- The stopped exit action is bounded by the original homogeneous potential value.
Its C112 premises are discharged by the supplied full-space classical potential. -/
theorem enlarged_stripExit_stopped_potential_le (H : Interval) (e : StripPole H ⊤)
    (b T : ℝ) (hb : e.1.time < b) (hBT : b ≤ T) (u : Point → ℝ)
    (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0)
    (hn : ∀ p, p.time ≤ b → 0 ≤ u p) :
    (∫ p, enlargedStoppedPotential b u p
      ∂stripExit hH hLE hlam hLam A H T (stripPoleFinite H e T (hb.trans_le hBT))) ≤
      u e.1 := by
  let S : Set Point := {p | p.time ≤ b}
  have hS : MeasurableSet S := (isClosed_le continuous_time continuous_const).measurableSet
  let E := stripExit hH hLE hlam hLam A H b (stripPoleFinite H e b hb)
  have hs : ∀ᵐ p ∂E, p ∈ S :=
    (stripExitOfRealization_ae_closed_future hH hlam hLam A H
      (stripEvolution hH hLE hlam hLam A H)
      (stripEvolution_spec hH hLE hlam hLam A H) b (stripPoleFinite H e b hb)).mono
        fun _ hp => hp.2.1
  have hint := enlargedStoppedPotential_integrable b u hc M hM hbound E
  have heq : enlargedStoppedPotential b u =ᵐ[E] u := hs.mono fun p hp => ite_eq_left hp
  have hu : Integrable u E := hint.congr heq
  have hdom : (stripExit hH hLE hlam hLam A H T
      (stripPoleFinite H e T (hb.trans_le hBT))).restrict S ≤ E := by
    rcases eq_or_lt_of_le hBT with rfl | hlt
    · exact Measure.restrict_le_self
    · exact enlarged_stripExit_early_closed_le hH hLE hlam hLam A H e b T hb hlt
  have hnn := hs.mono fun p hp => hn p hp
  have hm := integral_mono_measure hdom hnn hu
  have hsub : reconstructionStrip H (e.1.time - 1) b ⊆ {p | p.time < b} :=
    fun _ hp => hp.2.1
  have hr : IsKineticC112On u (reconstructionStrip H (e.1.time - 1) b) := by
    rcases hphi with ⟨hc0, ht, hx, hv, htc, hxc, hvc, hvvc⟩
    exact ⟨hc0.mono hsub, fun p hp => ht p (hsub hp), fun p hp => hx p (hsub hp),
      fun p hp => hv p (hsub hp), htc.mono hsub, hxc.mono hsub, hvc.mono hsub,
      hvvc.mono hsub⟩
  have hi := strip_identity_C112 hH hLE hlam hLam A H (e.1.time - 1) b
    (by linarith) (stripPoleFinite H e b hb) (by change e.1.time - 1 < e.1.time; linarith)
    u hr
      (hc.mono fun p hp => by
        rcases hp with hp | hp
        · exact hp.2.1.le
        · rcases hp with hp | hp
          · exact hp.1.le
          · exact hp.2.1.le)
      ⟨M, fun p hp => ⟨hbound p hp.2.1.le, by rw [hop p hp.2.1, abs_zero]; exact hM⟩⟩
  have hz : (∫ p, forwardScalarOperator A.a u p
      ∂stripGreen hH hLE hlam hLam A H b (stripPoleFinite H e b hb)) = 0 := by
    apply integral_eq_zero_of_ae
    exact (stripGreenOfKernel_ae_mem_stripPast H _ b (stripPoleFinite H e b hb)).mono
      fun p hp => hop p hp.1
  rw [hz, sub_zero] at hi
  rw [← hi] at hm
  change (∫ p, S.indicator u p ∂_) ≤ u e.1
  rw [integral_indicator hS]
  exact hm
end

section
open Filter Parabolic SectionTwo TheoremA Evolution
/-- The actual exit action equals the value of a bounded homogeneous classical potential. -/
theorem enlarged_stripExit_potential_identity (H : Interval) (e : StripPole H ⊤)
    (b : ℝ) (hb : e.1.time < b) (u : Point → ℝ)
    (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0) :
    (∫ p, u p ∂stripExit hH hLE hlam hLam A H b (stripPoleFinite H e b hb)) = u e.1 := by
  have hsub : reconstructionStrip H (e.1.time - 1) b ⊆ {p | p.time < b} :=
    fun _ hp => hp.2.1
  have hr : IsKineticC112On u (reconstructionStrip H (e.1.time - 1) b) := by
    rcases hphi with ⟨hc0, ht, hx, hv, htc, hxc, hvc, hvvc⟩
    exact ⟨hc0.mono hsub, fun p hp => ht p (hsub hp), fun p hp => hx p (hsub hp),
      fun p hp => hv p (hsub hp), htc.mono hsub, hxc.mono hsub, hvc.mono hsub,
      hvvc.mono hsub⟩
  have hi := strip_identity_C112 hH hLE hlam hLam A H (e.1.time - 1) b
    (by linarith) (stripPoleFinite H e b hb) (by change e.1.time - 1 < e.1.time; linarith)
    u hr
      (hc.mono fun p hp => by
        rcases hp with hp | hp
        · exact hp.2.1.le
        · rcases hp with hp | hp
          · exact hp.1.le
          · exact hp.2.1.le)
      ⟨M, fun p hp => ⟨hbound p hp.2.1.le, by rw [hop p hp.2.1, abs_zero]; exact hM⟩⟩
  have hz : (∫ p, forwardScalarOperator A.a u p
      ∂stripGreen hH hLE hlam hLam A H b (stripPoleFinite H e b hb)) = 0 := by
    apply integral_eq_zero_of_ae
    exact (stripGreenOfKernel_ae_mem_stripPast H _ b (stripPoleFinite H e b hb)).mono
      fun p hp => hop p hp.1
  rw [hz, sub_zero] at hi
  exact hi.symm
end

section
open Parabolic SectionTwo TheoremA Evolution
/-- Full-space evolution supplies every regularity and positivity premise of stopped tests. -/
theorem enlarged_exists_fullspace_potential (b : ℝ)
    (F : BoundedBorel (EvolutionAmbientState 1)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF0 : ∀ z, 0 ≤ F z) :
    ∃ u : Point → ℝ, IsKineticC112On u {p | p.time < b} ∧
      ContinuousOn u {p | p.time ≤ b} ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ p, p.time ≤ b → |u p| ≤ M) ∧
      (∀ p, p.time < b → forwardScalarOperator A.a u p = 0) ∧
      (∀ p, p.time ≤ b → 0 ≤ u p) ∧
      (∀ p, p.time = b → u p = F (p.velocity, p.position)) ∧
      (∀ p (hp : p.time ≤ b), u p = ∫ z, F z ∂
        (fullSpaceEvolution hH hLE hlam hLam A).2.master
          (wholeSpaceQuery p.time b hp p.velocity p.position)) := by
  obtain ⟨v, hv, hr⟩ := fullspace_bounded_smooth_solution hH hlam hLam A
    (fullSpaceEvolution hH hLE hlam hLam A)
    (fullSpaceEvolution_spec hH hLE hlam hLam A) b F hF
  have hwhole (t : ℝ) : movingDomain autonomousWholeDomain (fun _ => 0) t = univ :=
    movingDomain_wholeSpace 1 t
  let u := v ∘ sectionTwoPoint
  have hm (p : Point) (hp : p.time ≤ b) : sectionTwoPoint p ∈
      evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) b := by
    refine ⟨hp, ?_⟩
    rw [hwhole, closure_univ]
    trivial
  have hc := hv.2.1.comp
    (continuous_sectionTwoPoint 1).continuousOn (fun p hp => hm p hp)
  have hs : IsKineticC112On u {p | p.time < b} := by
    apply nested_raw_isKineticC112On (isOpen_lt continuous_time continuous_const)
    let g : ℝ × (Vec 1 × Vec 1) → ℝ × (Vec 1 × Vec 1) :=
      fun q => (q.1, q.2.2, q.2.1)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by unfold g; fun_prop
    have hmaps : MapsTo g ((KineticPoint.equivProd 1) '' {p : Point | p.time < b})
        (evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) b) := by
      rintro q ⟨p, hp, rfl⟩
      refine ⟨hp, ?_⟩
      rw [hwhole]
      trivial
    exact hv.2.2.1.comp hg.contDiffOn hmaps
  have hrep (p : Point) (hp : p.time ≤ b) : u p = ∫ z, F z ∂
      (fullSpaceEvolution hH hLE hlam hLam A).2.master
        (wholeSpaceQuery p.time b hp p.velocity p.position) :=
    hr (wholeSpaceQuery p.time b hp p.velocity p.position) rfl
  refine ⟨u, hs, hc, ?_, ?_, ?_, ?_, hrep⟩
  · obtain ⟨M, hM, hb⟩ := hv.1
    exact ⟨M, hM, fun p hp => hb _ (hm p hp)⟩
  · intro p hp
    have hmem : sectionTwoPoint p ∈ evolutionPastOpenCylinder
        autonomousWholeDomain (fun _ => 0) b := by
      refine ⟨hp, ?_⟩
      rw [hwhole]
      trivial
    have ho := hv.2.2.2.1 (sectionTwoPoint p) hmem
    have he : v = u ∘ sectionTwoPoint := by rfl
    rw [he, reconstruction_scalar_operator_swap, sectionTwoPoint_involutive p] at ho
    exact ho
  · intro p hp
    rw [hrep p hp]
    exact integral_nonneg hF0
  · intro p hp
    exact hv.2.2.2.2.1 (sectionTwoPoint p) ⟨hp, by
      rw [hwhole, closure_univ]
      trivial⟩
end

/-- The literal finite physical slab is closed. -/
theorem nestedClosedSlab_isClosed (H : Interval) (s T : ℝ) :
    IsClosed (reconstructionClosedSlab H s T) := by
  have hv : Continuous (fun p : Point => p.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  exact (isClosed_le continuous_const continuous_time).inter
    ((isClosed_le continuous_time continuous_const).inter (isClosed_Icc.preimage hv))

/-- Smaller exits lie in the genuine larger closed future slab. -/
theorem nested_exit_ae_larger_slab (H1 H2 : Interval)
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus ≤ e.1.time) :
    ∀ᵐ p ∂stripExit hH hLE hlam hLam A H1 T e,
      p ∈ reconstructionClosedSlab H2 sMinus T := by
  have hcl : Icc H1.lo H1.hi ⊆ Icc H2.lo H2.hi := by
    have h := closure_mono hsub
    change closure (Ioo H1.lo H1.hi) ⊆ closure (Ioo H2.lo H2.hi) at h
    rwa [closure_Ioo H1.ordered.ne, closure_Ioo H2.ordered.ne] at h
  filter_upwards [stripExitOfRealization_ae_closed_future hH hlam hLam A H1 _
    (stripEvolution_spec hH hLE hlam hLam A H1) T e] with p hp
  exact ⟨he.trans hp.1, hp.2.1, hcl hp.2.2⟩

/-- Continuity and a proved uniform bound on the actual supporting slab imply integrability. -/
theorem nestedSlab_integrable (H : Interval) (s T : ℝ) (μ : Measure Point)
    [IsFiniteMeasure μ] (u : Point → ℝ)
    (hs : ∀ᵐ p ∂μ, p ∈ reconstructionClosedSlab H s T)
    (hc : ContinuousOn u (reconstructionClosedSlab H s T))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ reconstructionClosedSlab H s T, |u p| ≤ C) :
    Integrable u μ := by
  obtain ⟨C, -, hC⟩ := hb
  have hμ := Measure.restrict_eq_self_of_ae_mem hs
  have hm := hc.aestronglyMeasurable (nestedClosedSlab_isClosed H s T).measurableSet
    (μ := μ)
  rw [hμ] at hm
  apply Integrable.mono' (integrable_const C) hm
  filter_upwards [hs] with p hp
  rw [Real.norm_eq_abs]
  exact hC p hp

section
open SectionTwo TheoremA Evolution
/-- The genuine larger-strip compact-source potential satisfies the smaller-strip identity.
The strict lower-time condition is the source's open-strip hypothesis. -/
theorem nestedSourcePotential_small_identity (H1 H2 : Interval)
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier}) :
    (∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H2 T
      (nestedPoleInclusion H1 H2 hsub T e)) =
      (∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H1 T e) +
      ∫ p, nestedSourcePotential H2 (stripEvolution hH hLE hlam hLam A H2) T f p
        ∂stripExit hH hLE hlam hLam A H1 T e := by
  let E := stripEvolution hH hLE hlam hLam A H2
  have hE := stripEvolution_spec hH hLE hlam hLam A H2
  let u := nestedSourcePotential H2 E T f
  obtain ⟨⟨C, -, hC⟩, hu, hop⟩ :=
    nestedSourcePotential_regular_source hH hlam hLam A H2 E hE T f hfn hs
  have hc := (nestedSourcePotential_continuous_zero_exit
    hH hlam hLam A H2 E hE T f hfn hs).1
  have hi : reconstructionStrip H1 sMinus T ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier} :=
    fun _ hp => ⟨hp.2.1, hsub hp.2.2⟩
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  have hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H1 sMinus T,
      |u p| ≤ M ∧ |forwardScalarOperator A.a u p| ≤ M := by
    refine ⟨max C M, fun p hp => ⟨(hC p).trans (le_max_left _ _), ?_⟩⟩
    rw [hop p (hi hp).1 (hi hp).2, abs_neg]
    exact (hM p).1.trans (le_max_right _ _)
  have ht := WithTop.coe_lt_coe.mp e.2.1
  have hsmall : Parabolic.IsKineticC112On u (reconstructionStrip H1 sMinus T) :=
    ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
      fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
      hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
      hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩
  have hid := strip_identity_C112 hH hLE hlam hLam A H1 sMinus T
    (he.trans ht) e he u hsmall
    (hc.mono (nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T)) hb
  have hg : (fun p => forwardScalarOperator A.a u p) =ᵐ[
      stripGreen hH hLE hlam hLam A H1 T e] fun p => -exitProbePhysical f p := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
      (stripEvolution hH hLE hlam hLam A H1).2 T e] with p hp
    exact hop p hp.1 (hsub hp.2)
  rw [integral_congr_ae hg, integral_neg] at hid
  have hr := nestedSourcePotential_eq_green A H2 E T f
    (nestedPoleInclusion H1 H2 hsub T e)
  change u e.1 = ∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H2 T
    (nestedPoleInclusion H1 H2 hsub T e) at hr
  rw [← hr]
  linarith
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
