module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelEvolution
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open PDE
open scoped ENNReal ProbabilityTheory
open MeasureTheory Set

variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))

section
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- A continuous compactly supported kinetic source as bounded Borel data. -/
def duhamelSourceBorel (g : KineticPoint d → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) : BoundedBorel (KineticPoint d) :=
  ⟨g, hg.measurable, by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
    refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
    simpa only [Real.norm_eq_abs] using (hC p).trans (le_max_left _ _)⟩

/-- A smooth source supported in the past cylinder gives smooth compact terminal slices. -/
theorem isSmoothCompactTerminalDatum_duhamelSlice (g : KineticPoint d → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) (r : ℝ) :
    IsSmoothCompactTerminalDatum Ω γ r (duhamelSlice (duhamelSourceBorel g hg hc) r) := by
  let f : EvolutionAmbientState d → ℝ := fun w => g ⟨r, w.1, w.2⟩
  let P : KineticPoint d → EvolutionAmbientState d := fun p => (p.position, p.velocity)
  have hP : Continuous P := continuous_position.prodMk continuous_velocity
  have hsub : tsupport f ⊆ P '' (tsupport g ∩ KineticPoint.time ⁻¹' {r}) := by
    apply closure_minimal
    · intro w hw
      exact ⟨⟨r, w.1, w.2⟩, ⟨subset_closure hw, rfl⟩, rfl⟩
    · exact ((hc.inter_right (isClosed_eq continuous_time continuous_const)).image hP).isClosed
  refine ⟨hs.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
  · exact ((hc.inter_right (isClosed_eq continuous_time continuous_const)).image hP
      ).of_isClosed_subset (isClosed_tsupport f) hsub
  · intro w hw
    obtain ⟨p, ⟨hp, hpr⟩, rfl⟩ := hsub hw
    refine ⟨?_, mem_univ _⟩
    have hm := (hU hp).2
    change p.time = r at hpr
    simpa only [hpr] using hm

/-- The supplied terminal evolution identifies every source slice with a classical solution. -/
theorem exists_duhamelSlice_solution (hΩ : MeasurableSet Ω)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (g : KineticPoint d → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) (r : ℝ) :
    ∃ V : KineticPoint d → ℝ,
      IsClassicalTerminalSolution Ω γ B b r
        (duhamelSlice (duhamelSourceBorel g hg hc) r) V ∧
      ∀ (s : ℝ) (hsr : s ≤ r) (p : EvolutionState Ω γ s),
        V ⟨s, p.1.1, p.1.2⟩ =
          duhamelSourceIntegral K g (evolutionQueryOfState Ω γ s r hsr p) := by
  obtain ⟨V, hV, hVS, -⟩ := hreal.1 r _
    (isSmoothCompactTerminalDatum_duhamelSlice g hg hc hs T hU r)
  refine ⟨V, hV, fun s hsr p => ?_⟩
  rw [hVS s hsr p]
  exact (duhamelSourceIntegral_eq_evolution hΩ B b S K hreal
    (duhamelSourceBorel g hg hc) s r hsr p).symm

/-- On the closed source cylinder the zero-extended integrand is the classical slice solution. -/
theorem duhamelIntegrand_eq_slice_solution (hΩa : IsAdmissibleEvolutionDomain Ω)
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ) (r : ℝ)
    (V : KineticPoint d → ℝ)
    (hlat : ∀ p ∈ evolutionLateralFrontier Ω γ r, V p = 0)
    (hV : ∀ (s : ℝ) (hsr : s ≤ r) (p : EvolutionState Ω γ s),
      V ⟨s, p.1.1, p.1.2⟩ =
        duhamelSourceIntegral K g (evolutionQueryOfState Ω γ s r hsr p))
    (p : KineticPoint d) (hp : p ∈ evolutionPastClosedCylinder Ω γ r) :
    duhamelIntegrand K g p r = V p := by
  classical
  by_cases hm : p.position ∈ movingDomain Ω γ p.time
  · rw [duhamelIntegrand, dite_eq_left ⟨hp.1, hm⟩]
    exact (hV p.time hp.1 ⟨(p.position, p.velocity), hm, mem_univ _⟩).symm
  · rw [duhamelIntegrand, dite_eq_right (fun h => hm h.2)]
    have hf : p.position ∈ frontier (movingDomain Ω γ p.time) := by
      rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩa p.time).frontier_eq]
      exact ⟨hp.2, hm⟩
    exact (hlat p ⟨hp.1, hf⟩).symm

/-- Source slices are continuous on their closed past cylinders. -/
theorem continuousOn_duhamelIntegrand (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (g : KineticPoint d → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) (r : ℝ) :
    ContinuousOn (fun p => duhamelIntegrand K g p r)
      (evolutionPastClosedCylinder Ω γ r) := by
  obtain ⟨V, hV, hVe⟩ := exists_duhamelSlice_solution hΩ B b S K hreal g hg hc hs T hU r
  exact hV.2.1.congr (fun p hp =>
    duhamelIntegrand_eq_slice_solution hΩa K g r V hV.2.2.2.2.2 hVe p hp)
end

section
open Filter
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Dominated convergence gives continuity of the kinetic potential up to the past boundary. -/
theorem continuousWithinAt_duhamelPotential (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
    (p₀ : KineticPoint d) (hp₀ : p₀ ∈ evolutionPastClosedCylinder Ω γ T) :
    ContinuousWithinAt (duhamelPotential K T g)
      (evolutionPastClosedCylinder Ω γ T) p₀ := by
  obtain ⟨a, btime, -, hab⟩ := exists_time_window_of_hasCompactSupport g hgc
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hgb : ∀ p, g p ≤ C := fun p => (le_abs_self _).trans (by simpa using hC p)
  have hC0 : 0 ≤ C := (hgn ⟨0, 0, 0⟩).trans (hgb _)
  have hgm := hg.measurable
  have hmeas := measurable_duhamelIntegrand K hΩ hγ g hgm
  let F : KineticPoint d → ℝ → ℝ := fun p r =>
    (Ioc p.time T).indicator (duhamelIntegrand K g p) r
  have hW : duhamelPotential K T g = fun p => ∫ r, F p r :=
    funext fun p => (integral_indicator measurableSet_Ioc).symm
  have hFm : ∀ p, Measurable (F p) := fun p =>
    (hmeas.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioc
  have hF0 : ∀ p r, r ∉ Icc a btime → F p r = 0 := by
    intro p r hr
    by_cases h : r ∈ Ioc p.time T
    · exact (indicator_of_mem h _).trans
        (duhamelIntegrand_eq_zero_of_time_not_mem K g a btime hab p r hr)
    · exact indicator_of_notMem h _
  have hbd : ∀ p r, ‖F p r‖ ≤ (Icc a btime).indicator (fun _ => C) r := by
    intro p r
    by_cases hr : r ∈ Icc a btime
    · rw [indicator_of_mem hr, Real.norm_eq_abs]
      by_cases h : r ∈ Ioc p.time T
      · change |(Ioc p.time T).indicator (duhamelIntegrand K g p) r| ≤ C
        rw [indicator_of_mem h,
          abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
        exact duhamelIntegrand_le K g hgn C hC0 hgb p r
      · change |(Ioc p.time T).indicator (duhamelIntegrand K g p) r| ≤ C
        rw [indicator_of_notMem h, abs_zero]
        exact hC0
    · rw [indicator_of_notMem hr, hF0 p r hr, norm_zero]
  have hint : Integrable ((Icc a btime).indicator (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({p₀.time} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
  have hcont : ∀ᵐ r ∂(volume : Measure ℝ),
      ContinuousWithinAt (fun p => F p r) (evolutionPastClosedCylinder Ω γ T) p₀ := by
    filter_upwards [hne] with r hr
    rcases lt_trichotomy r p₀.time with h | h | h
    · have hopen : {p : KineticPoint d | r < p.time} ∈ 𝓝 p₀ :=
        (isOpen_lt continuous_const continuous_time).mem_nhds h
      have hev : (fun p => F p r) =ᶠ[𝓝[evolutionPastClosedCylinder Ω γ T] p₀] fun _ => (0 : ℝ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hopen] with p hp
        exact indicator_of_notMem (fun hh => absurd hh.1 (not_lt.2 hp.le)) _
      have h0 : F p₀ r = 0 := indicator_of_notMem (fun hh => absurd hh.1 (not_lt.2 h.le)) _
      exact continuousWithinAt_const.congr_of_eventuallyEq hev h0
    · exact absurd h (by simpa using hr)
    · by_cases hrT : r ≤ T
      · have hc1 := continuousOn_duhamelIntegrand hΩa hΩ B b S K hreal
          g hg hgc hgs T hgU r
        have hp₀r : p₀ ∈ evolutionPastClosedCylinder Ω γ r := ⟨h.le, hp₀.2⟩
        have hnh : evolutionPastClosedCylinder Ω γ r ∈ 𝓝[evolutionPastClosedCylinder Ω γ T] p₀ :=
          mem_nhdsWithin.2 ⟨{p | p.time < r}, isOpen_lt continuous_time continuous_const, h,
            fun p hp => ⟨hp.1.le, hp.2.2⟩⟩
        have hc2 := (hc1 p₀ hp₀r).mono_of_mem_nhdsWithin hnh
        have hev : (fun p => F p r) =ᶠ[𝓝[evolutionPastClosedCylinder Ω γ T] p₀]
            fun p => duhamelIntegrand K g p r := by
          have hopen : {p : KineticPoint d | p.time < r} ∈ 𝓝 p₀ :=
            (isOpen_lt continuous_time continuous_const).mem_nhds h
          filter_upwards [mem_nhdsWithin_of_mem_nhds hopen] with p hp
          exact indicator_of_mem (show r ∈ Ioc p.time T from ⟨hp, hrT⟩) _
        exact hc2.congr_of_eventuallyEq hev
          (indicator_of_mem (show r ∈ Ioc p₀.time T from ⟨h, hrT⟩) _)
      · have hz : ∀ p, F p r = 0 := fun p =>
          indicator_of_notMem (fun hh => hrT hh.2) _
        simp only [hz]
        exact continuousWithinAt_const
  rw [hW]
  exact continuousWithinAt_of_dominated
    (Eventually.of_forall fun p => (hFm p).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall fun r => hbd p r) hint hcont

/-- The kinetic Duhamel potential is continuous on the entire closed past cylinder. -/
theorem continuousOn_duhamelPotential (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) :
    ContinuousOn (duhamelPotential K T g) (evolutionPastClosedCylinder Ω γ T) :=
  fun p hp => continuousWithinAt_duhamelPotential hΩa hΩ hγ B b S K hreal
    g hgn hg hgc hgs T hgU p hp
end

/-- The Fourier measure of a Borel set depends measurably on the complete query. -/
theorem measurable_fourierProjection_apply {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (ξ : Vec d)
    (E : Set (Vec d)) (hE : MeasurableSet E) :
    Measurable (fun q : EvolutionQuery Ω γ => fourierProjection K q ξ E) := by
  have hm : Measurable (fun p : EvolutionQuery Ω γ × EvolutionAmbientState d =>
      fourierPhase ξ p.1.1.2.2.2 p.2) := by
    unfold fourierPhase vecDot
    fun_prop
  have hi := (hm.indicator (measurable_snd (hE.prod MeasurableSet.univ))).stronglyMeasurable
  have h := hi.integral_kernel_prod_right' (κ := K.master)
  convert h.measurable using 1
  funext q
  rw [fourierProjection_spec K q ξ E hE, ← integral_indicator (hE.prod MeasurableSet.univ)]
  rfl

/-- Whole-space Fourier kernels use starting position zero, removed later by covariance. -/
def fourierKernel {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) : ComplexMeasure (Vec d) :=
  fourierProjection K (wholeSpaceQuery σ τ hστ v 0) ξ

/-- The whole-space Fourier kernel satisfies the displacement integral characterization. -/
theorem fourierKernel_spec
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) :
    IsFourierProjection K (wholeSpaceQuery σ τ hστ v 0) ξ
      (fourierKernel K σ τ hστ ξ v) :=
  fourierProjection_spec K _ ξ

/-- Whole-space Fourier kernels are Borel in their starting velocity. -/
theorem measurable_fourierKernel_apply
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec d)
    (E : Set (Vec d)) (hE : MeasurableSet E) :
    Measurable (fun v => fourierKernel K σ τ hστ ξ v E) := by
  exact (measurable_fourierProjection_apply K ξ E hE).comp
    ((measurable_const.prodMk (measurable_const.prodMk
      (measurable_id.prodMk measurable_const))).subtype_mk)

/-- Total variation is dominated by the positive velocity marginal as a measure. -/
theorem fourierKernel_variation_le
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) :
    (fourierKernel K σ τ hστ ξ v).variation ≤
      K.firstMarginal (wholeSpaceQuery σ τ hστ v 0) :=
  fourierProjection_variation_le K _ ξ _ (fourierKernel_spec K σ τ hστ ξ v)

/-- Sub-Markov contraction bounds the Fourier kernel's total variation by one. -/
theorem fourierKernel_totalVariation_le_one
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) :
    totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤ 1 :=
  fourierProjection_totalVariation_le_one K _ ξ _ (fourierKernel_spec K σ τ hστ ξ v)

section
variable {d : ℕ}

/-- Ambient position translation is Borel. -/
theorem measurable_evolutionAmbientStateShift (h : Vec d) :
    Measurable (evolutionAmbientStateShift h) := by
  exact measurable_fst.prodMk (measurable_snd.add_const h)

/-- Translation on the terminal state subtype is Borel. -/
theorem measurable_evolutionStateShift (Ω : Set (Vec d))
    (γ : ℝ → Vec d) (σ : ℝ) (h : Vec d) :
    Measurable (evolutionStateShift Ω γ σ h) :=
  ((measurable_evolutionAmbientStateShift h).comp measurable_subtype_coe).subtype_mk

/-- Fiber covariance pushes forward to the ambient master measures. -/
theorem master_translation {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (K : MovingFiberKernel Ω γ)
    (hcov : IsTranslationCovariantEvolution Ω γ hΩ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (h : Vec d) :
    Measure.map (evolutionAmbientStateShift h)
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) =
      K.master (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) := by
  rw [← K.map_fiberKernel_eq_master hΩ σ τ hστ p,
    Measure.map_map (measurable_evolutionAmbientStateShift h) measurable_subtype_coe]
  have hc := congrArg
    (Measure.map (Subtype.val : EvolutionState Ω γ τ → EvolutionAmbientState d))
    (hcov σ τ hστ h p)
  rw [Measure.map_map measurable_subtype_coe
    (measurable_evolutionStateShift Ω γ τ h), K.map_fiberKernel_eq_master] at hc
  exact hc

/-- Translating both positions leaves the displacement Fourier phase unchanged. -/
theorem fourierPhase_shift (ξ z h : Vec d) (w : EvolutionAmbientState d) :
    fourierPhase ξ (z + h) (evolutionAmbientStateShift h w) = fourierPhase ξ z w := by
  simp only [fourierPhase, evolutionAmbientStateShift, add_sub_add_right_eq_sub]

/-- The Fourier projection is independent of simultaneous starting-position translation. -/
theorem fourierProjection_translation {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (K : MovingFiberKernel Ω γ)
    (hcov : IsTranslationCovariantEvolution Ω γ hΩ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (h ξ : Vec d) :
    fourierProjection K
      (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) ξ =
    fourierProjection K (evolutionQueryOfState Ω γ σ τ hστ p) ξ := by
  apply VectorMeasure.ext
  intro E hE
  rw [fourierProjection_spec K _ ξ E hE, fourierProjection_spec K _ ξ E hE,
    ← master_translation hΩ K hcov σ τ hστ p h]
  rw [← integral_indicator (hE.prod MeasurableSet.univ),
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  rw [integral_map (measurable_evolutionAmbientStateShift h).aemeasurable
    (((continuous_fourierPhase ξ _).measurable.indicator
      (hE.prod MeasurableSet.univ)).aestronglyMeasurable)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change (E ×ˢ univ).indicator (fourierPhase ξ (p.1.2 + h))
    (evolutionAmbientStateShift h w) = (E ×ˢ univ).indicator (fourierPhase ξ p.1.2) w
  by_cases hw : w.1 ∈ E
  · rw [indicator_of_mem (by exact ⟨hw, mem_univ _⟩),
      indicator_of_mem (by exact ⟨hw, mem_univ _⟩), fourierPhase_shift]
  · rw [indicator_of_notMem (by exact fun hw' => hw hw'.1),
      indicator_of_notMem (by exact fun hw' => hw hw'.1)]

end

/-- Starting position does not affect the whole-space Fourier kernel. -/
theorem fourierKernel_eq_startingPosition
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v z : Vec d) :
    fourierProjection K (wholeSpaceQuery σ τ hστ v z) ξ =
      fourierKernel K σ τ hστ ξ v := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ τ hστ v 0).property.2⟩
  have hq : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ
      (evolutionStateShift (wholeSpace d) (fun _ => 0) σ z p) =
      wholeSpaceQuery σ τ hστ v z := by
    apply Subtype.ext
    simp only [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
      wholeSpaceQuery, p, zero_add]
  have hp : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ p =
      wholeSpaceQuery σ τ hστ v 0 := rfl
  have ht := fourierProjection_translation MeasurableSet.univ K hcov σ τ hστ p z ξ
  exact (congrArg (fun q => fourierProjection K q ξ) hq).symm.trans
    (ht.trans (congrArg (fun q => fourierProjection K q ξ) hp))

/-- A derived fiber kernel is finite uniformly, by its sub-Markov mass bound. -/
instance fiberKernel_isFiniteKernel {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) : ProbabilityTheory.IsFiniteKernel (K.fiberKernel hΩ σ τ hστ) :=
  ⟨1, ENNReal.one_lt_top, K.fiberKernel_mass_le_one hΩ σ τ hστ⟩

section
variable {d : ℕ}

/-- Integrals against the ambient master measure equal integrals against the derived fiber. -/
theorem master_integral_eq_fiber {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (f : EvolutionAmbientState d → ℂ) (hf : Measurable f) :
    (∫ w, f w ∂K.master (evolutionQueryOfState Ω γ σ τ hστ p)) =
      ∫ w, f w.1 ∂K.fiberKernel hΩ σ τ hστ p := by
  rw [← K.map_fiberKernel_eq_master hΩ σ τ hστ p]
  exact integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable

/-- Fourier phases factor at the intermediate position, with the source sign convention. -/
theorem fourierPhase_factor (ξ z : Vec d)
    (w w' : EvolutionAmbientState d) :
    fourierPhase ξ z w' = fourierPhase ξ z w * fourierPhase ξ w.2 w' := by
  have hd : vecDot ξ (w'.2 - z) =
      vecDot ξ (w.2 - z) + vecDot ξ (w'.2 - w.2) := by
    unfold vecDot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  unfold fourierPhase
  rw [hd, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Chapman--Kolmogorov gives iterated integration of every bounded Borel complex datum. -/
theorem master_integral_composition {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hcomp : K.HasComposition hΩ) (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ)
    (p : EvolutionState Ω γ σ) (f : EvolutionAmbientState d → ℂ)
    (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C) :
    (∫ w, f w ∂K.master (evolutionQueryOfState Ω γ σ τ (hσr.trans hrτ) p)) =
      ∫ w, (∫ w', f w' ∂K.master (evolutionQueryOfState Ω γ r τ hrτ w))
        ∂K.fiberKernel hΩ σ r hσr p := by
  rw [master_integral_eq_fiber K hΩ σ τ (hσr.trans hrτ) p f hf,
    hcomp σ r τ hσr hrτ]
  have hi : Integrable (fun w : EvolutionState Ω γ τ => f w.1)
      ((K.fiberKernel hΩ r τ hrτ ∘ₖ K.fiberKernel hΩ σ r hσr) p) := by
    obtain ⟨C, hC⟩ := hbound
    exact Integrable.mono' (integrable_const C)
      (hf.comp measurable_subtype_coe).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun w => hC w.1))
  rw [ProbabilityTheory.Kernel.integral_comp hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w =>
    (master_integral_eq_fiber K hΩ r τ hrτ w f hf).symm

end

/-- Every Fourier kernel value has norm at most one, uniformly in the Borel set. -/
theorem fourierKernel_apply_norm_le_one
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) (E : Set (Vec d)) :
    ‖fourierKernel K σ τ hστ ξ v E‖ ≤ 1 := by
  have he :=
    (measure_mono (subset_univ E)).trans
      (fourierKernel_totalVariation_le_one K σ τ hστ ξ v)
  have hn := VectorMeasure.norm_measure_le_variation
    (μ := fourierKernel K σ τ hστ ξ v) (ne_of_lt (he.trans_lt ENNReal.one_lt_top))
  exact hn.trans (by simpa only [Measure.real, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top he)

section
variable (hcomp : K.HasComposition MeasurableSet.univ) (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
include hcomp hcov

/-- The Fourier kernel obeys temporal composition with complex multiplication pairing. -/
theorem fourierKernel_composition
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ v : Vec d)
    (E : Set (Vec d)) (hE : MeasurableSet E) :
    fourierKernel K σ τ (hσr.trans hrτ) ξ v E =
      ∫ᵛ v', fourierKernel K r τ hrτ ξ v' E
        ∂[ContinuousLinearMap.mul ℝ ℂ; fourierKernel K σ r hσr ξ v] := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ r hσr v 0).property.2⟩
  let f := fun v' => fourierKernel K r τ hrτ ξ v' E
  let g := (E ×ˢ univ).indicator (fourierPhase ξ (0 : Vec d))
  have hf := measurable_fourierKernel_apply K r τ hrτ ξ E hE
  have hg := (continuous_fourierPhase ξ 0).measurable.indicator
    (hE.prod MeasurableSet.univ)
  have hgb : ∃ C : ℝ, ∀ w, ‖g w‖ ≤ C := by
    refine ⟨1, fun w => ?_⟩
    by_cases hw : w ∈ E ×ˢ univ
    · simpa only [g, indicator_of_mem hw] using (norm_fourierPhase ξ 0 w).le
    · simp only [g, indicator_of_notMem hw, norm_zero, zero_le_one]
  have hfb : ∃ C : ℝ, ∀ v', ‖f v'‖ ≤ C :=
    ⟨1, fun v' => fourierKernel_apply_norm_le_one K r τ hrτ ξ v' E⟩
  rw [fourierProjection_integral_complex K _ ξ _
    (fourierKernel_spec K σ r hσr ξ v) f hf hfb]
  change _ = ∫ w, f w.1 * fourierPhase ξ 0 w
    ∂K.master (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ r hσr p)
  rw [fourierKernel_spec K σ τ (hσr.trans hrτ) ξ v E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  change (∫ w, g w ∂K.master
    (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ (hσr.trans hrτ) p)) = _
  rw [master_integral_composition K MeasurableSet.univ hcomp σ r τ hσr hrτ p g hg hgb,
    master_integral_eq_fiber K MeasurableSet.univ σ r hσr p
      (fun w => f w.1 * fourierPhase ξ 0 w)
      ((hf.comp measurable_fst).mul (continuous_fourierPhase ξ 0).measurable)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change (∫ w', g w' ∂K.master (wholeSpaceQuery r τ hrτ w.1.1 w.1.2)) =
    fourierKernel K r τ hrτ ξ w.1.1 E * fourierPhase ξ 0 w.1
  rw [← fourierKernel_eq_startingPosition K hcov r τ hrτ ξ w.1.1 w.1.2,
    fourierProjection_spec K _ ξ E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ), ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w'
  by_cases hw' : w'.1 ∈ E
  · simp only [g, indicator_of_mem (show w' ∈ E ×ˢ univ from ⟨hw', mem_univ _⟩)]
    rw [fourierPhase_factor ξ 0 w.1 w', mul_comm]
    rfl
  · simp only [g, indicator_of_notMem
      (show w' ∉ E ×ˢ univ from fun hw => hw' hw.1), zero_mul]

/-- Temporal Fourier composition contracts total variation by the largest terminal norm. -/
theorem fourierKernel_totalVariation_composition
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ v : Vec d) :
    totalVariationNorm (fourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤
      totalVariationNorm (fourierKernel K σ r hσr ξ v) *
        ⨆ v' : Vec d, totalVariationNorm (fourierKernel K r τ hrτ ξ v') := by
  classical
  let ν := fourierKernel K σ r hσr ξ v
  let ν' := fourierKernel K σ τ (hσr.trans hrτ) ξ v
  let C := ⨆ v' : Vec d, totalVariationNorm (fourierKernel K r τ hrτ ξ v')
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal
      (LinearMap.mkContinuous₂_norm_le (LinearMap.mul ℝ ℂ) zero_le_one
        (fun x y => by simpa only [LinearMap.mul_apply', one_mul] using norm_mul_le x y))).trans_eq
      ENNReal.ofReal_one
  by_contra hn
  have hlt := lt_of_not_ge hn
  obtain ⟨P, _, hPd, hPm, hPgt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation ν' MeasurableSet.univ hlt
  have hsum : ∑ E ∈ P, ‖ν' E‖ₑ ≤ totalVariationNorm ν * C := by
    calc
      _ ≤ ∑ E ∈ P, ∫⁻ v', ‖fourierKernel K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        apply Finset.sum_le_sum
        intro E hEP
        rw [fourierKernel_composition K hcomp hcov σ r τ hσr hrτ ξ v E (hPm E hEP)]
        exact (VectorMeasure.enorm_integral_le_lintegral_enorm).trans
          (by
            simpa only [one_mul] using
              (mul_le_mul' hB (le_refl
                (∫⁻ v', ‖fourierKernel K r τ hrτ ξ v' E‖ₑ ∂ν.variation))))
      _ = ∫⁻ v', ∑ E ∈ P, ‖fourierKernel K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        rw [lintegral_finsetSum P (fun E hEP =>
          (measurable_fourierKernel_apply K r τ hrτ ξ E (hPm E hEP)).enorm)]
      _ ≤ ∫⁻ v', C ∂ν.variation := by
        apply lintegral_mono
        intro v'
        exact (VectorMeasure.le_variation (fourierKernel K r τ hrτ ξ v')
          MeasurableSet.univ (fun E _ => subset_univ E) hPd).trans
          (le_iSup (fun x => totalVariationNorm (fourierKernel K r τ hrτ ξ x)) v')
      _ = totalVariationNorm ν * C := by
        rw [lintegral_const, mul_comm]
  exact (not_lt_of_ge hsum) hPgt

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
