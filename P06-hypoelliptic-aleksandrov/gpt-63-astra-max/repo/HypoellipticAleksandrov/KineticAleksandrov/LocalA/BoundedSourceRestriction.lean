module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Signed bounded-source Duhamel estimates

Contraction and integrability use the master kernel without source smoothness.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open scoped ENNReal
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (K : MovingFiberKernel Ω γ)

section
variable (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M)
include hM hgb

/-- Sub-Markov contraction bounds a signed source integral in absolute value. -/
theorem abs_duhamelSourceIntegral_le (q : EvolutionQuery Ω γ) :
    |duhamelSourceIntegral K g q| ≤ M := by
  have hn : ‖duhamelSourceIntegral K g q‖ ≤ M * (K.master q).real univ := by
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun w => hgb _
  exact hn.trans ((mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one q)) hM).trans_eq (mul_one M))

/-- Signed contraction also holds for the existing zero extension off the starting fiber. -/
theorem abs_duhamelIntegrand_le p r :
    |duhamelIntegrand K g p r| ≤ M := by
  unfold duhamelIntegrand
  split
  · exact abs_duhamelSourceIntegral_le K g M hM hgb _
  · exact (abs_zero).le.trans hM

end

/-- A bounded Borel source has an integrable source-time integrand on finite intervals. -/
theorem integrableOn_duhamelIntegrand_bounded
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ) g
    (hg : Measurable g) M (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M)
    p T :
    IntegrableOn (duhamelIntegrand K g p) (Ioc p.time T) := by
  refine ⟨((measurable_duhamelIntegrand K hΩ hγ g hg).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  exact Filter.Eventually.of_forall (abs_duhamelIntegrand_le K g M hM hgb p)

section
variable (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M)
include hM hgb

/-- The finite-horizon Duhamel estimate holds for signed bounded sources. -/
theorem abs_duhamelPotential_le p T (hp : p.time ≤ T) :
    |duhamelPotential K T g p| ≤ (T - p.time) * M := by
  have hn := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc p.time T)) (f := duhamelIntegrand K g p) (Filter.Eventually.of_forall (abs_duhamelIntegrand_le K g M hM hgb p))
  change |∫ r, duhamelIntegrand K g p r ∂volume.restrict (Ioc p.time T)| ≤ _
  rw [Real.norm_eq_abs] at hn
  simpa [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp), mul_comm] using hn

/-- An absolute time distance dominates the potential on the entire starting space. -/
theorem abs_duhamelPotential_le_abs_time p T :
    |duhamelPotential K T g p| ≤ |T - p.time| * M := by
  by_cases hp : p.time ≤ T
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hp)] using
      abs_duhamelPotential_le K g M hM hgb p T hp
  · rw [duhamelPotential_eq_zero_of_terminal_le K T g p (le_of_not_ge hp), abs_zero]
    bound

end

/-- Below-start source times contribute zero, and the diagonal has zero time measure. -/
theorem duhamelPotential_eq_integral_window
    g p {a T} (ha : a ≤ p.time) :
    duhamelPotential K T g p = ∫ r in Ioo a T, duhamelIntegrand K g p r := by
  rw [duhamelPotential, integral_Ioc_eq_integral_Ioo]
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
    (fun r hr => ⟨ha.trans_lt hr.1, hr.2⟩)
  filter_upwards [volume.ae_ne p.time] with r hne
  intro hr
  exact dite_eq_right (fun h => (not_le_of_gt (lt_of_le_of_ne (le_of_not_gt (hr.2 ⟨·, hr.1.2⟩)) hne)) h.1)

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Literal bounded-source linearity and terminal truncation -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (K : MovingFiberKernel Ω γ)

section
variable (f g : KineticPoint d → ℝ) (hf : Measurable f) (hg : Measurable g) (M N : ℝ)
  (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
include hf hg hfb hgb

/-- The actual source integral is additive for signed bounded Borel data. -/
theorem duhamelSourceIntegral_add_bounded
    (q : EvolutionQuery Ω γ) :
    duhamelSourceIntegral K (fun p => f p + g p) q =
      duhamelSourceIntegral K f q + duhamelSourceIntegral K g q := by
  have hm : Measurable (fun w : EvolutionAmbientState d =>
      (⟨q.1.2.1, w.1, w.2⟩ : KineticPoint d)) :=
    (KineticPoint.measurable_equivProd_symm d).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact integral_add ⟨(hf.comp hm).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun w => hfb _)⟩ ⟨(hg.comp hm).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun w => hgb _)⟩

/-- The zero-extended source integrand retains the same literal additivity. -/
theorem duhamelIntegrand_add_bounded
    p r :
    duhamelIntegrand K (fun p => f p + g p) p r =
      duhamelIntegrand K f p r + duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_add_bounded K f g hf hg M N hfb hgb _
  · simp

end

/-- Finite-horizon potentials are additive for the actual signed bounded sources. -/
theorem duhamelPotential_add_bounded
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    f g (hf : Measurable f) (hg : Measurable g)
    M N (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
    T p :
    duhamelPotential K T (fun p => f p + g p) p =
      duhamelPotential K T f p + duhamelPotential K T g p := by
  unfold duhamelPotential
  simp_rw [duhamelIntegrand_add_bounded K f g hf hg M N hfb hgb]
  exact integral_add (integrableOn_duhamelIntegrand_bounded K hΩ hγ f hf M hM hfb p T)
    (integrableOn_duhamelIntegrand_bounded K hΩ hγ g hg N hN hgb p T)

/-- Negation is retained exactly by the master-kernel source integrand. -/
theorem duhamelIntegrand_neg
    g p r :
    duhamelIntegrand K (fun p => -g p) p r = -duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact integral_neg _
  · exact neg_zero.symm

/-- Negation is retained exactly by the literal finite-horizon potential. -/
theorem duhamelPotential_neg
    g T p :
    duhamelPotential K T (fun p => -g p) p = -duhamelPotential K T g p := by
  unfold duhamelPotential
  simp_rw [duhamelIntegrand_neg]
  exact integral_neg _

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Source measures for bounded-source weak testing

A finite measure of starting points and a finite source-time window are transported
through the valid-query master kernel. This is a literal composition-product measure;
no distributional identity is postulated in its definition.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- Starting-point/source-time pairs on which the existing master query is valid. -/
def boundedSourcePairSet (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) :
    Set (KineticPoint d × ℝ) :=
  {q | q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time}

/-- The valid-pair carrier excludes invalid kernel queries. -/
abbrev BoundedSourcePair (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) :=
  {q : KineticPoint d × ℝ // q ∈ boundedSourcePairSet Ω γ}

/-- The valid pair set is Borel. -/
theorem measurableSet_boundedSourcePairSet (hΩ : MeasurableSet Ω) (hγ : Continuous γ) :
    MeasurableSet (boundedSourcePairSet Ω γ) := by
  have ht : MeasurableSet {q : KineticPoint d × ℝ | q.1.time ≤ q.2} :=
    measurableSet_le (continuous_time.measurable.comp measurable_fst) measurable_snd
  have hp : MeasurableSet {q : KineticPoint d × ℝ | q.1.position - γ q.1.time ∈ Ω} :=
    hΩ.preimage ((continuous_position.measurable.comp measurable_fst).sub
      (hγ.measurable.comp (continuous_time.measurable.comp measurable_fst)))
  convert ht.inter hp using 1
  ext q
  simp [boundedSourcePairSet, mem_ofPred_eq, mem_inter_iff, movingDomain,
    PDE.mem_translateSet_iff_sub_mem]

/-- Turn a valid starting-point/source-time pair into the existing query carrier. -/
def boundedSourcePairQuery (q : BoundedSourcePair Ω γ) : EvolutionQuery Ω γ :=
  ⟨(q.1.1.time, (q.1.2, (q.1.1.position, q.1.1.velocity))), q.2.1, q.2.2, mem_univ _⟩

/-- The query conversion is jointly measurable in starting point and source time. -/
theorem measurable_boundedSourcePairQuery : Measurable (@boundedSourcePairQuery d Ω γ) := by
  apply Measurable.subtype_mk
  exact (continuous_time.measurable.comp measurable_subtype_coe.fst).prodMk
    (measurable_subtype_coe.snd.prodMk
      ((continuous_position.measurable.comp measurable_subtype_coe.fst).prodMk
        (continuous_velocity.measurable.comp measurable_subtype_coe.fst)))

/-- The master kernel pulled back to valid starting-point/source-time pairs. -/
def boundedSourcePairKernel (K : MovingFiberKernel Ω γ) :
    ProbabilityTheory.Kernel (BoundedSourcePair Ω γ) (EvolutionAmbientState d) :=
  K.master.comap boundedSourcePairQuery measurable_boundedSourcePairQuery

/-- The joint source output is packed in (time, diffused, transported) coordinate order. -/
def boundedSourceOutput (q : BoundedSourcePair Ω γ × EvolutionAmbientState d) :
    ℝ × EvolutionAmbientState d := (q.1.1.2, q.2)

/-- Packing source output is measurable. -/
theorem measurable_boundedSourceOutput : Measurable (@boundedSourceOutput d Ω γ) :=
  (measurable_subtype_coe.snd.comp measurable_fst).prodMk measurable_snd

/-- Positive starting mass transported through the Duhamel source-time kernel. -/
def boundedSourceActionMeasure (K : MovingFiberKernel Ω γ)
    (ν : Measure (KineticPoint d)) (a T : ℝ) : Measure (ℝ × EvolutionAmbientState d) :=
  (((ν.prod (volume.restrict (Ioo a T))).comap
    ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)).compProd
      (boundedSourcePairKernel K)).map boundedSourceOutput

/-- A finite starting measure and finite time window produce a finite source measure. -/
instance boundedSourceActionMeasure_isFinite (K : MovingFiberKernel Ω γ)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (a T : ℝ) :
    IsFiniteMeasure (boundedSourceActionMeasure K ν a T) := by
  have : ProbabilityTheory.IsFiniteKernel (boundedSourcePairKernel K) := by
    unfold boundedSourcePairKernel
    infer_instance
  unfold boundedSourceActionMeasure
  infer_instance

/-- A bounded real Borel function is integrable against a finite measure. -/
theorem integrable_bounded_real {E} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] f (hf : Measurable f)
    (M : ℝ) (hb : ∀ x, |f x| ≤ M) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  exact Filter.Eventually.of_forall hb

/-- The source-action measure reproduces the jointly measurable Duhamel integral. -/
theorem integral_boundedSourceActionMeasure (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    ν [IsFiniteMeasure ν] a T
    g (hg : Measurable g)
    M (hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M) :
    (∫ q, g ⟨q.1, q.2.1, q.2.2⟩ ∂boundedSourceActionMeasure K ν a T) =
      ∫ p, (∫ r in Ioo a T, duhamelIntegrand K g p r) ∂ν := by
  let ρ := ν.prod (volume.restrict (Ioo a T))
  let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
  let κ := boundedSourcePairKernel K
  have : ProbabilityTheory.IsFiniteKernel κ := by
    dsimp [κ, boundedSourcePairKernel]
    infer_instance
  let f : ℝ × EvolutionAmbientState d → ℝ := fun q => g ⟨q.1, q.2.1, q.2.2⟩
  have hf : Measurable f :=
    hg.comp ((KineticPoint.measurable_equivProd_symm d).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
  have hD := measurableSet_boundedSourcePairSet hΩ hγ
  have hcoe : (fun q =>
      ∫ w, f (boundedSourceOutput (q,w)) ∂κ q) =
      fun q => duhamelIntegrand K g q.1.1 q.1.2 := by
    funext q
    unfold duhamelIntegrand
    have hq : q.1.1.time ≤ q.1.2 ∧
        q.1.1.position ∈ movingDomain Ω γ q.1.1.time := q.2
    rw [dite_eq_left hq]
    rfl
  have hind : (boundedSourcePairSet Ω γ).indicator
      (fun q => duhamelIntegrand K g q.1 q.2) =
      fun q => duhamelIntegrand K g q.1 q.2 := by
    funext q
    by_cases hq : q ∈ boundedSourcePairSet Ω γ
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq]
      unfold duhamelIntegrand
      change ¬(q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time) at hq
      rw [dite_eq_right hq]
  change (∫ q, f q ∂(η.compProd κ).map boundedSourceOutput) = _
  rw [integral_map measurable_boundedSourceOutput.aemeasurable hf.aestronglyMeasurable]
  change (∫ q, (f ∘ boundedSourceOutput) q ∂η.compProd κ) = _
  rw [Measure.integral_compProd
    (integrable_bounded_real _ _ (hf.comp measurable_boundedSourceOutput) M (fun q => hb _))]
  simp [Function.comp_apply]
  rw [hcoe]
  rw [(integral_subtype_comap (μ := ρ) hD
    (fun q => duhamelIntegrand K g q.1 q.2)), ← integral_indicator hD, hind]
  exact integral_prod _ (integrable_bounded_real _ _ (measurable_duhamelIntegrand K hΩ hγ g hg) M
    (fun q => abs_duhamelIntegrand_le K g M hM hb q.1 q.2))

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Support of the weak source-action measure -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The past moving cylinder in product coordinates used by the source-action measure. -/
def boundedSourcePast (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d) (T : ℝ) :
    Set (ℝ × EvolutionAmbientState d) :=
  {q | q.1 < T ∧ q.2.1 ∈ movingDomain Ω γ q.1}

/-- The source past set is Borel. -/
theorem measurableSet_boundedSourcePast (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    T : MeasurableSet (boundedSourcePast Ω γ T) := by
  have ht : MeasurableSet {q : ℝ × EvolutionAmbientState d | q.1 < T} :=
    measurableSet_lt measurable_fst measurable_const
  have hp : MeasurableSet {q : ℝ × EvolutionAmbientState d | q.2.1 - γ q.1 ∈ Ω} :=
    hΩ.preimage (measurable_snd.fst.sub (hγ.measurable.comp measurable_fst))
  convert ht.inter hp using 1
  ext q
  simp [boundedSourcePast, mem_ofPred_eq, mem_inter_iff, movingDomain,
    PDE.mem_translateSet_iff_sub_mem]

/-- An open moving domain gives an open past cylinder in product coordinates. -/
theorem isOpen_boundedSourcePast (hΩ : IsOpen Ω) (hγ : Continuous γ) T :
    IsOpen (boundedSourcePast Ω γ T) := by
  have ht : IsOpen {q : ℝ × EvolutionAmbientState d | q.1 < T} :=
    isOpen_lt continuous_fst continuous_const
  have hp : IsOpen {q : ℝ × EvolutionAmbientState d | q.2.1 - γ q.1 ∈ Ω} :=
    hΩ.preimage (continuous_snd.fst.sub (hγ.comp continuous_fst))
  convert ht.inter hp using 1
  ext q
  simp [boundedSourcePast, mem_ofPred_eq, mem_inter_iff, movingDomain,
    PDE.mem_translateSet_iff_sub_mem]

/-- The source-action measure retains the terminal support of the master kernel. -/
theorem boundedSourceActionMeasure_compl_past (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    ν [IsFiniteMeasure ν] a T :
    boundedSourceActionMeasure K ν a T (boundedSourcePast Ω γ T)ᶜ = 0 := by
  let ρ := ν.prod (volume.restrict (Ioo a T))
  let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
  let κ := boundedSourcePairKernel K
  have : ProbabilityTheory.IsFiniteKernel κ := by
    dsimp [κ, boundedSourcePairKernel]
    infer_instance
  have hU := measurableSet_boundedSourcePast hΩ hγ T
  have houtput : ∀ᵐ q ∂η.compProd κ,
      boundedSourceOutput q ∈ boundedSourcePast Ω γ T := by
    apply (Measure.ae_compProd_iff (hU.preimage measurable_boundedSourceOutput)).2
    filter_upwards [by
      refine ae_of_ae_map (p := fun q => q.2 ∈ Ioo a T)
        measurable_subtype_coe.aemeasurable ?_
      rw [map_comap_subtype_coe (measurableSet_boundedSourcePairSet hΩ hγ)]
      exact ae_restrict_of_ae ((Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
        (Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo))] with q hq
    filter_upwards [by
      change ∀ᵐ w ∂K.master (boundedSourcePairQuery q),
        w ∈ evolutionStateSet Ω γ q.1.2
      rw [← K.terminal_support]
      exact ae_restrict_mem (measurableSet_evolutionStateSet hΩ _)] with w hw
    exact ⟨hq.2, hw.1⟩
  change (Measure.map boundedSourceOutput (η.compProd κ)) _ = 0
  rw [measure_eq_zero_iff_ae_notMem]
  simpa only [Set.mem_compl_iff, not_not] using
    (ae_map_iff (p := fun q => q ∈ boundedSourcePast Ω γ T)
      measurable_boundedSourceOutput.aemeasurable hU).2 houtput

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Positive compact-test weights for bounded-source weak testing -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open scoped ENNReal
variable {d : ℕ}

/-- The positive part of a compact test defines a positive source measure. -/
def sourcePositiveMeasure (Λ : ℝ × EvolutionAmbientState d → ℝ) :
    Measure (ℝ × EvolutionAmbientState d) :=
  volume.withDensity (fun q => ENNReal.ofReal (max (Λ q) 0))

/-- Integrable positive parts give finite test weights. -/
theorem sourcePositiveMeasure_isFinite (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) :
    IsFiniteMeasure (sourcePositiveMeasure Λ) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal ((hΛ.max continuous_const).integrable_of_hasCompactSupport
    (hc.comp_left (g := fun r => max r 0) (max_self 0)))
    (Filter.Eventually.of_forall fun q => le_max_right (Λ q) 0)]
  exact ENNReal.ofReal_ne_top

/-- The same test weight on physical starting points uses the coordinate equivalence. -/
def sourcePositiveStartMeasure (Λ : ℝ × EvolutionAmbientState d → ℝ) :
    Measure (KineticPoint d) :=
  (sourcePositiveMeasure Λ).map (KineticPoint.equivProd d).symm

/-- Positive compact test weights are finite also in the starting-point carrier. -/
theorem sourcePositiveStartMeasure_isFinite (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) :
    IsFiniteMeasure (sourcePositiveStartMeasure Λ) := by
  have := sourcePositiveMeasure_isFinite Λ hΛ hc
  unfold sourcePositiveStartMeasure
  infer_instance

/-- Integrals against positive test weights are the ordinary weighted integrals. -/
theorem integral_sourcePositiveMeasure Λ
    (hΛ : Measurable Λ) (f : ℝ × EvolutionAmbientState d → ℝ) :
    (∫ q, f q ∂sourcePositiveMeasure Λ) = ∫ q, max (Λ q) 0 * f q := by
  unfold sourcePositiveMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (hΛ.max measurable_const).ennreal_ofReal
    (Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]

section
variable {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d} (K : MovingFiberKernel Ω γ)
  (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
include hΩ hγ

/-- The finite-window source action is Borel as a function of starting point. -/
theorem measurable_duhamel_window
    (g : KineticPoint d → ℝ) (hg : Measurable g) a T :
    Measurable (fun p => ∫ r in Ioo a T, duhamelIntegrand K g p r) :=
  ((measurable_duhamelIntegrand K hΩ hγ g hg).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo a T))).measurable

/-- A compact test's lower time bound identifies its action with the Duhamel potential. -/
theorem integral_boundedSourceAction_positive_potential
    Λ (hΛ : Continuous Λ)
    (hc : HasCompactSupport Λ) a T (hfloor : ∀ q, Λ q ≠ 0 → a ≤ q.1)
    (g : KineticPoint d → ℝ) (hg : Measurable g)
    M (hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M) :
    (∫ q, g ⟨q.1, q.2.1, q.2.2⟩
      ∂boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T) =
      ∫ q, max (Λ q) 0 * duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ := by
  rw [show (∫ q, g ⟨q.1, q.2.1, q.2.2⟩ ∂boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T) = ∫ q, max (Λ q) 0 * (∫ r in Ioo a T, duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r) from by
      have := sourcePositiveStartMeasure_isFinite Λ hΛ hc
      rw [integral_boundedSourceActionMeasure K hΩ hγ _ a T g hg M hM hb]
      unfold sourcePositiveStartMeasure
      rw [integral_map (KineticPoint.measurable_equivProd_symm d).aemeasurable
        (measurable_duhamel_window K hΩ hγ g hg a T).aestronglyMeasurable]
      exact integral_sourcePositiveMeasure Λ hΛ.measurable _]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  change max (Λ q) 0 *
    (∫ r in Ioo a T, duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r) =
      max (Λ q) 0 * duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩
  by_cases hq : Λ q = 0
  · simp [hq]
  · rw [duhamelPotential_eq_integral_window K g ⟨q.1, q.2.1, q.2.2⟩ (hfloor q hq)]

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Integrability of compact weak-test weights -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open scoped ENNReal
variable {d : ℕ}

section
variable (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ) (hc : HasCompactSupport Λ)
include hΛ hc

/-- A measurable function bounded on a compact test's support is integrable with that weight. -/
theorem integrable_compact_weight_bounded (f : ℝ × EvolutionAmbientState d → ℝ)
    (hf : Measurable f) C (_hC : 0 ≤ C)
    (hb : ∀ q, Λ q ≠ 0 → |f q| ≤ C) : Integrable (fun q => Λ q * f q) := by
  apply ((hΛ.integrable_of_hasCompactSupport hc).norm.const_mul C).mono' (hΛ.measurable.mul hf).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro q
  change ‖Λ q * f q‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (f q)]
  by_cases hq : Λ q = 0
  · simp only [hq, norm_zero, zero_mul, mul_zero, le_refl]
  · exact (mul_le_mul_of_nonneg_left (hb q hq) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Positive-part weights remain continuous with compact support. -/
theorem positive_weight_compact :
    Continuous (fun q => max (Λ q) 0) ∧ HasCompactSupport (fun q => max (Λ q) 0) :=
  ⟨hΛ.max continuous_const, hc.comp_left (g := fun r => max r 0) (max_self 0)⟩

/-- Positive and negative compact weights recover the signed weighted integral. -/
theorem integral_positive_negative_weight_sub (f : ℝ × EvolutionAmbientState d → ℝ)
    (hf : Measurable f) C (hC : 0 ≤ C)
    (hb : ∀ q, Λ q ≠ 0 → |f q| ≤ C) :
    (∫ q, max (Λ q) 0 * f q) - (∫ q, max (-Λ q) 0 * f q) = ∫ q, Λ q * f q := by
  obtain ⟨hpcont, hpcomp⟩ := positive_weight_compact Λ hΛ hc
  obtain ⟨hncont, hncomp⟩ := positive_weight_compact (-Λ ·) hΛ.neg hc.neg
  rw [← integral_sub (integrable_compact_weight_bounded _ hpcont hpcomp f hf C hC (fun q hq => by
    grind)) (integrable_compact_weight_bounded _ hncont hncomp f hf C hC (fun q hq => by
    grind))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  change max (Λ q) 0 * f q - max (-Λ q) 0 * f q = _
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Finite measures determined by the smooth Duhamel identity -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open scoped ENNReal
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (Ψ : ℝ × EvolutionAmbientState d → ℝ)

/-- Positive test weights vanish outside every set containing their closed support. -/
theorem sourcePositiveMeasure_compl_eq_zero {U}
    (hU : MeasurableSet U) (hs : tsupport Ψ ⊆ U) : sourcePositiveMeasure Ψ Uᶜ = 0 := by
  rw [sourcePositiveMeasure, withDensity_apply _ hU.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hU.compl] with q hq
  rw [image_eq_zero_of_notMem_tsupport (fun h => hq (hs h)), max_self, ENNReal.ofReal_zero]
  rfl

/-- Negating a compact weight preserves its closed support. -/
theorem tsupport_neg_weight :
    tsupport (fun q => -Ψ q) = tsupport Ψ := by simp

end

/-- The two positive source measures in a signed weak identity. -/
def weakSourcePositiveMeasure (K : MovingFiberKernel Ω γ)
    (Λ Ψ : ℝ × EvolutionAmbientState d → ℝ) (a T : ℝ) :
    Measure (ℝ × EvolutionAmbientState d) :=
  boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T + sourcePositiveMeasure Ψ

/-- The negative source measure uses the negative weights, without source-value cutoffs. -/
def weakSourceNegativeMeasure (K : MovingFiberKernel Ω γ)
    (Λ Ψ : ℝ × EvolutionAmbientState d → ℝ) (a T : ℝ) :
    Measure (ℝ × EvolutionAmbientState d) :=
  weakSourcePositiveMeasure K (fun q => -Λ q) (fun q => -Ψ q) a T

/-- Smooth compact-source identities determine the corresponding finite source measures.
The consumer supplies this identity from the proved smooth Duhamel theorem. -/
theorem weakSourceMeasures_eq_of_smooth_identity
    (K : MovingFiberKernel Ω γ) (hΩ : IsOpen Ω) (hγ : Continuous γ)
    Λ Ψ
    (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ)
    (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ)
    a T (haT : a < T) (hfloor : ∀ q, Λ q ≠ 0 → a ≤ q.1)
    (hΛU : tsupport Λ ⊆ boundedSourcePast Ω γ T)
    (hΨU : tsupport Ψ ⊆ boundedSourcePast Ω γ T)
    (hidentity : ∀ φ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ boundedSourcePast Ω γ T → (∀ q, 0 ≤ φ q ∧ φ q ≤ 1) →
      (∫ q, Λ q * duhamelPotential K T (φ ∘ KineticPoint.equivProd d)
        ⟨q.1, q.2.1, q.2.2⟩) = -(∫ q, Ψ q * φ q)) :
    weakSourcePositiveMeasure K Λ Ψ a T = weakSourceNegativeMeasure K Λ Ψ a T := by
  have hΛstart := sourcePositiveStartMeasure_isFinite Λ hΛ hΛc
  have hΛnstart := sourcePositiveStartMeasure_isFinite (-Λ ·) hΛ.neg hΛc.neg
  have hΨfin := sourcePositiveMeasure_isFinite Ψ hΨ hΨc
  have hΨnfin := sourcePositiveMeasure_isFinite (-Ψ ·) hΨ.neg hΨc.neg
  let μ := boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T
  let μn := boundedSourceActionMeasure K (sourcePositiveStartMeasure (-Λ ·)) a T
  have hfin : IsFiniteMeasure μ := by infer_instance
  have hnfin : IsFiniteMeasure μn := by infer_instance
  change μ + sourcePositiveMeasure Ψ = μn + sourcePositiveMeasure (-Ψ ·)
  have hU := measurableSet_boundedSourcePast hΩ.measurableSet hγ T
  apply measure_eq_of_smooth_integral_eq (isOpen_boundedSourcePast hΩ hγ T)
  · rw [Measure.add_apply, boundedSourceActionMeasure_compl_past K hΩ.measurableSet hγ,
      sourcePositiveMeasure_compl_eq_zero Ψ hU hΨU, add_zero]
  · rw [Measure.add_apply, boundedSourceActionMeasure_compl_past K hΩ.measurableSet hγ,
      sourcePositiveMeasure_compl_eq_zero (-Ψ ·) hU
        (by rw [tsupport_neg_weight]; exact hΨU), add_zero]
  intro φ hφ hφc hφU hφr
  have hφb : ∀ q, |φ q| ≤ 1 := fun q => by
    rw [abs_of_nonneg (hφr q).1]
    exact (hφr q).2
  have hφm := hφ.continuous.measurable
  have hφΨ := integrable_bounded_real (sourcePositiveMeasure Ψ) φ hφm 1 hφb
  have hφΨn := integrable_bounded_real (sourcePositiveMeasure (-Ψ ·)) φ hφm 1 hφb
  rw [integral_add_measure (integrable_bounded_real μ φ hφm 1 hφb) hφΨ, integral_add_measure (integrable_bounded_real μn φ hφm 1 hφb) hφΨn]
  let g := φ ∘ KineticPoint.equivProd d
  have hgm := hφm.comp (KineticPoint.measurable_equivProd d)
  have hgb : ∀ p, |g p| ≤ 1 := fun p => hφb _
  have hact := integral_boundedSourceAction_positive_potential K hΩ.measurableSet hγ
    Λ hΛ hΛc a T hfloor g hgm 1 zero_le_one hgb
  have hactn := integral_boundedSourceAction_positive_potential K hΩ.measurableSet hγ
    (-Λ ·) hΛ.neg hΛc.neg a T (fun q hq => hfloor q (neg_ne_zero.mp hq)) g hgm 1 zero_le_one hgb
  have hbase := integral_sourcePositiveMeasure Ψ hΨ.measurable φ
  have hbasen := integral_sourcePositiveMeasure (-Ψ ·) hΨ.neg.measurable φ
  have hWm : Measurable (fun q : ℝ × EvolutionAmbientState d =>
      duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩) :=
    (measurable_duhamelPotential K hΩ.measurableSet hγ T g hgm).comp
      (KineticPoint.measurable_equivProd_symm d)
  have hsub := integral_positive_negative_weight_sub Λ hΛ hΛc _ hWm
    (T - a) (sub_nonneg.mpr haT.le) (by
      intro q hq
      have hbnd := abs_duhamelPotential_le K g 1 zero_le_one hgb
        ⟨q.1, q.2.1, q.2.2⟩ T ((hΛU (subset_tsupport Λ hq)).1).le
      have hpoint := by
        simpa only [mul_one] using hbnd
      exact hpoint.trans (sub_le_sub_left (hfloor q hq) T))
  have hsubbase := integral_positive_negative_weight_sub Ψ hΨ hΨc φ hφm
    1 zero_le_one (fun q _ => hφb q)
  have hid := hidentity φ hφ hφc hφU hφr
  change (∫ q, φ q ∂μ) = _ at hact
  change (∫ q, φ q ∂μn) = _ at hactn
  rw [hact, hactn, hbase, hbasen]
  linarith only [hsub, hsubbase, hid]

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Smooth testing discharges the finite-measure determination premise -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open Evolution Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- Product-coordinate test sources retain their closed support under the homeomorphism. -/
theorem boundedSourceTest_support (φ : ℝ × EvolutionAmbientState d → ℝ) :
    tsupport (φ ∘ KineticPoint.equivProd d) =
      (KineticPoint.equivProd d) ⁻¹' tsupport φ := by
  change tsupport (φ ∘ KineticPoint.homeomorphProd d) = _
  rw [tsupport_comp_eq_preimage]
  rfl

/-- The transported adjoint's support is contained in the support of its test. -/
theorem boundedSourceAdjoint_support {B}
    {b} (ψ : EvolutionVec d → ℝ) :
    tsupport (transportedAdjoint B b ψ) ⊆ tsupport ψ := by
  apply closure_minimal
  · intro x hx
    by_contra hnot
    exact hx (transportedAdjoint_eq_zero_of_notMem_tsupport ψ hnot)
  · exact isClosed_tsupport ψ

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Bounded signed-source distributional Duhamel identity

The smooth identity determines two finite positive source measures. Their equality
extends the identity to bounded Borel sources without pointwise smooth approximation.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open Evolution Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
  (B : FullKineticCoefficient d) (b : PDE.Vec d → PDE.Vec d) (S : TerminalOperatorFamily Ω γ)
  (K : MovingFiberKernel Ω γ) (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
  (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
  (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
  (hgb : ∀ p, |g p| ≤ M) (T : ℝ)
include hΩa hγ hreal hB hBs hb hg hM hgb

section
variable {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
  (hψs : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T)
include hψ hc hψs

/-- The bounded-source weak identity in product coordinates. -/
theorem duhamel_bounded_product_identity :
    (∫ q, transportedAdjoint B b ψ (packQ d q) *
      duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩) =
      -(∫ q, ψ (packQ d q) * g ⟨q.1, q.2.1, q.2.2⟩) := by
  let Λ := fun q => transportedAdjoint B b ψ (packQ d q)
  let Ψ := fun q => ψ (packQ d q)
  have hΛ :=
    (contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ
  have hΛc : HasCompactSupport Λ :=
    hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc)
  have hΨ := hψ.continuous.comp continuous_packQ
  have hΨc := hasCompactSupport_comp_packQ hc
  have hpreΨ : tsupport Ψ = packQ d ⁻¹' tsupport ψ := by
    change tsupport (ψ ∘ (evolutionProdCLE d).symm.toHomeomorph) = _
    rw [tsupport_comp_eq_preimage]
    rfl
  have hpreΛ : tsupport Λ = packQ d ⁻¹' tsupport (transportedAdjoint B b ψ) := by
    change tsupport (transportedAdjoint B b ψ ∘ (evolutionProdCLE d).symm.toHomeomorph) = _
    rw [tsupport_comp_eq_preimage]
    rfl
  have hΨU : tsupport Ψ ⊆ boundedSourcePast Ω γ T := by
    rw [hpreΨ]
    intro q hq
    have hp := hψs hq
    change evolutionHomeomorph d (packQ d q) ∈ evolutionPastOpenCylinder Ω γ T at hp
    rw [duhamel_homeomorph_packQ] at hp
    exact hp
  have hΛU : tsupport Λ ⊆ boundedSourcePast Ω γ T := by
    rw [hpreΛ]
    intro q hq
    apply hΨU
    rw [hpreΨ]
    exact boundedSourceAdjoint_support ψ hq
  obtain ⟨lower, hLower⟩ := (hΛc.image continuous_fst).bddBelow
  let a := min lower (T - 1)
  have haT : a < T := (min_le_right lower (T - 1)).trans_lt (by linarith)
  have hfloor : ∀ q, Λ q ≠ 0 → a ≤ q.1 := by
    intro q hq
    exact (min_le_left lower (T - 1)).trans (hLower ⟨q, subset_tsupport Λ hq, rfl⟩)
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩa
  have heq := weakSourceMeasures_eq_of_smooth_identity K hΩo hγ Λ Ψ hΛ hΛc hΨ hΨc
    a T haT hfloor hΛU hΨU (fun φ hφ hφc hφU hφr =>
      by
        let g := φ ∘ KineticPoint.equivProd d
        have h := duhamel_weak_identity hΩa hΩ hγ B b S K hreal hB hBs hb g (fun p => (hφr _).1)
          (hφ.continuous.comp (KineticPoint.homeomorphProd d).continuous) (hφc.comp_homeomorph (KineticPoint.homeomorphProd d)) hφ T (by
            intro p hp
            rw [boundedSourceTest_support] at hp
            exact hφU hp) hψ hc hψs
        rw [integral_evolution_eq_prod, integral_evolution_eq_prod] at h
        simp only [duhamel_homeomorph_packQ] at h
        have hleft : (∫ q, transportedAdjoint B b ψ (packQ d q) *
            duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩) =
            ∫ q, duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ *
              transportedAdjoint B b ψ (packQ d q) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun q => mul_comm _ _
        exact hleft.trans (h.trans (congrArg Neg.neg (by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun q => mul_comm _ _))))
  have hΛstart := sourcePositiveStartMeasure_isFinite Λ hΛ hΛc
  have hΛnstart := sourcePositiveStartMeasure_isFinite (-Λ ·) hΛ.neg hΛc.neg
  have hΨfin := sourcePositiveMeasure_isFinite Ψ hΨ hΨc
  have hΨnfin := sourcePositiveMeasure_isFinite (-Ψ ·) hΨ.neg hΨc.neg
  let μ := boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T
  let μn := boundedSourceActionMeasure K (sourcePositiveStartMeasure (-Λ ·)) a T
  let f : ℝ × EvolutionAmbientState d → ℝ := fun q => g ⟨q.1, q.2.1, q.2.2⟩
  have hf := hg.comp (KineticPoint.measurable_equivProd_symm d)
  have hfb : ∀ q, |f q| ≤ M := fun q => hgb _
  have hμ := integrable_bounded_real μ f hf M hfb
  have hμn := integrable_bounded_real μn f hf M hfb
  have hν := integrable_bounded_real (sourcePositiveMeasure Ψ) f hf M hfb
  have hνn := integrable_bounded_real (sourcePositiveMeasure (-Ψ ·)) f hf M hfb
  have hint : (∫ q, f q ∂(μ + sourcePositiveMeasure Ψ)) =
      ∫ q, f q ∂(μn + sourcePositiveMeasure (fun q => -Ψ q)) :=
    congrArg (fun ν => ∫ q, f q ∂ν) heq
  rw [integral_add_measure hμ hν, integral_add_measure hμn hνn] at hint
  have hfloorN := fun q hq => hfloor q (neg_ne_zero.mp hq)
  have hact := integral_boundedSourceAction_positive_potential K hΩ hγ
    Λ hΛ hΛc a T hfloor g hg M hM hgb
  have hactn := integral_boundedSourceAction_positive_potential K hΩ hγ
    (-Λ ·) hΛ.neg hΛc.neg a T hfloorN g hg M hM hgb
  have hbase := integral_sourcePositiveMeasure Ψ hΨ.measurable f
  have hbasen := integral_sourcePositiveMeasure (-Ψ ·) hΨ.neg.measurable f
  change (∫ q, f q ∂μ) = _ at hact
  change (∫ q, f q ∂μn) = _ at hactn
  rw [hact, hactn, hbase, hbasen] at hint
  let W : ℝ × EvolutionAmbientState d → ℝ :=
    fun q => duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩
  have hWm :=
    (measurable_duhamelPotential K hΩ hγ T g hg).comp
      (KineticPoint.measurable_equivProd_symm d)
  have hsub := integral_positive_negative_weight_sub Λ hΛ hΛc W hWm
    ((T - a) * M) (mul_nonneg (sub_nonneg.mpr haT.le) hM) (by
      intro q hq
      exact (abs_duhamelPotential_le K g M hM hgb ⟨q.1, q.2.1, q.2.2⟩ T (hΛU (subset_tsupport Λ hq)).1.le).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (hfloor q hq) T) hM))
  have hsubbase := integral_positive_negative_weight_sub Ψ hΨ hΨc f hf M hM
    (fun q _ => hfb q)
  change (∫ q, Λ q * W q) = -(∫ q, Ψ q * f q)
  linarith only [hint, hsub, hsubbase]

end

/-- Bounded Borel sources give the existing kinetic weak-solution carrier. -/
theorem duhamel_bounded_isKineticWeakTransportedSolution :
    IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ T)
      (duhamelPotential K T g) (fun p => -g p) := by
  have hbound : Continuous (fun q =>
      |T - (evolutionHomeomorph d q).time| * M) :=
    (continuous_const.sub (continuous_time.comp
      (evolutionHomeomorph d).continuous)).abs.mul continuous_const
  have hW := (hbound.continuousOn.locallyIntegrableOn
    (μ := (volume : Measure (EvolutionVec d))) ((isOpen_duhamelCylinder
      (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).preimage
        (evolutionHomeomorph d).continuous).measurableSet).mono ((measurable_duhamelPotential K hΩ hγ T g hg).comp
    (evolutionHomeomorph d).continuous.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) hM)]
      exact abs_duhamelPotential_le_abs_time K g M hM hgb _ T)
  apply (isWeakTransportedSolution_comp_iff B b _ _ _).1
  refine ⟨hW, fun ψ hψ hc hs => ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp [Function.comp_apply, neg_mul, integral_neg]
    simpa [mul_comm] using by
        rw [integral_evolution_eq_prod, integral_evolution_eq_prod]
        simp [duhamel_homeomorph_packQ]
        exact duhamel_bounded_product_identity hΩa hΩ hγ B b S K hreal hB hBs hb
          g hg M hM hgb T hψ hc hs
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  · intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Terminal traces for signed bounded Borel source potentials

The finite-time contraction gives continuity at the terminal face without regularity
of the source. Lateral continuity requires a separate uniform spatial barrier.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
open Evolution
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The zero extension is continuous at terminal points for every bounded signed source. -/
theorem continuousAt_duhamelPotential_terminal
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) T p (hp : p.time = T) :
    ContinuousAt (duhamelPotential K T g) p := by
  rw [ContinuousAt, duhamelPotential_eq_zero_of_terminal_le K T g p hp.ge]
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hbound : Continuous (fun q : KineticPoint d => |T - q.time| * M) :=
    (continuous_const.sub continuous_time).abs.mul continuous_const
  apply squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (by
    simpa [hp] using (hbound.continuousAt (x := p)).tendsto)
  exact abs_duhamelPotential_le_abs_time K g M hM hgb q T

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set Evolution Occupation

/-! # Restriction of the existing kinetic weak equation

Weak tests supported in a smaller domain extend by zero to the larger domain.
-/

section
variable {d : ℕ}

/-- Restrict a kinetic weak solution to a subdomain without changing its source. -/
theorem boundedSource_weak_restrict {U V}
    (hUV : U ⊆ V)
    (B : FullKineticCoefficient d) b
    u f (h : IsKineticWeakTransportedSolution B b V u f) :
    IsKineticWeakTransportedSolution B b U u f := by
  refine ⟨h.1.mono_set hUV, fun ψ hψ hc hs => ?_⟩
  have hsV : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' V := fun x hx => hUV (hs hx)
  have heq := h.2 ψ hψ hc hsV
  have htest : ∀ W,
      tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' W →
      (∫ z in W, f z * ψ ((evolutionHomeomorph d).symm z)) =
        ∫ z, f z * ψ ((evolutionHomeomorph d).symm z) := by
    intro W hW
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn : (evolutionHomeomorph d).symm z ∉ tsupport ψ := by
      intro hx
      exact hz (by simpa using hW hx)
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hadj : ∀ W,
      tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' W →
      (∫ z in W, u z * transportedAdjoint B b ψ ((evolutionHomeomorph d).symm z)) =
        ∫ z, u z * transportedAdjoint B b ψ ((evolutionHomeomorph d).symm z) := by
    intro W hW
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn : (evolutionHomeomorph d).symm z ∉ tsupport ψ := by
      intro hx
      exact hz (by simpa using hW hx)
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ hn, mul_zero]
  grind

/-- Restrict an ambient homogeneous weak solution while retaining the literal adjoint. -/
theorem boundedSource_ambientWeak_restrict {U V}
    (hUV : U ⊆ V) (B : FullKineticCoefficient d) b
    u (h : IsWeakTransportedSolution B b V u (fun _ => 0)) :
    IsWeakTransportedSolution B b U u (fun _ => 0) := by
  refine ⟨h.1.mono_set hUV, fun ψ hψ hc hs => ?_⟩
  have heq := h.2 ψ hψ hc (hs.trans hUV)
  have hadj : ∀ W, tsupport ψ ⊆ W →
      (∫ z in W, u z * transportedAdjoint B b ψ z) =
        ∫ z, u z * transportedAdjoint B b ψ z := by
    intro W hW
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun hm => hz (hW hm)), mul_zero]
  simp only [zero_mul, integral_zero] at heq ⊢
  rw [hadj V (hs.trans hUV)] at heq
  rw [hadj U hs]
  exact heq

/-- Changing the source only outside the tested domain preserves the kinetic weak equation. -/
theorem boundedSource_weak_source_congr {U}
    (hU : MeasurableSet U) (B : FullKineticCoefficient d) b
    u f g (hfg : EqOn f g U)
    (h : IsKineticWeakTransportedSolution B b U u f) :
    IsKineticWeakTransportedSolution B b U u g := by
  refine ⟨h.1, fun ψ hψ hc hs => ?_⟩
  rw [h.2 ψ hψ hc hs]
  apply setIntegral_congr_fun hU
  intro z hz
  grind

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
