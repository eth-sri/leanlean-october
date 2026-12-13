module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelEvolution
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open PDE
open MeasureTheory Set

section
open scoped ENNReal
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Sub-Markov contraction bounds a signed source integral in absolute value. -/
theorem abs_duhamelSourceIntegral_le (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (q : EvolutionQuery Ω γ) :
    |duhamelSourceIntegral K g q| ≤ M := by
  have hn : ‖duhamelSourceIntegral K g q‖ ≤ M * (K.master q).real univ := by
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact hgb _
  have hm : (K.master q).real univ ≤ 1 := by
    simpa only [Measure.real, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one q)
  rw [Real.norm_eq_abs] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_left hm hM).trans_eq (mul_one M))

/-- Signed contraction also holds for the existing zero extension off the starting fiber. -/
theorem abs_duhamelIntegrand_le (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (p : KineticPoint d) (r : ℝ) :
    |duhamelIntegrand K g p r| ≤ M := by
  unfold duhamelIntegrand
  split
  · exact abs_duhamelSourceIntegral_le K g M hM hgb _
  · exact (abs_zero).le.trans hM

/-- A bounded Borel source has an integrable source-time integrand on finite intervals. -/
theorem integrableOn_duhamelIntegrand_bounded (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ) (g : KineticPoint d → ℝ)
    (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M)
    (p : KineticPoint d) (T : ℝ) :
    IntegrableOn (duhamelIntegrand K g p) (Ioc p.time T) := by
  have hm : Measurable (duhamelIntegrand K g p) :=
    (measurable_duhamelIntegrand K hΩ hγ g hg).comp
      (measurable_const.prodMk measurable_id)
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  exact Filter.Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs]
    exact abs_duhamelIntegrand_le K g M hM hgb p r

/-- The finite-horizon Duhamel estimate holds for signed bounded sources. -/
theorem abs_duhamelPotential_le (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (p : KineticPoint d) (T : ℝ) (hp : p.time ≤ T) :
    |duhamelPotential K T g p| ≤ (T - p.time) * M := by
  have hn := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc p.time T)) (f := duhamelIntegrand K g p)
    (C := M) (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]
      exact abs_duhamelIntegrand_le K g M hM hgb p r)
  change |∫ r, duhamelIntegrand K g p r ∂volume.restrict (Ioc p.time T)| ≤ _
  rw [Real.norm_eq_abs] at hn
  simpa only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp), mul_comm] using hn

/-- An absolute time distance dominates the potential on the entire starting space. -/
theorem abs_duhamelPotential_le_abs_time (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (p : KineticPoint d) (T : ℝ) :
    |duhamelPotential K T g p| ≤ |T - p.time| * M := by
  by_cases hp : p.time ≤ T
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hp)] using
      abs_duhamelPotential_le K g M hM hgb p T hp
  · rw [duhamelPotential_eq_zero_of_terminal_le K T g p (le_of_not_ge hp), abs_zero]
    exact mul_nonneg (abs_nonneg _) hM

/-- The Duhamel integrand vanishes strictly before its starting time. -/
theorem duhamelIntegrand_eq_zero_of_lt_start (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d) {r : ℝ} (hr : r < p.time) :
    duhamelIntegrand K g p r = 0 := by
  unfold duhamelIntegrand
  exact dite_eq_right (fun h => (not_le_of_gt hr) h.1)

/-- Below-start source times contribute zero, and the diagonal has zero time measure. -/
theorem duhamelPotential_eq_integral_window (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d) {a T : ℝ} (ha : a ≤ p.time) :
    duhamelPotential K T g p = ∫ r in Ioo a T, duhamelIntegrand K g p r := by
  rw [duhamelPotential, integral_Ioc_eq_integral_Ioo]
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
    (fun r hr => ⟨ha.trans_lt hr.1, hr.2⟩)
  filter_upwards [(volume : Measure ℝ).ae_ne p.time] with r hne
  intro hr
  have hle : r ≤ p.time := le_of_not_gt (fun h => hr.2 ⟨h, hr.1.2⟩)
  exact duhamelIntegrand_eq_zero_of_lt_start K g p (lt_of_le_of_ne hle hne)
end

section
open Filter
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- The actual source integral is additive for signed bounded Borel data. -/
theorem duhamelSourceIntegral_add_bounded (K : MovingFiberKernel Ω γ)
    (f g : KineticPoint d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M N : ℝ) (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
    (q : EvolutionQuery Ω γ) :
    duhamelSourceIntegral K (fun p => f p + g p) q =
      duhamelSourceIntegral K f q + duhamelSourceIntegral K g q := by
  have hm : Measurable (fun w : EvolutionAmbientState d =>
      (⟨q.1.2.1, w.1, w.2⟩ : KineticPoint d)) :=
    (KineticPoint.measurable_equivProd_symm d).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hfi : Integrable (fun w : EvolutionAmbientState d => f ⟨q.1.2.1, w.1, w.2⟩)
      (K.master q) := ⟨(hf.comp hm).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hfb _)⟩
  have hgi : Integrable (fun w : EvolutionAmbientState d => g ⟨q.1.2.1, w.1, w.2⟩)
      (K.master q) := ⟨(hg.comp hm).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hgb _)⟩
  exact integral_add hfi hgi

/-- The zero-extended source integrand retains the same literal additivity. -/
theorem duhamelIntegrand_add_bounded (K : MovingFiberKernel Ω γ)
    (f g : KineticPoint d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M N : ℝ) (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
    (p : KineticPoint d) (r : ℝ) :
    duhamelIntegrand K (fun p => f p + g p) p r =
      duhamelIntegrand K f p r + duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_add_bounded K f g hf hg M N hfb hgb _
  · exact (zero_add 0).symm

/-- Finite-horizon potentials are additive for the actual signed bounded sources. -/
theorem duhamelPotential_add_bounded (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (f g : KineticPoint d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfb : ∀ p, |f p| ≤ M) (hgb : ∀ p, |g p| ≤ N)
    (T : ℝ) (p : KineticPoint d) :
    duhamelPotential K T (fun p => f p + g p) p =
      duhamelPotential K T f p + duhamelPotential K T g p := by
  unfold duhamelPotential
  simp_rw [duhamelIntegrand_add_bounded K f g hf hg M N hfb hgb]
  exact integral_add (integrableOn_duhamelIntegrand_bounded K hΩ hγ f hf M hM hfb p T)
    (integrableOn_duhamelIntegrand_bounded K hΩ hγ g hg N hN hgb p T)

/-- Negation is retained exactly by the master-kernel source integrand. -/
theorem duhamelIntegrand_neg (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d) (r : ℝ) :
    duhamelIntegrand K (fun p => -g p) p r = -duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact integral_neg _
  · exact neg_zero.symm

/-- Negation is retained exactly by the literal finite-horizon potential. -/
theorem duhamelPotential_neg (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (T : ℝ) (p : KineticPoint d) :
    duhamelPotential K T (fun p => -g p) p = -duhamelPotential K T g p := by
  unfold duhamelPotential
  simp_rw [duhamelIntegrand_neg]
  exact integral_neg _

/-- A source that vanishes above a source time has zero integrand at that time. -/
theorem duhamelIntegrand_zero_above_source (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (s : ℝ) (hgz : ∀ p, s < p.time → g p = 0)
    (p : KineticPoint d) (r : ℝ) (hr : s < r) : duhamelIntegrand K g p r = 0 := by
  unfold duhamelIntegrand
  split
  · change (∫ w, g ⟨r, w.1, w.2⟩ ∂K.master _) = 0
    have hz (w : EvolutionAmbientState d) : g ⟨r, w.1, w.2⟩ = 0 :=
      hgz ⟨r, w.1, w.2⟩ hr
    simp_rw [hz]
    exact integral_zero _ _
  · rfl

/-- Removing terminal times above the source support does not change the actual potential. -/
theorem duhamelPotential_eq_short_terminal (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (s T : ℝ) (hsT : s ≤ T)
    (hgz : ∀ p, s < p.time → g p = 0) (p : KineticPoint d) :
    duhamelPotential K T g p = duhamelPotential K s g p := by
  unfold duhamelPotential
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
    (fun r hr => ⟨hr.1, hr.2.trans hsT⟩)
  exact Eventually.of_forall fun r hr => duhamelIntegrand_zero_above_source K g s hgz p r
    (lt_of_not_ge fun h => hr.2 ⟨hr.1.1, h⟩)
end

section
open scoped ENNReal ProbabilityTheory
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Starting-point/source-time pairs on which the existing master query is valid. -/
def boundedSourcePairSet (Ω : Set (Vec d)) (γ : ℝ → Vec d) :
    Set (KineticPoint d × ℝ) :=
  {q | q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time}

/-- The valid-pair carrier excludes invalid kernel queries. -/
abbrev BoundedSourcePair (Ω : Set (Vec d)) (γ : ℝ → Vec d) :=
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
  simp only [boundedSourcePairSet, mem_ofPred_eq, mem_inter_iff, movingDomain,
    mem_translateSet_iff_sub_mem]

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
theorem integrable_bounded_real {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ x, |f x| ≤ M) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hb x

/-- The source-action measure reproduces the jointly measurable Duhamel integral. -/
theorem integral_boundedSourceActionMeasure (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (a T : ℝ)
    (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M) :
    (∫ q, g ⟨q.1, q.2.1, q.2.2⟩ ∂boundedSourceActionMeasure K ν a T) =
      ∫ p, (∫ r in Ioo a T, duhamelIntegrand K g p r) ∂ν := by
  let ρ := ν.prod (volume.restrict (Ioo a T))
  let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
  let κ := boundedSourcePairKernel K
  have : ProbabilityTheory.IsFiniteKernel κ := by
    dsimp only [κ, boundedSourcePairKernel]
    infer_instance
  let f : ℝ × EvolutionAmbientState d → ℝ := fun q => g ⟨q.1, q.2.1, q.2.2⟩
  have hf : Measurable f :=
    hg.comp ((KineticPoint.measurable_equivProd_symm d).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
  have hF : Integrable (f ∘ boundedSourceOutput) (η.compProd κ) :=
    integrable_bounded_real _ _ (hf.comp measurable_boundedSourceOutput) M (fun q => hb _)
  have hm := measurable_duhamelIntegrand K hΩ hγ g hg
  have hi : Integrable (fun q : KineticPoint d × ℝ => duhamelIntegrand K g q.1 q.2) ρ :=
    integrable_bounded_real _ _ hm M
      (fun q => abs_duhamelIntegrand_le K g M hM hb q.1 q.2)
  have hD := measurableSet_boundedSourcePairSet hΩ hγ
  have hcoe : (fun q : BoundedSourcePair Ω γ =>
      ∫ w, f (boundedSourceOutput (q,w)) ∂κ q) =
      fun q => duhamelIntegrand K g q.1.1 q.1.2 := by
    funext q
    dsimp only [κ, boundedSourcePairKernel, ProbabilityTheory.Kernel.comap_apply,
      f, boundedSourceOutput, boundedSourcePairQuery]
    unfold duhamelIntegrand
    have hq : q.1.1.time ≤ q.1.2 ∧
        q.1.1.position ∈ movingDomain Ω γ q.1.1.time := q.2
    rw [dite_eq_left hq]
    rfl
  have hind : (boundedSourcePairSet Ω γ).indicator
      (fun q : KineticPoint d × ℝ => duhamelIntegrand K g q.1 q.2) =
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
  rw [Measure.integral_compProd hF]
  simp only [Function.comp_apply]
  rw [hcoe]
  have hsub := integral_subtype_comap (μ := ρ) hD
    (fun q : KineticPoint d × ℝ => duhamelIntegrand K g q.1 q.2)
  rw [hsub, ← integral_indicator hD, hind]
  exact integral_prod _ hi
end

section
open Filter
open scoped Topology ProbabilityTheory
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Approximation for the actual finite source-action measure yields almost-everywhere
convergence of the literal bounded potentials for the supplied starting measure. -/
theorem ae_tendsto_duhamelPotential_of_action_ae
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (a T : ℝ)
    (hfloor : ∀ᵐ p ∂ν, a ≤ p.time)
    (f : ℕ → KineticPoint d → ℝ) (hf : ∀ n, Measurable (f n))
    (F : KineticPoint d → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n p, |f n p| ≤ C)
    (hae : ∀ᵐ q ∂boundedSourceActionMeasure K ν a T,
      Tendsto (fun n => f n ⟨q.1, q.2.1, q.2.2⟩) atTop
        (𝓝 (F ⟨q.1, q.2.1, q.2.2⟩))) :
    ∀ᵐ p ∂ν, Tendsto (fun n => duhamelPotential K T (f n) p) atTop
      (𝓝 (duhamelPotential K T F p)) := by
  classical
  let ρ := ν.prod (volume.restrict (Ioo a T))
  let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
  let κ := boundedSourcePairKernel K
  have : ProbabilityTheory.IsFiniteKernel κ := by
    dsimp only [κ, boundedSourcePairKernel]
    infer_instance
  have hD := measurableSet_boundedSourcePairSet hΩ hγ
  have hout : ∀ᵐ q ∂η.compProd κ,
      Tendsto (fun n => f n ⟨q.1.1.2, q.2.1, q.2.2⟩) atTop
        (𝓝 (F ⟨q.1.1.2, q.2.1, q.2.2⟩)) := by
    exact ae_of_ae_map measurable_boundedSourceOutput.aemeasurable hae
  have hdis := Measure.ae_ae_of_ae_compProd hout
  have hvalid : ∀ᵐ q ∂η,
      Tendsto (fun n => duhamelIntegrand K (f n) q.1.1 q.1.2) atTop
        (𝓝 (duhamelIntegrand K F q.1.1 q.1.2)) := by
    filter_upwards [hdis] with q hq
    have : IsFiniteMeasure (κ q) := inferInstance
    have hi := tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hf n).aestronglyMeasurable.comp_measurable
        ((KineticPoint.measurable_equivProd_symm d).comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
      (integrable_const C) (fun n => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hb n _) hq
    have he (g : KineticPoint d → ℝ) :
        duhamelIntegrand K g q.1.1 q.1.2 = ∫ w, g ⟨q.1.2, w.1, w.2⟩ ∂κ q := by
      unfold duhamelIntegrand
      have hqvalid : q.1.1.time ≤ q.1.2 ∧
          q.1.1.position ∈ movingDomain Ω γ q.1.1.time := q.2
      rw [dite_eq_left hqvalid]
      rfl
    change Tendsto (fun n => ∫ w, f n ⟨q.1.2, w.1, w.2⟩ ∂κ q)
      atTop (𝓝 (∫ w, F ⟨q.1.2, w.1, w.2⟩ ∂κ q)) at hi
    simpa only [← he] using hi
  have hmap : ∀ᵐ q ∂Measure.map Subtype.val η,
      Tendsto (fun n => duhamelIntegrand K (f n) q.1 q.2) atTop
        (𝓝 (duhamelIntegrand K F q.1 q.2)) := by
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_tendsto_fun (fun n =>
        measurable_duhamelIntegrand K hΩ hγ (f n) (hf n))
        (measurable_duhamelIntegrand K hΩ hγ F hF))).2 hvalid
  have hrestricted : ∀ᵐ q ∂ρ.restrict (boundedSourcePairSet Ω γ),
      Tendsto (fun n => duhamelIntegrand K (f n) q.1 q.2) atTop
        (𝓝 (duhamelIntegrand K F q.1 q.2)) := by
    simpa only [η, map_comap_subtype_coe hD] using hmap
  have hpairs : ∀ᵐ q ∂ρ,
      Tendsto (fun n => duhamelIntegrand K (f n) q.1 q.2) atTop
        (𝓝 (duhamelIntegrand K F q.1 q.2)) := by
    filter_upwards [(ae_restrict_iff' hD).mp hrestricted] with q hq
    by_cases hqm : q ∈ boundedSourcePairSet Ω γ
    · exact hq hqm
    · have hz (g : KineticPoint d → ℝ) : duhamelIntegrand K g q.1 q.2 = 0 := by
        unfold duhamelIntegrand
        exact dite_eq_right hqm
      simpa only [hz] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hstarts := Measure.ae_ae_of_ae_prod hpairs
  filter_upwards [hstarts, hfloor] with p hp hpa
  have hi := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((measurable_duhamelIntegrand K hΩ hγ (f n) (hf n)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
    (integrable_const C) (fun n => Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]
      exact abs_duhamelIntegrand_le K (f n) C hC (hb n) p r) hp
  have he (g : KineticPoint d → ℝ) := duhamelPotential_eq_integral_window K g p (T := T) hpa
  simpa only [Function.comp_apply, id_eq, ← he] using hi
end

section
open scoped ENNReal ProbabilityTheory
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- The past moving cylinder in product coordinates used by the source-action measure. -/
def boundedSourcePast (Ω : Set (Vec d)) (γ : ℝ → Vec d) (T : ℝ) :
    Set (ℝ × EvolutionAmbientState d) :=
  {q | q.1 < T ∧ q.2.1 ∈ movingDomain Ω γ q.1}

/-- The source past set is Borel. -/
theorem measurableSet_boundedSourcePast (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (T : ℝ) : MeasurableSet (boundedSourcePast Ω γ T) := by
  have ht : MeasurableSet {q : ℝ × EvolutionAmbientState d | q.1 < T} :=
    measurableSet_lt measurable_fst measurable_const
  have hp : MeasurableSet {q : ℝ × EvolutionAmbientState d | q.2.1 - γ q.1 ∈ Ω} :=
    hΩ.preimage (measurable_snd.fst.sub (hγ.measurable.comp measurable_fst))
  convert ht.inter hp using 1
  ext q
  simp only [boundedSourcePast, mem_ofPred_eq, mem_inter_iff, movingDomain,
    mem_translateSet_iff_sub_mem]

/-- An open moving domain gives an open past cylinder in product coordinates. -/
theorem isOpen_boundedSourcePast (hΩ : IsOpen Ω) (hγ : Continuous γ) (T : ℝ) :
    IsOpen (boundedSourcePast Ω γ T) := by
  have ht : IsOpen {q : ℝ × EvolutionAmbientState d | q.1 < T} :=
    isOpen_lt continuous_fst continuous_const
  have hp : IsOpen {q : ℝ × EvolutionAmbientState d | q.2.1 - γ q.1 ∈ Ω} :=
    hΩ.preimage (continuous_snd.fst.sub (hγ.comp continuous_fst))
  convert ht.inter hp using 1
  ext q
  simp only [boundedSourcePast, mem_ofPred_eq, mem_inter_iff, movingDomain,
    mem_translateSet_iff_sub_mem]

/-- The source-action measure retains the terminal support of the master kernel. -/
theorem boundedSourceActionMeasure_compl_past (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (a T : ℝ) :
    boundedSourceActionMeasure K ν a T (boundedSourcePast Ω γ T)ᶜ = 0 := by
  let ρ := ν.prod (volume.restrict (Ioo a T))
  let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
  let κ := boundedSourcePairKernel K
  have : ProbabilityTheory.IsFiniteKernel κ := by
    dsimp only [κ, boundedSourcePairKernel]
    infer_instance
  have hD := measurableSet_boundedSourcePairSet hΩ hγ
  have hU := measurableSet_boundedSourcePast hΩ hγ T
  have hr : ∀ᵐ q ∂ρ, q.2 ∈ Ioo a T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
      (Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo)
  have hrη : ∀ᵐ q ∂η, q.1.2 ∈ Ioo a T := by
    have hmapped : ∀ᵐ q ∂Measure.map Subtype.val η, q.2 ∈ Ioo a T := by
      dsimp only [η]
      rw [map_comap_subtype_coe hD]
      exact ae_restrict_of_ae hr
    exact ae_of_ae_map (p := fun q : KineticPoint d × ℝ => q.2 ∈ Ioo a T)
      measurable_subtype_coe.aemeasurable hmapped
  have houtput : ∀ᵐ q ∂η.compProd κ,
      boundedSourceOutput q ∈ boundedSourcePast Ω γ T := by
    apply (Measure.ae_compProd_iff (hU.preimage measurable_boundedSourceOutput)).2
    filter_upwards [hrη] with q hq
    have hstate : ∀ᵐ w ∂κ q,
        w ∈ evolutionStateSet Ω γ q.1.2 := by
      change ∀ᵐ w ∂K.master (boundedSourcePairQuery q),
        w ∈ evolutionStateSet Ω γ q.1.2
      rw [← K.terminal_support (boundedSourcePairQuery q)]
      exact ae_restrict_mem (measurableSet_evolutionStateSet hΩ _)
    filter_upwards [hstate] with w hw
    exact ⟨hq.2, hw.1⟩
  change (Measure.map boundedSourceOutput (η.compProd κ)) _ = 0
  rw [measure_eq_zero_iff_ae_notMem]
  simpa only [Set.mem_compl_iff, not_not] using
    (ae_map_iff (p := fun q => q ∈ boundedSourcePast Ω γ T)
      measurable_boundedSourceOutput.aemeasurable hU).2 houtput
end

section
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
  have hint : Integrable (fun q => max (Λ q) 0) :=
    (hΛ.max continuous_const).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun r : ℝ => max r 0) (max_self 0))
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint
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
theorem integral_sourcePositiveMeasure (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Measurable Λ) (f : ℝ × EvolutionAmbientState d → ℝ) :
    (∫ q, f q ∂sourcePositiveMeasure Λ) = ∫ q, max (Λ q) 0 * f q := by
  unfold sourcePositiveMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((hΛ.max measurable_const).ennreal_ofReal)
    (Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]

/-- A starting-coordinate weight integrates by the literal coordinate permutation. -/
theorem integral_sourcePositiveStartMeasure (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Measurable Λ) (f : KineticPoint d → ℝ) (hf : Measurable f) :
    (∫ p, f p ∂sourcePositiveStartMeasure Λ) =
      ∫ q, max (Λ q) 0 * f ⟨q.1, q.2.1, q.2.2⟩ := by
  unfold sourcePositiveStartMeasure
  rw [integral_map (KineticPoint.measurable_equivProd_symm d).aemeasurable
    hf.aestronglyMeasurable]
  exact integral_sourcePositiveMeasure Λ hΛ _

/-- The finite-window source action is Borel as a function of starting point. -/
theorem measurable_duhamel_window {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (g : KineticPoint d → ℝ) (hg : Measurable g) (a T : ℝ) :
    Measurable (fun p => ∫ r in Ioo a T, duhamelIntegrand K g p r) :=
  ((measurable_duhamelIntegrand K hΩ hγ g hg).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo a T))).measurable

/-- Compact-test source weights reproduce the weighted Duhamel window integral. -/
theorem integral_boundedSourceAction_positive_weight
    {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ)
    (hc : HasCompactSupport Λ) (a T : ℝ)
    (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M) :
    (∫ q, g ⟨q.1, q.2.1, q.2.2⟩
      ∂boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T) =
      ∫ q, max (Λ q) 0 *
        (∫ r in Ioo a T, duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r) := by
  have := sourcePositiveStartMeasure_isFinite Λ hΛ hc
  rw [integral_boundedSourceActionMeasure K hΩ hγ _ a T g hg M hM hb]
  exact integral_sourcePositiveStartMeasure Λ hΛ.measurable _
    (measurable_duhamel_window K hΩ hγ g hg a T)

/-- A compact test's lower time bound identifies its action with the Duhamel potential. -/
theorem integral_boundedSourceAction_positive_potential
    {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ)
    (hc : HasCompactSupport Λ) (a T : ℝ) (hfloor : ∀ q, Λ q ≠ 0 → a ≤ q.1)
    (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M) :
    (∫ q, g ⟨q.1, q.2.1, q.2.2⟩
      ∂boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T) =
      ∫ q, max (Λ q) 0 * duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ := by
  rw [integral_boundedSourceAction_positive_weight K hΩ hγ Λ hΛ hc a T g hg M hM hb]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  change max (Λ q) 0 *
    (∫ r in Ioo a T, duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r) =
      max (Λ q) 0 * duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩
  by_cases hq : Λ q = 0
  · simp only [hq, max_self, zero_mul]
  · rw [duhamelPotential_eq_integral_window K g ⟨q.1, q.2.1, q.2.2⟩ (hfloor q hq)]
end

section
open scoped ENNReal
variable {d : ℕ}

/-- A measurable function bounded on a compact test's support is integrable with that weight. -/
theorem integrable_compact_weight_bounded
    (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ)
    (hc : HasCompactSupport Λ) (f : ℝ × EvolutionAmbientState d → ℝ)
    (hf : Measurable f) (C : ℝ) (_hC : 0 ≤ C)
    (hb : ∀ q, Λ q ≠ 0 → |f q| ≤ C) : Integrable (fun q => Λ q * f q) := by
  have hi : Integrable (fun q => C * ‖Λ q‖) :=
    (hΛ.integrable_of_hasCompactSupport hc).norm.const_mul C
  apply hi.mono' (hΛ.measurable.mul hf).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro q
  change ‖Λ q * f q‖ ≤ C * ‖Λ q‖
  rw [norm_mul, Real.norm_eq_abs (f q)]
  by_cases hq : Λ q = 0
  · simp only [hq, norm_zero, zero_mul, mul_zero, le_refl]
  · exact (mul_le_mul_of_nonneg_left (hb q hq) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Positive-part weights remain continuous with compact support. -/
theorem positive_weight_compact (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) :
    Continuous (fun q => max (Λ q) 0) ∧ HasCompactSupport (fun q => max (Λ q) 0) :=
  ⟨hΛ.max continuous_const, hc.comp_left (g := fun r : ℝ => max r 0) (max_self 0)⟩

/-- Positive and negative compact weights recover the signed weighted integral. -/
theorem integral_positive_negative_weight_sub
    (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ)
    (hc : HasCompactSupport Λ) (f : ℝ × EvolutionAmbientState d → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ q, Λ q ≠ 0 → |f q| ≤ C) :
    (∫ q, max (Λ q) 0 * f q) - (∫ q, max (-Λ q) 0 * f q) = ∫ q, Λ q * f q := by
  obtain ⟨hpcont, hpcomp⟩ := positive_weight_compact Λ hΛ hc
  obtain ⟨hncont, hncomp⟩ := positive_weight_compact (fun q => -Λ q) hΛ.neg hc.neg
  have hp : Integrable (fun q => max (Λ q) 0 * f q) :=
    integrable_compact_weight_bounded _ hpcont hpcomp f hf C hC (fun q hq => by
      apply hb q
      intro hz
      exact hq (by simp only [hz, max_self]))
  have hn : Integrable (fun q => max (-Λ q) 0 * f q) :=
    integrable_compact_weight_bounded _ hncont hncomp f hf C hC (fun q hq => by
      apply hb q
      intro hz
      exact hq (by simp only [hz, neg_zero, max_self]))
  rw [← integral_sub hp hn]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  change max (Λ q) 0 * f q - max (-Λ q) 0 * f q = Λ q * f q
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
