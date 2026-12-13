module

public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierOccupation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Green-measure integral calculus on the slab

* `firstMarginal_startingPosition`: the velocity marginal of the master kernel does not depend
  on the starting transported coordinate (translation covariance).
* `green_integral`: for a bounded complex Borel `f` supported in the slab `T < τ < 2T`,
  `∫ f dΓ = ∫_τ ∫_μ ∫_{master(σ₀→σ₀+τ)} f(τ,·)`.  The Green measure is identified with the explicit
  kernel-product measure by uniqueness (`existsUnique_greenMeasure`).
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal ProbabilityTheory

/-- The first marginal of the master kernel is independent of the starting `z` (case W). -/
theorem firstMarginal_startingPosition {d}
    K
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    σ τ hστ v z :
    K.firstMarginal (wholeSpaceQuery σ τ hστ v z) =
      K.firstMarginal (wholeSpaceQuery σ τ hστ v 0) := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ τ hστ v 0).property.2⟩
  have hq : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ
      (evolutionStateShift (wholeSpace d) (fun _ => 0) σ z p) = wholeSpaceQuery σ τ hστ v z := by
    apply Subtype.ext
    simp [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
      wholeSpaceQuery, p]
  have hp : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ p =
      wholeSpaceQuery σ τ hστ v 0 := rfl
  have hmt := master_translation (Ω := wholeSpace d) MeasurableSet.univ K hcov
    σ τ hστ p z
  rw [hq] at hmt
  rw [hp] at hmt
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.fst_apply, ← hmt,
    Measure.map_map measurable_fst (measurable_evolutionAmbientStateShift z)]
  rfl

section
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d} (K : MovingFiberKernel Ω γ) (σ₀ : ℝ)
  (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ]

variable (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ) {T : ℝ} (hT : 0 < T)
  (f : GreenCarrier d → ℂ) (hf : Measurable f) (hfb : ∀ p, ‖f p‖ ≤ 1)
  (hsupp : ∀ p, p ∉ slabSet T → f p = 0)
include hΓ hT hf hfb hsupp

/-- **Green integral calculus.**  For bounded complex Borel `f` supported in the slab,
`∫ f dΓ = ∫_τ ∫_μ ∫_{master (σ₀ → σ₀ + τ)} f(τ, ·)`. -/
theorem green_integral :
    ∫ p, f p ∂Γ = ∫ τ, (∫ p, (∫ w, f (τ, w) ∂K.master (elapsedQuery σ₀ p τ)) ∂μ)
      ∂elapsedVolume ⊤ := by
  have hint := by
    have hfin :=
      (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
        (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)
    have hi : Integrable ((slabSet (d := d) T).indicator (fun _ => (1 : ℝ))) Γ :=
      (integrable_indicator_iff (measurableSet_slabSet T)).2 (integrableOn_const hfin.ne)
    refine Integrable.mono' hi hf.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => ?_))
    by_cases hp : p ∈ slabSet T
    · simpa [Set.indicator_of_mem hp] using hfb p
    · simp [hsupp p hp, Set.indicator_of_notMem hp]
  have hι : Measurable (fun q : (EvolutionState Ω γ σ₀ × ElapsedTime ⊤) × EvolutionAmbientState d =>
      (q.1.2, q.2)) := by fun_prop
  set Ξ := (μ.prod (elapsedVolume ⊤)).compProd (elapsedKernel K σ₀ ⊤) with hΞ
  rw [(existsUnique_greenMeasure K σ₀ ⊤ (by simp) μ).unique hΓ (compProd_isGreenMeasure K σ₀ ⊤ μ)] at hint ⊢
  rw [integral_map hι.aemeasurable hf.aestronglyMeasurable]
  have hint' : Integrable (fun q : (EvolutionState Ω γ σ₀ × ElapsedTime ⊤) ×
      EvolutionAmbientState d => f (q.1.2, q.2)) Ξ :=
    (integrable_map_measure hf.aestronglyMeasurable hι.aemeasurable).1 hint
  have hfk : ProbabilityTheory.IsFiniteKernel (elapsedKernel K σ₀ ⊤) := by
    unfold elapsedKernel; infer_instance
  rw [Measure.integral_compProd hint']
  -- inner function on the product of source states and elapsed times
  set G : EvolutionState Ω γ σ₀ × ElapsedTime ⊤ → ℂ :=
    fun a => ∫ w, f (a.2, w) ∂elapsedKernel K σ₀ ⊤ a with hG
  have hGm : StronglyMeasurable G := by
    exact ((hf.comp hι).stronglyMeasurable).integral_kernel_prod_right'
  have hGb : ∀ a, ‖G a‖ ≤ (slabTimeSet T).indicator (fun _ => 1) a.2 := by
    intro a
    by_cases ha : a.2 ∈ slabTimeSet T
    · rw [Set.indicator_of_mem ha]
      calc ‖G a‖ ≤ ∫ w, ‖f (a.2, w)‖ ∂elapsedKernel K σ₀ ⊤ a := norm_integral_le_integral_norm _
        _ ≤ ∫ w, (1 : ℝ) ∂elapsedKernel K σ₀ ⊤ a :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall (fun w => norm_nonneg _))
              (integrable_const _) (Filter.Eventually.of_forall (fun w => hfb _))
        _ ≤ 1 := by
            have : elapsedKernel K σ₀ ⊤ a univ ≤ 1 := K.mass_le_one _
            simp
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    · rw [Set.indicator_of_notMem ha]
      have : ∀ w, f (a.2, w) = 0 := fun w => hsupp _ ha
      simp [hG, this]
  have hGi : Integrable G (μ.prod (elapsedVolume ⊤)) := by
    have hfinT : (μ.prod (elapsedVolume ⊤)) (univ ×ˢ slabTimeSet T) < ⊤ := by
      rw [Measure.prod_prod, elapsedVolume_slabTimeSet hT]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
    refine Integrable.mono' ?_ hGm.aestronglyMeasurable (Filter.Eventually.of_forall hGb)
    have : (fun a : EvolutionState Ω γ σ₀ × ElapsedTime ⊤ =>
        (slabTimeSet T).indicator (fun _ => 1) a.2) =
        (univ ×ˢ slabTimeSet T : Set _).indicator (fun _ => (1 : ℝ)) := by
      funext a; by_cases ha : a.2 ∈ slabTimeSet T <;> simp [Set.indicator, ha]
    rw [this]
    exact (integrable_indicator_iff (MeasurableSet.univ.prod (measurableSet_slabTimeSet T))).2
      (integrableOn_const hfinT.ne)
  rw [integral_prod_symm G hGi]
  rfl

end

/-!
# The `(τ, w)`-marginal on the slab (first sentence of Lemma 5.1, (5.1))

From the Proposition 4.2 conclusion (premise `ParabolicOccupationConclusion`) with `ρ` the velocity
marginal of `μ` and `S = 2T`: the `(τ,w)`-marginal of `Γ` on `T < τ < 2T` has a density with
`L^γ` norm at most `C_γ 2^{β_γ} M T^{β_γ}`.
-/

section
variable {d : ℕ}

/-- `L^γ` norms of a time-shifted occupation density on the slab. -/
lemma eLpNorm_slabShift_le (g : ℝ × PDE.Vec d → ℝ) (hgm : Measurable g)
    (hgn : ∀ q, 0 ≤ g q) (s T S γ Cn : ℝ) (hT : 0 ≤ T) (hs : 0 ≤ T - s) (hTS : 2 * T - s ≤ S)
    (hbound : eLpNorm g (ENNReal.ofReal γ)
      (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (PDE.Vec d)))) ≤ ENNReal.ofReal Cn) :
    eLpNorm (fun y => ENNReal.ofReal (g (slabShift d s y))) (ENNReal.ofReal γ) (slabBase d T) ≤
      ENNReal.ofReal Cn := by
  have hemb := measurableEmbedding_slabShift d s
  have h1 : eLpNorm (fun y => ENNReal.ofReal (g (slabShift d s y))) (ENNReal.ofReal γ)
      (slabBase d T) = eLpNorm g (ENNReal.ofReal γ) ((slabBase d T).map (slabShift d s)) := by
    rw [hemb.eLpNorm_map_measure]
    refine eLpNorm_congr_enorm_ae (ENNReal.measurable_ofReal.comp (hgm.comp hemb.measurable)).aestronglyMeasurable
      (hgm.comp hemb.measurable).aestronglyMeasurable (Filter.Eventually.of_forall (fun y => ?_))
    rw [Function.comp_apply, enorm_eq_self, Real.enorm_of_nonneg (hgn _)]
  rw [h1, map_slabBase_slabShift d T s hT]
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) hbound
  intro q hq
  grind

/-- Slab mass of the Green measure in terms of the occupation kernel of the velocity marginal. -/
theorem green_slab_marginal_eq
    K
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    σ₀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    T {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K σ₀ τ.1 v {w | (τ, w) ∈ E}
        ∂elapsedVolume ⊤) ∂μ.map (fun p => p.1.1) := by
  have hSEm : MeasurableSet
      {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := (hE.preimage (by fun_prop)).inter (measurableSet_slabSet T)
  have hmapm : Measurable (fun p : EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) σ₀ =>
      p.1.1) := measurable_fst.comp measurable_subtype_coe
  rw [← lintegral_indicator_one hSEm, hΓ _ (measurable_one.indicator hSEm),
    lintegral_map ((show Measurable (fun v : PDE.Vec d => ∫⁻ τ in slabTimeSet T, occupationKernel K σ₀ (τ.1 - 0) v {w | (τ, w) ∈ E} ∂elapsedVolume ⊤) from by
        have hE' : MeasurableSet {z : (PDE.Vec d × ElapsedTime ⊤) × PDE.Vec d | (z.1.2, z.2) ∈ E} :=
          hE.preimage (by fun_prop)
        exact (measurable_occupationKernel_sectionGen K σ₀
          (f := fun x : PDE.Vec d × ElapsedTime ⊤ => x.2.1 - 0) (u := fun x => x.1)
          (by fun_prop) (by fun_prop) hE').lintegral_prod_right') |> fun h => by simpa using h) hmapm]
  refine lintegral_congr (fun p => ?_)
  rw [← lintegral_indicator (measurableSet_slabTimeSet T)]
  refine lintegral_congr (fun τ => ?_)
  by_cases hτ : τ ∈ slabTimeSet T
  · rw [indicator_of_mem hτ]
    have hsec : MeasurableSet {w' : PDE.Vec d | (τ, w') ∈ E} := measurable_prodMk_left hE
    have hfun : (fun w =>
        {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}.indicator
          (1 : GreenCarrier d → ℝ≥0∞) (τ, w)) =
        {w : EvolutionAmbientState d | w.1 ∈ {w' : PDE.Vec d | (τ, w') ∈ E}}.indicator
          (1 : EvolutionAmbientState d → ℝ≥0∞) := by
      funext w
      by_cases h : (τ, w.1) ∈ E
      · have h1 : (τ, w) ∈ {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} :=
          ⟨h, hτ.1, hτ.2⟩
        have h2 : w ∈ {w : EvolutionAmbientState d | w.1 ∈ {w' : PDE.Vec d | (τ, w') ∈ E}} := h
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        rfl
      · have h1 : (τ, w) ∉ {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} :=
          fun h' => h h'.1
        have h2 : w ∉ {w : EvolutionAmbientState d | w.1 ∈ {w' : PDE.Vec d | (τ, w') ∈ E}} := h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hli := lintegral_indicator_one (μ := K.master (elapsedQuery σ₀ p τ))
      (s := {w : EvolutionAmbientState d | w.1 ∈ {w' : PDE.Vec d | (τ, w') ∈ E}})
      (measurable_fst hsec)
    rw [hfun, hli, ← K.firstMarginal_apply _ {w' : PDE.Vec d | (τ, w') ∈ E} hsec]
    have hq : elapsedQuery σ₀ p τ =
        wholeSpaceQuery σ₀ (σ₀ + τ.1) (le_add_of_nonneg_right τ.2.1.le) p.1.1 p.1.2 := rfl
    rw [hq, firstMarginal_startingPosition K hcov, occupationKernel_of_nonneg K σ₀ τ.1 τ.2.1.le]
  · rw [indicator_of_notMem hτ]
    exact (lintegral_congr (fun w => Set.indicator_of_notMem (fun h => hτ ⟨h.2.1, h.2.2⟩) _)).trans lintegral_zero

lemma one_le_slabGamma0 (hd : 0 < d) : 1 ≤ slabGamma0 d := by
  unfold slabGamma0
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ this]
  linarith

end

/-- The `ofReal` arithmetic of the marginal bound. -/
lemma ofReal_marginal_bound (C a M b : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (T : ℝ) (hT : 0 ≤ T)
    (β : ℝ) (hb : b = (2 * T) ^ β) (ha : a = (2 : ℝ) ^ β) :
    ENNReal.ofReal (C * M * b) =
      ENNReal.ofReal (C * a) * ENNReal.ofReal M * ENNReal.ofReal (T ^ β) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [hb, ha, Real.mul_rpow h2 hT, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
    (by positivity)]
  congr 1
  ring

/-- **Lemma 5.1, first sentence ((5.1)).**  The `(τ,w)`-marginal of the Green
measure on `T < τ < 2T` has a density with `‖g‖_{L^γ} ≤ C_γ 2^{β_γ} M T^{β_γ}`. -/
theorem slab_marginal_density {d} (hd : 0 < d)
    K
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    C (hocc : OccupationBoundedBy K C)
    σ₀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T} (hT : 0 < T) :
    ∃ g, Measurable g ∧
      (∀ E : Set (SlabBase d), MeasurableSet E →
        Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} = ∫⁻ y in E, g y ∂slabBase d T) ∧
      ∀ γ, 1 ≤ γ → γ ≤ slabGamma0 d →
        eLpNorm g (ENNReal.ofReal γ) (slabBase d T) ≤
          ENNReal.ofReal (C γ * 2 ^ slabBeta d γ) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ) := by
  have hmapm : Measurable (fun p : EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) σ₀ =>
      p.1.1) := measurable_fst.comp measurable_subtype_coe
  have : IsFiniteMeasure (μ.map (fun p => p.1.1)) := Measure.isFiniteMeasure_map _ _
  obtain ⟨g, hg, hnorm⟩ := hocc.2 (μ.map (fun p => p.1.1)) σ₀ (2 * T) (by linarith)
  refine ⟨fun y => ENNReal.ofReal (g (slabShift d 0 y)), ?_, ?_, ?_⟩
  · exact ENNReal.measurable_ofReal.comp (hg.1.comp (measurable_slabShift d 0))
  · intro E hE
    rw [green_slab_marginal_eq K hcov σ₀ μ Γ hΓ T hE]
    have := slab_occupation_identity K σ₀ 0 T (2 * T) hT.le hT (by linarith) (by linarith)
      (μ.map (fun p => p.1.1)) g hg (by
        have := (hnorm 1 le_rfl (one_le_slabGamma0 hd)).1
        rw [ENNReal.ofReal_one] at this
        exact memLp_one_iff_integrable.1 this) hE
    simp only [sub_zero] at this
    exact this.symm
  · intro γ hγ1 hγ2
    obtain ⟨hmem, hbd⟩ := hnorm γ hγ1 hγ2
    set Cn : ℝ := C γ * ((μ.map (fun p => p.1.1)) univ).toReal * (2 * T) ^ slabBeta d γ with hCn_def
    have := eLpNorm_slabShift_le g hg.1 hg.2.1 0 T (2 * T) γ Cn hT.le (by linarith)
      (by linarith) (by
        rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
        exact ENNReal.ofReal_le_ofReal hbd)
    refine this.trans (le_of_eq ?_)
    rw [hCn_def, Measure.map_apply hmapm MeasurableSet.univ, preimage_univ]
    rw [ofReal_marginal_bound (C γ) (2 ^ slabBeta d γ) (μ univ).toReal
      ((2 * T) ^ slabBeta d γ) (hocc.1 γ hγ1 hγ2) ENNReal.toReal_nonneg T hT.le (slabBeta d γ) rfl rfl,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

end HypoellipticAleksandrov.KineticAleksandrov.Green

/-!
# The evolved complex measure `η` and its total variation

Abstract measure theory behind the half-time evolution of Lemma 5.1: for a finite measure
`μ` on `X`, a finite kernel `κ : X → Y`, a unimodular measurable phase `ph : Y → ℂ` and a
measurable `π : Y → Z`, the complex measure `η = (((μ ⊗ₘ κ).snd).withDensityᵥ ph).map π` on `Z`
satisfies
* `‖∫ h dη‖ ≤ ∫ ‖h‖ d|η|` and `∫ᵛ h dη = ∫_μ ∫_{κ x} ph(y) h(π y)` for bounded Borel `h`;
* `|η|(Z) ≤ μ(X) · δ` whenever every fibre measure `((κ x).withDensityᵥ ph).map π` has total
  variation at most `δ`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal ProbabilityTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The complex measure of the half-time evolution. -/
def evolvedMeasure (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y) (ph : Y → ℂ) (π : Y → Z) :
    VectorMeasure Z ℂ :=
  (((μ ⊗ₘ κ).snd).withDensityᵥ ph).map π

/-- The fibre measure at `x`. -/
def fibreMeasure (κ : ProbabilityTheory.Kernel X Y) (ph : Y → ℂ) (π : Y → Z) (x : X) :
    VectorMeasure Z ℂ :=
  ((κ x).withDensityᵥ ph).map π

variable (μ : Measure X) [IsFiniteMeasure μ] (κ : ProbabilityTheory.Kernel X Y)
  [ProbabilityTheory.IsFiniteKernel κ] (ph : Y → ℂ) (π : Y → Z)

/-- Integrals against the second marginal of a kernel product. -/
lemma integral_snd_compProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Y → E) (hf : Integrable f (μ ⊗ₘ κ).snd) :
    ∫ y, f y ∂(μ ⊗ₘ κ).snd = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have hsnd : Measurable (Prod.snd : X × Y → Y) := measurable_snd
  have hf' : Integrable (fun p : X × Y => f p.2) (μ ⊗ₘ κ) := (integrable_map_measure hf.aestronglyMeasurable hsnd.aemeasurable).1 hf
  rw [Measure.snd, integral_map hsnd.aemeasurable hf.aestronglyMeasurable, Measure.integral_compProd hf']

section
variable (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) (hπ : Measurable π) (h : Z → ℂ)
  (hh : Measurable h) (hb : ∃ C : ℝ, ∀ z, ‖h z‖ ≤ C)
include hph hph1 hπ hh hb

/-- Pairing of bounded Borel `h` with `η`, as an iterated kernel integral. -/
lemma evolved_integral :
    (∫ᵛ z, h z ∂[ContinuousLinearMap.mul ℝ ℂ; evolvedMeasure μ κ ph π]) =
      ∫ x, ∫ y, h (π y) * ph y ∂κ x ∂μ := by
  set Λ : Measure Y := (μ ⊗ₘ κ).snd with hΛ
  have hi : Integrable (fun y => h (π y)) Λ := by
    obtain ⟨C, hC⟩ := hb
    exact Integrable.mono' (integrable_const C) (hh.comp hπ).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => hC (π y)))
  have hiv : (Λ.withDensityᵥ ph).Integrable (h ∘ π) := by
    simpa [VectorMeasure.Integrable, (variation_density_one Λ ph hph hph1), Function.comp_def] using hi
  unfold evolvedMeasure
  rw [VectorMeasure.integral_map hπ hh.aestronglyMeasurable hiv,
    integral_density_one Λ ph hph hph1 _ hi]
  exact integral_snd_compProd μ κ (fun y => h (π y) * ph y)
    (hi.mul_bdd hph.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => (hph1 y).le)))

/-- `‖∫ h dη‖ ≤ ∫ ‖h‖ d|η|`. -/
lemma evolved_integral_enorm_le :
    ‖∫ x, ∫ y, h (π y) * ph y ∂κ x ∂μ‖ₑ ≤ ∫⁻ z, ‖h z‖ₑ ∂(evolvedMeasure μ κ ph π).variation := by
  rw [← evolved_integral μ κ ph π hph hph1 hπ h hh hb]
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  have : ‖(ContinuousLinearMap.mul ℝ ℂ)‖ₑ ≤ 1 := by simp
  calc _ ≤ 1 * ∫⁻ z, ‖h z‖ₑ ∂(evolvedMeasure μ κ ph π).variation := by gcongr
    _ = _ := one_mul _

end

lemma integrable_phase_finite {W : Type*} [MeasurableSpace W] (ν : Measure W) [IsFiniteMeasure ν]
    (ph : W → ℂ) (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) : Integrable ph ν :=
  Integrable.mono' (integrable_const 1) hph.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun w => (hph1 w).le))

section
variable (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1)
include hph hph1

section
variable (hπ : Measurable π)
include hπ

lemma fibreMeasure_apply
    (x : X) {t : Set Z} (ht : MeasurableSet t) :
    fibreMeasure κ ph π x t = ∫ y, (π ⁻¹' t).indicator ph y ∂κ x := by
  unfold fibreMeasure
  rw [VectorMeasure.map_apply _ hπ ht, withDensityᵥ_apply (integrable_phase_finite _ ph hph hph1)
    (hπ ht), integral_indicator (hπ ht)]

/-- **Mass of `|η|`.**  If every fibre has total variation at most `δ`, so does `η` up to `μ(X)`. -/
lemma evolved_variation_le
    (δ : ℝ≥0∞) (hδ : ∀ x, (fibreMeasure κ ph π x).variation univ ≤ δ) :
    (evolvedMeasure μ κ ph π).variation univ ≤ μ univ * δ := by
  refine le_of_forall_lt (fun a ha => ?_)
  obtain ⟨P, hPs, hPd, hPm, hsum⟩ :=
    (evolvedMeasure μ κ ph π).exists_lt_sum_of_lt_variation MeasurableSet.univ ha
  have hfib : ∀ t ∈ P, Measurable (‖fibreMeasure κ ph π · t‖ₑ) := by
    intro t ht
    have h1 :=
      fun x => fibreMeasure_apply κ ph π hph hph1 hπ x (hPm t ht)
    simp_rw [h1]
    exact ((((hph.indicator (hπ (hPm t ht))).comp measurable_snd).stronglyMeasurable).integral_kernel_prod_right' (κ := κ)).measurable.enorm
  have hle : ∀ t ∈ P, ‖evolvedMeasure μ κ ph π t‖ₑ ≤ ∫⁻ x, ‖fibreMeasure κ ph π x t‖ₑ ∂μ := by
    intro t ht
    rw [show evolvedMeasure μ κ ph π t = ∫ x, ∫ y, (π ⁻¹' t).indicator ph y ∂κ x ∂μ from by
        have ht₀ := hPm t ht
        unfold evolvedMeasure
        rw [VectorMeasure.map_apply _ hπ ht₀, withDensityᵥ_apply (integrable_phase_finite _ ph hph hph1)
          (hπ ht₀), ← integral_indicator (hπ ht₀)]
        refine integral_snd_compProd μ κ _ ?_
        exact (integrable_phase_finite _ ph hph hph1).indicator (hπ ht₀)]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr (fun x => ?_)
    rw [fibreMeasure_apply κ ph π hph hph1 hπ x (hPm t ht)]
  calc a < ∑ t ∈ P, ‖evolvedMeasure μ κ ph π t‖ₑ := hsum
    _ ≤ ∑ t ∈ P, ∫⁻ x, ‖fibreMeasure κ ph π x t‖ₑ ∂μ := Finset.sum_le_sum hle
    _ = ∫⁻ x, ∑ t ∈ P, ‖fibreMeasure κ ph π x t‖ₑ ∂μ :=
        (lintegral_finsetSum' P (fun t ht => (hfib t ht).aemeasurable)).symm
    _ ≤ ∫⁻ _x, δ ∂μ := by
        refine lintegral_mono (fun x => ?_)
        exact (VectorMeasure.le_variation (fibreMeasure κ ph π x) MeasurableSet.univ hPs hPd).trans
          (hδ x)
    _ = μ univ * δ := by rw [lintegral_const, mul_comm]

end

/-- The variation measure of `η` is finite. -/
lemma evolved_variation_finite :
    IsFiniteMeasure (evolvedMeasure μ κ ph π).variation := by
  have hle : (evolvedMeasure μ κ ph π).variation ≤ ((μ ⊗ₘ κ).snd).map π := by
    refine VectorMeasure.variation_map_le.trans ?_
    rw [variation_density_one _ ph hph hph1]
  have : IsFiniteMeasure (((μ ⊗ₘ κ).snd).map π) := inferInstance
  exact isFiniteMeasure_of_le _ hle

end

end HypoellipticAleksandrov.KineticAleksandrov.Green

/-!
# Lemma 5.1: domination of the Fourier marginal

Half-time evolution `η_T^ξ` of `μ` (velocity Fourier measure at time `σ₀ + T/2`) and the domination
`|∫_{T<τ<2T} e^{-iξ·z} Φ(τ,w) dΓ| ≤ ∫_T^{2T} ∫ |Φ| g(τ - T/2, w)`, where `g` is the occupation
density of `|η_T^ξ|`.  Only composition and translation covariance of the kernel and the total
variation domination are used.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal ProbabilityTheory

variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))

section
variable (d : ℕ)

/-- Initial phase `e^{-iξ·z₁}` at the half time. -/
def halfPhase (ξ : PDE.Vec d) (r : ℝ) :
    EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) r → ℂ :=
  fun w => fourierPhase ξ 0 w.1

/-- Velocity coordinate of a half-time state. -/
def halfVelocity (r : ℝ) :
    EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) r → PDE.Vec d := fun w => w.1.1

end

section
variable (ξ : PDE.Vec d) (r : ℝ)

lemma measurable_halfPhase : Measurable (halfPhase d ξ r) :=
  (continuous_fourierPhase ξ 0).measurable.comp measurable_subtype_coe

lemma norm_halfPhase (w) : ‖halfPhase d ξ r w‖ = 1 :=
  norm_fourierPhase ξ 0 w.1

end

lemma measurable_halfVelocity (r : ℝ) : Measurable (halfVelocity d r) :=
  measurable_fst.comp measurable_subtype_coe

/-- The half-time fibre kernel. -/
def halfKernel (σ₀ r : ℝ) (hσr : σ₀ ≤ r) :
    ProbabilityTheory.Kernel (EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) σ₀)
      (EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) r) :=
  K.fiberKernel MeasurableSet.univ σ₀ r hσr

instance halfKernel_isFiniteKernel (σ₀ r : ℝ) (hσr : σ₀ ≤ r) :
    ProbabilityTheory.IsFiniteKernel (halfKernel K σ₀ r hσr) :=
  fiberKernel_isFiniteKernel K MeasurableSet.univ σ₀ r hσr

section
variable (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
include hcov

/-- The displacement phase integrated over a `v`-slab: `e^{-iξ·z}` times the Fourier kernel. -/
lemma master_phase_integral
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v z : PDE.Vec d) {E : Set (PDE.Vec d)} (hE : MeasurableSet E) :
    ∫ w, (E ×ˢ (univ : Set (PDE.Vec d))).indicator (fourierPhase ξ 0) w
        ∂K.master (wholeSpaceQuery σ τ hστ v z) =
      fourierPhase ξ 0 (v, z) * fourierKernel K σ τ hστ ξ v E := by
  rw [← fourierKernel_eq_startingPosition K hcov σ τ hστ ξ v z,
    fourierProjection_spec K (wholeSpaceQuery σ τ hστ v z) ξ E hE, ← integral_const_mul,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
  by_cases hw : w ∈ E ×ˢ univ
  · simp only [Set.indicator_of_mem hw]
    exact fourierPhase_factor ξ 0 (v, z) w
  · simp only [Set.indicator_of_notMem hw]

section
variable (σ₀ r : ℝ) (hσr : σ₀ ≤ r) (ξ : PDE.Vec d)
  (x : EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) σ₀)

/-- Each fibre of the half-time evolution has the total variation of the Fourier kernel. -/
lemma fibreMeasure_variation_le :
    (fibreMeasure (halfKernel K σ₀ r hσr) (halfPhase d ξ r) (halfVelocity d r) x).variation univ ≤
      totalVariationNorm (fourierKernel K σ₀ r hσr ξ x.1.1) := by
  have hle : (fibreMeasure (halfKernel K σ₀ r hσr) (halfPhase d ξ r)
      (halfVelocity d r) x).variation ≤ (fourierKernel K σ₀ r hσr ξ x.1.1).variation := by
    refine VectorMeasure.variation_le_of_forall_enorm_le (fun E hE => ?_)
    have h1 : ‖fourierPhase ξ 0 x.1‖ₑ = 1 := by
      rw [← ofReal_norm, norm_fourierPhase]; simp
    have fibreMeasure_halfKernel :
      fibreMeasure (halfKernel K σ₀ r hσr) (halfPhase d ξ r) (halfVelocity d r) x E =
      fourierPhase ξ 0 x.1 * fourierKernel K σ₀ r hσr ξ x.1.1 E := by
      rw [fibreMeasure_apply _ _ _ (measurable_halfPhase ξ r) (norm_halfPhase ξ r)
        (measurable_halfVelocity r) x hE]
      let G := (E ×ˢ univ).indicator (fourierPhase ξ 0)
      have h1 : ∀ y : EvolutionState (wholeSpace d) (fun _ => 0) r,
          (halfVelocity d r ⁻¹' E).indicator (halfPhase d ξ r) y = G y.1 := by
        intro y
        by_cases hy : y.1.1 ∈ E
        · have h2 : y ∈ halfVelocity d r ⁻¹' E := hy
          have h3 : y.1 ∈ E ×ˢ univ := ⟨hy, mem_univ _⟩
          rw [Set.indicator_of_mem h2]
          simp [G, Set.indicator_of_mem h3]
          rfl
        · have h2 : y ∉ halfVelocity d r ⁻¹' E := hy
          have h3 : y.1 ∉ E ×ˢ univ := fun h => hy h.1
          rw [Set.indicator_of_notMem h2]
          simp [G, Set.indicator_of_notMem h3]
      simp_rw [h1]
      have h4 : ∫ y, G y.1 ∂(halfKernel K σ₀ r hσr) x =
          ∫ w, G w ∂K.master (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ₀ r hσr x) := by
        rw [← K.map_fiberKernel_eq_master MeasurableSet.univ σ₀ r hσr x,
          integral_map measurable_subtype_coe.aemeasurable
            ((continuous_fourierPhase ξ 0).measurable.indicator
              (hE.prod MeasurableSet.univ)).aestronglyMeasurable]
        rfl
      rw [h4]
      exact master_phase_integral K hcov σ₀ r hσr ξ x.1.1 x.1.2 hE
    rw [fibreMeasure_halfKernel, enorm_mul, h1, one_mul]
    exact VectorMeasure.enorm_measure_le_variation _ E
  exact Measure.le_iff.1 hle univ MeasurableSet.univ

end

end

/-- The phase `e^{-iξ·z'}` cut to the velocity set `E`. -/
def phaseSection (d : ℕ) (ξ : PDE.Vec d) (E : Set (PDE.Vec d)) : EvolutionAmbientState d → ℂ :=
  (E ×ˢ (univ : Set (PDE.Vec d))).indicator (fourierPhase ξ 0)

lemma norm_phaseSection_le (ξ : PDE.Vec d) (E : Set (PDE.Vec d)) (w : EvolutionAmbientState d) :
    ‖phaseSection d ξ E w‖ ≤ 1 := by
  unfold phaseSection
  by_cases hw : w ∈ E ×ˢ univ
  · rw [Set.indicator_of_mem hw, norm_fourierPhase]
  · rw [Set.indicator_of_notMem hw, norm_zero]; exact zero_le_one

section
variable (σ₀ T : ℝ)

/-- The half time `σ₀ + T/2`. -/
lemma le_halfTime (hT : 0 ≤ T) : σ₀ ≤ σ₀ + T / 2 :=
  le_add_of_nonneg_right (by positivity)

/-- The complex velocity measure `η_T^ξ` of the half-time evolution of `μ`. -/
def halfMeasure (hT : 0 ≤ T)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : PDE.Vec d)) σ₀)) (ξ : PDE.Vec d) :
    VectorMeasure (PDE.Vec d) ℂ :=
  evolvedMeasure μ (halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT))
    (halfPhase d ξ (σ₀ + T / 2)) (halfVelocity d (σ₀ + T / 2))

end

/-- **Per-section bound.**  For `τ` in the slab, the section integral is dominated by the occupation
of `|η_T^ξ|`. -/
theorem slab_section_bound
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) σ₀
    μ
    [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) ξ (τ : ElapsedTime ⊤)
    (hτ : T < τ.1) {E} (hE : MeasurableSet E) :
    ‖∫ p, ∫ w, phaseSection d ξ E w ∂K.master (elapsedQuery σ₀ p τ) ∂μ‖ₑ ≤
      ∫⁻ v, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v E
        ∂(halfMeasure K σ₀ T hT.le μ ξ).variation := by
  have hrτ : σ₀ + T / 2 ≤ σ₀ + τ.1 := by linarith
  have slab_pairing :
    ∫ p, ∫ w, phaseSection d ξ E w ∂K.master (elapsedQuery σ₀ p τ) ∂μ =
    ∫ x, ∫ y, fourierKernel K (σ₀ + T / 2) (σ₀ + τ.1) hrτ ξ (halfVelocity d (σ₀ + T / 2) y) E * halfPhase d ξ (σ₀ + T / 2) y
      ∂halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT.le) x ∂μ := by
    let r := σ₀ + T / 2
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    dsimp only
    have hq : elapsedQuery σ₀ p τ = evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ₀ (σ₀ + τ.1)
        (le_add_of_nonneg_right τ.2.1.le) p := rfl
    rw [hq, master_integral_composition K MeasurableSet.univ hcomp σ₀ r (σ₀ + τ.1) (le_halfTime σ₀ T hT.le) hrτ p
      (phaseSection d ξ E) ((continuous_fourierPhase ξ 0).measurable.indicator (hE.prod MeasurableSet.univ)) ⟨1, norm_phaseSection_le ξ E⟩]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    dsimp only
    have hq' : evolutionQueryOfState (wholeSpace d) (fun _ => 0) r (σ₀ + τ.1) hrτ y =
        wholeSpaceQuery r (σ₀ + τ.1) hrτ y.1.1 y.1.2 := rfl
    rw [hq']
    have := master_phase_integral K hcov r (σ₀ + τ.1) hrτ ξ y.1.1 y.1.2 hE
    rw [mul_comm]
    exact this
  rw [slab_pairing]
  refine (evolved_integral_enorm_le μ (halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT.le))
    (halfPhase d ξ (σ₀ + T / 2)) (halfVelocity d (σ₀ + T / 2)) (measurable_halfPhase ξ _)
    (norm_halfPhase ξ _) (measurable_halfVelocity _)
    (fourierKernel K (σ₀ + T / 2) (σ₀ + τ.1) hrτ ξ · E)
    (measurable_fourierKernel_apply K _ _ hrτ ξ E hE)
      ⟨1, fun v => fourierKernel_apply_norm_le_one K _ _ hrτ ξ v E⟩).trans ?_
  refine lintegral_mono (fun v => ?_)
  rw [show occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v = K.firstMarginal (wholeSpaceQuery (σ₀ + T / 2) (σ₀ + τ.1) (by linarith) v 0) from by
      rw [occupationKernel_of_nonneg K _ _ (by linarith) v]
      simp]
  refine (VectorMeasure.enorm_measure_le_variation _ E).trans ?_
  exact Measure.le_iff.1 (fourierKernel_variation_le K _ _ hrτ ξ v) E hE

/-- The Fourier phase on the Green carrier. -/
def greenPhase (d : ℕ) (ξ : PDE.Vec d) (p : GreenCarrier d) : ℂ :=
  Complex.exp (-((PDE.vecDot ξ p.2.2 : ℝ) * Complex.I))

section
variable (ξ : PDE.Vec d)

lemma greenPhase_eq (τ : ElapsedTime ⊤) (w : EvolutionAmbientState d) :
    greenPhase d ξ (τ, w) = fourierPhase ξ 0 w := by
  unfold greenPhase fourierPhase
  rw [sub_zero, neg_mul, mul_comm]

lemma measurable_greenPhase : Measurable (greenPhase d ξ) := by
  unfold greenPhase PDE.vecDot
  fun_prop

lemma norm_greenPhase (p : GreenCarrier d) : ‖greenPhase d ξ p‖ = 1 := by
  rw [greenPhase_eq]
  exact norm_fourierPhase ξ 0 p.2

end

/-- The slab set of a measurable `E ⊆ SlabBase`. -/
lemma slabPreimage_eq {d : ℕ} (T : ℝ) (E : Set (SlabBase d)) :
    {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
      (fun p : GreenCarrier d => (p.1, p.2.1)) ⁻¹' E ∩ slabSet T := rfl

/-- **Domination of the Fourier marginal (`#fourier-domination`, inequality for sets).** -/
theorem slab_domination_ineq
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) σ₀
    μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) ξ {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    ‖∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
        greenPhase d ξ p ∂Γ‖ₑ ≤
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v
          {w | (τ, w) ∈ E} ∂elapsedVolume ⊤) ∂(halfMeasure K σ₀ T hT.le μ ξ).variation := by
  set ρ := (halfMeasure K σ₀ T hT.le μ ξ).variation with hρ
  have hρfin : IsFiniteMeasure ρ :=
    evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  have hSEm :
    MeasurableSet {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} :=
    (hE.preimage (by fun_prop)).inter (measurableSet_slabSet T)
  set SE : Set (GreenCarrier d) := {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} with hSE
  have hSEsub : SE ⊆ slabSet T := by
    intro p hp; exact ⟨hp.2.1, hp.2.2⟩
  have hf1b : ∀ p, ‖SE.indicator (greenPhase d ξ) p‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ SE
    · rw [Set.indicator_of_mem hp, norm_greenPhase]
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact zero_le_one
  rw [← integral_indicator hSEm,
    green_integral K σ₀ μ Γ hΓ hT _ ((measurable_greenPhase ξ).indicator hSEm) hf1b
      (fun p hp => Set.indicator_of_notMem (fun h => hp (hSEsub h)) _)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hmeas := by
    have hE' : MeasurableSet {z : (ElapsedTime ⊤ × PDE.Vec d) × PDE.Vec d | (z.1.1, z.2) ∈ E} :=
      hE.preimage (by fun_prop)
    exact measurable_occupationKernel_sectionGen K (σ₀ + T / 2)
      (f := fun x : ElapsedTime ⊤ × PDE.Vec d => x.1.1 - T / 2) (u := fun x => x.2)
      (by fun_prop) (by fun_prop) hE'
  calc ∫⁻ τ, ‖∫ p, ∫ w, SE.indicator (greenPhase d ξ) (τ, w) ∂K.master (elapsedQuery σ₀ p τ) ∂μ‖ₑ
        ∂elapsedVolume ⊤
      ≤ ∫⁻ τ, (slabTimeSet T).indicator (fun τ => ∫⁻ v, occupationKernel K (σ₀ + T / 2)
          (τ.1 - T / 2) v {w | (τ, w) ∈ E} ∂ρ) τ ∂elapsedVolume ⊤ := by
        refine lintegral_mono (fun τ => ?_)
        by_cases hτ : τ ∈ slabTimeSet T
        · rw [Set.indicator_of_mem hτ]
          have hfun : ∀ w, SE.indicator (greenPhase d ξ) (τ, w) =
              phaseSection d ξ {w' : PDE.Vec d | (τ, w') ∈ E} w := by
            intro w
            unfold phaseSection
            by_cases hw : (τ, w.1) ∈ E
            · have h1 : (τ, w) ∈ SE := ⟨hw, hτ.1, hτ.2⟩
              have h2 : w ∈ ({w' : PDE.Vec d | (τ, w') ∈ E} ×ˢ univ) :=
                ⟨hw, mem_univ _⟩
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, greenPhase_eq]
            · rw [Set.indicator_of_notMem (hw ·.1), Set.indicator_of_notMem (hw ·.1)]
          simp_rw [hfun]
          exact slab_section_bound K hcov hcomp σ₀ μ hT ξ τ hτ.1 (measurable_prodMk_left hE)
        · rw [Set.indicator_of_notMem hτ]
          have hz : ∀ w, SE.indicator (greenPhase d ξ) (τ, w) = 0 :=
            fun w => Set.indicator_of_notMem (fun h => hτ ⟨h.2.1, h.2.2⟩) _
          simp [hz]
    _ = ∫⁻ τ in slabTimeSet T, ∫⁻ v, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v
          {w | (τ, w) ∈ E} ∂ρ ∂elapsedVolume ⊤ :=
        lintegral_indicator (measurableSet_slabTimeSet T) _
    _ = _ := by
        refine lintegral_lintegral_swap ?_
        exact hmeas.aemeasurable

end HypoellipticAleksandrov.KineticAleksandrov.Green

/-!
# The Fourier marginal has a density `k^ξ`, dominated by the shifted occupation density

* `ae_enorm_le_of_setIntegral_enorm_le`: `‖∫_E k‖ ≤ ∫_E G` for all `E` gives `‖k‖ ≤ G` a.e.
* `slab_fourier_ae_bound` (Lemma 5.1): any density `k` of the complex
  measure `E ↦ ∫_{(τ,w)∈E, T<τ<2T} e^{-iξ·z} dΓ` on `(T,2T) × ℝ^d` satisfies
  `‖k(τ,w)‖ ≤ g^ξ(τ - T/2, w)` a.e., where `g^ξ` is the occupation density of `|η_T^ξ|`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal ProbabilityTheory

/-- A density `k` with `‖∫_E k‖ ≤ ∫_E ĝ` for all measurable `E` satisfies `‖k‖ ≤ ĝ` a.e. -/
theorem ae_enorm_le_of_setIntegral_enorm_le {α} [MeasurableSpace α] (m : Measure α)
    [SigmaFinite m] (k : α → ℂ) (hk : Integrable k m) (G : α → ℝ≥0∞)
    (h : ∀ E, MeasurableSet E → ‖∫ y in E, k y ∂m‖ₑ ≤ ∫⁻ y in E, G y ∂m) :
    ∀ᵐ y ∂m, ‖k y‖ₑ ≤ G y := by
  have hle : (m.withDensityᵥ k).variation ≤ m.withDensity G := by
    refine VectorMeasure.variation_le_of_forall_enorm_le (fun E hE => ?_)
    rw [withDensityᵥ_apply hk hE, withDensity_apply _ hE]
    exact h E hE
  rw [Measure.variation_withDensityᵥ hk] at hle
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hk.aestronglyMeasurable.enorm
    (fun E hE _ => ?_)
  have := Measure.le_iff.1 hle E hE
  rwa [withDensity_apply, withDensity_apply] at this

variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))

/-- **Lemma 5.1: pointwise domination of any density `k^ξ`.**
`gξ` is the occupation density of `|η_T^ξ|` (start time `σ₀ + T/2`, horizon `3T/2`); `k` is any
integrable density of the Fourier marginal. -/
theorem slab_fourier_ae_bound
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) σ₀
    μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T} (hT : 0 < T) ξ gξ
    (hgξ : SlabOccupationDensity K (σ₀ + T / 2) (3 * T / 2)
      (halfMeasure K σ₀ T hT.le μ ξ).variation gξ)
    (hint : Integrable gξ (volume.restrict (Ioo 0 (3 * T / 2) ×ˢ univ)))
    k (hk : Integrable k (slabBase d T))
    (hkE : ∀ E, MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((PDE.vecDot ξ p.2.2) * Complex.I)) ∂Γ) :
    ∀ᵐ y ∂slabBase d T, ‖k y‖ₑ ≤ ENNReal.ofReal (gξ (slabShift d (T / 2) y)) := by
  have hρfin : IsFiniteMeasure (halfMeasure K σ₀ T hT.le μ ξ).variation :=
    evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  refine ae_enorm_le_of_setIntegral_enorm_le (slabBase d T) k hk _ (fun E hE => ?_)
  rw [hkE E hE]
  refine (slab_domination_ineq K hcov hcomp σ₀ μ Γ hΓ hT ξ hE).trans (le_of_eq ?_)
  exact (slab_occupation_identity K (σ₀ + T / 2) (T / 2) T (3 * T / 2) (by linarith) hT
    (by linarith) (by linarith) _ gξ hgξ hint hE).symm

end HypoellipticAleksandrov.KineticAleksandrov.Green

/-!
# `L^γ` bound of the Fourier marginal density (Lemma 5.1)

Given the occupation estimate and the decay estimate for the realized kernel, the density `k^ξ`
of the Fourier marginal satisfies
`‖k^ξ‖_{L^γ} ≤ C_γ C M T^{β_γ} 2^{β_γ} exp(-(c/2) T |ξ|^{2/3})` for `1 ≤ γ ≤ γ₀`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Green

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal NNReal ProbabilityTheory

variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))

/-- `β_γ ≥ 0` for `1 ≤ γ ≤ γ₀`. -/
lemma slabBeta_nonneg {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ slabGamma0 d) :
    0 ≤ slabBeta d γ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : d * γ ≤ d + 1 := by
    have := (le_div_iff₀ hd').1 hγ2
    linarith
  unfold slabBeta
  have : (d : ℝ) / 2 ≤ ((d : ℝ) + 2) / (2 * γ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- Real arithmetic of the `L^γ` bound for `k^ξ`. -/
lemma fourier_bound_arith (Cocc Cdec M E β T ρm : ℝ) (hC : 0 ≤ Cocc) (hCd : 0 ≤ Cdec)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hT : 0 < T) (hβ : 0 ≤ β) (hρ : ρm ≤ M * (Cdec * E)) :
    Cocc * ρm * (3 * T / 2) ^ β ≤ (Cocc * Cdec * (2 : ℝ) ^ β) * M * T ^ β * E := by
  have h32 : (3 * T / 2) ^ β = (3 / 2 : ℝ) ^ β * T ^ β := by
    rw [show 3 * T / 2 = 3 / 2 * T by ring, Real.mul_rpow (by norm_num) hT.le]
  have h2 : (3 / 2 : ℝ) ^ β ≤ (2 : ℝ) ^ β := Real.rpow_le_rpow (by norm_num) (by norm_num) hβ
  calc Cocc * ρm * (3 * T / 2) ^ β
      ≤ Cocc * (M * (Cdec * E)) * ((3 / 2 : ℝ) ^ β * T ^ β) := by
        rw [h32]
        gcongr
    _ ≤ Cocc * (M * (Cdec * E)) * ((2 : ℝ) ^ β * T ^ β) := by gcongr
    _ = Cocc * Cdec * (2 : ℝ) ^ β * M * T ^ β * E := by ring

/-- **Lemma 5.1.**  Any integrable density `k^ξ` of the Fourier marginal
satisfies `‖k^ξ‖_{L^γ} ≤ C_γ C 2^{β_γ} M T^{β_γ} exp(-(c/2) T |ξ|^{2/3})` for `1 ≤ γ ≤ γ₀`
(`C_γ` the occupation constant, `C, c` the decay constants). -/
theorem slab_fourier_density_bound (hd : 0 < d)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ)
    Cocc (hocc : OccupationBoundedBy K Cocc)
    Cdec cdec (hCdec : 0 < Cdec) (hdec : FourierDecayBoundedBy K Cdec cdec) σ₀
    μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T} (hT : 0 < T) ξ k (hk : Integrable k (slabBase d T))
    (hkE : ∀ E, MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((PDE.vecDot ξ p.2.2) * Complex.I)) ∂Γ) :
    ∀ γ, 1 ≤ γ → γ ≤ slabGamma0 d →
      eLpNorm k (ENNReal.ofReal γ) (slabBase d T) ≤
        ENNReal.ofReal (Cocc γ * Cdec * 2 ^ slabBeta d γ) * μ univ *
          ENNReal.ofReal (T ^ slabBeta d γ) *
          ENNReal.ofReal (Real.exp
            (-((cdec / 2) * T * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
  intro γ hγ1 hγ2
  have hρfin : IsFiniteMeasure (halfMeasure K σ₀ T hT.le μ ξ).variation :=
    evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  obtain ⟨gξ, hgξ, hnorm⟩ := hocc.2 (halfMeasure K σ₀ T hT.le μ ξ).variation (σ₀ + T / 2)
    (3 * T / 2) (by positivity)
  have hkae := slab_fourier_ae_bound K hcov hcomp σ₀ μ Γ hΓ hT ξ gξ hgξ (by
    have := (hnorm 1 le_rfl (one_le_slabGamma0 hd)).1
    rw [ENNReal.ofReal_one] at this
    exact memLp_one_iff_integrable.1 this) k hk hkE
  obtain ⟨hmem, hbd⟩ := hnorm γ hγ1 hγ2
  have hC0 := hocc.1 γ hγ1 hγ2
  have h1 : eLpNorm k (ENNReal.ofReal γ) (slabBase d T) ≤
      eLpNorm (fun y => ENNReal.ofReal (gξ (slabShift d (T / 2) y))) (ENNReal.ofReal γ)
        (slabBase d T) := by
    refine eLpNorm_mono_enorm_ae hk.aestronglyMeasurable ?_
    filter_upwards [hkae] with y hy
    rwa [enorm_eq_self]
  -- step 2: the occupation bound
  set Cn : ℝ := Cocc γ * ((halfMeasure K σ₀ T hT.le μ ξ).variation univ).toReal *
    (3 * T / 2) ^ slabBeta d γ with hCn
  have h2 := eLpNorm_slabShift_le gξ hgξ.1 hgξ.2.1 (T / 2) T (3 * T / 2) γ Cn hT.le
    (by linarith) (by linarith) (by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hbd)
  -- step 3: arithmetic
  set E : ℝ := Real.exp (-(cdec / 2 * T * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))) with hE
  have hmass :
    (halfMeasure K σ₀ T hT.le μ ξ).variation univ ≤
    μ univ * ENNReal.ofReal (Cdec * Real.exp
      (-(cdec * (T / 2) * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
    unfold halfMeasure
    refine evolved_variation_le μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
      (measurable_halfVelocity _) _ (fun x => ?_)
    refine (fibreMeasure_variation_le K hcov σ₀ _ (le_halfTime σ₀ T hT.le) ξ x).trans ?_
    have hlt : σ₀ < σ₀ + T / 2 := by linarith
    have h := hdec σ₀ (σ₀ + T / 2) hlt x.1.1 ξ
    have he : σ₀ + T / 2 - σ₀ = T / 2 := by ring
    rw [he] at h
    exact h
  refine h1.trans (h2.trans ?_)
  refine (ENNReal.ofReal_le_ofReal
    (fourier_bound_arith _ _ _ _ _ _ _ hC0 hCdec.le ENNReal.toReal_nonneg (Real.exp_pos _).le hT
      (slabBeta_nonneg hd hγ1 hγ2) (by
      have hexp : Real.exp (-(cdec * (T / 2) * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))) = E := by
        rw [hE]; congr 1; ring
      rw [hexp] at hmass
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hmass
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this))).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC0 hCdec.le) (Real.rpow_nonneg (by norm_num) _)), ENNReal.ofReal_toReal (measure_ne_top _ _)]

end HypoellipticAleksandrov.KineticAleksandrov.Green
