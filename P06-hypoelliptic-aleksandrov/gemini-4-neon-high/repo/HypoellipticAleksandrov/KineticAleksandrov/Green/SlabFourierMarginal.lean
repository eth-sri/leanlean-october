module

public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierPremises
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Green
open PDE Filter Real
open scoped ProbabilityTheory
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set
open scoped ENNReal NNReal

variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))

lemma occupationKernel_of_nonneg
    (σ t : ℝ) (ht : 0 ≤ t) (v : Vec d) :
    occupationKernel K σ t v =
      K.firstMarginal (wholeSpaceQuery σ (σ + t) (le_add_of_nonneg_right ht) v 0) := by
  unfold occupationKernel
  have hc : ∀ (a b : ℝ) (h₁ : σ ≤ a) (h₂ : σ ≤ b), a = b →
      wholeSpaceQuery σ a h₁ v 0 = wholeSpaceQuery σ b h₂ v 0 := by
    rintro a b h₁ h₂ rfl; rfl
  rw [hc _ _ _ _ (by rw [max_eq_left ht])]

lemma measurable_occupationQuery {d : ℕ} (σ : ℝ) :
    Measurable (fun x : ℝ × Vec d =>
      wholeSpaceQuery σ (σ + max x.1 0) (le_add_of_nonneg_right (le_max_right x.1 0)) x.2 0) := by
  apply Measurable.subtype_mk
  fun_prop

instance firstMarginal_isFiniteKernel {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) : ProbabilityTheory.IsFiniteKernel K.firstMarginal := by
  unfold MovingFiberKernel.firstMarginal
  infer_instance

instance occupationKernel_isFiniteMeasure {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ t : ℝ) (v : Vec d) :
    IsFiniteMeasure (occupationKernel K σ t v) := by
  unfold occupationKernel; infer_instance

lemma occupationKernel_univ_le (σ t : ℝ) (v : Vec d) :
    occupationKernel K σ t v univ ≤ 1 := by
  unfold occupationKernel
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact K.mass_le_one _

lemma measurable_occupationKernel_section (σ : ℝ)
    {A : Set (ℝ × Vec d)} (hA : MeasurableSet A) :
    Measurable (fun x : ℝ × Vec d => occupationKernel K σ x.1 x.2 {w | (x.1, w) ∈ A}) := by
  let κ : ProbabilityTheory.Kernel (ℝ × Vec d) (Vec d) :=
    K.firstMarginal.comap _ (measurable_occupationQuery σ)
  have hS : MeasurableSet {z : (ℝ × Vec d) × Vec d | (z.1.1, z.2) ∈ A} :=
    hA.preimage (by fun_prop)
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hS

/-- Bounded Borel indicator of a measurable set. -/
def indicatorBB {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) :
    BoundedBorel α :=
  ⟨A.indicator (fun _ => (1 : ℝ)), measurable_const.indicator hA, 1, zero_le_one,
    fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩

lemma indicatorBB_apply {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A)
    (x : α) : indicatorBB hA x = A.indicator (fun _ => (1 : ℝ)) x := rfl

lemma integral_indicatorBB_occupation (σ t : ℝ) (v : Vec d)
    {A : Set (ℝ × Vec d)} (hA : MeasurableSet A) :
    ∫ w, indicatorBB hA (t, w) ∂occupationKernel K σ t v =
      (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal := by
  have hs : MeasurableSet {w : Vec d | (t, w) ∈ A} := measurable_prodMk_left hA
  have hf : (fun w => indicatorBB hA (t, w)) =
      {w : Vec d | (t, w) ∈ A}.indicator (fun _ => (1 : ℝ)) := by
    funext w; simp [indicatorBB_apply, indicator]
  rw [hf, integral_indicator_const _ hs]
  simp [measureReal_def]


section
variable (S : ℝ) (hS : 0 < S)
include hS

lemma elapsed_finite_set :
    {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal S} = Ioo 0 S := by
  ext τ
  simp only [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hS]

lemma integral_elapsed_finite (F : ℝ → ℝ) :
    ∫ τ : ElapsedTime (ENNReal.ofReal S), F τ.1 ∂elapsedVolume (ENNReal.ofReal S) =
      ∫ t in Ioo 0 S, F t := by
  have h := integral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime (ENNReal.ofReal S)) F
  refine Eq.trans h ?_
  rw [elapsed_finite_set S hS]

lemma lintegral_elapsed_finite (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ : ElapsedTime (ENNReal.ofReal S), F τ.1 ∂elapsedVolume (ENNReal.ofReal S) =
      ∫⁻ t in Ioo 0 S, F t := by
  have h := lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime (ENNReal.ofReal S)) F
  refine Eq.trans h ?_
  rw [elapsed_finite_set S hS]

end

/-- The right-hand side of (4.2) for an indicator, as a real number. -/
lemma occupation_rhs_indicator (σ S : ℝ) (hS : 0 < S)
    (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] {A : Set (ℝ × Vec d)}
    (hA : MeasurableSet A) :
    (∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, indicatorBB hA (τ.1, w)
        ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal S) ∂ρ) =
      (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ).toReal := by
  have hmeas := measurable_occupationKernel_section K σ hA
  have h1 : ∀ v, (∫ τ : ElapsedTime (ENNReal.ofReal S), ∫ w, indicatorBB hA (τ.1, w)
        ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0) ∂elapsedVolume (ENNReal.ofReal S)) =
      (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}).toReal := by
    intro v
    have h2 : ∀ τ : ElapsedTime (ENNReal.ofReal S),
        (∫ w, indicatorBB hA (τ.1, w) ∂K.firstMarginal (wholeSpaceQuery σ (σ + τ.1)
          (le_add_of_nonneg_right τ.2.1.le) v 0)) =
        (fun t : ℝ => (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal) τ.1 := by
      intro τ
      rw [← occupationKernel_of_nonneg K σ τ.1 τ.2.1.le v]
      exact integral_indicatorBB_occupation K σ τ.1 v hA
    refine (integral_congr_ae (Eventually.of_forall h2)).trans ?_
    refine (integral_elapsed_finite S hS
      (fun t : ℝ => (occupationKernel K σ t v {w | (t, w) ∈ A}).toReal)).trans ?_
    refine integral_toReal ?_ ?_
    · exact ((hmeas.comp (measurable_id.prodMk measurable_const))).aemeasurable
    · refine Eventually.of_forall (fun t => ?_)
      exact (measure_lt_top _ _)
  simp_rw [h1]
  refine integral_toReal ?_ ?_
  · refine Measurable.aemeasurable ?_
    exact (hmeas.comp measurable_swap).lintegral_prod_right'
  · refine Eventually.of_forall (fun v => ?_)
    calc ∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}
        ≤ ∫⁻ t in Ioo 0 S, 1 := by
          refine lintegral_mono (fun t => ?_)
          exact (measure_mono (subset_univ _)).trans (occupationKernel_univ_le K σ t v)
      _ < ⊤ := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            volume_Ioo]
          simp


/-- **Occupation identity for sets.**  (4.2) tested on `1_A`, as lower integrals. -/
theorem occupation_set_identity (σ S : ℝ) (hS : 0 < S)
    (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (g : ℝ × Vec d → ℝ)
    (hg : SlabOccupationDensity K σ S ρ g)
    (hint : Integrable g (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)))))
    {A : Set (ℝ × Vec d)} (hA : MeasurableSet A)
    (hAS : A ⊆ Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d))) :
    ∫⁻ q in A, ENNReal.ofReal (g q) =
      ∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ := by
  obtain ⟨hgm, hgn, hchar⟩ := hg
  have h := hchar (indicatorBB hA)
  rw [occupation_rhs_indicator K σ S hS ρ hA] at h
  set R : Set (ℝ × Vec d) := Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)) with hR
  have hrestr : (volume.restrict R).restrict A = volume.restrict A := by
    rw [Measure.restrict_restrict hA, inter_eq_left.2 hAS]
  have hL : (∫ q, indicatorBB hA q * g q ∂volume.restrict R) =
      (∫⁻ q in A, ENNReal.ofReal (g q)).toReal := by
    have h1 : (fun q => indicatorBB hA q * g q) = A.indicator g := by
      funext q; by_cases hq : q ∈ A <;> simp [indicatorBB_apply, indicator, hq]
    rw [h1, integral_indicator hA, hrestr]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgn)
      hgm.aestronglyMeasurable
  rw [hL] at h
  have hfin1 : ∫⁻ q in A, ENNReal.ofReal (g q) ≠ ⊤ := by
    have hle : ∫⁻ q in A, ENNReal.ofReal (g q) ≤ ∫⁻ q, ‖g q‖ₑ ∂volume.restrict R := by
      rw [← hrestr]
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono (fun q => ?_))
      simpa [enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (g q))
    exact ne_top_of_le_ne_top hint.hasFiniteIntegral.ne hle
  have hfin2 : (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ) ≠ ⊤ := by
    have hle : (∫⁻ v, (∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}) ∂ρ) ≤
        ∫⁻ _v, ENNReal.ofReal S ∂ρ := by
      refine lintegral_mono (fun v => ?_)
      calc ∫⁻ t in Ioo 0 S, occupationKernel K σ t v {w | (t, w) ∈ A}
          ≤ ∫⁻ t in Ioo 0 S, 1 := by
            refine lintegral_mono (fun t => ?_)
            exact (measure_mono (subset_univ _)).trans (occupationKernel_univ_le K σ t v)
        _ = ENNReal.ofReal S := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
              volume_Ioo, sub_zero, one_mul]
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).1 h


/-- Measurability of the occupation kernel evaluated on a measurable family of sections. -/
lemma measurable_occupationKernel_sectionGen {d : ℕ} {γ : Type*} [MeasurableSpace γ]
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ : ℝ)
    {f : γ → ℝ} (hf : Measurable f) {u : γ → Vec d} (hu : Measurable u)
    {E : Set (γ × Vec d)} (hE : MeasurableSet E) :
    Measurable (fun x : γ => occupationKernel K σ (f x) (u x) {w | (x, w) ∈ E}) := by
  have hq : Measurable (fun x : γ =>
      wholeSpaceQuery σ (σ + max (f x) 0)
        (le_add_of_nonneg_right (le_max_right (f x) 0)) (u x) 0) := by
    apply Measurable.subtype_mk
    fun_prop
  let κ : ProbabilityTheory.Kernel γ (Vec d) := K.firstMarginal.comap _ hq
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hE


lemma lintegral_slabTime (T : ℝ) (hT : 0 ≤ T) (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ in slabTimeSet T, F τ.1 ∂elapsedVolume ⊤ = ∫⁻ t in Ioo T (2 * T), F t := by
  have he : MeasurableEmbedding (Subtype.val : ElapsedTime ⊤ → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)
  rw [← map_slabTime T hT, he.lintegral_map]

lemma lintegral_Ioo_sub (a b s : ℝ) (H : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo a b, H (t - s) = ∫⁻ t in Ioo (a - s) (b - s), H t := by
  have he : MeasurableEmbedding (fun t : ℝ => t - s) := (Homeomorph.subRight s).measurableEmbedding
  rw [← map_sub_restrict_Ioo a b s, he.lintegral_map]

lemma slabBase_ae_slab (d : ℕ) (T s : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ y ∂slabBase d T, y.1.1 ∈ Ioo T (2 * T) := by
  have hB : MeasurableSet (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (Vec d))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have h0 : slabBase d T ((slabShift d s) ⁻¹' (Ioo (T - s) (2 * T - s) ×ˢ univ)ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_slabShift d s) hB.compl, map_slabBase_slabShift d T s hT,
      Measure.restrict_apply hB.compl]
    simp
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h0
  simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true,
    slabShift] at hy ⊢
  intro h
  exact hy ⟨by linarith [h.1], by linarith [h.2]⟩


/-- The real-line set carried by `E ⊆ SlabBase`: shift and cut to the slab. -/
def slabImage (d : ℕ) (T s : ℝ) (E : Set (SlabBase d)) : Set (ℝ × Vec d) :=
  slabShift d s '' E ∩ (Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (Vec d)))

section
variable {d : ℕ}

lemma measurableSet_slabImage (T s : ℝ) {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    MeasurableSet (slabImage d T s E) :=
  ((measurableEmbedding_slabShift d s).measurableSet_image.2 hE).inter
    (measurableSet_Ioo.prod MeasurableSet.univ)

lemma preimage_slabImage (T s : ℝ) (E : Set (SlabBase d)) :
    slabShift d s ⁻¹' slabImage d T s E = E ∩ {y | y.1.1 ∈ Ioo T (2 * T)} := by
  ext y
  simp only [slabImage, mem_preimage, mem_inter_iff, mem_image, mem_prod, mem_Ioo, mem_univ,
    and_true, mem_ofPred_eq, slabShift]
  constructor
  · rintro ⟨⟨y', hy', hyy'⟩, h1, h2⟩
    have : y' = y := (measurableEmbedding_slabShift d s).injective hyy'
    subst this
    exact ⟨hy', by linarith, by linarith⟩
  · rintro ⟨hy, h1, h2⟩
    exact ⟨⟨y, hy, rfl⟩, by linarith, by linarith⟩

lemma section_shift_image (s : ℝ) (E : Set (SlabBase d)) (τ : ElapsedTime ⊤) :
    {w | (τ.1 - s, w) ∈ slabShift d s '' E} = {w | (τ, w) ∈ E} := by
  ext w
  constructor
  · intro ⟨y, hy, hyψ⟩
    have h1 : y.1.1 - s = τ.1 - s := congrArg Prod.fst hyψ
    have h2 : y.2 = w := congrArg Prod.snd hyψ
    have h3 : y.1 = τ := Subtype.ext (by linarith)
    have h4 : y = (τ, w) := Prod.ext h3 h2
    rwa [h4] at hy
  · intro hw
    exact ⟨(τ, w), hw, rfl⟩

lemma section_slabImage (T s : ℝ) (E : Set (SlabBase d)) (t : ℝ) :
    {w | (t, w) ∈ slabImage d T s E} =
      if t ∈ Ioo (T - s) (2 * T - s) then {w | (t, w) ∈ slabShift d s '' E} else ∅ := by
  by_cases ht : t ∈ Ioo (T - s) (2 * T - s)
  · ext w
    simp [slabImage, ht, mem_prod]
  · ext w
    simp [slabImage, ht, mem_prod]

end

/-- **Occupation identity on the slab.**  If `g` is the occupation density (at horizon `S`, start
time `σ₁`) of `ρ`, then for measurable `E ⊆ SlabBase`, the `slabBase`-mass of `E` under the density
`ofReal (g ∘ slabShift s)` equals the occupation of `ρ` over the slab sections of `E`. -/
theorem slab_occupation_identity (σ₁ s T S : ℝ)
    (hs : s ≤ T) (hT : 0 < T) (hTS : 2 * T - s ≤ S) (hS : 0 < S)
    (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (g : ℝ × Vec d → ℝ)
    (hg : SlabOccupationDensity K σ₁ S ρ g)
    (hint : Integrable g (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)))))
    {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    ∫⁻ y in E, ENNReal.ofReal (g (slabShift d s y)) ∂slabBase d T =
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K σ₁ (τ.1 - s) v {w | (τ, w) ∈ E}
        ∂elapsedVolume ⊤) ∂ρ := by
  have hA := measurableSet_slabImage T s hE
  have hAB : slabImage d T s E ⊆ Ioo (T - s) (2 * T - s) ×ˢ (univ : Set (Vec d)) :=
    inter_subset_right
  have hAS : slabImage d T s E ⊆ Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)) := by
    intro q hq
    have := hAB hq
    simp at this ⊢
    constructor <;> linarith [this.1, this.2]
  have hid := occupation_set_identity K σ₁ S hS ρ g hg hint hA hAS
  -- left side
  have hL : ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) =
      ∫⁻ y in E, ENNReal.ofReal (g (slabShift d s y)) ∂slabBase d T := by
    have hmap := map_slabBase_slabShift d T s hT.le
    have h1 : ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) =
        ∫⁻ q in slabImage d T s E, ENNReal.ofReal (g q) ∂(slabBase d T).map (slabShift d s) := by
      rw [hmap, Measure.restrict_restrict hA, inter_eq_left.2 hAB]
    have hm : Measurable (fun q : ℝ × Vec d => ENNReal.ofReal (g q)) :=
      ENNReal.measurable_ofReal.comp hg.1
    rw [h1, setLIntegral_map hA hm (measurable_slabShift d s), preimage_slabImage]
    have hae : (E ∩ {y : SlabBase d | y.1.1 ∈ Ioo T (2 * T)}) =ᵐ[slabBase d T] E := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [slabBase_ae_slab d T s hT.le] with y hy
      exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
    rw [Measure.restrict_congr_set hae]
  rw [hL] at hid
  rw [hid]
  refine lintegral_congr (fun v => ?_)
  have hBt : MeasurableSet (Ioo (T - s) (2 * T - s)) := measurableSet_Ioo
  have hBsub : Ioo (T - s) (2 * T - s) ⊆ Ioo (0 : ℝ) S := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set H : ℝ → ℝ≥0∞ := fun t =>
    occupationKernel K σ₁ t v {w | (t, w) ∈ slabShift d s '' E} with hH
  have h1 : ∀ t : ℝ, occupationKernel K σ₁ t v {w | (t, w) ∈ slabImage d T s E} =
      (Ioo (T - s) (2 * T - s)).indicator H t := by
    intro t
    rw [section_slabImage]
    by_cases ht : t ∈ Ioo (T - s) (2 * T - s) <;> simp [hH, ht]
  simp_rw [h1]
  rw [lintegral_indicator hBt, Measure.restrict_restrict hBt, inter_eq_left.2 hBsub,
    ← lintegral_Ioo_sub T (2 * T) s H, ← lintegral_slabTime T hT.le (fun t => H (t - s))]
  refine lintegral_congr (fun τ => ?_)
  simp only [hH, section_shift_image]

/-- The first marginal of the master kernel is independent of the starting `z` (case W). -/
theorem firstMarginal_startingPosition
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d) :
    K.firstMarginal (wholeSpaceQuery σ τ hστ v z) =
      K.firstMarginal (wholeSpaceQuery σ τ hστ v 0) := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ τ hστ v 0).property.2⟩
  have hq : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ
      (evolutionStateShift (wholeSpace d) (fun _ => 0) σ z p) = wholeSpaceQuery σ τ hστ v z := by
    apply Subtype.ext
    simp only [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
      wholeSpaceQuery, p, zero_add]
  have hp : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ p =
      wholeSpaceQuery σ τ hστ v 0 := rfl
  have hmt := master_translation (Ω := wholeSpace d) (γ := fun _ => 0) MeasurableSet.univ K hcov
    σ τ hστ p z
  rw [hq] at hmt
  rw [hp] at hmt
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.fst_apply, ← hmt,
    Measure.map_map measurable_fst (measurable_evolutionAmbientStateShift z)]
  rfl

section
variable {d : ℕ}

/-- A Green measure is the explicit kernel-product measure. -/
theorem green_eq_compProd {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (ElapsedTime ⊤ × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ) :
    Γ = (((μ.prod (elapsedVolume ⊤)).compProd (elapsedKernel K σ₀ ⊤)).map
      (fun q => (q.1.2, q.2))) :=
  (existsUnique_greenMeasure K σ₀ ⊤ (by simp) μ).unique hΓ (compProd_isGreenMeasure K σ₀ ⊤ μ)


/-- A bounded Borel function supported in the slab is integrable against a Green measure. -/
theorem integrable_green_slab {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (f : GreenCarrier d → ℂ) (hf : Measurable f)
    (hfb : ∀ p, ‖f p‖ ≤ 1) (hsupp : ∀ p, p ∉ slabSet T → f p = 0) : Integrable f Γ := by
  have hfin : Γ (slabSet (d := d) T) < ⊤ :=
    (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
      (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)
  have hi : Integrable ((slabSet (d := d) T).indicator (fun _ => (1 : ℝ))) Γ :=
    (integrable_indicator_iff (measurableSet_slabSet T)).2 (integrableOn_const hfin.ne)
  refine Integrable.mono' hi hf.aestronglyMeasurable (Eventually.of_forall (fun p => ?_))
  by_cases hp : p ∈ slabSet T
  · simpa [indicator_of_mem hp] using hfb p
  · simp [hsupp p hp, indicator_of_notMem hp]


/-- **Green integral calculus.**  For bounded complex Borel `f` supported in the slab,
`∫ f dΓ = ∫_τ ∫_μ ∫_{master (σ₀ → σ₀ + τ)} f(τ, ·)`. -/
theorem green_integral {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (f : GreenCarrier d → ℂ) (hf : Measurable f)
    (hfb : ∀ p, ‖f p‖ ≤ 1) (hsupp : ∀ p, p ∉ slabSet T → f p = 0) :
    ∫ p, f p ∂Γ = ∫ τ, (∫ p, (∫ w, f (τ, w) ∂K.master (elapsedQuery σ₀ p τ)) ∂μ)
      ∂elapsedVolume ⊤ := by
  have hint := integrable_green_slab K σ₀ μ Γ hΓ hT f hf hfb hsupp
  have hι : Measurable (fun q : (EvolutionState Ω γ σ₀ × ElapsedTime ⊤) × EvolutionAmbientState d =>
      (q.1.2, q.2)) := by fun_prop
  set Ξ := (μ.prod (elapsedVolume ⊤)).compProd (elapsedKernel K σ₀ ⊤) with hΞ
  have hΓeq := green_eq_compProd K σ₀ μ Γ hΓ
  rw [hΓeq] at hint ⊢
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
    have h1 := (hf.comp hι).stronglyMeasurable
    exact h1.integral_kernel_prod_right' (κ := elapsedKernel K σ₀ ⊤)
  have hGb : ∀ a, ‖G a‖ ≤ (slabTimeSet T).indicator (fun _ => (1 : ℝ)) a.2 := by
    intro a
    by_cases ha : a.2 ∈ slabTimeSet T
    · rw [indicator_of_mem ha]
      calc ‖G a‖ ≤ ∫ w, ‖f (a.2, w)‖ ∂elapsedKernel K σ₀ ⊤ a := norm_integral_le_integral_norm _
        _ ≤ ∫ w, (1 : ℝ) ∂elapsedKernel K σ₀ ⊤ a :=
            integral_mono_of_nonneg (Eventually.of_forall (fun w => norm_nonneg _))
              (integrable_const _) (Eventually.of_forall (fun w => hfb _))
        _ ≤ 1 := by
            have : elapsedKernel K σ₀ ⊤ a univ ≤ 1 := K.mass_le_one _
            simp
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    · rw [indicator_of_notMem ha]
      have : ∀ w, f (a.2, w) = 0 := fun w => hsupp _ (fun h => ha h)
      simp [hG, this]
  have hGi : Integrable G (μ.prod (elapsedVolume ⊤)) := by
    have hfinT : (μ.prod (elapsedVolume ⊤)) (univ ×ˢ slabTimeSet T) < ⊤ := by
      rw [Measure.prod_prod, elapsedVolume_slabTimeSet hT]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
    have hi : Integrable (fun a : EvolutionState Ω γ σ₀ × ElapsedTime ⊤ =>
        (slabTimeSet T).indicator (fun _ => (1 : ℝ)) a.2) (μ.prod (elapsedVolume ⊤)) := by
      have : (fun a : EvolutionState Ω γ σ₀ × ElapsedTime ⊤ =>
          (slabTimeSet T).indicator (fun _ => (1 : ℝ)) a.2) =
          (univ ×ˢ slabTimeSet T : Set _).indicator (fun _ => (1 : ℝ)) := by
        funext a; by_cases ha : a.2 ∈ slabTimeSet T <;> simp [indicator, ha]
      rw [this]
      exact (integrable_indicator_iff (MeasurableSet.univ.prod (measurableSet_slabTimeSet T))).2
        (integrableOn_const hfinT.ne)
    exact Integrable.mono' hi hGm.aestronglyMeasurable (Eventually.of_forall hGb)
  rw [integral_prod_symm G hGi]
  rfl

/-- `L^γ` norms of a time-shifted occupation density on the slab. -/
lemma eLpNorm_slabShift_le (g : ℝ × Vec d → ℝ) (hgm : Measurable g)
    (hgn : ∀ q, 0 ≤ g q) (s T S γ Cn : ℝ) (hT : 0 ≤ T) (hs : 0 ≤ T - s) (hTS : 2 * T - s ≤ S)
    (hbound : eLpNorm g (ENNReal.ofReal γ)
      (volume.restrict (Ioo (0 : ℝ) S ×ˢ (univ : Set (Vec d)))) ≤ ENNReal.ofReal Cn) :
    eLpNorm (fun y => ENNReal.ofReal (g (slabShift d s y))) (ENNReal.ofReal γ) (slabBase d T) ≤
      ENNReal.ofReal Cn := by
  have hemb := measurableEmbedding_slabShift d s
  have h1 : eLpNorm (fun y => ENNReal.ofReal (g (slabShift d s y))) (ENNReal.ofReal γ)
      (slabBase d T) = eLpNorm g (ENNReal.ofReal γ) ((slabBase d T).map (slabShift d s)) := by
    rw [hemb.eLpNorm_map_measure]
    have hm1 :=
      ENNReal.measurable_ofReal.comp (hgm.comp hemb.measurable)
    refine eLpNorm_congr_enorm_ae hm1.aestronglyMeasurable
      (hgm.comp hemb.measurable).aestronglyMeasurable (Eventually.of_forall (fun y => ?_))
    rw [Function.comp_apply, enorm_eq_self, enorm_of_nonneg (hgn _)]
  rw [h1, map_slabBase_slabShift d T s hT]
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) hbound
  intro q hq
  simp at hq ⊢
  constructor <;> linarith [hq.1, hq.2]


end

/-- The occupation-kernel integral over the slab sections of `E`, as a function of `v`. -/
lemma measurable_slab_occupation (σ₁ s T : ℝ)
    {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    Measurable (fun v : Vec d => ∫⁻ τ in slabTimeSet T,
      occupationKernel K σ₁ (τ.1 - s) v {w | (τ, w) ∈ E} ∂elapsedVolume ⊤) := by
  have hE' : MeasurableSet {z : (Vec d × ElapsedTime ⊤) × Vec d | (z.1.2, z.2) ∈ E} :=
    hE.preimage (by fun_prop)
  have hm := measurable_occupationKernel_sectionGen K σ₁
    (f := fun x : Vec d × ElapsedTime ⊤ => x.2.1 - s) (u := fun x => x.1)
    (by fun_prop) (by fun_prop) hE'
  exact hm.lintegral_prod_right'

/-- Slab mass of the Green measure in terms of the occupation kernel of the velocity marginal. -/
theorem green_slab_marginal_eq
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (σ₀ : ℝ) (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    (T : ℝ) {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K σ₀ τ.1 v {w | (τ, w) ∈ E}
        ∂elapsedVolume ⊤) ∂μ.map (fun p => p.1.1) := by
  have hSE : {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
      (fun p : GreenCarrier d => (p.1, p.2.1)) ⁻¹' E ∩ slabSet T := by
    ext p; simp [slabSet, slabTimeSet]
  have hSEm : MeasurableSet
      {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
    rw [hSE]
    exact (hE.preimage (by fun_prop)).inter (measurableSet_slabSet T)
  have hmapm : Measurable (fun p : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀ =>
      p.1.1) := measurable_fst.comp measurable_subtype_coe
  rw [← lintegral_indicator_one hSEm, hΓ _ (measurable_one.indicator hSEm),
    lintegral_map (measurable_slab_occupation K σ₀ 0 T hE |> fun h => by simpa using h) hmapm]
  refine lintegral_congr (fun p => ?_)
  rw [← lintegral_indicator (measurableSet_slabTimeSet T)]
  refine lintegral_congr (fun τ => ?_)
  by_cases hτ : τ ∈ slabTimeSet T
  · rw [indicator_of_mem hτ]
    have hsec : MeasurableSet {w' : Vec d | (τ, w') ∈ E} := measurable_prodMk_left hE
    have hfun : (fun w : EvolutionAmbientState d =>
        {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}.indicator
          (1 : GreenCarrier d → ℝ≥0∞) (τ, w)) =
        {w : EvolutionAmbientState d | w.1 ∈ {w' : Vec d | (τ, w') ∈ E}}.indicator
          (1 : EvolutionAmbientState d → ℝ≥0∞) := by
      funext w
      by_cases h : (τ, w.1) ∈ E
      · have h1 : (τ, w) ∈ {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} :=
          ⟨h, hτ.1, hτ.2⟩
        have h2 : w ∈ {w : EvolutionAmbientState d | w.1 ∈ {w' : Vec d | (τ, w') ∈ E}} := h
        rw [indicator_of_mem h1, indicator_of_mem h2]
        rfl
      · have h1 : (τ, w) ∉ {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} :=
          fun h' => h h'.1
        have h2 : w ∉ {w : EvolutionAmbientState d | w.1 ∈ {w' : Vec d | (τ, w') ∈ E}} := h
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    have hli := lintegral_indicator_one (μ := K.master (elapsedQuery σ₀ p τ))
      (s := {w : EvolutionAmbientState d | w.1 ∈ {w' : Vec d | (τ, w') ∈ E}})
      (measurable_fst hsec)
    rw [hfun, hli, ← K.firstMarginal_apply _ {w' : Vec d | (τ, w') ∈ E} hsec]
    have hq : elapsedQuery σ₀ p τ =
        wholeSpaceQuery σ₀ (σ₀ + τ.1) (le_add_of_nonneg_right τ.2.1.le) p.1.1 p.1.2 := rfl
    rw [hq, firstMarginal_startingPosition K hcov, occupationKernel_of_nonneg K σ₀ τ.1 τ.2.1.le]
  · rw [indicator_of_notMem hτ]
    have hz : ∀ w : EvolutionAmbientState d,
        {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}.indicator
          (1 : GreenCarrier d → ℝ≥0∞) (τ, w) = 0 :=
      fun w => indicator_of_notMem (fun h => hτ ⟨h.2.1, h.2.2⟩) _
    exact (lintegral_congr hz).trans lintegral_zero


lemma one_le_slabGamma0 {d : ℕ} (hd : 0 < d) : 1 ≤ slabGamma0 d := by
  unfold slabGamma0
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ this]
  linarith

/-- The `ofReal` arithmetic of the marginal bound. -/
lemma ofReal_marginal_bound (C a M b : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (T : ℝ) (hT : 0 ≤ T)
    (β : ℝ) (hb : b = (2 * T) ^ β) (ha : a = (2 : ℝ) ^ β) :
    ENNReal.ofReal (C * M * b) =
      ENNReal.ofReal (C * a) * ENNReal.ofReal M * ENNReal.ofReal (T ^ β) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [hb, ha, mul_rpow h2 hT, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
    (by positivity)]
  congr 1
  ring

/-- **Lemma 5.1, first sentence ((5.1)).**  The `(τ,w)`-marginal of the Green
measure on `T < τ < 2T` has a density with `‖g‖_{L^γ} ≤ C_γ 2^{β_γ} M T^{β_γ}`. -/
theorem slab_marginal_density {d : ℕ} (hd : 0 < d)
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (C : ℝ → ℝ) (hocc : OccupationBoundedBy K C)
    (σ₀ : ℝ) (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) :
    ∃ g : SlabBase d → ℝ≥0∞, Measurable g ∧
      (∀ E : Set (SlabBase d), MeasurableSet E →
        Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} = ∫⁻ y in E, g y ∂slabBase d T) ∧
      ∀ γ : ℝ, 1 ≤ γ → γ ≤ slabGamma0 d →
        eLpNorm g (ENNReal.ofReal γ) (slabBase d T) ≤
          ENNReal.ofReal (C γ * (2 : ℝ) ^ slabBeta d γ) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ) := by
  have hmapm : Measurable (fun p : EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀ =>
      p.1.1) := measurable_fst.comp measurable_subtype_coe
  have : IsFiniteMeasure (μ.map (fun p : EvolutionState (wholeSpace d)
      (fun _ => (0 : Vec d)) σ₀ => p.1.1)) := Measure.isFiniteMeasure_map _ _
  obtain ⟨g, hg, hnorm⟩ := hocc.2 (μ.map (fun p => p.1.1)) σ₀ (2 * T) (by linarith)
  have hint :=  by
    have := (hnorm 1 le_rfl (one_le_slabGamma0 hd)).1
    rw [ENNReal.ofReal_one] at this
    exact memLp_one_iff_integrable.1 this
  refine ⟨fun y => ENNReal.ofReal (g (slabShift d 0 y)), ?_, ?_, ?_⟩
  · exact ENNReal.measurable_ofReal.comp (hg.1.comp (measurable_slabShift d 0))
  · intro E hE
    rw [green_slab_marginal_eq K hcov σ₀ μ Γ hΓ T hE]
    have := slab_occupation_identity K σ₀ 0 T (2 * T) hT.le hT (by linarith) (by linarith)
      (μ.map (fun p => p.1.1)) g hg hint hE
    simp at this
    exact this.symm
  · intro γ hγ1 hγ2
    obtain ⟨hmem, hbd⟩ := hnorm γ hγ1 hγ2
    have hCn := hocc.1 γ hγ1 hγ2
    set Cn : ℝ := C γ * ((μ.map (fun p => p.1.1)) univ).toReal * (2 * T) ^ slabBeta d γ with hCn_def
    have hbd' : eLpNorm g (ENNReal.ofReal γ)
        (volume.restrict (Ioo (0 : ℝ) (2 * T) ×ˢ (univ : Set (Vec d)))) ≤
          ENNReal.ofReal Cn := by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hbd
    have := eLpNorm_slabShift_le g hg.1 hg.2.1 0 T (2 * T) γ Cn hT.le (by linarith)
      (by linarith) hbd'
    refine this.trans (le_of_eq ?_)
    rw [hCn_def, Measure.map_apply hmapm MeasurableSet.univ, preimage_univ]
    rw [ofReal_marginal_bound (C γ) ((2 : ℝ) ^ slabBeta d γ) ((μ univ).toReal)
      ((2 * T) ^ slabBeta d γ) hCn ENNReal.toReal_nonneg T hT.le (slabBeta d γ) rfl rfl,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

end HypoellipticAleksandrov.KineticAleksandrov.Green
