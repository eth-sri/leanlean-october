module

public import PottsDiscontinuity.RC.Model
public import PottsDiscontinuity.Infra.Mixing

/-! # Infinite volume

The free and the wired state are the limits of the finite volume laws along the net of all finite sets of edges. -/

@[expose] public section

open Finset Function MeasureTheory Filter Topology
open scoped Classical

namespace PottsDiscontinuity.RC

variable {V E : Type*}

section FinLaw
variable {X Ω : Type*} [Fintype X] [Nonempty X] [MeasurableSpace Ω] (w : X → ℝ) (hw : ∀ x, 0 < w x) (f : X → Ω)

/-- The law of `f` when `x` has weight `w x`. -/
noncomputable def finLaw : ProbabilityMeasure Ω :=
  ⟨∑ x, ENNReal.ofReal (w x / ∑ y, w y) • Measure.dirac (f x), by
    have hZ : 0 < ∑ y, w y := sum_pos (fun x _ => hw x) univ_nonempty
    refine ⟨?_⟩
    simp only [Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => (div_pos (hw x) hZ).le, ← sum_div, div_self hZ.ne', ENNReal.ofReal_one]⟩

theorem finLaw_real {A : Set Ω} (hA : MeasurableSet A) : (finLaw w hw f).toMeasure.real A = (∑ x, if f x ∈ A then w x else 0) / ∑ x, w x := by
  have hZ : 0 < ∑ y, w y := sum_pos (fun x _ => hw x) univ_nonempty
  change ((∑ x, _ : Measure Ω) A).toReal = _
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x ∈ A <;> simp [Measure.dirac_apply' _ hA, hx, ENNReal.toReal_ofReal (div_pos (hw x) hZ).le]

theorem integral_finLaw [MeasurableSingletonClass Ω] (g : Ω → ℝ) : ∫ ω, g ω ∂(finLaw w hw f).toMeasure = (∑ x, w x * g (f x)) / ∑ x, w x := by
  have hZ : 0 < ∑ y, w y := sum_pos (fun x _ => hw x) univ_nonempty
  change ∫ ω, g ω ∂(∑ x, _ : Measure Ω) = _
  rw [integral_finsetSum_measure fun x _ => ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top), sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (div_pos (hw x) hZ).le, smul_eq_mul]
  ring

end FinLaw

section Weak
variable {E : Type*} [Countable E]

theorem isClopen_agree {S : Type*} [TopologicalSpace S] [DiscreteTopology S] (F : Finset E) (ξ : E → S) : IsClopen {ω : E → S | ∀ e ∈ F, ω e = ξ e} := by
  simp only [Set.ofPred_forall]
  exact isClopen_biInter_finset fun e _ => (isClopen_discrete {ξ e}).preimage (continuous_apply e)

theorem isOpen_of_finite {A : Set (E → Bool)} (h : ∀ ω ∈ A, ∃ F : Finset E, ∀ ω', (∀ e ∈ F, ω' e = ω e) → ω' ∈ A) : IsOpen A :=
  isOpen_iff_mem_nhds.2 fun ω hω => by
    obtain ⟨F, hF⟩ := h ω hω
    exact Filter.mem_of_superset ((isClopen_agree F ω).isOpen.mem_nhds fun _ _ => rfl) hF

def allOpen (F : Finset E) : Set (E → Bool) := {ω | ∀ e ∈ F, ω e = true}

theorem isClopen_allOpen (F : Finset E) : IsClopen (allOpen F) := isClopen_agree F fun _ => true

theorem isUpperSet_allOpen (F : Finset E) : IsUpperSet (allOpen F) := fun _ _ h hω e he => Bool.eq_true_of_true_le (hω e he ▸ h e)

theorem isPiSystem_allOpen : IsPiSystem (Set.range (allOpen (E := E))) := by
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ -
  exact ⟨F ∪ G, by ext; simp [allOpen, or_imp, forall_and]⟩

theorem generateFrom_allOpen : MeasurableSpace.pi = MeasurableSpace.generateFrom (Set.range (allOpen (E := E))) := by
  refine le_antisymm (iSup_le fun e => ?_) (MeasurableSpace.generateFrom_le ?_)
  · let := MeasurableSpace.generateFrom (Set.range (allOpen (E := E)))
    exact (measurable_to_bool (f := fun ω : E → Bool => ω e)
      (MeasurableSpace.measurableSet_generateFrom (show _ ∈ Set.range _ from ⟨{e}, by ext; simp [allOpen]⟩))).comap_le
  · rintro _ ⟨F, rfl⟩
    exact (isClopen_allOpen F).isOpen.measurableSet

theorem ext_of_allOpen {μ ν : ProbabilityMeasure (E → Bool)} (h : ∀ F, μ.toMeasure.real (allOpen F) = ν.toMeasure.real (allOpen F)) : μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective (ext_of_generate_finite _ generateFrom_allOpen isPiSystem_allOpen ?_ (by simp))
  rintro _ ⟨F, rfl⟩
  exact (measureReal_eq_measureReal_iff).1 (h F)

/-- Weak convergence can be checked on the events that finitely many edges are open. -/
theorem isClosedEmbedding_allOpen :
    IsClosedEmbedding fun (μ : ProbabilityMeasure (E → Bool)) (F : Finset E) => μ.toMeasure.real (allOpen F) := by
  refine Continuous.isClosedEmbedding (continuous_pi fun F => continuous_iff_continuousAt.2 fun μ => ?_) fun μ ν h => ext_of_allOpen (congrFun h)
  exact (NNReal.continuous_coe.tendsto _).comp (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (isClopen_allOpen F))

end Weak

variable [Countable E] (P : Param) (s : E → Sym2 V) {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite volume law on the configurations of all edges. -/
noncomputable def law (j : ι → E) (η : E → Bool) : ProbabilityMeasure (E → Bool) :=
  finLaw (fun σ : ι → Bool => weight P s j (ends s j) (extend j σ η)) (fun _ => weight_pos ..) (extend j · η)

variable {P s} {j : ι → E} {η : E → Bool}

theorem law_real {A : Set (E → Bool)} (hA : MeasurableSet A) : (law P s j η).toMeasure.real A = prob P s j η A := by
  rw [law, finLaw_real _ _ _ hA, prob, mass, mass]
  simp only [Set.indicator_apply, Set.mem_univ, ite_true]

theorem integral_law (hj : Injective j) {U : Finset V} (hU : ends s j ⊆ U) (g : (E → Bool) → ℝ) : ∫ ω, g ω ∂(law P s j η).toMeasure =
    (∑ σ : ι → Bool, weight P s j U (extend j σ η) * g (extend j σ η)) / ∑ σ : ι → Bool, weight P s j U (extend j σ η) := by
  obtain ⟨c, hc, hw⟩ := weight_ends (P := P) (η := η) hj hU
  simp only [hw, mul_assoc, ← mul_sum]
  rw [mul_div_mul_left _ _ hc.ne', law, integral_finLaw]

variable (P s)

/-- The finite volume law on a finite set of edges. -/
noncomputable abbrev vol (η : E → Bool) (F : Finset E) : ProbabilityMeasure (E → Bool) := law P s ((↑) : F → E) η

variable {P s}

theorem vol_wired_le {F G : Finset E} (h : F ⊆ G) {A B : Set (E → Bool)} (hA : IsUpperSet A) (hB : Outside F B)
    (hA' : MeasurableSet A) (hB' : MeasurableSet B) :
    (vol P s ⊤ G).toMeasure.real (A ∩ B) ≤ (vol P s ⊤ F).toMeasure.real A * (vol P s ⊤ G).toMeasure.real B := by
  rw [law_real (hA'.inter hB'), law_real hA', law_real hB']
  exact prob_wired_le Subtype.val_injective Subtype.val_injective (by simpa using h) hA (by simpa using hB)

theorem vol_free_ge {F G : Finset E} (h : F ⊆ G) {A B : Set (E → Bool)} (hA : IsUpperSet A) (hB : Outside F B)
    (hA' : MeasurableSet A) (hB' : MeasurableSet B) :
    (vol P s ⊥ F).toMeasure.real A * (vol P s ⊥ G).toMeasure.real B ≤ (vol P s ⊥ G).toMeasure.real (A ∩ B) := by
  rw [law_real (hA'.inter hB'), law_real hA', law_real hB']
  exact prob_free_ge Subtype.val_injective Subtype.val_injective (by simpa using h) hA (by simpa using hB)

theorem vol_mono {F G : Finset E} (h : F ⊆ G) {A : Set (E → Bool)} (hA : IsUpperSet A) (hA' : MeasurableSet A) :
    (vol P s ⊥ F).toMeasure.real A ≤ (vol P s ⊥ G).toMeasure.real A ∧ (vol P s ⊤ G).toMeasure.real A ≤ (vol P s ⊤ F).toMeasure.real A := by
  simpa using And.intro (vol_free_ge (P := P) (s := s) h hA (B := .univ) (fun _ _ _ _ => trivial) hA' .univ)
    (vol_wired_le (P := P) (s := s) h hA (B := .univ) (fun _ _ _ _ => trivial) hA' .univ)

variable (P s)

theorem exists_state (b : Bool) : ∃ φ, Tendsto (vol P s fun _ => b) atTop (𝓝 φ) := by
  have h F : ∃ c, Tendsto (fun G => (vol P s (fun _ => b) G).toMeasure.real (allOpen F)) atTop (𝓝 c) := by
    have hF := isUpperSet_allOpen F
    have hF' := (isClopen_allOpen F).isOpen.measurableSet
    cases b
    · exact ⟨_, tendsto_atTop_ciSup (fun _ _ h => (vol_mono h hF hF').1) ⟨1, by rintro _ ⟨_, rfl⟩; exact measureReal_le_one⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (fun _ _ h => (vol_mono h hF hF').2) ⟨0, by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg⟩⟩
  choose c hc using h
  obtain ⟨φ, rfl⟩ := isClosedEmbedding_allOpen.isClosed_range.mem_of_tendsto (tendsto_pi_nhds.2 hc) (.of_forall fun G => ⟨_, rfl⟩)
  exact ⟨φ, isClosedEmbedding_allOpen.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hc)⟩

/-- The free state (`b = false`) and the wired state (`b = true`). -/
noncomputable def state (b : Bool) : ProbabilityMeasure (E → Bool) := (exists_state P s b).choose

variable {P s} {b : Bool}

theorem tendsto_state : Tendsto (vol P s fun _ => b) atTop (𝓝 (state P s b)) := (exists_state P s b).choose_spec

theorem tendsto_clopen {A : Set (E → Bool)} (hA : IsClopen A) :
    Tendsto (fun F => (vol P s (fun _ => b) F).toMeasure.real A) atTop (𝓝 ((state P s b).toMeasure.real A)) :=
  (NNReal.continuous_coe.tendsto _).comp (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_state hA)

/-- The event `A` for the configuration which is replaced by `η` off `F`. -/
def trunc (F : Finset E) (η : E → Bool) (A : Set (E → Bool)) : Set (E → Bool) := {ω | extend ((↑) : F → E) (fun e => ω e) η ∈ A}

theorem isClopen_trunc (F : Finset E) (A : Set (E → Bool)) : IsClopen (trunc F η A) :=
  (isClopen_discrete {σ : F → Bool | extend ((↑) : F → E) σ η ∈ A}).preimage (continuous_pi fun e : F => continuous_apply e.1)

theorem isUpperSet_trunc (F : Finset E) {A : Set (E → Bool)} (hA : IsUpperSet A) : IsUpperSet (trunc F η A) :=
  fun _ _ h => hA (extend_le (fun e : F => h e) le_rfl)

theorem vol_trunc (F : Finset E) {A : Set (E → Bool)} (hA : MeasurableSet A) :
    (vol P s η F).toMeasure.real (trunc F η A) = (vol P s η F).toMeasure.real A := by
  rw [law_real hA, law_real (isClopen_trunc F A).isOpen.measurableSet]
  exact prob_congr fun σ => by simp only [trunc, Set.mem_ofPred_eq, Subtype.val_injective.extend_apply]

theorem vol_le_state (F : Finset E) {A : Set (E → Bool)} (hA : IsUpperSet A) (h : IsOpen A) :
    (vol P s ⊥ F).toMeasure.real A ≤ (state P s false).toMeasure.real A := by
  have hT' := isClopen_trunc (η := ⊥) F A
  refine (vol_trunc F h.measurableSet).symm.trans_le ((ge_of_tendsto (tendsto_clopen hT') ?_).trans
    (measureReal_mono fun ω hω => hA ((extend_le le_rfl bot_le).trans_eq (extend_agree fun _ _ => rfl)) hω))
  filter_upwards [eventually_ge_atTop F] with G hG
  exact (vol_mono hG (isUpperSet_trunc F hA) hT'.isOpen.measurableSet).1

theorem state_le_vol (F : Finset E) {A : Set (E → Bool)} (hA : IsUpperSet A) (h : IsClosed A) :
    (state P s true).toMeasure.real A ≤ (vol P s ⊤ F).toMeasure.real A := by
  have hT' := isClopen_trunc (η := ⊤) F A
  refine (measureReal_mono fun ω hω => ?_).trans ((le_of_tendsto (tendsto_clopen hT') ?_).trans_eq (vol_trunc F h.measurableSet))
  · exact hA ((extend_agree (j := ((↑) : F → E)) (η := ω) fun _ _ => rfl).symm.trans_le (extend_le le_rfl le_top)) hω
  · filter_upwards [eventually_ge_atTop F] with G hG
    exact (vol_mono hG (isUpperSet_trunc F hA) hT'.isOpen.measurableSet).2

theorem toReal_mono_iff {μ ν : ProbabilityMeasure (E → Bool)} {A : Set (E → Bool)} :
    μ.toMeasure.real A ≤ ν.toMeasure.real A ↔ μ.toMeasure A ≤ ν.toMeasure A :=
  ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)

theorem tendsto_open {A : Set (E → Bool)} (hA : IsUpperSet A) (h : IsOpen A) :
    Tendsto (fun F => (vol P s ⊥ F).toMeasure.real A) atTop (𝓝 ((state P s false).toMeasure.real A)) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_of_le_liminf_of_limsup_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_state h) (limsup_le_of_le (h := .of_forall fun F => toReal_mono_iff.1 (vol_le_state F hA h))))

theorem tendsto_closed {A : Set (E → Bool)} (hA : IsUpperSet A) (h : IsClosed A) :
    Tendsto (fun F => (vol P s ⊤ F).toMeasure.real A) atTop (𝓝 ((state P s true).toMeasure.real A)) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le (h := .of_forall fun F => toReal_mono_iff.1 (state_le_vol F hA h))) (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_state h))

theorem state_fkg {A B : Set (E → Bool)} (hA : IsUpperSet A) (hA' : IsOpen A) (hB : IsUpperSet B) (hB' : IsOpen B) :
    (state P s false).toMeasure.real A * (state P s false).toMeasure.real B ≤ (state P s false).toMeasure.real (A ∩ B) := by
  refine le_of_tendsto_of_tendsto' ((tendsto_open hA hA').mul (tendsto_open hB hB')) (tendsto_open (hA.inter hB) (hA'.inter hB')) fun F => ?_
  rw [law_real hA'.measurableSet, law_real hB'.measurableSet, law_real (hA'.inter hB').measurableSet]
  exact prob_fkg Subtype.val_injective hA hB

/-! ### Symmetries and mixing -/

omit [Countable E] in
theorem prob_range (hj : Injective j) {j₁ : κ → E} (hj₁ : Injective j₁) (h : Set.range j₁ = Set.range j) (A : Set (E → Bool)) :
    prob P s j η A = prob P s j₁ η A := by
  have hC B : prob P s j η (B ∩ {ω | ∀ e ∉ Set.range j₁, ω e = η e}) = prob P s j η B :=
    prob_congr fun σ => and_iff_left fun e he => extend_apply' _ _ _ fun h' => he (h.ge h')
  have h' := hC .univ
  rw [Set.univ_inter, prob_univ] at h'
  rw [← hC, prob_inter hj hj₁ h.subset fun _ _ => rfl, h', mul_one]

variable {T : E ≃ E} {t : V ≃ V}

theorem reachable_symm (h : ∀ e, s (T e) = (s e).map t) (ω : E → Bool) (x y : V) :
    (graph s (ω ∘ T)).Reachable x y ↔ (graph s ω).Reachable (t x) (t y) := by
  let I : graph s (ω ∘ T) ≃g graph s ω := ⟨t, fun {x y} => by
    simp only [graph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, t.injective.ne_iff]
    refine and_congr_left fun _ => ⟨fun ⟨e, he, h'⟩ => ⟨T.symm e, by simpa, ?_⟩, fun ⟨e, he, h'⟩ => ⟨T e, he, by rw [h, h']; rfl⟩⟩
    refine Sym2.map.injective t.injective ?_
    rw [← h, T.apply_symm_apply, h']; rfl⟩
  exact I.reachable_iff.symm

theorem infinite_symm (h : ∀ e, s (T e) = (s e).map t) (ω : E → Bool) (x : V) : (cluster s (ω ∘ T) x).Infinite ↔ (cluster s ω (t x)).Infinite := by
  rw [← Set.infinite_image_iff t.injective.injOn]
  refine iff_of_eq (congrArg _ (Set.ext fun z => ?_))
  obtain ⟨z, rfl⟩ := t.surjective z
  exact (t.injective.mem_set_image (s := cluster s (ω ∘ T) x)).trans (reachable_symm h ω x z)

theorem label_symm (h : ∀ e, s (T e) = (s e).map t) (ω : E → Bool) (x y : V) :
    label s (ω ∘ T) x = label s (ω ∘ T) y ↔ label s ω (t x) = label s ω (t y) := by
  rw [label_eq_iff, label_eq_iff, reachable_symm h, infinite_symm h, infinite_symm h]

theorem map_state (h : ∀ e, s (T e) = (s e).map t) : (state P s b).toMeasure.map (fun ω => ω ∘ T) = (state P s b).toMeasure := by
  have hc : Continuous fun ω : E → Bool => ω ∘ T := continuous_pi fun e => continuous_apply _
  refine congrArg ProbabilityMeasure.toMeasure (ext_of_allOpen (μ := (state P s b).map fun ω => ω ∘ T) fun F₀ => ?_)
  have hA := isClopen_allOpen F₀
  refine (map_measureReal_apply hc.measurable hA.isOpen.measurableSet).trans (tendsto_nhds_unique
    ((tendsto_clopen (hA.preimage hc)).comp (f := fun F : Finset E => F.map T.toEmbedding) (tendsto_atTop.2 fun G => ?_)) ((tendsto_clopen hA).congr fun F => ?_))
  · filter_upwards [eventually_ge_atTop (G.map T.symm.toEmbedding)] with F hF e he
    exact mem_map.2 ⟨T.symm e, hF (mem_map_of_mem _ he), T.apply_symm_apply e⟩
  · rw [comp_apply, law_real hA.isOpen.measurableSet, law_real (hA.preimage hc).isOpen.measurableSet]
    refine .trans ?_ (prob_range (j := fun e : F => T e) (T.injective.comp Subtype.val_injective) Subtype.val_injective
      (by ext; simp [← T.eq_symm_apply]) _)
    have he (σ : F → Bool) : extend (fun e : F => T e) σ (fun _ => b) ∘ T = extend ((↑) : F → E) σ fun _ => b := by
      ext e
      by_cases he : e ∈ F
      · exact ((T.injective.comp Subtype.val_injective).extend_apply σ _ ⟨e, he⟩).trans (Subtype.val_injective.extend_apply σ _ ⟨e, he⟩).symm
      · rw [comp_apply, extend_apply' _ _ _ (by simpa using he), extend_apply' _ _ _ (by simpa using he)]
    have hB (i : F) (σ : F → Bool) : (∀ x ∈ s i.1, ∀ y ∈ s i.1, label s (extend ((↑) : F → E) σ fun _ => b) x = label s (extend ((↑) : F → E) σ fun _ => b) y) ↔
        ∀ x ∈ s (T i.1), ∀ y ∈ s (T i.1), label s (extend (fun e : F => T e) σ fun _ => b) x = label s (extend (fun e : F => T e) σ fun _ => b) y := by
      simp only [h, Sym2.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ← label_symm h, he]
    have hT := T.injective.comp (Subtype.val_injective (p := (· ∈ F)))
    refine (prob_le_of_below (fun i σ => (hB i σ).1) Subtype.val_injective hT fun σ τ h' hσ => ?_).antisymm
      (prob_le_of_below (fun i σ => (hB i σ).2) hT Subtype.val_injective fun σ τ h' hσ => ?_)
    · change extend (fun e : F => T e) τ (fun _ => b) ∘ T ∈ allOpen F₀
      rw [he]
      exact isUpperSet_allOpen F₀ (extend_le h' le_rfl) hσ
    · change extend (fun e : F => T e) σ (fun _ => b) ∘ T ∈ allOpen F₀ at hσ
      rw [he] at hσ
      exact isUpperSet_allOpen F₀ (extend_le h' le_rfl) hσ

theorem abs_cov_le {u x y β β' : ℝ} (h : 0 ≤ β) (h' : 0 ≤ β') (h₁ : β + β' = 1) (hx : x ≤ u * β) (hy : y ≤ u * β') :
    |x - (x + y) * β| ≤ u - (x + y) := by
  obtain rfl : β' = 1 - β := by linarith
  have h₂ : 0 ≤ u - (x + y) := by linarith
  exact abs_le.2 ⟨by nlinarith [mul_nonneg h₂ h'], by nlinarith [mul_nonneg h₂ h]⟩

/-- Decorrelation from the exterior of a finite volume. -/
theorem state_cov {F : Finset E} {A B : Set (E → Bool)} (hA : IsUpperSet A) (hA' : IsClopen A) (hB : IsClopen B) (hF : Outside F B) :
    |(state P s b).toMeasure.real (A ∩ B) - (state P s b).toMeasure.real A * (state P s b).toMeasure.real B| ≤
      |(vol P s (fun _ => b) F).toMeasure.real A - (state P s b).toMeasure.real A| := by
  have h₁ := measureReal_inter_add_sdiff (μ := (state P s b).toMeasure) (s := A) (t := B) hB.isOpen.measurableSet
  have h₂ := probReal_add_probReal_compl (μ := (state P s b).toMeasure) hB.isOpen.measurableSet
  have h₃ := measureReal_nonneg (μ := (state P s b).toMeasure) (s := B)
  have h₄ := measureReal_nonneg (μ := (state P s b).toMeasure) (s := Bᶜ)
  rw [Set.sdiff_eq] at h₁
  have hF' : Outside F Bᶜ := fun ω ω' h hω hω' => hω (hF ω' ω (fun e he => (h e he).symm) hω')
  rw [← h₁]
  cases b
  · have key {B} (hB : IsClopen B) (hF : Outside F B) := neg_le_neg (le_of_tendsto_of_tendsto ((tendsto_clopen (P := P) (s := s) (b := false) hB).const_mul _)
      (tendsto_clopen (hA'.inter hB)) ((eventually_ge_atTop F).mono fun G hG => vol_free_ge hG hA hF hA'.isOpen.measurableSet hB.isOpen.measurableSet))
    have h := abs_cov_le h₃ h₄ h₂ ((key hB hF).trans_eq (neg_mul ..).symm) ((key hB.compl hF').trans_eq (neg_mul ..).symm)
    rw [← abs_neg] at h
    exact (le_of_eq_of_le (by congr 1; ring) h).trans ((le_abs_self _).trans_eq (by rw [← abs_neg]; congr 1; ring!))
  · have key {B} (hB : IsClopen B) (hF : Outside F B) := le_of_tendsto_of_tendsto (tendsto_clopen (P := P) (s := s) (b := true) (hA'.inter hB))
      ((tendsto_clopen hB).const_mul _) ((eventually_ge_atTop F).mono fun G hG => vol_wired_le hG hA hF hA'.isOpen.measurableSet hB.isOpen.measurableSet)
    exact (abs_cov_le h₃ h₄ h₂ (key hB hF) (key hB.compl hF')).trans (le_abs_self _)

/-- Conditioning on likely events far away does not change the limit. -/
theorem tendsto_cond {A : Set (E → Bool)} (hA : IsUpperSet A) (hA' : IsClosed A) {F : ℕ → Finset E} (hF : Tendsto F atTop atTop) {B : ℕ → Set (E → Bool)}
    (hB : ∀ G : Finset E, ∀ᶠ n in atTop, Outside G (B n)) (hB' : ∀ n, MeasurableSet (B n)) {β : ℝ} (hβ : 0 < β) (h : ∀ᶠ n in atTop, β ≤ (vol P s ⊤ (F n)).toMeasure.real (B n)) :
    Tendsto (fun n => (vol P s ⊤ (F n)).toMeasure.real (A ∩ B n) / (vol P s ⊤ (F n)).toMeasure.real (B n)) atTop (𝓝 ((state P s true).toMeasure.real A)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨G, hG⟩ := (Metric.tendsto_nhds.1 (tendsto_closed (P := P) (s := s) hA hA') (ε * β / 2) (by positivity)).exists
  filter_upwards [hB G, hF.eventually_ge_atTop G, h] with n hn hG' h₆
  let μ := (vol P s ⊤ (F n)).toMeasure
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := A) (hB' n)
  have h₂ := probReal_add_probReal_compl (μ := μ) (hB' n)
  have hn' : Outside G (B n)ᶜ := fun ω ω' h hω hω' => hω (hn ω' ω (fun e he => (h e he).symm) hω')
  rw [Set.sdiff_eq] at h₁
  have h₃ := abs_cov_le measureReal_nonneg measureReal_nonneg h₂ (vol_wired_le hG' hA hn hA'.measurableSet (hB' n)) (vol_wired_le hG' hA hn' hA'.measurableSet (hB' n).compl)
  have h₄ := state_le_vol (P := P) (s := s) (F n) hA hA'
  have h₅ := (vol_mono (P := P) (s := s) hG' hA hA'.measurableSet).2
  change β ≤ μ.real (B n) at h₆
  have h₇ : μ.real (B n) ≤ 1 := measureReal_le_one
  rw [h₁] at h₃
  rw [Real.dist_eq] at hG ⊢
  have h₈ := (le_abs_self _).trans_lt hG
  have h₉ : 0 < μ.real (B n) := hβ.trans_le h₆
  obtain ⟨h₃, h₃'⟩ := abs_le.1 h₃
  change |μ.real (A ∩ B n) / μ.real (B n) - _| < ε
  rw [div_sub' h₉.ne', abs_div, abs_of_pos h₉, div_lt_iff₀ h₉, abs_lt]
  have h₁₀ := mul_le_mul_of_nonneg_left h₇ (sub_nonneg.2 h₄)
  have h₁₁ := mul_nonneg (sub_nonneg.2 h₄) h₉.le
  have h₁₂ := mul_le_mul_of_nonneg_left h₆ hε.le
  constructor <;> nlinarith

theorem mixing_state {Γ : Type*} {T : Γ → E ≃ E} {t : Γ → V ≃ V} (h : ∀ a e, s (T a e) = (s e).map (t a)) (hT : ∀ e e', {a | T a e = e'}.Finite) :
    Mixing (state P s b).toMeasure (fun a ω => ω ∘ T a) cofinite := by
  have hc a : Continuous fun ω : E → Bool => ω ∘ T a := continuous_pi fun e => continuous_apply _
  refine .of_piSystem (fun a => ⟨(hc a).measurable, map_state (h a)⟩) generateFrom_allOpen isPiSystem_allOpen ?_
  rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.1 (tendsto_clopen (P := P) (s := s) (b := b) (isClopen_allOpen F₁)) ε hε).exists
  have hF₂ : ∀ᶠ a in cofinite, ∀ e ∈ F₂, ∀ e' ∈ F, T a e ≠ e' := (eventually_all_finset F₂).2 fun e _ => (eventually_all_finset F).2 fun e' _ => by simpa [eventually_cofinite] using hT e e'
  filter_upwards [hF₂] with a ha
  have hi : (state P s b).toMeasure.real ((fun ω => ω ∘ T a) ⁻¹' allOpen F₂) = (state P s b).toMeasure.real (allOpen F₂) := by
    rw [← map_measureReal_apply (hc a).measurable (isClopen_allOpen F₂).isOpen.measurableSet, map_state (h a)]
  refine (hi ▸ state_cov (F := F) (isUpperSet_allOpen F₁) (isClopen_allOpen F₁) ((isClopen_allOpen F₂).preimage (hc a)) fun ω ω' h hω e he => ?_).trans_lt hF
  exact (h _ fun h' => ha e he _ h' rfl).symm.trans (hω e he)

end PottsDiscontinuity.RC
