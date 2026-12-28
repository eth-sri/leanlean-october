module

public import PottsDiscontinuity.RC.Limit

/-! # Uniform colourings of the clusters

`kernel c A ξ ω` is the probability of the colours `ξ` on `A` when the finite clusters of `ω` get independent uniform
colours and the infinite clusters get the colour `c`. -/

@[expose] public section

open Finset Function MeasureTheory Filter Topology
open scoped Classical

namespace PottsDiscontinuity.RC

variable {V E : Type*} [Countable E] {s : E → Sym2 V}

/-! ### Topology of cluster events -/

theorem isOpen_reachable (x y : V) : IsOpen {ω | (graph s ω).Reachable x y} := by
  refine isOpen_of_finite ?_
  rintro ω ⟨w⟩
  induction w with
  | nil => exact ⟨∅, fun _ _ => .rfl⟩
  | cons h w ih =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨⟨e, he, h'⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
    exact ⟨insert e F, fun ω' h => .trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2
      ⟨⟨e, (h e (mem_insert_self ..)).trans he, h'⟩, hne⟩)) (hF ω' fun e he => h e (mem_insert_of_mem he))⟩

variable (hs : ∀ x, {e | x ∈ s e}.Finite)
include hs

theorem isOpen_finite_cluster (x : V) (B : Set V) : IsOpen {ω | (cluster s ω x).Finite ∧ cluster s ω x ⊆ B} := isOpen_of_finite fun ω ⟨h, hB⟩ => by
  refine ⟨(h.biUnion fun y _ => hs y).toFinset, fun ω' hω => ?_⟩
  have key : cluster s ω' x ⊆ cluster s ω x := fun y hy => by
    rw [cluster, Set.mem_ofPred_eq, SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact .rfl
    | tail _ h₁ ih =>
      obtain ⟨⟨e, he, h'⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h₁
      refine SimpleGraph.Reachable.trans ih (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, (hω e ?_).symm.trans he, h'⟩, hne⟩))
      exact (h.biUnion fun y _ => hs y).mem_toFinset.2 (Set.mem_biUnion ih (by simp [h']))
  exact ⟨h.subset key, key.trans hB⟩

/-- Labels of sites and of the common infinite cluster. -/
noncomputable def lab (s : E → Sym2 V) (ω : E → Bool) (z : Option V) : Option (Set V) := z.elim none (label s ω)

theorem isClosed_lab : ∀ z w : Option V, IsClosed {ω | lab s ω z = lab s ω w}
  | none, none => by simp [lab]
  | some x, none => by
    have := isOpen_finite_cluster hs x .univ
    simpa [lab, label_eq_none, ← isOpen_compl_iff, Set.compl_ofPred] using this
  | none, some x => by
    have := isOpen_finite_cluster hs x .univ
    simpa [lab, eq_comm (a := none), label_eq_none, ← isOpen_compl_iff, Set.compl_ofPred] using this
  | some x, some y => by
    rw [← isOpen_compl_iff]
    convert (isOpen_finite_cluster hs x {y}ᶜ).union (isOpen_finite_cluster hs y {x}ᶜ) using 1
    ext ω
    have h : x ∈ cluster s ω y ↔ y ∈ cluster s ω x := ⟨.symm, .symm⟩
    simp only [lab, Option.elim_some, label_eq_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and_or, Set.not_infinite, Set.mem_union,
      Set.subset_compl_singleton_iff, h, ← or_and_right]
    exact and_comm

omit hs in
theorem lab_mono {ω ω' : E → Bool} (h : ω ≤ ω') : ∀ z w : Option V, lab s ω z = lab s ω w → lab s ω' z = lab s ω' w := by
  have hi x (hx : label s ω x = none) : label s ω' x = none :=
    label_eq_none.2 ((label_eq_none.1 hx).mono fun _ => .mono (graph_mono h))
  rintro (_ | x) (_ | y) h'
  exacts [rfl, (hi y h'.symm).symm, hi x h', label_mono h h']

omit hs

/-! ### Colourings -/

variable {q : ℕ} (c : Set.Icc 1 q)

noncomputable def finite (s : E → Sym2 V) (ω : E → Bool) (A : Finset V) : Finset (Option (Set V)) := (A.image (label s ω)).erase none

noncomputable def kernel (s : E → Sym2 V) (A : Finset V) (ξ : V → Set.Icc 1 q) (ω : E → Bool) : ℝ :=
  if (∀ x ∈ A, ∀ y ∈ A, label s ω x = label s ω y → ξ x = ξ y) ∧ ∀ x ∈ A, label s ω x = none → ξ x = c then
    ((q : ℝ) ^ (finite s ω A).card)⁻¹ else 0

variable {c} {ω : E → Bool} {A Λ : Finset V} {ξ : V → Set.Icc 1 q}

/-- The sites outside `Λ` get the colour `c`. -/
noncomputable def outer (c : Set.Icc 1 q) (σ : ↥(Λ : Set V) → Set.Icc 1 q) (x : V) : Set.Icc 1 q := if h : x ∈ Λ then σ ⟨x, h⟩ else c

theorem outer_coe (σ : ↥(Λ : Set V) → Set.Icc 1 q) (x : (Λ : Set V)) : outer c σ x = σ x := dite_eq_left x.2

theorem outer_notMem (σ : ↥(Λ : Set V) → Set.Icc 1 q) {x : V} (hx : x ∉ Λ) : outer c σ x = c := dite_eq_right hx

/-- The colours agree along an edge. -/
def Agree (c : Set.Icc 1 q) (σ : ↥(Λ : Set V) → Set.Icc 1 q) (e : Sym2 V) : Prop := ∀ x ∈ e, ∀ y ∈ e, outer c σ x = outer c σ y

def Matches (A : Finset V) (ξ : V → Set.Icc 1 q) (σ : ↥(Λ : Set V) → Set.Icc 1 q) : Prop := ∀ x : (Λ : Set V), x.1 ∈ A → σ x = ξ x

/-- Colourings of a finite set which are constant on clusters. -/
theorem card_colourings (hA : A ⊆ Λ) : ((univ.filter fun σ : ↥(Λ : Set V) → Set.Icc 1 q => Matches A ξ σ ∧
    (∀ x y : (Λ : Set V), label s ω x = label s ω y → σ x = σ y) ∧ ∀ x : (Λ : Set V), label s ω x = none → σ x = c).card : ℝ) =
      (q : ℝ) ^ (finite s ω Λ).card * kernel c s A ξ ω := by
  have hq : (q : ℝ) ≠ 0 := by have := c.2.1.trans c.2.2; positivity
  by_cases h : (∀ x ∈ A, ∀ y ∈ A, label s ω x = label s ω y → ξ x = ξ y) ∧ ∀ x ∈ A, label s ω x = none → ξ x = c
  · let L := finite s ω Λ
    let S (l : L) : Finset (Set.Icc 1 q) := univ.filter fun d => ∀ x ∈ A, label s ω x = l → ξ x = d
    have hL {x} (hx : x ∈ Λ) : label s ω x ∈ L ↔ label s ω x ≠ none := by simp only [L, finite, mem_erase, mem_image_of_mem _ hx, and_true]
    have hr (l : L) : ∃ x : (Λ : Set V), label s ω x = l := by
      obtain ⟨x, hx, h⟩ := mem_image.1 (mem_erase.1 l.2).2
      exact ⟨⟨x, hx⟩, h⟩
    choose r hr using hr
    have h₁ : (univ.filter fun σ : ↥(Λ : Set V) → Set.Icc 1 q => Matches A ξ σ ∧
        (∀ x y : (Λ : Set V), label s ω x = label s ω y → σ x = σ y) ∧ ∀ x : (Λ : Set V), label s ω x = none → σ x = c).card = (Fintype.piFinset S).card := by
      refine card_nbij' (fun σ l => σ (r l)) (fun f x => if h : label s ω x ∈ L then f ⟨_, h⟩ else c) (fun σ hσ => ?_) (fun f hf => ?_) (fun σ hσ => ?_) fun f _ => ?_
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe, Fintype.mem_piFinset, S, mem_filter] at hσ ⊢
        exact fun l x hx hl => (hσ.1 ⟨x, hA hx⟩ hx).symm.trans (hσ.2.1 _ _ (hl.trans (hr l).symm))
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe, Fintype.mem_piFinset, S, mem_filter] at hf ⊢
        refine ⟨fun x hx => ?_, fun x y hxy => by simp only [hxy], fun x hx => by split_ifs with h; exacts [((hL x.2).1 h hx).elim, rfl]⟩
        dsimp only
        split_ifs with hl
        · exact (hf _ x hx rfl).symm
        · exact (h.2 x hx (not_not.1 (mt (hL x.2).2 hl))).symm
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
        ext1 x
        dsimp only
        split_ifs with hl
        · exact hσ.2.1 _ _ (hr _)
        · exact (hσ.2.2 x (not_not.1 (mt (hL x.2).2 hl))).symm
      · ext1 l
        simp [hr]
    have h₂ (l : L) : (S l).card = if l.1 ∈ finite s ω A then 1 else q := by
      split_ifs with hl
      · obtain ⟨x, hx, hl⟩ := mem_image.1 (mem_erase.1 hl).2
        refine card_eq_one.2 ⟨ξ x, ?_⟩
        ext d
        simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => (h x hx hl).symm, fun hd y hy h' => (h.1 y hy x hx (h'.trans hl.symm)).trans hd.symm⟩
      · have : S l = univ := filter_true_of_mem fun d _ x hx h => (hl (mem_erase.2 ⟨(mem_erase.1 l.2).1, mem_image.2 ⟨x, hx, h⟩⟩)).elim
        simp [this]
    have h₃ : finite s ω A ⊆ L := erase_subset_erase _ (image_subset_image hA)
    rw [h₁, Fintype.card_piFinset, kernel, ite_eq_left h]
    simp only [h₂]
    rw [prod_ite, prod_const_one, one_mul, prod_const, eq_mul_inv_iff_mul_eq₀ (by positivity)]
    rw_mod_cast [← pow_add]
    congr 1
    have h₄ : (univ.filter fun l : L => l.1 ∉ finite s ω A).card = (L \ finite s ω A).card := by
      refine card_nbij (·.1) (fun l hl => ?_) (Subtype.val_injective.injOn) fun l hl => ?_
      · simpa using hl
      · simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hl
        exact ⟨⟨l, hl.1⟩, by simpa using hl.2, rfl⟩
    rw [h₄, card_sdiff_add_card_eq_card h₃]
  · rw [kernel, ite_eq_right h, mul_zero, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    refine fun σ _ hσ => h ⟨fun x hx y hy hxy => ?_, fun x hx hx' => ?_⟩
    · rw [← hσ.1 ⟨x, hA hx⟩ hx, ← hσ.1 ⟨y, hA hy⟩ hy]
      exact hσ.2.1 _ _ hxy
    · rw [← hσ.1 ⟨x, hA hx⟩ hx]
      exact hσ.2.2 _ hx'

/-- Edwards–Sokal: colourings of `Λ`, weighted by the agreement along the edges, are uniform colourings of random clusters. -/
theorem edwards_sokal {P : Param} {ι : Type*} [Fintype ι] {j : ι → E} (hj : Injective j) {η : E → Bool} (h₀ : ∀ e ∉ Set.range j, η e = true → ∀ x ∈ s e, x ∉ Λ)
    (hη : ∀ (τ : ι → Bool) i, τ i = true → ∀ x ∈ s (j i), x ∉ Λ → label s (extend j τ η) x = none) (hA : A ⊆ Λ) :
    ∑ σ : ↥(Λ : Set V) → Set.Icc 1 q, (if Matches A ξ σ then ∏ i, (if Agree c σ (s (j i)) then 1 else 1 - P.p) else 0) =
      ∑ τ : ι → Bool, (∏ i, if τ i then P.p else 1 - P.p) * ((q : ℝ) ^ (finite s (extend j τ η) Λ).card * kernel c s A ξ (extend j τ η)) := by
  have hp (σ : ↥(Λ : Set V) → Set.Icc 1 q) : ∏ i, (if Agree c σ (s (j i)) then 1 else 1 - P.p) =
      ∑ τ : ι → Bool, if ∀ i, τ i = true → Agree c σ (s (j i)) then ∏ i, if τ i then P.p else 1 - P.p else 0 := by
    have := prod_univ_sum (t := fun _ : ι => (univ : Finset Bool)) (f := fun i b => if b then if Agree c σ (s (j i)) then P.p else 0 else 1 - P.p)
    rw [Fintype.piFinset_univ] at this
    refine (prod_congr rfl fun i _ => ?_).trans (this.trans (sum_congr rfl fun τ _ => ?_))
    · split_ifs <;> simp
    · split_ifs with h
      · exact prod_congr rfl fun i _ => by split_ifs with h' h'' <;> first | rfl | exact (h'' (h i h')).elim
      · obtain ⟨i, h⟩ := not_forall.1 h
        obtain ⟨hi, h⟩ := Classical.not_imp.1 h
        exact prod_eq_zero (mem_univ i) (by rw [ite_eq_left hi, ite_eq_right h])
  have hc (τ : ι → Bool) (σ : ↥(Λ : Set V) → Set.Icc 1 q) : (∀ i, τ i = true → Agree c σ (s (j i))) ↔
      (∀ x y : (Λ : Set V), label s (extend j τ η) x = label s (extend j τ η) y → σ x = σ y) ∧ ∀ x : (Λ : Set V), label s (extend j τ η) x = none → σ x = c := by
    constructor
    · intro h
      have hr {x y} (hxy : (graph s (extend j τ η)).Reachable x y) : outer c σ x = outer c σ y := by
        obtain ⟨w⟩ := hxy
        induction w with
        | nil => rfl
        | cons h' _ ih =>
          refine .trans ?_ ih
          obtain ⟨⟨e, he, h'⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h'
          by_cases hr : e ∈ Set.range j
          · obtain ⟨i, rfl⟩ := hr
            exact h i ((hj.extend_apply ..).symm.trans he) _ (by simp [h']) _ (by simp [h'])
          · have := h₀ e hr ((extend_apply' _ _ _ hr).symm.trans he)
            rw [outer_notMem σ (this _ (h' ▸ Sym2.mem_mk_left _ _)), outer_notMem σ (this _ (h' ▸ Sym2.mem_mk_right _ _))]
      have hi (x : (Λ : Set V)) (hx : (cluster s (extend j τ η) x).Infinite) : σ x = c := by
        obtain ⟨y, hy, hy'⟩ := hx.exists_notMem_finset Λ
        exact (outer_coe σ x).symm.trans ((hr hy).trans (outer_notMem σ hy'))
      refine ⟨fun x y hxy => (label_eq_iff.1 hxy).elim (fun h => ?_) fun h => (hi x h.1).trans (hi y h.2).symm, fun x hx => hi x (label_eq_none.1 hx)⟩
      rw [← outer_coe σ x, hr h, outer_coe]
    · rintro ⟨h, h'⟩ i hi x hx y hy
      by_cases hxy : x = y
      · rw [hxy]
      have hl : label s (extend j τ η) x = label s (extend j τ η) y := label_eq_iff.2 (.inl (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨j i, (hj.extend_apply ..).trans hi, (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩⟩, hxy⟩)))
      by_cases hx' : x ∈ Λ <;> by_cases hy' : y ∈ Λ <;> simp only [outer, hx', hy', dite_true, dite_false]
      · exact h _ _ hl
      · exact h' ⟨x, hx'⟩ (hl.trans (hη τ i hi y hy hy'))
      · exact (h' ⟨y, hy'⟩ (hl.symm.trans (hη τ i hi x hx hx'))).symm
  simp only [hp, hc, ← card_colourings hA]
  have h (p : Prop) [Decidable p] (Q : (ι → Bool) → Prop) [DecidablePred Q] (w : (ι → Bool) → ℝ) :
      (if p then ∑ τ, if Q τ then w τ else 0 else 0) = ∑ τ, if p ∧ Q τ then w τ else 0 := by
    split_ifs with h <;> simp [h]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun τ _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem finite_eq : finite s ω A = (A.filter fun x => label s ω x ≠ none).image (label s ω) := by
  ext z
  simp only [finite, mem_erase, mem_image, mem_filter]
  exact ⟨fun ⟨h, x, hx, h'⟩ => ⟨x, ⟨hx, h' ▸ h⟩, h'⟩, fun ⟨x, ⟨hx, h⟩, h'⟩ => ⟨h' ▸ h, x, hx, h'⟩⟩

/-- The kernel only depends on the relation between the labels of the sites in `A`. -/
theorem kernel_congr {V' E' : Type*} [Countable E'] {s' : E' → Sym2 V'} {ω' : E' → Bool} (t : V ↪ V') {ξ' : V' → Set.Icc 1 q} (h : ∀ x ∈ A, ξ x = ξ' (t x))
    (h₁ : ∀ x ∈ A, ∀ y ∈ A, label s ω x = label s ω y ↔ label s' ω' (t x) = label s' ω' (t y))
    (h₂ : ∀ x ∈ A, label s ω x = none ↔ label s' ω' (t x) = none) : kernel c s A ξ ω = kernel c s' (A.map t) ξ' ω' := by
  have h₃ : (finite s ω A).card = (finite s' ω' (A.map t)).card := by
    rw [finite_eq, finite_eq, map_eq_image, filter_image, image_image, filter_congr fun x hx => not_congr (h₂ x hx)]
    exact card_image_congr fun x hx y hy => h₁ x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
  rw [kernel, kernel, h₃]
  simp only [forall_mem_map]
  refine if_congr (and_congr (forall₂_congr fun x hx => forall₂_congr fun y hy => ?_) (forall₂_congr fun x hx => ?_)) rfl rfl
  · rw [h₁ x hx y hy, h x hx, h y hy]
  · rw [h₂ x hx, h x hx]

theorem kernel_empty : kernel c s ∅ ξ ω = 1 := by simp [kernel, finite]

theorem kernel_mem : 0 ≤ kernel c s A ξ ω ∧ kernel c s A ξ ω ≤ 1 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast c.2.1.trans c.2.2
  unfold kernel
  split_ifs
  · exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hq)⟩
  · exact ⟨le_rfl, zero_le_one⟩

variable (s A) in
/-- The relation between the labels of the sites in `A` and of the infinite cluster. -/
noncomputable def pattern (ω : E → Bool) (i : Option A × Option A) : Bool := lab s ω (i.1.map (↑)) = lab s ω (i.2.map (↑))

variable (c s A ξ) in
theorem exists_kernel : ∃ K : (Option A × Option A → Bool) → ℝ, ∀ ω, kernel c s A ξ ω = K (pattern s A ω) := by
  have h : FactorsThrough (kernel c s A ξ) (pattern s A) := fun ω ω' h => by
    have h' (z w : Option A) : lab s ω (Option.map ((↑) : A → V) z) = lab s ω (Option.map (↑) w) ↔ lab s ω' (Option.map ((↑) : A → V) z) = lab s ω' (Option.map (↑) w) := by
      simpa [pattern] using congrFun h (z, w)
    exact (kernel_congr (.refl V) (fun _ _ => rfl) (fun x hx y hy => h' (some ⟨x, hx⟩) (some ⟨y, hy⟩)) fun x hx => h' (some ⟨x, hx⟩) none).trans (by rw [map_refl])
  exact ⟨extend (pattern s A) (kernel c s A ξ) 0, fun ω => (h.extend_apply 0 ω).symm⟩

section Convergence
variable (hs : ∀ x, {e | x ∈ s e}.Finite)
include hs

theorem measurable_pattern : Measurable (pattern s A) := measurable_pi_iff.2 fun i => measurable_to_bool (by
  convert (isClosed_lab hs (i.1.map ((↑) : A → V)) (i.2.map (↑))).measurableSet using 1
  ext; simp [pattern])

theorem measurable_kernel : Measurable (kernel c s A ξ) := by
  obtain ⟨K, hK⟩ := exists_kernel s c A ξ
  exact (funext hK : kernel c s A ξ = K ∘ pattern s A) ▸ (measurable_of_countable K).comp (measurable_pattern hs)

theorem integrable_kernel (φ : Measure (E → Bool)) [IsFiniteMeasure φ] : Integrable (kernel c s A ξ) φ :=
  .of_bound (measurable_kernel hs).aestronglyMeasurable 1 (.of_forall fun ω => by rw [Real.norm_of_nonneg kernel_mem.1]; exact kernel_mem.2)

/-- Convergence of the probabilities that given pairs of labels agree implies convergence of the colourings. -/
theorem tendsto_kernel {β : Type*} {l : Filter β} {ν : β → ProbabilityMeasure (E → Bool)} {φ : ProbabilityMeasure (E → Bool)}
    (h : ∀ T : Finset (Option V × Option V), Tendsto (fun b => (ν b).toMeasure.real {ω | ∀ i ∈ T, lab s ω i.1 = lab s ω i.2}) l
      (𝓝 (φ.toMeasure.real {ω | ∀ i ∈ T, lab s ω i.1 = lab s ω i.2}))) :
    Tendsto (fun b => ∫ ω, kernel c s A ξ ω ∂(ν b).toMeasure) l (𝓝 (∫ ω, kernel c s A ξ ω ∂φ.toMeasure)) := by
  obtain ⟨K, hK⟩ := exists_kernel s c A ξ
  have hm := measurable_pattern (A := A) hs
  have hr (μ : ProbabilityMeasure (E → Bool)) (F : Finset (Option A × Option A)) : (μ.map (pattern s A)).toMeasure.real (allOpen F) =
      μ.toMeasure.real {ω | ∀ i ∈ F.image (Prod.map (Option.map ((↑) : A → V)) (Option.map (↑))), lab s ω i.1 = lab s ω i.2} := by
    refine (map_measureReal_apply hm (isClopen_allOpen F).isOpen.measurableSet).trans (congrArg _ ?_)
    ext ω
    simp only [allOpen, pattern, Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_true_eq, forall_mem_image]
    rfl
  have ht : Tendsto (fun b => (ν b).map (pattern s A)) l (𝓝 (φ.map (pattern s A))) :=
    isClosedEmbedding_allOpen.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun F => by simpa only [comp_apply, hr] using h _)
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht (BoundedContinuousFunction.mkOfCompact ⟨K, continuous_of_discreteTopology⟩)
  have hi (μ : ProbabilityMeasure (E → Bool)) : ∫ f, K f ∂(μ.map (pattern s A)).toMeasure = ∫ ω, kernel c s A ξ ω ∂μ.toMeasure := by
    simp only [hK]
    exact integral_map hm.aemeasurable (measurable_of_countable K).aestronglyMeasurable
  simpa only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, hi] using this

end Convergence

end PottsDiscontinuity.RC
