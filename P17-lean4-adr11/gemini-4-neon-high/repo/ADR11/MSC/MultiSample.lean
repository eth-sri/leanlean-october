module

public import ADR11.MSC.Marginal

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

abbrev pre (s : L → X) (A : Finset X) : Finset L := univ.filter fun l => s l ∈ A

def extendClusters (H : Finset (Finset X)) (s : L → X) : Finset (Finset L) :=
  H.image (pre s) ∪ univ.image fun l => {l}

omit [DecidableEq L] in
private lemma pre_univ (s : L → X) : pre s (univ : Finset X) = univ := filter_true_of_mem fun _ _ => mem_univ _

omit [Fintype X] [DecidableEq L] in
lemma pre_mono (s : L → X) {A B : Finset X} (h : A ⊆ B) : pre s A ⊆ pre s B :=
  fun _ hl => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hl).2⟩

omit [Fintype X] [DecidableEq L] in
private lemma pre_sub {s : L → X} (hs : Function.Surjective s) {A B : Finset X} :
    pre s A ⊆ pre s B ↔ A ⊆ B :=
  ⟨fun h x hx => let ⟨l, hl⟩ := hs x; hl ▸ (mem_filter.1 (h (mem_filter.2 ⟨mem_univ l, hl.symm ▸ hx⟩))).2, pre_mono s⟩

omit [Fintype X] [DecidableEq L] in
private lemma pre_inj {s : L → X} (hs : Function.Surjective s) {A B : Finset X} :
    pre s A = pre s B ↔ A = B :=
  ⟨fun h => subset_antisymm ((pre_sub hs).1 h.le) ((pre_sub hs).1 h.ge), (· ▸ rfl)⟩

omit [Fintype X] [DecidableEq L] in
private lemma pre_ssub {s : L → X} (hs : Function.Surjective s) {A B : Finset X} :
    pre s A ⊂ pre s B ↔ A ⊂ B := by
  rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne, pre_sub hs, Ne, Ne, pre_inj hs]

omit [Fintype X] [DecidableEq L] in
lemma pre_ne {s : L → X} (hs : Function.Surjective s) {A : Finset X} (hA : A.Nonempty) :
    (pre s A).Nonempty := let ⟨x, hx⟩ := hA; let ⟨l, hl⟩ := hs x; ⟨l, mem_filter.2 ⟨mem_univ l, hl.symm ▸ hx⟩⟩

omit [Fintype X] [DecidableEq L] in
private lemma card_le_pre {s : L → X} (hs : Function.Surjective s) (A : Finset X) : #A ≤ #(pre s A) :=
  (card_le_card (t := (pre s A).image s) fun x hx =>
    let ⟨l, hl⟩ := hs x; hl ▸ mem_image_of_mem s (mem_filter.2 ⟨mem_univ l, hl.symm ▸ hx⟩)).trans card_image_le

noncomputable def SpeciesTree.extendLength (σ : SpeciesTree X) (s : L → X) (B : Finset L) : ℝ :=
  if h : ∃ A ∈ σ.clusters, pre s A = B ∧ 2 ≤ #B then σ.length h.choose else 1

noncomputable def SpeciesTree.extend (σ : SpeciesTree X) (s : L → X)
    (hs : Function.Surjective s) : SpeciesTree L where
  clusters := extendClusters σ.clusters s
  univ_mem := mem_union_left _ (mem_image.2 ⟨univ, σ.univ_mem, by simp [pre]⟩)
  singleton_mem l := mem_union_right _ (mem_image_of_mem _ (mem_univ l))
  nonempty_of_mem B hB := (mem_union.1 hB).elim
    (fun h => let ⟨A, hA, e⟩ := mem_image.1 h; e ▸ pre_ne hs (σ.nonempty_of_mem A hA))
    (fun h => let ⟨l, _, e⟩ := mem_image.1 h; e ▸ singleton_nonempty l)
  laminar B hB C hC := by
    have hsing (l : L) (D : Finset L) : {l} ⊆ D ∨ D ⊆ {l} ∨ Disjoint {l} D := by by_cases h : l ∈ D <;> simp [h]
    rcases mem_union.1 hB with hB | hB
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
      rcases mem_union.1 hC with hC | hC
      · obtain ⟨A', hA', rfl⟩ := mem_image.1 hC
        rcases σ.laminar A hA A' hA' with h | h | h
        · exact .inl (pre_mono s h)
        · exact .inr (.inl (pre_mono s h))
        · exact .inr (.inr (disjoint_left.2 fun _ h1 h2 => disjoint_left.1 h (mem_filter.1 h1).2 (mem_filter.1 h2).2))
      · obtain ⟨l, -, rfl⟩ := mem_image.1 hC
        rcases hsing l (pre s A) with h | h | h; exacts [.inr (.inl h), .inl h, .inr (.inr h.symm)]
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hB; exact hsing l C
  length := σ.extendLength s
  length_pos B _ hBu := by
    unfold SpeciesTree.extendLength; split_ifs with h
    · exact σ.length_pos _ h.choose_spec.1 fun hu => hBu (by rw [← h.choose_spec.2.1, hu]; simp [pre])
    · exact one_pos

private lemma extendLength_pre (σ : SpeciesTree X) {s : L → X} (hs : Function.Surjective s)
    {A : Finset X} (hA : A ∈ σ.clusters) (h2 : 2 ≤ #(pre s A)) :
    σ.extendLength s (pre s A) = σ.length A := by
  unfold SpeciesTree.extendLength
  have h : ∃ A' ∈ σ.clusters, pre s A' = pre s A ∧ 2 ≤ #(pre s A) := ⟨A, hA, rfl, h2⟩
  rw [dite_eq_left h, (pre_inj hs).1 h.choose_spec.2.1]

theorem SpeciesTree.rootedDist_extend (σ : SpeciesTree X) {s : L → X}
    (hs : Function.Surjective s) (h2 : ∀ x, #(univ.filter fun l => s l = x) ≤ 2)
    (G : Finset (Finset L)) :
    σ.rootedDist s G = (σ.extend s hs).rootedDist id G := by
  have hE : IsHierarchy (extendClusters σ.clusters s) := (σ.extend s hs).isHierarchy
  have hPK {A : Finset X} (hA : A ∈ σ.clusters) (h2' : 2 ≤ #(pre s A)) :
      populationKernel (L := L) σ.length A = populationKernel (σ.extendLength s) (pre s A) := by
    unfold populationKernel; by_cases hAu : A = univ
    · rw [ite_eq_left hAu, ite_eq_left (hAu ▸ pre_univ s)]
    · rw [ite_eq_right hAu, ite_eq_right (fun h => hAu ((pre_inj hs).1 (h.trans (pre_univ s).symm))),
        extendLength_pre σ hs hA h2']
  have hsf A : sampledForest s A = sampledForest id (pre s A) := by unfold sampledForest; congr 1; ext l; simp [pre]
  suffices ∀ {A : Finset X}, A ∈ σ.clusters → ∀ G,
      forestDist σ.clusters σ.length s A G = forestDist (extendClusters σ.clusters s) (σ.extendLength s) id (pre s A) G by
    unfold SpeciesTree.rootedDist; rw [this σ.univ_mem G, pre_univ]; rfl
  intro A hA G
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  obtain ⟨x, hx⟩ := σ.nonempty_of_mem A hA
  rcases Nat.lt_or_ge 1 #A with hA2 | hA1
  · have hch : childClusters (extendClusters σ.clusters s) (pre s A) = (childClusters σ.clusters A).image (pre s) := by
      ext C; rw [mem_image]; constructor
      · intro hC; obtain ⟨hCE, hCA, hmax⟩ := mem_childClusters.1 hC
        rcases mem_union.1 hCE with hCE | hCE
        · obtain ⟨D, hD, rfl⟩ := mem_image.1 hCE
          exact ⟨D, mem_childClusters.2 ⟨hD, (pre_ssub hs).1 hCA, fun D' hD' hDD' hD'A =>
            hmax _ (mem_union_left _ (mem_image_of_mem _ hD')) ((pre_ssub hs).2 hDD') ((pre_ssub hs).2 hD'A)⟩, rfl⟩
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hCE
          obtain ⟨B, hB, hlB⟩ := σ.isHierarchy.exists_mem_childClusters hA2 (mem_filter.1 (hCA.subset (mem_singleton_self l))).2
          refine ⟨B, hB, (singleton_subset_iff.2 (mem_filter.2 ⟨mem_univ _, hlB⟩) : {l} ⊆ pre s B).eq_or_ssubset.elim Eq.symm fun h =>
            absurd ((pre_ssub hs).2 (mem_childClusters.1 hB).2.1)
              (hmax _ (mem_union_left _ (mem_image_of_mem _ (mem_childClusters.1 hB).1)) h)⟩
      · rintro ⟨B, hB, rfl⟩; obtain ⟨hBH, hBA, hmax⟩ := mem_childClusters.1 hB
        refine mem_childClusters.2 ⟨mem_union_left _ (mem_image_of_mem _ hBH), (pre_ssub hs).2 hBA, fun C hC hBC hCA => ?_⟩
        rcases mem_union.1 hC with hC | hC
        · obtain ⟨D, hD, rfl⟩ := mem_image.1 hC; exact hmax D hD ((pre_ssub hs).1 hBC) ((pre_ssub hs).1 hCA)
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hC; exact (pre_ne hs (σ.nonempty_of_mem B hBH)).ne_empty (ssubset_singleton_iff.1 hBC)
    let e : childClusters σ.clusters A ≃ childClusters (extendClusters σ.clusters s) (pre s A) :=
      Equiv.ofBijective (fun B => ⟨pre s B, hch ▸ mem_image_of_mem _ B.2⟩)
        ⟨fun _ _ h => Subtype.ext ((pre_inj hs).1 (congrArg Subtype.val h)), fun C => by
          obtain ⟨B, hB, hBC⟩ := mem_image.1 (show (C : Finset L) ∈ (childClusters σ.clusters A).image (pre s) from hch ▸ C.2)
          exact ⟨⟨B, hB⟩, Subtype.ext hBC⟩⟩
    rw [forestDist.eq_1 σ.clusters, forestDist.eq_1 (extendClusters σ.clusters s),
      ← (e.arrowCongr (Equiv.refl _)).sum_comp]
    refine sum_congr rfl fun g _ => ?_; congr 1
    · rw [← e.prod_comp]; exact prod_congr rfl fun B _ => by
        simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
        exact ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1 _
    · rw [hPK hA ((show 2 ≤ #A from hA2).trans (card_le_pre hs A)), hsf A]
      congr 2; symm; conv_lhs => rw [← map_univ_equiv e, sup_map]
      exact sup_congr rfl fun B _ => by simp [Equiv.arrowCongr_apply]
  · obtain rfl : A = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => card_le_one.1 hA1 y hy x hx⟩
    have hpre : pre s {x} = univ.filter fun l => s l = x := by simp [pre]
    have hx1 : 1 ≤ #(univ.filter fun l => s l = x) := let ⟨l, hl⟩ := hs x; card_pos.2 ⟨l, mem_filter.2 ⟨mem_univ l, hl⟩⟩
    rcases (show #(univ.filter fun l => s l = x) = 1 ∨ #(univ.filter fun l => s l = x) = 2 by have := h2 x; omega) with h1 | h2'
    · obtain ⟨l, hl⟩ := card_eq_one.1 h1
      rw [forestDist_singleton_of_card_le_one σ.isHierarchy σ.length h1.le, hpre, hl,
        forestDist_id_singleton hE, hsf {x}, hpre, hl]
      congr 2; ext C; simp [sampledForest, eq_comm]
    · obtain ⟨l₁, l₂, hne, hl⟩ := card_eq_two.1 h2'
      rw [forestDist_of_childClusters_eq_empty (σ.isHierarchy.childClusters_singleton x),
        hPK hA (by rw [hpre]; omega), hsf {x}, hpre, hl,
        forestDist_of_childClusters_eq_pair (hE.childClusters_eq_pair ((σ.extend s hs).singleton_mem l₁)
          ((σ.extend s hs).singleton_mem l₂) (disjoint_singleton.2 hne) (insert_eq l₁ {l₂}).symm) (by simpa using hne)]
      simp [forestDist_id_singleton hE, insert_eq_of_mem, singleton_mem_sampledForest]

theorem SpeciesTree.sameRootedMetricTree_of_extend (hX : 2 ≤ Fintype.card X)
    (σ σ' : SpeciesTree X) {s : L → X} (hs : Function.Surjective s)
    (h : (σ.extend s hs).SameRootedMetricTree (σ'.extend s hs)) :
    σ.SameRootedMetricTree σ' ∧
      ∀ x, 2 ≤ #(univ.filter fun l => s l = x) → σ.length {x} = σ'.length {x} := by
  obtain ⟨hcl, hlen⟩ := h
  have hmem {τ τ' : SpeciesTree X} (hcl : extendClusters τ.clusters s = extendClusters τ'.clusters s)
      A (hA : A ∈ τ.clusters) : A ∈ τ'.clusters := by
    rcases mem_union.1 (hcl ▸ mem_union_left _ (mem_image_of_mem _ hA) : pre s A ∈ extendClusters τ'.clusters s) with h | h
    · obtain ⟨A', hA', hA'A⟩ := mem_image.1 h; rwa [(pre_inj hs).1 hA'A] at hA'
    · obtain ⟨l, -, hl⟩ := mem_image.1 h
      have : A = {s l} := eq_singleton_iff_unique_mem.2
        ⟨(mem_filter.1 (show l ∈ pre s A from hl ▸ mem_singleton_self l)).2,
         fun y hy => let ⟨l', hl'⟩ := hs y; hl' ▸ congrArg s (mem_singleton.1 (hl ▸ mem_filter.2 ⟨mem_univ l', hl'.symm ▸ hy⟩))⟩
      exact this ▸ τ'.singleton_mem _
  have hcl' : σ.clusters = σ'.clusters := subset_antisymm (hmem hcl) (hmem hcl.symm)
  have key A (hA : A ∈ σ.clusters) (h2 : 2 ≤ #(pre s A)) (hAu : A ≠ univ) : σ.length A = σ'.length A := by
    have := hlen (pre s A) (mem_union_left _ (mem_image_of_mem _ hA)) h2
      (fun h => hAu ((pre_inj hs).1 (h.trans (pre_univ s).symm)))
    change σ.extendLength s _ = σ'.extendLength s _ at this
    rwa [extendLength_pre σ hs hA h2, extendLength_pre σ' hs (hcl' ▸ hA) h2] at this
  refine ⟨⟨hcl', fun A hA hA2 hAu => key A hA (hA2.trans (card_le_pre hs A)) hAu⟩,
    fun x hx => key {x} (σ.singleton_mem x) (by simpa [pre] using hx) fun hxu => by
      have := congrArg card hxu; rw [card_singleton, card_univ] at this; omega⟩

end ADR11
