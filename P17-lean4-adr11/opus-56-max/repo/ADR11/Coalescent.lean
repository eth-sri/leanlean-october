module

public import ADR11.Kingman

/-! # The multispecies coalescent -/

@[expose] public section

namespace ADR11

open Finset Filter Topology
open Matrix hiding compl
variable {L K X : Type*} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] {σ σ' : SpeciesTree X} {s : L → X} {A B C : Finset X}

theorem Good.rd {T : Finset L} {F} (h : Good T F) : Rd F := by
  simp only [Good, Rd, roots, mem_filter] at *
  grind

theorem Good.next {T : Finset L} : Clo (Good T) := by
  rintro F ⟨g1, g2, g3⟩ G hG
  have h1 : Rd F := Good.rd ⟨g1, g2, g3⟩
  rw [kingmanGenerator] at hG
  split_ifs at hG with h2 h3
  · exact h2 ▸ ⟨g1, g2, g3⟩
  · obtain ⟨A, hA, B, hB, hn, rfl⟩ := h3
    have h3 := (mem_filter.1 hA).1
    have h4 := (mem_filter.1 hB).1
    have h5 : Disjoint A B := by
      rw [disjoint_left]
      have := h1 A h3
      have := h1 B h4
      grind
    refine ⟨by grind, fun C hC => ?_, ?_⟩
    · rcases mem_insert.1 hC with rfl | hC
      · refine ⟨(g2 A h3).1.inl, union_subset (g2 A h3).2.1 (g2 B h4).2.1, fun D hD l hl hl' => ?_⟩
        have := h1 D
        clear g1 g2 g3 h1
        grind
      · have := g2 C hC
        have := h1 C hC
        grind
    · clear g1 g2 h1
      grind
  · simp at hG

/-- A closed property of the rows of all transition matrices holds for the rows of every population kernel. -/
theorem pk_mem (hA : A ∈ σ.clusters) {F : St L} {F' : St K} (h : Rd F) (h' : Rd F') {C : Set ((St L → ℝ) × (St K → ℝ))} (hC : IsClosed C)
    (H : ∀ t > 0, (kingmanTransition t F, kingmanTransition t F') ∈ C) : (populationKernel σ.length A F, populationKernel σ.length A F') ∈ C := by
  simp only [populationKernel]
  split_ifs with h1
  · exact hC.mem_of_tendsto ((tendsto_pi_nhds.2 fun G => lim h).prodMk_nhds (tendsto_pi_nhds.2 fun G => lim h')) ((eventually_gt_atTop 0).mono H)
  · exact H _ (σ.length_pos A hA h1)

theorem pk_res (hA : A ∈ σ.clusters) (ι : K → L) {F : St L} (h : Rd F) (u : St K → ℝ) :
    (populationKernel σ.length A *ᵥ (u ∘ res ι)) F = (populationKernel σ.length A *ᵥ u) (res ι F) :=
  pk_mem (C := {p | p.1 ⬝ᵥ (u ∘ res ι) = p.2 ⬝ᵥ u}) hA h (rd_res ι h) (isClosed_eq (by fun_prop) (by fun_prop)) fun t _ => trans_res ι h u t

theorem pk_good (hA : A ∈ σ.clusters) {T : Finset L} {F : St L} (h : Good T F) :
    (∀ G, 0 ≤ populationKernel σ.length A F G ∧ (populationKernel σ.length A F G ≠ 0 → Good T G)) ∧ ∑ G, populationKernel σ.length A F G = 1 := by
  have key {C : Set (St L → ℝ)} (hC : IsClosed C) (H : ∀ t > 0, kingmanTransition t F ∈ C) : populationKernel σ.length A F ∈ C :=
    pk_mem (C := Prod.fst ⁻¹' C) hA h.rd h.rd (hC.preimage continuous_fst) H
  refine ⟨fun G => ⟨key (C := {v | 0 ≤ v G}) (isClosed_le (by fun_prop) (by fun_prop)) fun t ht => (trans_nonneg ht.le _ _).1, fun h1 => ?_⟩,
    key (C := {v | ∑ G, v G = 1}) (isClosed_eq (by fun_prop) (by fun_prop)) fun t _ => ?_⟩
  · by_contra h2
    exact h1 (key (C := {v | v G = 0}) (isClosed_eq (by fun_prop) (by fun_prop)) fun t _ => not_not.1 (mt (supp Good.next h) h2))
  · simpa [mulVec, dotProduct] using eig Rd.next (v := 1) (c := 0) (fun F h => by simp [gen_eq h, flow]) t h.rd

/-- The children of `A` in the species tree. -/
abbrev Ch (σ : SpeciesTree X) (A : Finset X) := childClusters σ.clusters A

theorem pl_mono (h : A ⊆ B) : pl s A ⊆ pl s B := monotone_filter_right _ fun _ _ h' => h h'

theorem child_disj (hB : B ∈ Ch σ A) (hC : C ∈ Ch σ A) : B = C ∨ Disjoint B C := by
  have := σ.laminar B (mem_filter.1 hB).1 C (mem_filter.1 hC).1
  grind [childClusters]

/-- The law of the forest leaving the population above `A`. -/
noncomputable abbrev fd (σ : SpeciesTree X) (s : L → X) := forestDist σ.clusters σ.length s

/-- The expectation of `φ` for the forest entering the population above `A`. -/
noncomputable def ent (σ : SpeciesTree X) (s : L → X) (A : Finset X) (φ : St L → ℝ) : ℝ :=
  ∑ f : Ch σ A → St L, (∏ B : Ch σ A, fd σ s B (f B)) * φ (univ.sup f ∪ sampledForest s A)

theorem fd_ent (v : St L → ℝ) : fd σ s A ⬝ᵥ v = ent σ s A (populationKernel σ.length A *ᵥ v) := by
  simp only [ent, mulVec, dotProduct, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun F _ => by rw [fd, forestDist, sum_mul]

/-- The forests that can enter the population above `A`. -/
def En (σ : SpeciesTree X) (s : L → X) (A : Finset X) (F : St L) : Prop :=
  Good (pl s A) F ∧ ∀ C ∈ F, 1 < #C → ∃ B ∈ Ch σ A, C ⊆ pl s B

theorem en_union {f : Ch σ A → St L} (h : ∀ B : Ch σ A, Good (pl s B) (f B)) : En σ s A (univ.sup f ∪ sampledForest s A) := by
  have hd (B C : Ch σ A) l : s l ∈ B.1 → s l ∈ C.1 → B = C := fun h h' =>
    Subtype.ext ((child_disj B.2 C.2).resolve_right fun hd => disjoint_left.1 hd h h')
  have hs (B : Ch σ A) l : s l ∈ B.1 → s l ∈ A := fun h => (mem_filter.1 B.2).2.1.1 h
  have h3 (C : Finset L) : C ∈ univ.sup f ∪ sampledForest s A ↔ (∃ B, C ∈ f B) ∨ ∃ l, s l ∈ A ∧ C = {l} := by
    simp [sampledForest, Finset.mem_sup, eq_comm]
  have h4 (B) := (h B).2.1
  have h5 (B) := (h B).2.2
  simp only [En, Good, h3, subset_iff, mem_filter, mem_univ, true_and] at *
  refine ⟨⟨by grind, ?_, by grind⟩, by grind⟩
  rintro C (⟨B, hB⟩ | ⟨l, hl, rfl⟩)
  · have := h4 B C hB
    refine ⟨this.1, by grind, ?_⟩
    rintro D (⟨B', hB'⟩ | ⟨l, hl, rfl⟩)
    · have := h4 B' D hB'
      grind
    · grind
  · simp_all

theorem ent_congr' (ih : ∀ (B : Ch σ A) F, fd σ s B F ≠ 0 → Good (pl s B) F) {φ ψ : St L → ℝ} (h : ∀ F, En σ s A F → φ F = ψ F) :
    ent σ s A φ = ent σ s A ψ := by
  refine sum_congr rfl fun f _ => ?_
  by_cases h1 : ∏ B : Ch σ A, fd σ s B (f B) = 0
  · rw [h1, zero_mul, zero_mul]
  · rw [h _ (en_union fun B => ih B _ (prod_ne_zero_iff.1 h1 B (mem_univ _)))]

theorem fd_good (hA : A ∈ σ.clusters) : (∀ F, 0 ≤ fd σ s A F ∧ (fd σ s A F ≠ 0 → Good (pl s A) F)) ∧ ∑ F, fd σ s A F = 1 := by
  induction A using Finset.strongInduction with | H A ih =>
  have ih (B : Ch σ A) := ih B (mem_filter.1 B.2).2.1 (mem_filter.1 B.2).1
  have key {φ ψ : St L → ℝ} := ent_congr' (φ := φ) (ψ := ψ) fun B F => ((ih B).1 F).2
  have h (F) : fd σ s A F = ent σ s A (populationKernel σ.length A · F) := by rw [fd, forestDist]; rfl
  refine ⟨fun F => ⟨?_, fun h1 => ?_⟩, ?_⟩
  · rw [h, key fun G hG => (abs_of_nonneg ((pk_good hA hG.1).1 F).1).symm]
    exact sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun B _ => ((ih B).1 _).1) (abs_nonneg _)
  · by_contra h2
    exact h1 (by rw [h, key (ψ := 0) fun G hG => not_not.1 (mt ((pk_good hA hG.1).1 F).2 h2)]; simp [ent])
  · rw [← dotProduct_one, fd_ent, key (ψ := 1) fun G hG => by rw [mulVec, dotProduct_one, (pk_good hA hG.1).2]; rfl]
    simp only [ent, Pi.one_apply, mul_one]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    exact prod_eq_one fun B _ => (ih B).2

theorem ent_congr {φ ψ : St L → ℝ} : (∀ F, En σ s A F → φ F = ψ F) → ent σ s A φ = ent σ s A ψ :=
  ent_congr' fun B F => ((fd_good (mem_filter.1 B.2).1).1 F).2

theorem fd_res {ι : K → L} (hι : ι.Injective) (hA : A ∈ σ.clusters) (u : St K → ℝ) : fd σ s A ⬝ᵥ (u ∘ res ι) = fd σ (s ∘ ι) A ⬝ᵥ u := by
  induction A using Finset.strongInduction generalizing u with | H A ih =>
  have h2 (f : Ch σ A → St L) : res ι (univ.sup f ∪ sampledForest s A) = univ.sup (res ι ∘ f) ∪ sampledForest (s ∘ ι) A := by
    ext C
    simp only [res, sampledForest, mem_erase, mem_image, mem_union, Finset.mem_sup, mem_univ, true_and, mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨h1, D, ⟨B, h2⟩ | ⟨l, h2, rfl⟩, rfl⟩
      · exact .inl ⟨B, h1, D, h2, rfl⟩
      · obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 h1
        simp only [mem_filter, mem_singleton, mem_univ, true_and] at hk
        subst hk
        exact .inr ⟨k, h2, by ext; simp [hι.eq_iff]⟩
    · rintro (⟨B, h1, D, h2, rfl⟩ | ⟨k, h1, rfl⟩)
      · exact ⟨h1, D, .inl ⟨B, h2⟩, rfl⟩
      · exact ⟨by simp, {ι k}, .inr ⟨_, h1, rfl⟩, by ext; simp [hι.eq_iff]⟩
  have h3 (B : Ch σ A) (F : St K) : fd σ (s ∘ ι) B F = ∑ G, if res ι G = F then fd σ s B G else 0 := by
    simpa [Pi.single_apply, dotProduct] using (ih B (mem_filter.1 B.2).2.1 (mem_filter.1 B.2).1 (Pi.single F 1)).symm
  rw [fd_ent, fd_ent, ent_congr fun F hF => pk_res hA ι hF.1.rd u]
  simp only [ent, h2, h3, prod_univ_sum, sum_mul, Fintype.piFinset_univ, prod_ite_zero, mem_univ, forall_const]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_eq_single (res ι ∘ f) fun g hg => by rw [ite_eq_right fun h => hg (funext fun i => (h i).symm), zero_mul]]
  simp

theorem exists_child (hB : B ∈ σ.clusters) (h : B ⊂ A) : ∃ C ∈ Ch σ A, B ⊆ C := by
  obtain ⟨C, h1, h2⟩ := (σ.clusters.filter (· ⊂ A)).exists_le_maximal (mem_filter.2 ⟨hB, h⟩)
  have := mem_filter.1 h2.1
  exact ⟨C, mem_filter.2 ⟨this.1, this.2, fun D hD h3 h4 => h3.2 (h2.2 (mem_filter.2 ⟨hD, h4⟩) h3.1)⟩, h1⟩

/-- Sums over the clusters strictly below `A`, split along the children of `A`. -/
theorem sum_below (g : Finset X → ℝ) : ∑ B ∈ σ.clusters with B ⊂ A, g B = ∑ C : Ch σ A, (g C + ∑ B ∈ σ.clusters with B ⊂ C.1, g B) := by
  have h C (hC : C ∈ Ch σ A) : ∑ B ∈ σ.clusters with B ⊆ C, g B = g C + ∑ B ∈ σ.clusters with B ⊂ C, g B := by
    rw [← sum_insert (by simp)]
    congr 1
    ext B
    have := mem_filter.1 hC
    simp only [mem_insert, mem_filter, Finset.ssubset_iff_subset_ne]
    grind
  rw [sum_coe_sort (Ch σ A) fun C => g C + ∑ B ∈ σ.clusters with B ⊂ C, g B, ← sum_congr rfl h, ← sum_biUnion]
  · congr 1
    ext B
    rw [mem_biUnion, mem_filter]
    exact ⟨fun h => let ⟨C, h1, h2⟩ := exists_child h.1 h.2; ⟨C, h1, mem_filter.2 ⟨h.1, h2⟩⟩, fun ⟨C, h1, h2⟩ =>
      ⟨(mem_filter.1 h2).1, (mem_filter.1 h2).2.trans_ssubset (mem_filter.1 h1).2.1⟩⟩
  · intro B hB C hC hn
    refine disjoint_left.2 fun D h1 h2 => ?_
    obtain ⟨x, hx⟩ := σ.nonempty_of_mem D (mem_filter.1 h1).1
    exact disjoint_left.1 ((child_disj hB hC).resolve_left hn) ((mem_filter.1 h1).2 hx) ((mem_filter.1 h2).2 hx)

theorem child_ne (hB : B ∈ Ch σ A) : B ≠ univ := by
  rintro rfl
  exact (mem_filter.1 hB).2.1.2 (subset_univ _)

theorem samp_sub : sampledForest s A ⊆ F0 L := image_subset_image (subset_univ _)

/-- The indicator of the absence of coalescences. -/
abbrev N (F : St L) : ℝ := if F ⊆ F0 L then 1 else 0

theorem Good.sub_iff {T : Finset L} {F : St L} (h : Good T F) : F ⊆ F0 L ↔ F = T.image singleton := by
  refine ⟨fun h1 => Subset.antisymm (fun C hC => ?_) fun C hC => ?_, fun h => h ▸ image_subset_image (subset_univ _)⟩
  · obtain ⟨l, -, rfl⟩ := mem_image.1 (h1 hC)
    exact mem_image_of_mem _ ((h.2.1 _ hC).2.1 (mem_singleton_self l))
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hC
    exact h.1 l hl

/-- The probability that the lineages of `A` leave its population without any coalescence. -/
theorem fd0 (h : A ≠ univ) : fd σ s A ⬝ᵥ N = Real.exp (-(σ.length A * (#(pl s A)).choose 2)) * ent σ s A N := by
  rw [fd_ent, ent_congr (ψ := Real.exp (-(σ.length A * (#(pl s A)).choose 2)) • N) fun F hF => ?_]
  · simp only [ent, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  · rw [populationKernel, ite_eq_right h, mulVec, dotProduct, Fintype.sum_eq_single ((pl s A).image singleton) fun G hG => ?_]
    · rw [trans_gen0 hF.1.rd]
      simp [N, hF.1.sub_iff, image_subset_image]
    · by_cases h1 : kingmanTransition (σ.length A) F G = 0
      · rw [h1, zero_mul]
      · simp [N, (supp Good.next hF.1 h1).sub_iff, hG]

theorem ent0 : ent σ s A N = Real.exp (-∑ B ∈ σ.clusters with B ⊂ A, σ.length B * (#(pl s B)).choose 2) := by
  induction A using Finset.strongInduction with | H A ih =>
  trans ∏ B : Ch σ A, fd σ s B ⬝ᵥ N
  · simp only [dotProduct, prod_univ_sum, Fintype.piFinset_univ, ent, prod_mul_distrib, N, prod_ite_zero, prod_const_one, mem_univ, forall_const]
    refine sum_congr rfl fun f _ => ?_
    congr 2
    simp [union_subset_iff, samp_sub]
  · rw [sum_below, ← sum_neg_distrib, Real.exp_sum]
    exact prod_congr rfl fun B _ => by rw [fd0 (child_ne B.2), ih B (mem_filter.1 B.2).2.1, ← Real.exp_add, neg_add]

theorem pl_disj (h : Disjoint A B) : #(pl s A) + #(pl s B) ≤ Fintype.card L := by
  rw [← card_union_of_disjoint (disjoint_left.2 fun a ha hb => disjoint_left.1 h (mem_filter.1 ha).2 (mem_filter.1 hb).2)]
  exact card_le_univ _

/-- If `B` holds all lineages but one, the other children of `A` are irrelevant. -/
theorem ent_big (hB : B ∈ Ch σ A) (h : Fintype.card L < #(pl s B) + 2) (φ : St L → ℝ) :
    ent σ s A (fun F => φ (F ∪ F0 L)) = fd σ s B ⬝ᵥ fun F => φ (F ∪ F0 L) := by
  have h1 := prod_univ_sum (fun _ : Ch σ A => (univ : Finset (St L))) fun C F => fd σ s C F * if C = ⟨B, hB⟩ then φ (F ∪ F0 L) else 1
  rw [Fintype.prod_eq_single ⟨B, hB⟩ fun C hC => by simp [hC, (fd_good (mem_filter.1 C.2).1).2]] at h1
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, Fintype.piFinset_univ] at h1
  rw [dotProduct, h1, ent]
  refine sum_congr rfl fun f _ => ?_
  by_cases h2 : ∏ C : Ch σ A, fd σ s C (f C) = 0
  · rw [h2, zero_mul, zero_mul]
  · refine congrArg (_ * φ ·) ?_
    ext C
    have h3 (D : Ch σ A) (hD : C ∈ f D) : D = ⟨B, hB⟩ ∨ ∃ l, {l} = C := by
      refine or_iff_not_imp_left.2 fun h3 => ?_
      have h4 := (((fd_good (mem_filter.1 D.2).1).1 _).2 (prod_ne_zero_iff.1 h2 D (mem_univ _))).2.1 C hD
      have := pl_disj (s := s) ((child_disj D.2 hB).resolve_left fun h => h3 (Subtype.ext h))
      have := card_le_card h4.2.1
      have := h4.1.card_pos
      obtain ⟨l, h⟩ := card_eq_one.1 (show #C = 1 by omega)
      exact ⟨l, h.symm⟩
    simp only [mem_union, Finset.mem_sup, mem_univ, true_and, sampledForest, mem_image, mem_filter]
    grind

theorem samp_pos (hA : A ∈ σ.clusters) (h : A ≠ univ) : 0 < fd σ s A (sampledForest s A) := by
  have h1 : fd σ s A ⬝ᵥ N = fd σ s A (sampledForest s A) := by
    rw [dotProduct, Fintype.sum_eq_single (sampledForest s A) fun F hF => ?_, N, ite_eq_left samp_sub, mul_one]
    by_cases h1 : fd σ s A F = 0
    · rw [h1, zero_mul]
    · rw [N, ite_eq_right (mt (((fd_good hA).1 F).2 h1).sub_iff.1 hF), mul_zero]
  rw [← h1, fd0 h, ent0]
  positivity

theorem samp_union : (univ.sup fun B : Ch σ A => sampledForest s B.1) ∪ sampledForest s A = sampledForest s A :=
  union_eq_right.2 (Finset.sup_le fun B _ => image_subset_image fun l hl => by
    simp only [mem_filter] at *; exact ⟨hl.1, (mem_filter.1 B.2).2.1.1 hl.2⟩)

theorem ent_nonneg {φ : St L → ℝ} (hφ : ∀ F, 0 ≤ φ F) : 0 ≤ ent σ s A φ :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun B _ => ((fd_good (mem_filter.1 B.2).1).1 _).1) (hφ _)

theorem ent_one : ent σ s A (fun _ => 1) = 1 := by
  simp only [ent, mul_one]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum, prod_eq_one fun B _ => (fd_good (mem_filter.1 B.2).1).2]

theorem ent_pos {φ : St L → ℝ} (hφ : ∀ F, 0 ≤ φ F) (f : Ch σ A → St L) (hf : ∀ B : Ch σ A, 0 < fd σ s B (f B))
    (h : 0 < φ (univ.sup f ∪ sampledForest s A)) : 0 < ent σ s A φ :=
  sum_pos' (fun _ _ => mul_nonneg (prod_nonneg fun B _ => ((fd_good (mem_filter.1 B.2).1).1 _).1) (hφ _)) ⟨f, mem_univ _, mul_pos (prod_pos fun B _ => hf B) h⟩

/-- Two lineages may coalesce in the population above `A`, and nothing else happen. -/
theorem fd_pair (hA : A ∈ σ.clusters) (h : A ≠ univ) {a b : L} (ha : a ∈ pl s A) (hb : b ∈ pl s A) (hab : a ≠ b) :
    0 < fd σ s A (insert {a, b} (sampledForest s A)) := by
  have h1 : fd σ s A (insert {a, b} (sampledForest s A)) = ent σ s A fun F => |populationKernel σ.length A F (insert {a, b} (sampledForest s A))| := by
    rw [← ent_congr fun F hF => (abs_of_nonneg ((pk_good hA hF.1).1 _).1).symm, fd, forestDist]
    rfl
  rw [h1]
  refine ent_pos (fun _ => abs_nonneg _) (fun B => sampledForest s B.1) (fun B => samp_pos (mem_filter.1 B.2).1 (child_ne B.2)) (abs_pos.2 ?_)
  rw [samp_union, populationKernel, ite_eq_right h]
  refine ((trans_nonneg (σ.length_pos A hA h).le _ _).2 (σ.length_pos A hA h) ?_).ne'
  have h3 : ({a, b} : Finset L) ∉ sampledForest s A := by
    simp only [sampledForest, mem_image, not_exists, not_and]
    intro l _ h
    simpa [hab] using congrArg card h
  have h4 (l) (hl : l ∈ pl s A) : {l} ∈ roots (sampledForest s A) := by
    simp only [roots, sampledForest, mem_filter, mem_image]
    exact ⟨⟨l, mem_filter.1 hl, rfl⟩, by rintro _ ⟨k, -, rfl⟩ h; simpa [eq_comm] using h⟩
  rw [kingmanGenerator, ite_eq_right (by simpa using h3), ite_eq_left ⟨_, h4 a ha, _, h4 b hb, by simpa using hab, rfl⟩]
  exact one_pos

section
variable {m : ℕ} {O : List (Finset L)} {c : ℕ → ℤ} {κ : Finset L → ℤ} {z : ℤ} {U : St L} (t : Test m O c κ z U)
include t

theorem Test.all {T : Finset L} (hT : m < #T) {F : St L} (hF : Good T F) :
    flow F (fun G => wt O c (G ∪ F0 L)) = (if F = T.image singleton then κ T * (2 * (#T).choose 2) else 0) ∧ (univ ∈ F → wt O c F = if unroot F = U then z else 0) := by
  have h2 := hF.2.1
  by_cases h1 : ∀ C ∈ F, C ∈ F0 L ∨ C ∈ O
  · have h3 : T.image singleton ∪ (O.filter (· ∈ F)).toFinset = F := by
      ext C
      have := h1 C
      have := hF.1
      have := fun l (h : C = {l}) => (h2 C · |>.2.1 (h ▸ mem_singleton_self l))
      simp only [mem_union, mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_univ, true_and] at *
      grind
    have h4 := t.2.2.2 T hT (O.filter (· ∈ F)) (List.mem_sublists.2 (List.monotone_filter_right _ fun C hC => by simp only [decide_eq_true_eq] at *; exact (h2 C hC).2.1))
      fun A hA B hB => by
        have := h2 A
        simp only [List.mem_filter, decide_eq_true_eq, disjoint_left] at *
        grind
    rw [h3] at h4
    exact h4 hF
  · have h2 (G) (hG : F ⊆ G) : wt O c G = 0 := ite_eq_right fun h => h1 fun C hC => h C (hG hC)
    refine ⟨?_, fun h => ?_⟩
    · rw [ite_eq_right (by rintro rfl; exact h1 fun C hC => .inl (image_subset_image (subset_univ _) hC))]
      exact sum_eq_zero fun A _ => sum_eq_zero fun B _ => sub_eq_zero.2 ((h2 _ ((subset_insert _ _).trans subset_union_left)).trans (h2 _ subset_union_left).symm)
    · rw [h2 _ subset_rfl, ite_eq_right]
      rintro rfl
      refine h1 fun C hC => ?_
      by_cases h : C = univ
      · exact .inr (h ▸ t.2.1)
      · exact t.2.2.1 C (mem_union_left _ (mem_erase.2 ⟨h, hC⟩))

theorem edge {T : Finset L} (hT : m < #T) {F : St L} (hF : Good T F) (r : ℝ) : (kingmanTransition r *ᵥ fun G => (wt O c (G ∪ F0 L) : ℝ)) F =
    wt O c (F ∪ F0 L) + κ T * (1 - Real.exp (-(r * (#T).choose 2))) * N F := by
  have := eig Good.next (v := (fun G => (wt O c (G ∪ F0 L) : ℝ)) + (κ T : ℝ) • Pi.single (T.image singleton) 1) (c := 0) (fun F hF => by
    have h := congrArg (Int.cast : ℤ → ℝ) (t.all hT hF).1
    simp only [flow, Int.cast_sum, Int.cast_sub] at h
    rw [mulVec_add, mulVec_smul, Pi.add_apply, gen_eq hF.rd, flow, h, Pi.smul_apply, mulVec_single_one, col_apply, gen0 hF.rd]
    split_ifs <;> simp; ring) r hF
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, mulVec_single_one, col_apply, trans_gen0 hF.rd] at this
  simp only [mul_zero, Real.exp_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, N, hF.sub_iff] at this ⊢
  split_ifs at this ⊢ <;> linarith

omit t
/-- The exponent collected strictly below `A` by the clusters with at most `m` lineages. -/
noncomputable def Om (σ : SpeciesTree X) (s : L → X) (m : ℕ) (A : Finset X) : ℝ :=
  Real.exp (-∑ B ∈ σ.clusters with B ⊂ A, if #(pl s B) ≤ m then σ.length B * (#(pl s B)).choose 2 else 0)

theorem Om_top {m : ℕ} (h : ∀ B ∈ σ.clusters, B ⊂ A → #(pl s B) ≤ m) : Om σ s m A = ent σ s A N := by
  rw [ent0, Om]
  congr 2
  exact sum_congr rfl fun C hC => ite_eq_left (h C (mem_filter.1 hC).1 (mem_filter.1 hC).2)

theorem pl_card (h : B ⊆ A) : #(pl s B) ≤ #(pl s A) := card_le_card (pl_mono h)

variable (hK : Fintype.card L = m + 2) (hB : B ∈ σ.clusters) (hm : m < #(pl s B))
include hK hB hm

theorem small_below (hC : C ∈ σ.clusters) (h : ¬ C ⊆ B) (h' : ¬ B ⊆ C) : #(pl s C) ≤ 1 := by
  have := pl_disj (s := s) (((σ.laminar C hC B hB).resolve_left h).resolve_left h')
  omega

omit hB in
theorem Om_step (h : B ∈ Ch σ A) (k : ℕ) :
    Om σ s k A = Om σ s k B * if #(pl s B) ≤ k then Real.exp (-(σ.length B * (#(pl s B)).choose 2)) else 1 := by
  obtain ⟨hB, h1, h2⟩ := mem_filter.1 h
  rw [Om, ← sum_subset (s₁ := insert B (σ.clusters.filter (· ⊂ B))), sum_insert (by simp), neg_add, Real.exp_add, mul_comm, Om]
  · split_ifs <;> simp
  · intro D hD
    simp only [mem_insert, mem_filter] at *
    exact hD.elim (fun h => h ▸ ⟨hB, h1⟩) fun h => ⟨h.1, h.2.trans h1⟩
  · intro D hD hD'
    simp only [mem_insert, mem_filter, Finset.ssubset_iff_subset_ne] at *
    have := small_below hK hB hm hD.1 (by tauto) fun h => h2 D hD.1 ⟨h, by tauto⟩ hD.2
    simp [Nat.choose_eq_zero_of_lt (show #(pl s D) < 2 by omega)]

/-- Going down to a cluster that holds all lineages but at most one changes the expectation of a test function by an explicit term. -/
theorem chain (hA : A ∈ σ.clusters) (h : B ⊆ A) : Om σ s m A = Om σ s m B ∧ ∀ {O c κ z U}, Test m O c κ z U → ∀ x : ℤ,
    (∀ C ∈ σ.clusters, C ≠ univ → #(pl s C) = m + 1 → κ (pl s C) = x) →
      ent σ s A (fun F => wt O c (F ∪ F0 L)) + x * Om σ s (m + 1) A = ent σ s B (fun F => wt O c (F ∪ F0 L)) + x * Om σ s (m + 1) B := by
  induction A using Finset.strongInduction with | H A ih =>
  rcases h.eq_or_ssubset with rfl | h
  · exact ⟨rfl, fun _ _ _ => rfl⟩
  obtain ⟨C, hC, h1⟩ := exists_child hB h
  have hC' := mem_filter.1 hC
  have h2 := hm.trans_le (pl_card h1)
  obtain ⟨h3, h4⟩ := ih C hC'.2.1 hC'.1 h1
  refine ⟨by rw [Om_step hK h2 hC, ite_eq_right h2.not_ge, mul_one, h3], fun {O c κ z U} t x hx => (h4 t x hx).symm.trans ?_ |>.symm⟩
  let y := κ (pl s C) * (1 - Real.exp (-(σ.length C * (#(pl s C)).choose 2)))
  have h5 : ent σ s A (fun F => wt O c (F ∪ F0 L)) = ent σ s C (fun F => wt O c (F ∪ F0 L)) + y * ent σ s C N := by
    rw [ent_big hC (by omega) fun F => (wt O c F : ℝ), fd_ent, ent_congr (ψ := fun F => wt O c (F ∪ F0 L) + y * N F) fun F hF => by
      rw [populationKernel, ite_eq_right (child_ne hC)]; exact edge t h2 hF.1 _]
    simp only [ent, mul_add, sum_add_distrib, mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => mul_left_comm ..)
  have h6 : #(pl s C) ≤ m + 2 := hK ▸ card_le_univ _
  rw [h5, Om_step hK h2 hC]
  by_cases h7 : #(pl s C) = m + 1
  · rw [← Om_top fun D _ h => h7 ▸ pl_card h.1, ← hx C hC'.1 (child_ne hC) h7, ite_eq_left h7.le]
    ring
  · simp [y, (card_eq_iff_eq_univ _).1 (show #(pl s C) = Fintype.card L by omega), t.1, hK]

end

/-- Above the root all lineages coalesce. -/
theorem abs_univ [Nonempty L] {F G : St L} (hF : Good univ F) (hG : Good univ G) (h : univ ∉ G) : kingmanAbsorption F G = 0 := by
  obtain ⟨R, hR, -⟩ := exists_root (hG.1 (Classical.arbitrary L) (mem_univ _))
  obtain ⟨b, hb⟩ : ∃ b, b ∉ R := by
    by_contra h'
    push Not at h'
    exact h (eq_univ_iff_forall.2 h' ▸ (mem_filter.1 hR).1)
  obtain ⟨S, hS, h2⟩ := exists_root (hG.1 b (mem_univ b))
  have h3 := one_lt_card.2 ⟨R, hR, S, hS, by rintro rfl; exact hb (h2 (mem_singleton_self b))⟩
  exact tendsto_nhds_unique (lim hF.rd) (squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht => (trans_nonneg ht F G).1)
    ((eventually_ge_atTop 0).mono fun t ht => dec hF.rd hG.rd h3 ht) Real.tendsto_exp_neg_atTop_nhds_zero)

/-- The traces on the lineages of the clusters other than the root. -/
def tc (σ : SpeciesTree X) (s : L → X) : Finset (Finset L) := (σ.clusters.erase univ).image (pl s)

theorem mem_tc {P : Finset L} : P ∈ tc σ s ↔ ∃ B ∈ σ.clusters, B ≠ univ ∧ pl s B = P := by simp [tc]; tauto

theorem nested {P Q : Finset L} (hP : P ∈ tc σ s) (hQ : Q ∈ tc σ s) : P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q := by
  obtain ⟨A, hA, -, rfl⟩ := mem_tc.1 hP
  obtain ⟨B, hB, -, rfl⟩ := mem_tc.1 hQ
  have := σ.laminar A hA B hB
  rw [disjoint_left] at *
  simp only [subset_iff, mem_filter, mem_univ, true_and] at *
  grind

theorem pl_univ : pl s univ = univ := by simp

theorem unroot_sum (σ : SpeciesTree X) (s : L → X) (U : St L) : σ.unrootedDist s U = fd σ s univ ⬝ᵥ fun F => if unroot F = U then 1 else 0 := by
  simp [SpeciesTree.unrootedDist, SpeciesTree.rootedDist, dotProduct]

theorem Test.pT [Nonempty L] {m : ℕ} {O : List (Finset L)} {c : ℕ → ℤ} {κ : Finset L → ℤ} {z : ℤ} {U : St L} (t : Test m O c κ z U) (hm : m < Fintype.card L) :
    z * σ.unrootedDist s U = ent σ s univ fun F => (wt O c (F ∪ F0 L) : ℝ) := by
  rw [← card_univ] at hm
  rw [unroot_sum, ← smul_eq_mul, ← dotProduct_smul, fd_ent]
  refine ent_congr fun F hF => ?_
  replace hF := pl_univ (s := s) ▸ hF.1
  have h3 := tendsto_finsetSum univ fun G _ => (lim (G := G) hF.rd).mul_const (wt O c (G ∪ F0 L) : ℝ)
  have h4 := edge t hm hF
  simp only [mulVec, dotProduct, t.1, Int.cast_zero, zero_mul, add_zero] at h4
  simp only [h4] at h3
  rw [← tendsto_nhds_unique h3 tendsto_const_nhds, populationKernel, ite_eq_left rfl]
  refine sum_congr rfl fun G _ => ?_
  by_cases h5 : kingmanAbsorption F G = 0
  · simp [h5]
  · have h6 := ((pk_good σ.univ_mem hF).1 G).2 (by rwa [populationKernel, ite_eq_left rfl])
    have h7 := not_not.1 (mt (abs_univ hF h6) h5)
    have h0 : G ∪ F0 L = G := union_eq_left.2 fun C hC => by
      obtain ⟨l, -, rfl⟩ := mem_image.1 hC
      exact h6.1 l (mem_univ l)
    simp [h0, (t.all hm h6).2 h7]

/-- The gene tree probabilities as averages of test functions, with weights that do not depend on the gene tree. -/
theorem key [Nonempty L] (σ : SpeciesTree X) (s : L → X) {m : ℕ} (hK : Fintype.card L = m + 2) (hm : 0 < m) : ∃ w : St L → ℝ, (∀ F, 0 ≤ w F) ∧ ∑ F, w F = 1 ∧ w (F0 L) = Om σ s m univ ∧
    (∀ F, w F ≠ 0 → F0 L ⊆ F ∧ ∀ C ∈ F, C ∉ F0 L → 1 < #C ∧ ∃ P ∈ tc σ s, #P ≤ m ∧ C ⊆ P) ∧
    (∀ P ∈ tc σ s, #P ≤ m → ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 0 < w (insert {a, b} (F0 L))) ∧
    ∀ {O c κ z U}, Test m O c κ z U → ∀ x : ℤ, (∀ P ∈ tc σ s, #P = m + 1 → κ P = x) →
      z * σ.unrootedDist s U = ∑ F, w F * wt O c F + x * (Om σ s m univ - Om σ s (m + 1) univ) := by
  obtain ⟨B, hB⟩ := (σ.clusters.filter fun B => m < #(pl s B)).exists_minimal ⟨univ, mem_filter.2 ⟨σ.univ_mem, by rw [pl_univ, card_univ]; omega⟩⟩
  obtain ⟨hB', h0⟩ := mem_filter.1 hB.1
  have h1 C (hC : C ∈ σ.clusters) (h : C ⊂ B) : #(pl s C) ≤ m := not_lt.1 fun h' => h.2 (hB.2 (mem_filter.2 ⟨hC, h'⟩) h.1)
  have h2 {k} (hk : m ≤ k) := Om_top fun C hC h => (h1 C hC h).trans hk
  obtain ⟨h3, h4⟩ := chain hK hB' h0 σ.univ_mem (subset_univ B)
  have h5 (φ : St L → ℝ) : ∑ F, ent σ s B (fun G => if G ∪ F0 L = F then 1 else 0) * φ F = ent σ s B fun F => φ (F ∪ F0 L) := by
    simp only [ent, sum_mul]
    rw [sum_comm]
    simp
  refine ⟨fun F => ent σ s B fun G => if G ∪ F0 L = F then 1 else 0, fun F => ?_, ?_, ?_, fun F hF => ?_, fun P hP h6 a ha b hb hab => ?_, fun {O c κ z U} t x hx => ?_⟩
  · exact ent_nonneg fun G => by positivity
  · simpa [ent_one] using h5 1
  · simp only [union_eq_right, h3, h2 le_rfl, N]
  · obtain ⟨G, hG, rfl⟩ : ∃ G, En σ s B G ∧ G ∪ F0 L = F := by
      by_contra h
      push Not at h
      exact hF ((ent_congr (ψ := 0) fun G hG => ite_eq_right (h G hG)).trans (by simp [ent]))
    refine ⟨subset_union_right, fun C hC hC' => ?_⟩
    have hC := (mem_union.1 hC).resolve_right hC'
    have h6 : 1 < #C := by
      by_contra h6
      obtain ⟨l, rfl⟩ := card_eq_one.1 ((not_lt.1 h6).antisymm (hG.1.2.1 C hC).1.card_pos)
      exact hC' (mem_image_of_mem _ (mem_univ l))
    obtain ⟨D, hD, h7⟩ := hG.2 C hC h6
    exact ⟨h6, _, mem_tc.2 ⟨D, (mem_filter.1 hD).1, child_ne hD, rfl⟩, h1 D (mem_filter.1 hD).1 (mem_filter.1 hD).2.1, h7⟩
  · obtain ⟨C, hC, h, rfl⟩ := mem_tc.1 hP
    have h8 : ¬ B ⊆ C := fun h => by have := pl_card (s := s) h; omega
    have h7 : C ⊂ B := by
      by_contra h7
      have := small_below hK hB' h0 hC (fun h => h7 ⟨h, h8⟩) h8
      have := one_lt_card.2 ⟨a, ha, b, hb, hab⟩
      omega
    obtain ⟨D, hD, h7⟩ := exists_child hC h7
    refine ent_pos (fun G => by positivity) (fun E => if E.1 = D then insert {a, b} (sampledForest s E.1) else sampledForest s E.1) (fun E => ?_) ?_
    · split_ifs with h
      · exact fd_pair (mem_filter.1 E.2).1 (child_ne E.2) (h ▸ pl_mono h7 ha) (h ▸ pl_mono h7 hb) hab
      · exact samp_pos (mem_filter.1 E.2).1 (child_ne E.2)
    · rw [ite_eq_left]
      · exact one_pos
      have h15 E C (h : C ∈ sampledForest s E) : C ∈ F0 L := samp_sub h
      ext C
      simp only [mem_union, Finset.mem_sup, mem_univ, true_and, mem_insert]
      constructor
      · grind
      · rintro (rfl | h)
        exacts [.inl (.inl ⟨⟨D, hD⟩, by simp⟩), .inr h]
  · have := h4 t x fun C hC h h' => hx _ (mem_tc.2 ⟨C, hC, h, rfl⟩) h'
    rw [t.pT (by omega), h3, h2 le_rfl, ← h2 m.le_succ, h5 fun F => (wt O c F : ℝ)]
    linarith

theorem dist_dot (σ : SpeciesTree X) (s : L → X) (g : St L → ℝ) : fd σ s univ ⬝ᵥ (g ∘ unroot) = σ.unrootedDist s ⬝ᵥ g := by
  simp only [dotProduct, SpeciesTree.unrootedDist, SpeciesTree.rootedDist, sum_mul]
  rw [sum_comm]
  simp

/-- The restriction of an unrooted tree to the lineages `ι k`. -/
theorem unroot_res (ι : K → L) (F : St L) : unroot (res ι F) = (((unroot F).image (pl ι)).erase ∅).erase univ := by
  have h : pl ι ∘ compl = compl ∘ pl ι := by ext; simp
  have h1 (A : Finset L) (h2 : pl ι A ≠ univ) : A ≠ univ := by rintro rfl; simp at h2
  have h3 (A : Finset K) : (Aᶜ = ∅ ↔ A = univ) ∧ (Aᶜ = univ ↔ A = ∅) := by simp
  rw [unroot, unroot, image_union, image_image, h]
  ext C
  simp only [res, mem_union, mem_erase, mem_image, Function.comp_apply]
  grind

theorem dist_res {ι : K → L} (hι : ι.Injective) (U : St K) :
    σ.unrootedDist (s ∘ ι) U = σ.unrootedDist s ⬝ᵥ fun T => if ((T.image (pl ι)).erase ∅).erase univ = U then 1 else 0 := by
  rw [← dotProduct_single_one (σ.unrootedDist (s ∘ ι)), ← dist_dot, ← fd_res hι σ.univ_mem, ← dist_dot]
  simp only [Function.comp_def, unroot_res, Pi.single_apply]

theorem unrooted_res {ι : K → L} (hι : ι.Injective) (h : σ.unrootedDist s = σ'.unrootedDist s) : σ.unrootedDist (s ∘ ι) = σ'.unrootedDist (s ∘ ι) := by
  funext U
  rw [dist_res hι, dist_res hι, h]

theorem ud_nonneg (σ : SpeciesTree X) (s : L → X) (U : St L) : 0 ≤ σ.unrootedDist s U :=
  sum_nonneg fun F _ => ite_nonneg ((fd_good σ.univ_mem).1 F).1 le_rfl

theorem ud_sum (σ : SpeciesTree X) (s : L → X) : ∑ U, σ.unrootedDist s U = 1 := by
  simpa [dotProduct, Function.comp_def, (fd_good σ.univ_mem).2] using (dist_dot σ s 1).symm

/-- Relabelling the lineages by `e` relabels the gene trees. -/
theorem relabel {e : K → K} (he : e.Injective) (hee : e ∘ e = id) {s : K → X} {T U : St K} (h : ((T.image (pl e)).erase ∅).erase univ = U)
    (h' : ((U.image (pl e)).erase ∅).erase univ = T) : σ.unrootedDist (s ∘ e) U = σ.unrootedDist s T := by
  have key {s : K → X} {T U : St K} (h : ((T.image (pl e)).erase ∅).erase univ = U) : σ.unrootedDist s T ≤ σ.unrootedDist (s ∘ e) U := by
    rw [dist_res he]
    simpa [h, dotProduct] using single_le_sum (f := fun T => σ.unrootedDist s T * if ((T.image (pl e)).erase ∅).erase univ = U then 1 else 0)
      (fun T _ => mul_nonneg (ud_nonneg ..) (by positivity)) (mem_univ T)
  have := key (s := s ∘ e) h'
  rw [Function.comp_assoc, hee] at this
  exact this.antisymm (key h)

/-- The sum of `f`, over the traces of the clusters on the lineages, weighted by the edge lengths. -/
noncomputable def T (σ : SpeciesTree X) (s : L → X) (f : Finset L → ℤ) : ℝ := ∑ B ∈ σ.clusters with B ≠ univ, σ.length B * f (pl s B)

theorem len_pos {B : Finset X} (hB : B ∈ σ.clusters.filter (· ≠ univ)) : 0 < σ.length B :=
  σ.length_pos B (mem_filter.1 hB).1 (mem_filter.1 hB).2

/-- `T` turns pointwise linear relations between weights into linear relations. -/
theorem T_lin {ι : Type*} [Fintype ι] {f : Finset L → ℤ} (c : ι → ℤ) (g : ι → Finset L → ℤ) (h : ∀ P, f P = ∑ i, c i * g i P) :
    T σ s f = ∑ i, c i * T σ s (g i) := by
  simp only [T, h, Int.cast_sum, Int.cast_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem T_nonneg {f : Finset L → ℤ} (hf : ∀ P, 0 ≤ f P) : 0 ≤ T σ s f :=
  sum_nonneg fun _ hB => mul_nonneg (len_pos hB).le (Int.cast_nonneg (hf _))

theorem T_eq_zero {f : Finset L → ℤ} (hf : ∀ P, 0 ≤ f P) : T σ s f = 0 ↔ ∀ P ∈ tc σ s, f P = 0 := by
  rw [T, sum_eq_zero_iff_of_nonneg fun _ hB => mul_nonneg (len_pos hB).le (Int.cast_nonneg (hf _))]
  refine ⟨fun h P hP => ?_, fun h B hB => by simp [h _ (mem_tc.2 ⟨B, (mem_filter.1 hB).1, (mem_filter.1 hB).2, rfl⟩)]⟩
  obtain ⟨B, hB, h1, rfl⟩ := mem_tc.1 hP
  have hB : B ∈ σ.clusters.filter (· ≠ univ) := mem_filter.2 ⟨hB, h1⟩
  exact_mod_cast (mul_eq_zero.1 (h B hB)).resolve_left (len_pos hB).ne'

theorem tc_comp (ι : K → L) : tc σ (s ∘ ι) = (tc σ s).image (pl ι) := by
  rw [tc, tc, image_image]
  exact image_congr fun B _ => by ext; simp

theorem T_comp (ι : K → L) (f : Finset K → ℤ) : T σ (s ∘ ι) f = T σ s fun P => f (pl ι P) :=
  sum_congr rfl fun B _ => by rw [show pl (s ∘ ι) B = pl ι (pl s B) by ext; simp]

theorem Om_eq (m : ℕ) : Om σ s m univ = Real.exp (-T σ s fun P => if #P ≤ m then (#P).choose 2 else 0) := by
  simp [Om, T, ssubset_univ_iff]

theorem F0_lt {F : St L} (h : F0 L ⊆ F) (h' : F ≠ F0 L) : (∃ C ∈ F, C ∉ F0 L) ∧ Fintype.card L < #F := by
  have h1 := h.ssubset_of_ne h'.symm
  have := card_lt_card h1
  rw [card_image_of_injective _ singleton_injective, card_univ] at this
  exact ⟨exists_of_ssubset h1, this⟩

theorem T_congr {s : L → X} {f g : Finset L → ℤ} (h : ∀ P ∈ tc σ s, f P = g P) : T σ s f = T σ s g :=
  sum_congr rfl fun B hB => by rw [h _ (mem_tc.2 ⟨B, (mem_filter.1 hB).1, (mem_filter.1 hB).2, rfl⟩)]

/-- The length of the edges whose trace is `P`. -/
noncomputable abbrev l (σ : SpeciesTree X) (s : L → X) (P : Finset L) : ℝ := T σ s fun Q => if Q = P then 1 else 0

theorem T_l (f : Finset L → ℤ) : T σ s f = ∑ P, f P * l σ s P := T_lin f _ (by simp)

