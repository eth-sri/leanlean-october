module

public import ADR11.Defs

@[expose] public section

namespace ADR11

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L]

def IsForest (F : Finset (Finset L)) : Prop :=
  (∀ A ∈ F, A.Nonempty) ∧ ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def merges (F : Finset (Finset L)) : Finset (Finset (Finset L)) :=
  ((roots F ×ˢ roots F).filter fun p => p.1 ≠ p.2).image fun p => insert (p.1 ∪ p.2) F

def lineages (F : Finset (Finset L)) : Finset L := F.sup id

theorem mem_roots {F : Finset (Finset L)} {A : Finset L} :
    A ∈ roots F ↔ A ∈ F ∧ ∀ B ∈ F, A ⊆ B → B = A := mem_filter

theorem roots_subset (F : Finset (Finset L)) : roots F ⊆ F := filter_subset _ _

theorem mem_merges {F G : Finset (Finset L)} :
    G ∈ merges F ↔ ∃ A ∈ roots F, ∃ B ∈ roots F, A ≠ B ∧ G = insert (A ∪ B) F := by
  simp only [merges, mem_image, mem_filter, mem_product, Prod.exists]; grind

omit [Fintype L] in
theorem mem_lineages {F : Finset (Finset L)} {l : L} : l ∈ lineages F ↔ ∃ A ∈ F, l ∈ A := by
  simp only [lineages, mem_sup, id]

omit [Fintype L] in
theorem subset_lineages {F : Finset (Finset L)} {A : Finset L} (hA : A ∈ F) : A ⊆ lineages F :=
  le_sup (f := id) hA

theorem exists_mem_roots_subset {F : Finset (Finset L)} {A : Finset L} (hA : A ∈ F) :
    ∃ R ∈ roots F, A ⊆ R :=
  let ⟨R, hAR, hR⟩ := F.exists_le_maximal hA
  ⟨R, mem_roots.2 ⟨hR.1, fun _ hB hRB => le_antisymm (hR.2 hB hRB) hRB⟩, hAR⟩

theorem IsForest.disjoint_of_mem_roots {F : Finset (Finset L)} (hF : IsForest F) {A B : Finset L}
    (hA : A ∈ roots F) (hB : B ∈ roots F) (hAB : A ≠ B) : Disjoint A B := by
  rw [mem_roots] at hA hB; have := hF.2 A hA.1 B hB.1; grind

theorem IsForest.eq_of_mem_roots_of_mem {F : Finset (Finset L)} (hF : IsForest F)
    {A B : Finset L} (hA : A ∈ roots F) (hB : B ∈ roots F) {l : L} (hlA : l ∈ A) (hlB : l ∈ B) :
    A = B := by_contra fun h => disjoint_left.1 (hF.disjoint_of_mem_roots hA hB h) hlA hlB

theorem lineages_roots {F : Finset (Finset L)} : lineages (roots F) = lineages F :=
  (sup_mono (roots_subset F)).antisymm (Finset.sup_le fun _ hA =>
    let ⟨_, hR, hAR⟩ := exists_mem_roots_subset hA; hAR.trans (subset_lineages hR))

theorem union_not_mem_of_mem_roots {F : Finset (Finset L)} {A B : Finset L}
    (hA : A ∈ roots F) (hB : B ∈ roots F) (hAB : A ≠ B) : A ∪ B ∉ F := fun h => by
  rw [mem_roots] at hA hB
  exact hAB (hB.2 A hA.1 (hA.2 _ h subset_union_left ▸ subset_union_right))

private theorem forest_root_subset_union {F : Finset (Finset L)} (hF : IsForest F)
    {A B C : Finset L} (hA : A ∈ roots F) (hB : B ∈ roots F) (hC : C ∈ roots F)
    (h : C ⊆ A ∪ B) : C = A ∨ C = B :=
  let ⟨_, hx⟩ := hF.1 C (roots_subset F hC)
  (mem_union.1 (h hx)).imp (hF.eq_of_mem_roots_of_mem hC hA hx) (hF.eq_of_mem_roots_of_mem hC hB hx)

private theorem forest_subset_or_disjoint_union {F : Finset (Finset L)} (hF : IsForest F)
    {A B : Finset L} (hA : A ∈ roots F) (hB : B ∈ roots F) {C : Finset L} (hC : C ∈ F) :
    C ⊆ A ∪ B ∨ Disjoint C (A ∪ B) := by
  obtain ⟨R, hR, hCR⟩ := exists_mem_roots_subset hC
  by_cases hRA : R = A; · exact .inl (hCR.trans (hRA ▸ subset_union_left))
  by_cases hRB : R = B; · exact .inl (hCR.trans (hRB ▸ subset_union_right))
  exact .inr (disjoint_union_right.2 ⟨(hF.disjoint_of_mem_roots hR hA hRA).mono_left hCR,
    (hF.disjoint_of_mem_roots hR hB hRB).mono_left hCR⟩)

theorem IsForest.isForest_merge {F : Finset (Finset L)} (hF : IsForest F) {A B : Finset L}
    (hA : A ∈ roots F) (hB : B ∈ roots F) : IsForest (insert (A ∪ B) F) :=
  ⟨fun C hC => (mem_insert.1 hC).elim (· ▸ (hF.1 A (roots_subset F hA)).mono subset_union_left) (hF.1 C),
   fun C hC D hD => by
    rcases mem_insert.1 hC with rfl | hC <;> rcases mem_insert.1 hD with rfl | hD
    · exact .inl subset_rfl
    · exact (forest_subset_or_disjoint_union hF hA hB hD).elim (.inr ∘ .inl) fun h => .inr (.inr h.symm)
    · exact (forest_subset_or_disjoint_union hF hA hB hC).elim .inl (.inr ∘ .inr)
    · exact hF.2 C hC D hD⟩

theorem IsForest.roots_merge {F : Finset (Finset L)} (hF : IsForest F) {A B : Finset L}
    (hA : A ∈ roots F) (hB : B ∈ roots F) (hAB : A ≠ B) :
    roots (insert (A ∪ B) F) = insert (A ∪ B) (((roots F).erase A).erase B) := by
  have hA' := mem_roots.1 hA; have hB' := mem_roots.1 hB
  ext C; simp only [mem_insert, mem_erase, mem_roots]
  refine ⟨fun ⟨hCi, hmax⟩ => hCi.imp_right fun hC => ?_, fun h => ?_⟩
  · exact ⟨by rintro rfl; exact hAB (hA'.2 C hC (hmax _ (.inl rfl) subset_union_right ▸ subset_union_left)).symm,
      by rintro rfl; exact hAB (hB'.2 C hC (hmax _ (.inl rfl) subset_union_left ▸ subset_union_right)),
      hC, fun D hD => hmax D (.inr hD)⟩
  · rcases h with rfl | ⟨hCB, hCA, hC, hmax⟩
    · exact ⟨.inl rfl, fun D hDi hUD => hDi.elim id fun hD =>
        absurd (hB'.2 D hD (subset_union_right.trans hUD)) (hA'.2 D hD (subset_union_left.trans hUD) ▸ hAB)⟩
    · exact ⟨.inr hC, fun D hD hCD => hD.elim
        (fun e => (forest_root_subset_union hF hA hB (mem_roots.2 ⟨hC, hmax⟩) (e ▸ hCD)).elim (absurd · hCA) (absurd · hCB))
        (hmax D · hCD)⟩

theorem IsForest.card_merges {F : Finset (Finset L)} (hF : IsForest F) :
    #(merges F) = (#(roots F)).choose 2 := by
  let g : Sym2 (Finset L) → Finset (Finset L) := Sym2.lift ⟨fun A B => insert (A ∪ B) F, fun _ _ => by simp [union_comm]⟩
  have h1 : merges F = ((roots F).offDiag.image Sym2.mk.uncurry).image g := by
    ext G; simp only [mem_merges, image_image, mem_image, mem_offDiag, Function.comp_apply,
      Function.uncurry_apply_pair, Prod.exists, g, Sym2.lift_mk]; grind
  rw [h1, card_image_of_injOn, Sym2.card_image_offDiag]
  rintro _ hz _ hw hzw
  obtain ⟨⟨A, B⟩, hp, rfl⟩ := mem_image.1 hz; obtain ⟨⟨C, D⟩, hq, rfl⟩ := mem_image.1 hw
  obtain ⟨hA, hB, hAB⟩ := mem_offDiag.1 hp; obtain ⟨hC, hD, hCD⟩ := mem_offDiag.1 hq
  dsimp [g] at hA hB hAB hC hD hCD hzw ⊢
  have hU : A ∪ B = C ∪ D := (mem_insert.1 (hzw ▸ mem_insert_self (A ∪ B) F)).resolve_right (union_not_mem_of_mem_roots hA hB hAB)
  rcases forest_root_subset_union hF hA hB hC (hU ▸ subset_union_left) with rfl | rfl <;>
    rcases forest_root_subset_union hF hA hB hD (hU ▸ subset_union_right) with rfl | rfl <;>
    first | exact absurd rfl hCD | rfl | exact Sym2.eq_swap

theorem IsForest.of_mem_merges {F G : Finset (Finset L)} (hF : IsForest F) (hG : G ∈ merges F) :
    IsForest G ∧ #(roots G) + 1 = #(roots F) ∧ F ⊆ G ∧ G ≠ F ∧ lineages G = lineages F := by
  obtain ⟨A, hA, B, hB, hAB, rfl⟩ := mem_merges.1 hG
  have hU : A ∪ B ∉ ((roots F).erase A).erase B := fun h =>
    union_not_mem_of_mem_roots hA hB hAB (roots_subset F (mem_of_mem_erase (mem_of_mem_erase h)))
  refine ⟨hF.isForest_merge hA hB, ?_, subset_insert _ _,
    fun h => union_not_mem_of_mem_roots hA hB hAB (h ▸ mem_insert_self _ _), ?_⟩
  · rw [hF.roots_merge hA hB hAB, card_insert_of_notMem hU,
      card_erase_add_one (mem_erase.2 ⟨hAB.symm, hB⟩), card_erase_add_one hA]
  · rw [lineages, sup_insert, id_eq, sup_eq_union, ← lineages, union_eq_right]
    exact union_subset (subset_lineages (roots_subset F hA)) (subset_lineages (roots_subset F hB))

theorem IsForest.sum_kingmanGenerator_mul {F : Finset (Finset L)} (hF : IsForest F)
    (v : Finset (Finset L) → ℝ) :
    ∑ G, kingmanGenerator F G * v G =
      -((#(roots F)).choose 2 : ℝ) * v F + ∑ G ∈ merges F, v G := by
  have hF' : F ∉ merges F := fun h => (hF.of_mem_merges h).2.2.2.1 rfl
  have hadd G : kingmanGenerator F G =
      (if G = F then -((#(roots F)).choose 2 : ℝ) else 0) + (if G ∈ merges F then 1 else 0) := by
    rw [show kingmanGenerator F G = if G = F then -((#(roots F)).choose 2 : ℝ) else if G ∈ merges F then 1 else 0 by simp only [kingmanGenerator, mem_merges]]
    split_ifs <;> simp_all
  simp [hadd, add_mul, sum_add_distrib]

theorem IsForest.kingmanGenerator_mul_apply {F : Finset (Finset L)} (hF : IsForest F)
    (M : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ) (G : Finset (Finset L)) :
    (kingmanGenerator (L := L) * M) F G =
      -((#(roots F)).choose 2 : ℝ) * M F G + ∑ F' ∈ merges F, M F' G :=
  hF.sum_kingmanGenerator_mul fun F' => M F' G

theorem isForest_sampledForest {X : Type*} [DecidableEq X] (s : L → X) (A : Finset X) :
    IsForest (sampledForest s A) :=
  ⟨fun _ hA => by obtain ⟨l, _, rfl⟩ := mem_image.1 hA; exact singleton_nonempty l,
   fun _ hA _ hB => by
    obtain ⟨l, _, rfl⟩ := mem_image.1 hA; obtain ⟨m, _, rfl⟩ := mem_image.1 hB
    by_cases h : l = m <;> simp [h]⟩

end ADR11
