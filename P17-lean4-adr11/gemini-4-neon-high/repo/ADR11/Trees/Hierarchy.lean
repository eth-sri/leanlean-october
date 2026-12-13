module

public import ADR11.MSC.Basic

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace IsHierarchy

variable {H : Finset (Finset X)}

omit [DecidableEq X] in
theorem subset_or_subset_of_mem (hH : IsHierarchy H) {A B : Finset X} (hA : A ∈ H) (hB : B ∈ H)
    {x : X} (hxA : x ∈ A) (hxB : x ∈ B) : A ⊆ B ∨ B ⊆ A :=
  (hH.2.2.2 A hA B hB).elim .inl fun h => h.elim .inr fun hd => absurd hxB (disjoint_left.1 hd hxA)

theorem exists_mem_childClusters_superset (_ : IsHierarchy H) {A B : Finset X} (hB : B ∈ H)
    (hBA : B ⊂ A) : ∃ C ∈ childClusters H A, B ⊆ C := by
  obtain ⟨M, hM, hmax⟩ := exists_max_image (H.filter fun C => B ⊆ C ∧ C ⊂ A) card
    ⟨B, mem_filter.2 ⟨hB, subset_rfl, hBA⟩⟩
  obtain ⟨hMH, hBM, hMA⟩ := mem_filter.1 hM
  exact ⟨M, mem_childClusters.2 ⟨hMH, hMA, fun C hC hMC hCA =>
    not_lt_of_ge (hmax C (mem_filter.2 ⟨hC, hBM.trans hMC.1, hCA⟩)) (card_lt_card hMC)⟩, hBM⟩

theorem nonempty_of_mem_unroot (hH : IsHierarchy H) {A : Finset X} (hA : A ∈ unroot H) :
    A.Nonempty ∧ A ≠ univ :=
  (mem_unroot.1 hA).elim (fun ⟨h1, h2⟩ => ⟨hH.2.2.1 A h1, h2⟩)
    fun ⟨h1, h2⟩ => ⟨(compl_ne_univ_iff_nonempty A).1 h2, fun e => not_nonempty_empty (hH.2.2.1 _ (by rwa [e, compl_univ] at h1))⟩

theorem mem_of_mem_unroot_of_subset (hH : IsHierarchy H) {A C : Finset X} (hA : A ∈ H)
    (hAu : A ≠ univ) (hC : C ∈ unroot H) (hCA : C ⊆ A) : C ∈ H :=
  (mem_unroot.1 hC).elim (·.1) fun ⟨h, hu⟩ => by
    rcases hH.2.2.2 _ h A hA with h' | h' | h'
    · exact absurd (eq_univ_iff_forall.2 fun x => by_contra fun hx => hx (h' (compl_subset_compl.2 hCA (mem_compl.2 hx)))) hAu
    · exact absurd (eq_univ_iff_forall.2 fun x => mem_compl.2 fun hx => mem_compl.1 (h' (hCA hx)) hx) hu
    · exact compl_inj_iff.1 (Subset.antisymm (subset_compl_iff_disjoint_right.2 h') (compl_subset_compl.2 hCA)) ▸ hA

theorem mem_of_triples (hH : IsHierarchy H) {A : Finset X} (hA : A.Nonempty)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∉ A, ∃ C ∈ H, a ∈ C ∧ a' ∈ C ∧ b ∉ C) : A ∈ H := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨L, hL, hLmin⟩ := exists_min_image (H.filter (A ⊆ ·)) card ⟨univ, mem_filter.2 ⟨hH.1, subset_univ _⟩⟩
  obtain ⟨hLH, hAL⟩ := mem_filter.1 hL
  suffices L ⊆ A by rwa [← Subset.antisymm this hAL]
  intro b hbL; by_contra hbA
  obtain ⟨C₀, hC₀, haC₀, -, hbC₀⟩ := h a ha a ha b hbA
  obtain ⟨U, hU, hUmax⟩ := exists_max_image (H.filter fun C => a ∈ C ∧ b ∉ C) card
    ⟨C₀, mem_filter.2 ⟨hC₀, haC₀, hbC₀⟩⟩
  obtain ⟨hUH, haU, hbU⟩ := mem_filter.1 hU
  have hAU : A ⊆ U := fun a' ha' => by
    obtain ⟨C, hC, haC, ha'C, hbC⟩ := h a ha a' ha' b hbA
    exact (hH.subset_or_subset_of_mem hC hUH haC haU).elim (· ha'C)
      fun hUC => eq_of_subset_of_card_le hUC (hUmax C (mem_filter.2 ⟨hC, haC, hbC⟩)) ▸ ha'C
  exact hbU ((hH.subset_or_subset_of_mem hLH hUH (hAL ha) haU).elim (· hbL)
    fun hUL => eq_of_subset_of_card_le hUL (hLmin U (mem_filter.2 ⟨hUH, hAU⟩)) ▸ hbL)

end IsHierarchy

omit [Fintype X] in
theorem mem_restrictClusters {S : Finset X} {H : Finset (Finset X)} {C : Finset S} :
    C ∈ restrictClusters S H ↔ ∃ A ∈ H, (A ∩ S).Nonempty ∧ A.subtype (· ∈ S) = C := by
  simp only [restrictClusters, mem_image, mem_filter, and_assoc]

omit [Fintype X] in
theorem subtype_nonempty_iff {S A : Finset X} : (A.subtype (· ∈ S)).Nonempty ↔ (A ∩ S).Nonempty :=
  ⟨fun ⟨x, hx⟩ => ⟨x, mem_inter.2 ⟨mem_subtype.1 hx, x.2⟩⟩, fun ⟨x, hx⟩ => ⟨⟨x, (mem_inter.1 hx).2⟩, mem_subtype.2 (mem_inter.1 hx).1⟩⟩

theorem subtype_ne_univ_iff {S A : Finset X} : A.subtype (· ∈ S) ≠ univ ↔ (Aᶜ ∩ S).Nonempty := by
  rw [← subtype_nonempty_iff, subtype_compl, Ne, ← compl_eq_empty_iff, ← not_nonempty_iff_eq_empty, not_not]

omit [Fintype X] in
theorem subtype_mem_restrictClusters {S : Finset X} {H : Finset (Finset X)} {A : Finset X}
    (hA : A ∈ H) (hAS : (A ∩ S).Nonempty) : A.subtype (· ∈ S) ∈ restrictClusters S H :=
  mem_restrictClusters.2 ⟨A, hA, hAS, rfl⟩

namespace SpeciesTree

@[simp] theorem restrict_clusters (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    (σ.restrict S hS).clusters = restrictClusters S σ.clusters := rfl

@[simp] theorem restrict_length (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    (σ.restrict S hS).length = σ.restrictLength S := rfl

theorem restrictLength_subtype_eq (σ : SpeciesTree X) {S A : Finset X} (hA : A ∈ σ.clusters)
    (hAu : A ≠ univ) (h : ∀ B ∈ σ.clusters, B.subtype (· ∈ S) = A.subtype (· ∈ S) → B = A) :
    σ.restrictLength S (A.subtype (· ∈ S)) = σ.length A :=
  sum_eq_single_of_mem A (mem_filter.2 ⟨hA, hAu, rfl⟩) fun B hB hBA =>
    absurd (h B (mem_filter.1 hB).1 (mem_filter.1 hB).2.2) hBA

theorem restrict_unroot (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    unroot (σ.restrict S hS).clusters = restrictSplits S (unroot σ.clusters) := by
  ext C; rw [mem_unroot, restrict_clusters]; simp only [restrictSplits, mem_image, mem_filter, and_assoc]
  constructor
  · rintro (⟨hC, hCu⟩ | ⟨hC, hCu⟩)
    · obtain ⟨A, hA, hAS, rfl⟩ := mem_restrictClusters.1 hC
      exact ⟨A, mem_unroot.2 (.inl ⟨hA, fun e => hCu (e ▸ subtype_univ _)⟩), hAS, subtype_ne_univ_iff.1 hCu, rfl⟩
    · obtain ⟨A, hA, hAS, hAC⟩ := mem_restrictClusters.1 hC
      exact ⟨Aᶜ, compl_mem_unroot.2 (mem_unroot.2 (.inl ⟨hA, fun e => hCu (hAC ▸ e ▸ subtype_univ _)⟩)),
        subtype_ne_univ_iff.1 (hAC ▸ hCu), by rwa [compl_compl], by rw [subtype_compl, hAC, compl_compl]⟩
  · rintro ⟨A, hA, hAS, hAcS, rfl⟩
    rcases mem_unroot.1 hA with ⟨hA', -⟩ | ⟨hA', -⟩
    · exact .inl ⟨subtype_mem_restrictClusters hA' hAS, subtype_ne_univ_iff.2 hAcS⟩
    · rw [← subtype_compl]; exact .inr ⟨subtype_mem_restrictClusters hA' hAcS, subtype_ne_univ_iff.2 (by rwa [compl_compl])⟩

end SpeciesTree

end ADR11
