module

public import ADR11.Trees.Hierarchy

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem steel_laminar_avoid (σ : SpeciesTree X) {b₀ : X} {C D : Finset X}
    (hC : C ∈ unroot σ.clusters) (hD : D ∈ unroot σ.clusters) (hC₀ : b₀ ∉ C) (hD₀ : b₀ ∉ D) :
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  have h12 {P Q : Finset X} (hP : P ∈ σ.clusters) (hQ : Qᶜ ∈ σ.clusters) (hP₀ : b₀ ∉ P) (hQ₀ : b₀ ∉ Q) :
      P ⊆ Q ∨ Disjoint P Q := by
    rcases σ.laminar P hP Qᶜ hQ with h | h | h
    · exact .inr (subset_compl_iff_disjoint_right.1 h)
    · exact absurd (h (mem_compl.2 hQ₀)) hP₀
    · exact .inl fun x hx => by_contra fun hxQ => disjoint_left.1 h hx (mem_compl.2 hxQ)
  rcases mem_unroot.1 hC with ⟨hC1, -⟩ | ⟨hC1, -⟩ <;> rcases mem_unroot.1 hD with ⟨hD1, -⟩ | ⟨hD1, -⟩
  · exact σ.laminar C hC1 D hD1
  · exact (h12 hC1 hD1 hC₀ hD₀).elim .inl (.inr ∘ .inr)
  · exact (h12 hD1 hC1 hD₀ hC₀).elim (.inr ∘ .inl) fun h => .inr (.inr h.symm)
  · rcases σ.laminar Cᶜ hC1 Dᶜ hD1 with h | h | h
    · exact .inr (.inl (compl_subset_compl.1 h))
    · exact .inl (compl_subset_compl.1 h)
    · exact absurd (mem_compl.2 hD₀) (disjoint_left.1 h (mem_compl.2 hC₀))

theorem mem_unroot_iff_quartets (σ : SpeciesTree X) {A : Finset X} (hA : 2 ≤ #A) (hA' : 2 ≤ #Aᶜ) :
    A ∈ unroot σ.clusters ↔
      ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ Aᶜ, ∀ b' ∈ Aᶜ, a ≠ a' → b ≠ b' →
        ∃ C ∈ unroot σ.clusters, a ∈ C ∧ a' ∈ C ∧ b ∉ C ∧ b' ∉ C := by
  refine ⟨fun h a ha a' ha' b hb b' hb' _ _ => ⟨A, h, ha, ha', mem_compl.1 hb, mem_compl.1 hb'⟩, fun hq => ?_⟩
  obtain ⟨b₀, hb₀⟩ : Aᶜ.Nonempty := card_pos.1 (by omega)
  have hb₀A : b₀ ∉ A := mem_compl.1 hb₀
  obtain ⟨b₁, hb₁, hb₁₀⟩ := exists_mem_ne (show 1 < #Aᶜ by omega) b₀
  set F := (unroot σ.clusters).filter (b₀ ∉ ·)
  set H := insert univ (insert {b₀} F)
  have hsing x : {x} ∈ H := by
    by_cases hx : x = b₀; · exact hx ▸ mem_insert_of_mem (mem_insert_self _ _)
    by_cases hu : ({x} : Finset X) = univ; · exact hu ▸ mem_insert_self _ _
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨mem_unroot.2 (.inl ⟨σ.singleton_mem x, hu⟩), by simp [Ne.symm hx]⟩))
  have hH : IsHierarchy H := ⟨mem_insert_self _ _, hsing,
    fun C hC => (mem_insert.1 hC).elim (· ▸ ⟨b₀, mem_univ _⟩) fun hC => (mem_insert.1 hC).elim (· ▸ singleton_nonempty _)
      fun hC => (σ.isHierarchy.nonempty_of_mem_unroot (mem_filter.1 hC).1).1,
    fun C hC D hD => by
      rcases mem_insert.1 hC with rfl | hC; · exact .inr (.inl (subset_univ _))
      rcases mem_insert.1 hD with rfl | hD; · exact .inl (subset_univ _)
      rcases mem_insert.1 hC with rfl | hC <;> rcases mem_insert.1 hD with rfl | hD
      · exact .inl subset_rfl
      · exact .inr (.inr (disjoint_singleton_left.2 (mem_filter.1 hD).2))
      · exact .inr (.inr (disjoint_singleton_right.2 (mem_filter.1 hC).2))
      · exact steel_laminar_avoid σ (mem_filter.1 hC).1 (mem_filter.1 hD).1 (mem_filter.1 hC).2 (mem_filter.1 hD).2⟩
  have key : A ∈ H := hH.mem_of_triples (card_pos.1 (by omega)) fun a ha a' ha' b hb => by
    by_cases haa : a = a'
    · exact ⟨{a}, hsing a, mem_singleton_self a, haa ▸ mem_singleton_self a, fun h => hb (mem_singleton.1 h ▸ ha)⟩
    · obtain ⟨C, hC, h1, h2, h3, h4⟩ : ∃ C ∈ unroot σ.clusters, a ∈ C ∧ a' ∈ C ∧ b ∉ C ∧ b₀ ∉ C := by
        by_cases hbb : b = b₀
        · obtain ⟨C, hC, h1, h2, -, h4⟩ := hq a ha a' ha' b₁ hb₁ b₀ hb₀ haa hb₁₀
          exact ⟨C, hC, h1, h2, hbb ▸ h4, h4⟩
        · exact hq a ha a' ha' b (mem_compl.2 hb) b₀ hb₀ haa hbb
      exact ⟨C, mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨hC, h4⟩)), h1, h2, h3⟩
  rcases mem_insert.1 key with h | h; · exact absurd (h ▸ mem_univ b₀) hb₀A
  rcases mem_insert.1 h with h | h; · exact absurd (h ▸ mem_singleton_self b₀) hb₀A
  exact (mem_filter.1 h).1

private theorem steel_exists_pair (σ : SpeciesTree X) {N : Finset X} (hN : 2 ≤ #N) :
    ∃ x ∈ N, ∃ y ∈ N, x ≠ y ∧ ∀ C ∈ σ.clusters, x ∈ C → y ∈ C → ¬ C ⊂ N := by
  obtain ⟨x, hx⟩ : N.Nonempty := card_pos.1 (by omega)
  have hxN : ({x} : Finset X) ⊂ N := (singleton_subset_iff.2 hx).ssubset_of_ne fun h => by rw [← h, card_singleton] at hN; omega
  obtain ⟨M, hM, hMmax⟩ := exists_max_image (σ.clusters.filter fun C => x ∈ C ∧ C ⊂ N) card
    ⟨{x}, mem_filter.2 ⟨σ.singleton_mem x, mem_singleton_self x, hxN⟩⟩
  obtain ⟨hMc, hxM, hMN⟩ := mem_filter.1 hM; obtain ⟨y, hyN, hyM⟩ := exists_of_ssubset hMN
  refine ⟨x, hx, y, hyN, fun e => hyM (e ▸ hxM), fun C hC hxC hyC hCN => ?_⟩
  rcases σ.laminar C hC M hMc with h | h | h
  · exact hyM (h hyC)
  · exact (eq_of_subset_of_card_le h (hMmax C (mem_filter.2 ⟨hC, hxC, hCN⟩)) ▸ hyM) hyC
  · exact disjoint_left.1 h hxC hxM

private theorem steel_distinguishing_of_mem (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ σ.clusters) (hAu : A ≠ univ) (hA₁ : 2 ≤ #A) (hA₂ : 2 ≤ #Aᶜ) :
    ∃ a ∈ A, ∃ a' ∈ A, ∃ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, a ≠ a' ∧ b ≠ b' ∧
      ∀ C ∈ unroot σ.clusters, a ∈ C → a' ∈ C → b ∉ C → b' ∉ C → C = A := by
  obtain ⟨z, hz⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, a', ha', haa, hpair⟩ := steel_exists_pair σ hA₁
  have hup C (hC : C ∈ σ.clusters) (h1 : a ∈ C) (h2 : a' ∈ C) : A ⊆ C :=
    (σ.laminar C hC A hA).elim (fun h => (by_contra fun hne => hpair C hC h1 h2 (h.ssubset_of_ne hne) : C = A) ▸ subset_rfl)
      fun h => h.elim id fun hd => absurd ha (disjoint_left.1 hd h1)
  obtain ⟨P, hP, hPmin⟩ := exists_min_image (σ.clusters.filter (A ⊂ ·)) card ⟨univ, mem_filter.2 ⟨σ.univ_mem, ssubset_univ_iff.2 hAu⟩⟩
  obtain ⟨hPc, hAP⟩ := mem_filter.1 hP
  have hPle C (hC : C ∈ σ.clusters) (hAC : A ⊂ C) : P ⊆ C :=
    (σ.laminar C hC P hPc).elim (fun h => (eq_of_subset_of_card_le h (hPmin C (mem_filter.2 ⟨hC, hAC⟩))) ▸ subset_rfl)
      fun h => h.elim id fun hd => absurd (hAP.1 hz) (disjoint_left.1 hd (hAC.1 hz))
  obtain ⟨b, hb, b', hb', hbb, hP1, hP2⟩ : ∃ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, b ≠ b' ∧
      (∀ C ∈ σ.clusters, A ⊂ C → b ∈ C ∨ b' ∈ C) ∧ (∀ D ∈ σ.clusters, b ∈ D → b' ∈ D → ¬ D ⊂ Aᶜ) := by
    by_cases hPu : P = univ
    · obtain ⟨b, hb, b', hb', hbb, h⟩ := steel_exists_pair σ hA₂
      exact ⟨b, hb, b', hb', hbb, fun C hC hAC => .inl ((hPu ▸ hPle C hC hAC) (mem_univ b)), h⟩
    · obtain ⟨b, hbP, hbA⟩ := exists_of_ssubset hAP
      obtain ⟨b', hb'⟩ := not_forall.1 (mt eq_univ_iff_forall.2 hPu)
      refine ⟨b, mem_compl.2 hbA, b', mem_compl.2 fun h => hb' (hAP.1 h), fun e => hb' (e ▸ hbP),
        fun C hC hAC => .inl (hPle C hC hAC hbP), fun D hD hbD hb'D hDA => ?_⟩
      rcases σ.laminar D hD P hPc with h | h | h
      · exact hb' (h hb'D)
      · exact mem_compl.1 (hDA.1 (h (hAP.1 hz))) hz
      · exact disjoint_left.1 h hbD hbP
  refine ⟨a, ha, a', ha', b, hb, b', hb', haa, hbb, fun C hC haC ha'C hbC hb'C => ?_⟩
  rcases mem_unroot.1 hC with ⟨hC1, -⟩ | ⟨hC1, -⟩
  · exact by_contra fun hne => (hP1 C hC1 ((hup C hC1 haC ha'C).ssubset_of_ne (Ne.symm hne))).elim hbC hb'C
  · have hDA : Cᶜ ⊆ Aᶜ := by
      rcases σ.laminar Cᶜ hC1 A hA with h | h | h
      · exact absurd (h (mem_compl.2 hbC)) (mem_compl.1 hb)
      · exact absurd haC (mem_compl.1 (h ha))
      · exact subset_compl_iff_disjoint_right.2 h
    exact compl_injective (by_contra fun hne => hP2 Cᶜ hC1 (mem_compl.2 hbC) (mem_compl.2 hb'C) (hDA.ssubset_of_ne hne))

theorem exists_distinguishing_quartet (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA₁ : 2 ≤ #A) (hA₂ : 2 ≤ #Aᶜ) :
    ∃ a ∈ A, ∃ a' ∈ A, ∃ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, a ≠ a' ∧ b ≠ b' ∧
      ∀ C ∈ unroot σ.clusters, a ∈ C → a' ∈ C → b ∉ C → b' ∉ C → C = A := by
  rcases mem_unroot.1 hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩
  · exact steel_distinguishing_of_mem σ hA1 hA2 hA₁ hA₂
  · obtain ⟨a, ha, a', ha', b, hb, b', hb', haa, hbb, h⟩ :=
      steel_distinguishing_of_mem σ hA1 hA2 hA₂ (by rwa [compl_compl])
    rw [compl_compl] at hb hb'
    exact ⟨b, hb, b', hb', a, ha, a', ha', hbb, haa, fun C hC hbC hb'C haC ha'C =>
      compl_injective (h Cᶜ (compl_mem_unroot.2 hC) (mem_compl.2 haC) (mem_compl.2 ha'C)
        (fun h' => mem_compl.1 h' hbC) (fun h' => mem_compl.1 h' hb'C))⟩

end ADR11
