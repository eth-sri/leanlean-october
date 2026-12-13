module

public import ADR11.External.Quartets.Steel

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem rl_compl_nonempty {A : Finset X} (hAu : A ≠ univ) : Aᶜ.Nonempty :=
  let ⟨x, hx⟩ := not_forall.1 (mt eq_univ_iff_forall.2 hAu); ⟨x, mem_compl.2 hx⟩

theorem rl_eq_of_mem_childClusters {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A R R' : Finset X} (hR : R ∈ childClusters H A) (hR' : R' ∈ childClusters H A) {x : X}
    (hx : x ∈ R) (hx' : x ∈ R') : R = R' :=
  by_contra fun hne => disjoint_left.1 (hH.disjoint_of_mem_childClusters hR hR' hne) hx hx'

theorem rl_ne_univ_of_mem_childClusters {H : Finset (Finset X)} {R : Finset X}
    (hR : R ∈ childClusters H univ) : R ≠ univ := ssubset_univ_iff.1 (mem_childClusters.1 hR).2.1

theorem rl_eq_of_unroot_eq {H H' : Finset (Finset X)} (hH : IsHierarchy H) (hH' : IsHierarchy H')
    (hU : unroot H = unroot H') (hR : childClusters H univ = childClusters H' univ) : H = H' := by
  have hiff {G : Finset (Finset X)} (hG : IsHierarchy G) {C : Finset X} :
      C ∈ G ↔ C = univ ∨ (C ∈ unroot G ∧ ∃ R ∈ childClusters G univ, C ⊆ R) :=
    ⟨fun hC => if hCu : C = univ then .inl hCu
      else .inr ⟨mem_unroot.2 (.inl ⟨hC, hCu⟩), hG.exists_mem_childClusters_superset hC (ssubset_univ_iff.2 hCu)⟩,
     fun h => h.elim (· ▸ hG.1) fun ⟨hC, R, hR, hCR⟩ =>
      hG.mem_of_mem_unroot_of_subset (mem_childClusters.1 hR).1 (rl_ne_univ_of_mem_childClusters hR) hC hCR⟩
  ext C; rw [hiff hH, hiff hH', hU, hR]

theorem rl_mem_childClusters_restrict_iff (σ : SpeciesTree X) {S : Finset X} (hS : S.Nonempty)
    (hmrca : ∀ R ∈ childClusters σ.clusters univ, ¬ S ⊆ R) {C : Finset S} :
    C ∈ childClusters (σ.restrict S hS).clusters univ ↔
      ∃ R ∈ childClusters σ.clusters univ, (R ∩ S).Nonempty ∧ R.subtype (· ∈ S) = C := by
  have hH := σ.isHierarchy
  have htr R (hR : R ∈ childClusters σ.clusters univ) (hRS : (R ∩ S).Nonempty) :
      R.subtype (· ∈ S) ∈ (σ.restrict S hS).clusters ∧ R.subtype (· ∈ S) ⊂ univ :=
    ⟨subtype_mem_restrictClusters (mem_childClusters.1 hR).1 hRS,
      ssubset_univ_iff.2 (subtype_ne_univ_iff.2 (let ⟨y, hyS, hyR⟩ := not_subset.1 (hmrca R hR); ⟨y, mem_inter.2 ⟨mem_compl.2 hyR, hyS⟩⟩))⟩
  constructor
  · intro hC; obtain ⟨hCcl, hCu, hmax⟩ := mem_childClusters.1 hC
    obtain ⟨B, hB, hBS, rfl⟩ := mem_restrictClusters.1 hCcl
    obtain ⟨R, hR, hBR⟩ := hH.exists_mem_childClusters_superset hB (ssubset_univ_iff.2 fun e => ssubset_univ_iff.1 hCu (e ▸ subtype_univ _))
    have hRS : (R ∩ S).Nonempty := let ⟨y, hy⟩ := hBS; ⟨y, mem_inter.2 ⟨hBR (mem_inter.1 hy).1, (mem_inter.1 hy).2⟩⟩
    obtain ⟨hRcl, hRu⟩ := htr R hR hRS
    exact ⟨R, hR, hRS, (subtype_mono hBR).eq_or_ssubset.elim Eq.symm fun h => absurd hRu (hmax _ hRcl h)⟩
  · rintro ⟨R, hR, hRS, rfl⟩; obtain ⟨hRcl, hRu⟩ := htr R hR hRS
    refine mem_childClusters.2 ⟨hRcl, hRu, fun D hD hRD hDu => ?_⟩
    obtain ⟨B, hB, -, rfl⟩ := mem_restrictClusters.1 hD
    obtain ⟨R', hR', hBR'⟩ := hH.exists_mem_childClusters_superset hB (ssubset_univ_iff.2 fun e => ssubset_univ_iff.1 hDu (e ▸ subtype_univ _))
    obtain ⟨y, hy⟩ := hRS
    have hyB : y ∈ B := mem_subtype.1 (hRD.subset (mem_subtype.2 (mem_inter.1 hy).1 : (⟨y, (mem_inter.1 hy).2⟩ : S) ∈ _))
    exact not_subset_of_ssubset hRD (subtype_mono (rl_eq_of_mem_childClusters hH hR hR' (mem_inter.1 hy).1 (hBR' hyB) ▸ hBR'))

omit [DecidableEq X] in
theorem rl_exists_five (hX : 5 ≤ Fintype.card X) {T : Finset X} (hT : #T ≤ 5) :
    ∃ S, T ⊆ S ∧ #S = 5 :=
  let ⟨S, hTS, _, hS⟩ := exists_subsuperset_card_eq (subset_univ T) hT (by rwa [card_univ]); ⟨S, hTS, hS⟩

theorem rl_sameRootedMetricTree_of_clusters_eq (hX : 5 ≤ Fintype.card X) {σ σ' : SpeciesTree X}
    (hcl : σ.clusters = σ'.clusters) (hU : σ.SameUnrootedMetricTree σ')
    (h5 : ∀ S : Finset X, ∀ hS : S.Nonempty, #S = 5 →
      (σ.restrict S hS).SameRootedMetricTree (σ'.restrict S hS)) :
    σ.SameRootedMetricTree σ' := by
  have hH := σ.isHierarchy
  refine ⟨hcl, fun A hA hA2 hAu => ?_⟩
  by_cases hAc : Aᶜ ∈ σ.clusters
  · have hAR : A ∈ childClusters σ.clusters univ :=
      (hH.childClusters_eq_pair hA hAc disjoint_compl_right (union_compl A)) ▸ mem_insert_self _ _
    obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := one_lt_card.1 (hH.two_le_card_childClusters hA2)
    obtain ⟨a₁, ha₁⟩ := hH.2.2.1 B₁ (mem_childClusters.1 hB₁).1
    obtain ⟨a₂, ha₂⟩ := hH.2.2.1 B₂ (mem_childClusters.1 hB₂).1
    have ha12 : a₁ ≠ a₂ := fun e => disjoint_left.1 (hH.disjoint_of_mem_childClusters hB₁ hB₂ hne) ha₁ (e ▸ ha₂)
    obtain ⟨w, hw⟩ := hH.2.2.1 Aᶜ hAc
    obtain ⟨S, hTS, hS5⟩ := rl_exists_five hX (T := {w, a₁, a₂}) (card_le_three.trans (by norm_num))
    have ha₁A := (mem_childClusters.1 hB₁).2.1.subset ha₁; have ha₂A := (mem_childClusters.1 hB₂).2.1.subset ha₂
    have huniq C (hC : C ∈ σ.clusters) (hCA : C.subtype (· ∈ S) = A.subtype (· ∈ S)) : C = A := by
      have hCu : C ≠ univ := fun e => mem_compl.1 hw ((mem_iff_of_subtype_eq hCA (hTS (by simp))).1 (e ▸ mem_univ w))
      have ha₁C := (mem_iff_of_subtype_eq hCA (hTS (by simp))).2 ha₁A
      have ha₂C := (mem_iff_of_subtype_eq hCA (hTS (by simp))).2 ha₂A
      have hAC : A ⊆ C := (hH.subset_or_subset_of_mem hC hA ha₁C ha₁A).elim (fun h => by_contra fun hAC =>
        let ⟨B', hB', hCB'⟩ := hH.exists_mem_childClusters_superset hC (ssubset_of_subset_not_subset h hAC)
        disjoint_left.1 (hH.disjoint_of_mem_childClusters hB₁ hB₂ hne)
          (rl_eq_of_mem_childClusters hH hB₁ hB' ha₁ (hCB' ha₁C) ▸ hCB' ha₂C) ha₂) id
      obtain ⟨R, hR, hCR⟩ := hH.exists_mem_childClusters_superset hC (ssubset_univ_iff.2 hCu)
      exact Subset.antisymm (rl_eq_of_mem_childClusters hH hAR hR ha₁A (hCR (hAC ha₁A)) ▸ hCR) hAC
    have h2 : 2 ≤ #(A.subtype (· ∈ S)) := one_lt_card.2 ⟨⟨a₁, hTS (by simp)⟩, mem_subtype.2 ha₁A,
      ⟨a₂, hTS (by simp)⟩, mem_subtype.2 ha₂A, fun h => ha12 (congrArg Subtype.val h)⟩
    have := (h5 S ⟨w, hTS (by simp)⟩ hS5).2 (A.subtype (· ∈ S))
      (subtype_mem_restrictClusters hA ⟨a₁, mem_inter.2 ⟨ha₁A, hTS (by simp)⟩⟩)
      h2 (subtype_ne_univ_iff.2 ⟨w, mem_inter.2 ⟨hw, hTS (by simp)⟩⟩)
    change σ.restrictLength S _ = σ'.restrictLength S _ at this
    rwa [σ.restrictLength_subtype_eq hA hAu huniq,
      σ'.restrictLength_subtype_eq (hcl ▸ hA) hAu fun C hC => huniq C (hcl ▸ hC)] at this
  · have hAc2 : 2 ≤ #Aᶜ := by_contra fun hlt =>
      let ⟨x, hx⟩ := card_eq_one.1 (le_antisymm (by omega) (card_pos.2 (rl_compl_nonempty hAu)))
      hAc (hx ▸ σ.singleton_mem x)
    have hunr (τ : SpeciesTree X) (hAτ : A ∈ τ.clusters) (hAcτ : Aᶜ ∉ τ.clusters) : τ.unrootedLength A = τ.length A :=
      sum_eq_single_of_mem A (mem_filter.2 ⟨hAτ, hAu, .inl rfl⟩) fun C hC hCA =>
        (mem_filter.1 hC).2.2.elim (absurd · hCA) fun e => absurd (e ▸ (mem_filter.1 hC).1) hAcτ
    rw [← hunr σ hA hAc, ← hunr σ' (hcl ▸ hA) (hcl ▸ hAc)]
    exact hU.2 A (mem_unroot.2 (.inl ⟨hA, hAu⟩)) hA2 hAc2

end ADR11
