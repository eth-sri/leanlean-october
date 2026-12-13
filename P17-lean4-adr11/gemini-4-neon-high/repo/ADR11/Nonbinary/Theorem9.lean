module

public import ADR11.Identifiability.Corollary10
public import ADR11.Nonbinary.FourTaxa
public import ADR11.Trees.RootLocation

@[expose] public section

namespace ADR11

open Finset

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

private theorem rl_nb_exists_five_not_mem_childClusters (hX : 5 ≤ Fintype.card X) (σ : SpeciesTree X)
    {A : Finset X} (hA : A ∈ unroot σ.clusters) (hAR : A ∉ childClusters σ.clusters univ) :
    ∃ S : Finset X, ∃ hS : S.Nonempty, #S = 5 ∧ (A ∩ S).Nonempty ∧ (Aᶜ ∩ S).Nonempty ∧
      A.subtype (· ∈ S) ∉ childClusters (σ.restrict S hS).clusters univ := by
  have hH := σ.isHierarchy
  obtain ⟨⟨x, hxA⟩, hAu⟩ := hH.nonempty_of_mem_unroot hA
  obtain ⟨R, hR, hxR, y, hyA, z, hzR, hdis⟩ :
      ∃ R ∈ childClusters σ.clusters univ, x ∈ R ∧ ∃ y ∈ Aᶜ, ∃ z ∉ R, y ∈ R ∨ z ∈ A := by
    rcases mem_unroot.1 hA with ⟨hA', hAu'⟩ | ⟨hAc', hAcu⟩
    · obtain ⟨R, hR, hARsub⟩ := hH.exists_mem_childClusters_superset hA' (ssubset_univ_iff.2 hAu')
      obtain ⟨y, hyR, hyA⟩ := exists_of_ssubset (hARsub.ssubset_of_ne fun e => hAR (e ▸ hR))
      obtain ⟨z, hz⟩ := rl_compl_nonempty (rl_ne_univ_of_mem_childClusters hR)
      exact ⟨R, hR, hARsub hxA, y, mem_compl.2 hyA, z, mem_compl.1 hz, .inl hyR⟩
    · obtain ⟨y, hyA⟩ := rl_compl_nonempty hAu
      obtain ⟨R, hR, hxR⟩ := hH.exists_mem_childClusters (by rw [card_univ]; omega) (mem_univ x)
      obtain ⟨z, hzA, hzR⟩ : ∃ z ∈ A, z ∉ R := by_contra fun hcon => by
        have hsub : A ⊆ R := fun z hz => by_contra fun hzR => hcon ⟨z, hz, hzR⟩
        obtain ⟨R', hR', hAcR'⟩ := hH.exists_mem_childClusters_superset hAc' (ssubset_univ_iff.2 hAcu)
        rcases eq_or_ne R R' with rfl | hne
        · exact rl_ne_univ_of_mem_childClusters hR (eq_univ_iff_forall.2 fun w =>
            by_cases (fun hw : w ∈ A => hsub hw) (fun hw => hAcR' (mem_compl.2 hw)))
        · exact hAR (subset_antisymm hsub (fun w hwR => by_contra fun hwA =>
            disjoint_left.1 (hH.disjoint_of_mem_childClusters hR hR' hne) hwR (hAcR' (mem_compl.2 hwA))) ▸ hR)
      exact ⟨R, hR, hxR, y, hyA, z, hzR, .inr hzA⟩
  obtain ⟨S, hTS, hS5⟩ := rl_exists_five hX (T := {x, y, z}) (card_le_three.trans (by norm_num))
  refine ⟨S, ⟨x, hTS (by simp)⟩, hS5, ⟨x, mem_inter.2 ⟨hxA, hTS (by simp)⟩⟩,
    ⟨y, mem_inter.2 ⟨hyA, hTS (by simp)⟩⟩, fun hC => ?_⟩
  obtain ⟨R', hR', -, hR'eq⟩ := (rl_mem_childClusters_restrict_iff σ _ fun R' hR' hSR' =>
    hzR (rl_eq_of_mem_childClusters hH hR hR' hxR (hSR' (hTS (by simp))) ▸ hSR' (hTS (by simp)))).1 hC
  have hEq := rl_eq_of_mem_childClusters hH hR hR' hxR ((mem_iff_of_subtype_eq hR'eq (hTS (by simp))).2 hxA)
  rcases hdis with hyR | hzA
  · exact mem_compl.1 hyA ((mem_iff_of_subtype_eq hR'eq (hTS (by simp))).1 (hEq ▸ hyR))
  · exact hzR (hEq ▸ (mem_iff_of_subtype_eq hR'eq (hTS (by simp))).2 hzA)

private theorem rl_nb_mem_childClusters_iff (hX : 5 ≤ Fintype.card X) (σ : SpeciesTree X)
    {A : Finset X} (hA : A ∈ unroot σ.clusters) :
    A ∈ childClusters σ.clusters univ ↔
      ∀ S : Finset X, ∀ hS : S.Nonempty, #S = 5 → (A ∩ S).Nonempty → (Aᶜ ∩ S).Nonempty →
        A.subtype (· ∈ S) ∈ childClusters (σ.restrict S hS).clusters univ :=
  ⟨fun hAR _ hS _ hAS hAcS => (rl_mem_childClusters_restrict_iff σ hS fun _ hR hSR =>
      let ⟨_, hy⟩ := hAS; let ⟨_, hz⟩ := hAcS
      mem_compl.1 (mem_inter.1 hz).1 (rl_eq_of_mem_childClusters σ.isHierarchy hAR hR (mem_inter.1 hy).1 (hSR (mem_inter.1 hy).2) ▸ hSR (mem_inter.1 hz).2)).2
      ⟨A, hAR, hAS, rfl⟩,
   fun h => by_contra fun hAR => let ⟨S, hS, hS5, hAS, hAcS, hnot⟩ := rl_nb_exists_five_not_mem_childClusters hX σ hA hAR
     hnot (h S hS hS5 hAS hAcS)⟩

theorem rl_nb_theorem9 (hX : 5 ≤ Fintype.card X) (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id)
    (five : ∀ S : Finset X, ∀ hS : S.Nonempty, #S = 5 →
      (σ.restrict S hS).unrootedDist id = (σ'.restrict S hS).unrootedDist id →
      (σ.restrict S hS).SameRootedMetricTree (σ'.restrict S hS)) :
    σ.SameRootedMetricTree σ' := by
  have hU := sameUnrootedMetricTree_of_unrootedDist_eq σ σ' h
  have h5 S hS hS5 := five S hS hS5 (unrootedDist_restrict_eq h S hS)
  have hRsub (τ τ' : SpeciesTree X) (hU : unroot τ.clusters = unroot τ'.clusters)
      (h5 : ∀ S : Finset X, ∀ hS : S.Nonempty, #S = 5 → (τ.restrict S hS).clusters = (τ'.restrict S hS).clusters)
      A (hA : A ∈ childClusters τ.clusters univ) : A ∈ childClusters τ'.clusters univ := by
    have hAU : A ∈ unroot τ.clusters := mem_unroot.2 (.inl ⟨(mem_childClusters.1 hA).1, rl_ne_univ_of_mem_childClusters hA⟩)
    exact (rl_nb_mem_childClusters_iff hX τ' (hU ▸ hAU)).2 fun S hS hS5 hAS hAcS =>
      h5 S hS hS5 ▸ (rl_nb_mem_childClusters_iff hX τ hAU).1 hA S hS hS5 hAS hAcS
  exact rl_sameRootedMetricTree_of_clusters_eq hX
    (rl_eq_of_unroot_eq σ.isHierarchy σ'.isHierarchy hU.1
      (ext fun A => ⟨hRsub σ σ' hU.1 (fun S hS hS5 => (h5 S hS hS5).1) A,
        hRsub σ' σ hU.1.symm (fun S hS hS5 => (h5 S hS hS5).1.symm) A⟩)) hU h5

end ADR11
