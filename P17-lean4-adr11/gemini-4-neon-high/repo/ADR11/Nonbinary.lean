module

public import ADR11.MSC.Contract
public import ADR11.MSC.Relabel
public import ADR11.FourTaxa

@[expose] public section

namespace ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem lim_continuous_length (σ : SpeciesTree X) (A : Finset X) :
    Continuous fun ε : ℝ => if A ∈ σ.clusters then σ.length A else ε :=
  continuous_if_const _ (fun _ => continuous_const) fun _ => continuous_id

theorem lim_unrootedDist_eq (σ : SpeciesTree X) {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hsub : σ.clusters ⊆ H) (T : Finset (Finset X)) (φ : (Finset X → ℝ) → ℝ)
    (hφ : ∀ τ : SpeciesTree X, τ.clusters = H → τ.unrootedDist id T = φ τ.length)
    (hcont : ContinuousAt (fun ε : ℝ => φ fun A => if A ∈ σ.clusters then σ.length A else ε) 0) :
    σ.unrootedDist id T = φ fun A => if A ∈ σ.clusters then σ.length A else 0 :=
  tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    ((σ.tendsto_unrootedDistOf hH hsub id T).mono_left nhdsWithin_le_nhds)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) =>
      hφ ⟨H, hH.1, hH.2.1, hH.2.2.1, hH.2.2.2, fun A => if A ∈ σ.clusters then σ.length A else ε,
        fun A _ hA => by split_ifs with h; exacts [σ.length_pos A h hA, hε]⟩ rfl)

theorem relabelFamily_treeOfClusters {Y : Type*} [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (C : Finset (Finset X)) :
    relabelFamily e (treeOfClusters C) = treeOfClusters (relabelFamily e C) := by
  unfold treeOfClusters hierarchyOf; rw [← unroot_relabelFamily]; congr 1
  simp only [relabelFamily, image_insert, image_union, image_image, Finset.map_univ_equiv]
  congr 2; ext D; simp only [mem_image, mem_univ, true_and, Function.comp_apply, Finset.map_singleton]
  exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨y, hy⟩ => ⟨e.symm y, by simpa using hy⟩⟩

private def lamB (a b : ℕ) : Bool := (a &&& b == a) || (a &&& b == b) || (a &&& b == 0)
private def popB (n a : ℕ) : ℕ := ((List.finRange n).filter fun i : Fin n => a.testBit i.val).length
private def ntB (n a : ℕ) : Bool := let k := popB n a; decide (2 ≤ k ∧ k < n)

private def mapB (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => (if a.testBit x then 1 else 0) + 2 * mapB a l

private def insAll (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (insAll x l).map (y :: ·)

private def perms : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: l => (perms l).flatMap (insAll x)

private def allLam : List ℕ → List ℕ → List (List ℕ)
  | acc, [] => [acc]
  | acc, a :: M => allLam acc M ++ if acc.all (lamB · a) then allLam (a :: acc) M else []

private def covAll (n : ℕ) (targets : List (List ℕ)) : Bool :=
  let P := perms (List.range n)
  (allLam [] ((List.range (2 ^ n)).filter (ntB n))).all fun S =>
    P.any fun p => targets.any fun T => S.all fun a => mapB a p ∈ T

private theorem popB_eq_card (n a : ℕ) : popB n a = #(Computation.decC n a) := by
  unfold popB; rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp [Computation.decC]

private theorem testBit_mapB (a : ℕ) : ∀ (p : List ℕ) (j : ℕ) (hj : j < p.length),
    (mapB a p).testBit j = a.testBit p[j]
  | _ :: _, 0, _ => by simp [mapB]; cases a.testBit _ <;> simp
  | x :: l, j + 1, hj => by
    simp only [mapB, List.getElem_cons_succ]
    rw [← testBit_mapB a l j (Nat.lt_of_succ_lt_succ hj)]
    cases a.testBit x <;> simp [Nat.testBit_succ, show (1 + 2 * mapB a l) / 2 = mapB a l by omega]

private theorem perm_of_mem_insAll {x : ℕ} : ∀ {l p : List ℕ}, p ∈ insAll x l → p.Perm (x :: l)
  | [], _, h => by simp [insAll] at h; rw [h]
  | y :: l, _, h => by
    simp only [insAll, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact .refl _
    · exact ((perm_of_mem_insAll hq).cons y).trans (List.Perm.swap x y l)

private theorem perm_of_mem_perms : ∀ {l p : List ℕ}, p ∈ perms l → p.Perm l
  | [], _, h => by simp [perms] at h; rw [h]
  | x :: l, _, h => by
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 h
    exact (perm_of_mem_insAll hp).trans ((perm_of_mem_perms hq).cons x)

private theorem mem_allLam : ∀ {M acc S : List ℕ}, S.Sublist M →
    (∀ a ∈ acc, ∀ b ∈ S, lamB a b = true) → S.Pairwise (fun a b => lamB a b = true) →
    S.reverse ++ acc ∈ allLam acc M
  | [], acc, [], _, _, _ => by simp [allLam]
  | a :: M, acc, S, hsub, hacc, hpw => by
    rw [allLam, List.mem_append]
    cases hsub with
    | cons _ hsub' => exact Or.inl (mem_allLam hsub' hacc hpw)
    | cons_cons _ hsub' =>
      rw [List.pairwise_cons] at hpw
      rw [ite_eq_left (List.all_eq_true.2 fun x hx => hacc x hx a (List.mem_cons_self ..))]
      refine Or.inr ?_
      simpa [List.reverse_cons] using mem_allLam hsub' (fun x hx b hb =>
        (List.mem_cons.1 hx).elim (· ▸ hpw.1 b hb) fun hx' => hacc x hx' b (List.mem_cons_of_mem _ hb)) hpw.2

private theorem exists_sub_of_covAll {n : ℕ} {targets : List (List ℕ)}
    (hcov : covAll n targets = true) (τ : SpeciesTree (Fin n)) :
    ∃ g : Equiv.Perm (Fin n), ∃ T ∈ targets, (τ.relabel g).clusters ⊆ hierarchyOf (Computation.decF n T) := by
  let M := (List.range (2 ^ n)).filter (ntB n)
  let S := M.filter fun a => decide (Computation.decC n a ∈ τ.clusters)
  have hS : ∀ a ∈ S, a < 2 ^ n ∧ Computation.decC n a ∈ τ.clusters ∧ ntB n a = true := fun a ha => by
    simpa [S, M, and_assoc] using ha
  have hpw : S.Pairwise (fun a b => lamB a b = true) := List.pairwise_iff_getElem.2 fun i j hi hj _ => by
    have hi' := hS S[i] (List.getElem_mem hi); have hj' := hS S[j] (List.getElem_mem hj)
    simp only [lamB, Bool.or_eq_true, beq_iff_eq]
    rcases τ.laminar _ hi'.2.1 _ hj'.2.1 with h | h | h
    · exact Or.inl (Or.inl ((Computation.decC_subset_iff hi'.1).1 h))
    · exact Or.inl (Or.inr (Nat.and_comm _ _ ▸ (Computation.decC_subset_iff hj'.1).1 h))
    · exact Or.inr ((Computation.decC_disjoint_iff hi'.1).1 h)
  have hrev : S.reverse ∈ allLam [] M := by simpa using mem_allLam (acc := []) (List.filter_sublist) (by simp) hpw
  simp only [covAll, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hcov
  obtain ⟨p, hp, T, hT, hmap⟩ := hcov S.reverse hrev
  have hperm := perm_of_mem_perms hp
  have hlen : p.length = n := by rw [hperm.length_eq, List.length_range]
  have hnd : p.Nodup := hperm.nodup_iff.2 List.nodup_range
  let v : Fin n → Fin n := fun j => ⟨p[j.val]'(by omega), List.mem_range.1 (hperm.subset (List.getElem_mem _))⟩
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective v
    (Finite.injective_iff_bijective.1 fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (congrArg Fin.val h)))
  refine ⟨e.symm, T, hT, fun C hC => ?_⟩
  obtain ⟨D, hD, rfl⟩ := mem_image.1 (SpeciesTree.relabel_clusters τ e.symm ▸ hC)
  have := (τ.nonempty_of_mem D hD).card_pos; have : #D ≤ n := by simpa using card_le_univ D
  by_cases h1 : #D = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h1; simp [hierarchyOf]
  · by_cases hn : #D = n
    · rw [eq_univ_of_card D (by simpa using hn), map_univ_equiv]; simp [hierarchyOf]
    · have hbij := (Fintype.bijective_iff_injective_and_card (fun a : Fin (2 ^ n) => Computation.decC n a.val)).2
        ⟨fun a b h => Fin.ext ((Computation.decC_inj a.2 b.2).1 h), by simp⟩
      obtain ⟨⟨a, ha⟩, hDa⟩ := hbij.2 D; dsimp only at hDa; subst hDa
      have haS : a ∈ S.reverse := by
        rw [List.mem_reverse]; simp [S, M, ha, ntB, popB_eq_card, hD]; omega
      have hDm : (Computation.decC n a).map e.symm.toEmbedding = Computation.decC n (mapB a p) := by
        ext j; simp [mem_map_equiv, Computation.mem_decC, testBit_mapB a p j.val (by omega), e, v]
      rw [hDm]; exact mem_insert_of_mem (mem_union_left _ (Computation.decC_mem_decF (hmap a haS)))

theorem n4_exists_sub (τ : SpeciesTree (Fin 4)) :
    ∃ g : Equiv.Perm (Fin 4),
      (τ.relabel g).clusters ⊆ balanced4 ∨ (τ.relabel g).clusters ⊆ caterpillar4 := by
  obtain ⟨g, T, hT, hg⟩ := exists_sub_of_covAll (n := 4) (targets := [[3, 12], [3, 7]]) (by decide +kernel) τ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact ⟨g, Or.inl (hg.trans (by decide +kernel))⟩
  · exact ⟨g, Or.inr (hg.trans (by decide +kernel))⟩

theorem n5_exists_sub (τ : SpeciesTree (Fin 5)) :
    ∃ g : Equiv.Perm (Fin 5),
      (τ.relabel g).clusters ⊆ balanced5 ∨ (τ.relabel g).clusters ⊆ caterpillar5 ∨
      (τ.relabel g).clusters ⊆ pseudocaterpillar5 := by
  obtain ⟨g, T, hT, hg⟩ := exists_sub_of_covAll (n := 5) (targets := [[3, 7, 24], [3, 7, 15], [3, 24, 27]]) (by decide +kernel) τ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact ⟨g, Or.inl (hg.trans (by decide +kernel))⟩
  · exact ⟨g, Or.inr (Or.inl (hg.trans (by decide +kernel)))⟩
  · exact ⟨g, Or.inr (Or.inr (hg.trans (by decide +kernel)))⟩

end ADR11
