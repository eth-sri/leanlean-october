module

public import ADR11.External.Quartets.Steel

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private theorem card_quartet {a a' b b' : X} (haa : a ≠ a') (hab : a ≠ b) (hab' : a ≠ b')
    (ha'b : a' ≠ b) (ha'b' : a' ≠ b') (hbb : b ≠ b') : #({a, a', b, b'} : Finset X) = 4 := by
  rw [card_insert_of_notMem (by simp [haa, hab, hab']), card_insert_of_notMem (by simp [ha'b, ha'b']), card_pair hbb]

private theorem quart_unroot_subset (σ σ' : SpeciesTree X)
    (h : ∀ Q : Finset X, ∀ hQ : Q.Nonempty, #Q = 4 →
      unroot (σ.restrict Q hQ).clusters = unroot (σ'.restrict Q hQ).clusters) :
    unroot σ.clusters ⊆ unroot σ'.clusters := by
  intro A hA
  have hAne := (σ.isHierarchy.nonempty_of_mem_unroot hA).1
  have hAcne := (σ.isHierarchy.nonempty_of_mem_unroot (compl_mem_unroot.2 hA)).1
  by_cases h1 : #A ≤ 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 hAne))
    exact mem_unroot.2 (.inl ⟨σ'.singleton_mem x, fun hu => not_nonempty_empty (by rwa [hu, compl_univ] at hAcne)⟩)
  by_cases h2 : #Aᶜ ≤ 1
  · obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm h2 (card_pos.2 hAcne))
    exact mem_unroot.2 (.inr ⟨hx ▸ σ'.singleton_mem x, fun hu => hAne.ne_empty (by rw [← compl_compl A, hu, compl_univ])⟩)
  rw [mem_unroot_iff_quartets σ' (by omega) (by omega)]
  intro a ha a' ha' b hb b' hb' haa hbb; rw [mem_compl] at hb hb'
  set Q : Finset X := {a, a', b, b'}
  have hQ : Q.Nonempty := insert_nonempty _ _
  have hQ4 : #Q = 4 := card_quartet haa (fun e => hb (e ▸ ha)) (fun e => hb' (e ▸ ha))
    (fun e => hb (e ▸ ha')) (fun e => hb' (e ▸ ha')) hbb
  have h1 : A.subtype (· ∈ Q) ∈ restrictSplits Q (unroot σ'.clusters) := by
    rw [← σ'.restrict_unroot Q hQ, ← h Q hQ hQ4, σ.restrict_unroot]
    exact mem_image.2 ⟨A, mem_filter.2 ⟨hA, ⟨a, mem_inter.2 ⟨ha, by simp [Q]⟩⟩, ⟨b, mem_inter.2 ⟨mem_compl.2 hb, by simp [Q]⟩⟩⟩, rfl⟩
  obtain ⟨C, hC, hCA⟩ := mem_image.1 h1
  exact ⟨C, (mem_filter.1 hC).1, (mem_iff_of_subtype_eq hCA (by simp [Q])).2 ha,
    (mem_iff_of_subtype_eq hCA (by simp [Q])).2 ha',
    mt (mem_iff_of_subtype_eq hCA (by simp [Q])).1 hb,
    mt (mem_iff_of_subtype_eq hCA (by simp [Q])).1 hb'⟩

theorem SpeciesTree.sameUnrootedMetricTree_of_restrict (σ σ' : SpeciesTree X)
    (h : ∀ Q : Finset X, ∀ hQ : Q.Nonempty, #Q = 4 →
      (σ.restrict Q hQ).SameUnrootedMetricTree (σ'.restrict Q hQ)) :
    σ.SameUnrootedMetricTree σ' := by
  have hU : unroot σ.clusters = unroot σ'.clusters :=
    Subset.antisymm (quart_unroot_subset σ σ' fun Q hQ h4 => (h Q hQ h4).1)
      (quart_unroot_subset σ' σ fun Q hQ h4 => (h Q hQ h4).1.symm)
  refine ⟨hU, fun A hA hA₁ hA₂ => ?_⟩
  obtain ⟨a, ha, a', ha', b, hb, b', hb', haa, hbb, huniq⟩ := exists_distinguishing_quartet σ hA hA₁ hA₂
  rw [mem_compl] at hb hb'
  set Q : Finset X := {a, a', b, b'}
  have hQ : Q.Nonempty := insert_nonempty _ _
  have hQ4 : #Q = 4 := card_quartet haa (fun e => hb (e ▸ ha)) (fun e => hb' (e ▸ ha))
    (fun e => hb (e ▸ ha')) (fun e => hb' (e ▸ ha')) hbb
  set C₀ := A.subtype (· ∈ Q)
  have hC₀ : C₀ ∈ unroot (σ.restrict Q hQ).clusters := by
    rw [σ.restrict_unroot]
    exact mem_image.2 ⟨A, mem_filter.2 ⟨hA, ⟨a, mem_inter.2 ⟨ha, by simp [Q]⟩⟩, ⟨b, mem_inter.2 ⟨mem_compl.2 hb, by simp [Q]⟩⟩⟩, rfl⟩
  have hC₀₁ : 2 ≤ #C₀ := one_lt_card.2 ⟨⟨a, by simp [Q]⟩, mem_subtype.2 ha, ⟨a', by simp [Q]⟩, mem_subtype.2 ha', fun h => haa (congrArg Subtype.val h)⟩
  have hC₀₂ : 2 ≤ #C₀ᶜ := one_lt_card.2 ⟨⟨b, by simp [Q]⟩, by simp [C₀, hb], ⟨b', by simp [Q]⟩, by simp [C₀, hb'], fun h => hbb (congrArg Subtype.val h)⟩
  have hC₀ne : C₀.Nonempty := card_pos.1 (by omega); have hC₀cne : C₀ᶜ.Nonempty := card_pos.1 (by omega)
  have hC₀u : C₀ ≠ univ := fun e => not_nonempty_empty (by rwa [e, compl_univ] at hC₀cne)
  have hC₀cu : C₀ᶜ ≠ univ := (compl_ne_univ_iff_nonempty C₀).2 hC₀ne
  have hlen (τ : SpeciesTree X)
      (huniqτ : ∀ C ∈ unroot τ.clusters, a ∈ C → a' ∈ C → b ∉ C → b' ∉ C → C = A) :
      (τ.restrict Q hQ).unrootedLength C₀ = τ.unrootedLength A := by
    have hsub B (hB : B ∈ unroot τ.clusters) (hBA : B.subtype (· ∈ Q) = C₀) : B = A :=
      huniqτ B hB ((mem_iff_of_subtype_eq hBA (by simp [Q])).2 ha) ((mem_iff_of_subtype_eq hBA (by simp [Q])).2 ha')
        (mt (mem_iff_of_subtype_eq hBA (by simp [Q])).1 hb) (mt (mem_iff_of_subtype_eq hBA (by simp [Q])).1 hb')
    unfold unrootedLength; rw [restrict_clusters, restrict_length]
    symm; rw [show τ.clusters.filter (fun B => B ≠ univ ∧ (B = A ∨ B = Aᶜ)) =
        τ.clusters.filter (fun B => B ≠ univ ∧ (B.subtype (· ∈ Q) = C₀ ∨ B.subtype (· ∈ Q) = C₀ᶜ)) by
      refine filter_congr fun B hB => and_congr_right fun hBu => ⟨fun h => h.elim (· ▸ .inl rfl) (· ▸ .inr (subtype_compl A)),
        fun h => h.elim (fun h1 => .inl (hsub B (mem_unroot.2 (.inl ⟨hB, hBu⟩)) h1))
          fun h1 => .inr (compl_inj_iff.1 (by rw [compl_compl]; exact hsub Bᶜ (compl_mem_unroot.2 (mem_unroot.2 (.inl ⟨hB, hBu⟩))) (by rw [subtype_compl, h1, compl_compl])))⟩,
      ← sum_fiberwise_of_maps_to (g := fun B : Finset X => B.subtype (· ∈ Q))
        (t := (restrictClusters Q τ.clusters).filter fun D => D ≠ univ ∧ (D = C₀ ∨ D = C₀ᶜ))]
    · refine sum_congr rfl fun D hD => ?_
      unfold restrictLength; rw [filter_filter]
      exact sum_congr (filter_congr fun B _ => ⟨fun ⟨⟨h2, _⟩, h3⟩ => ⟨h2, h3⟩,
        fun ⟨h2, h3⟩ => ⟨⟨h2, h3.symm ▸ (mem_filter.1 hD).2.2⟩, h3⟩⟩) fun _ _ => rfl
    · intro B hB; obtain ⟨hB1, -, hB3⟩ := mem_filter.1 hB
      exact mem_filter.2 ⟨mem_restrictClusters.2 ⟨B, hB1, subtype_nonempty_iff.1 (hB3.elim (· ▸ hC₀ne) (· ▸ hC₀cne)), rfl⟩,
        hB3.elim (· ▸ hC₀u) (· ▸ hC₀cu), hB3⟩
  rw [← hlen σ huniq, ← hlen σ' (hU ▸ huniq)]
  exact (h Q hQ hQ4).2 _ hC₀ hC₀₁ hC₀₂

end ADR11
