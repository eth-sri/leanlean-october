module

public import Erdos821.S2.HistoryReconstructionTask

@[expose] public noncomputable section

namespace Erdos821.S2Hist

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ}

variable {A : Model F P J m} (H : MemoryHistory A n)

section
variable (hH : H.Valid) (S : LifespanAssignment P n) (hS : H.toResiduePath.lifespanValid S) (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧ H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g) (i : Fin (n + 1))
include hH hm

theorem reconstructed_before_eq :
    (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).before i = H.before i := by
  apply Prod.ext
  · exact (H.small_residue_translation hH i).symm
  · apply Prod.ext
    · rfl
    · funext g
      exact (hm i g).1

theorem reconstructed_after_eq :
    (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).after i = H.after i := by
  apply Prod.ext
  · exact (H.small_residue_translation hH i).symm.trans (hH.2.2.1 i).1
  · apply Prod.ext
    · exact (hH.2.2.1 i).2.1
    · funext g
      exact (hm i g).2

end

def birthAddressBeforeVisit (i : Fin (n + 1)) :
    BirthAddress P (J + F.ell) n H.birthBound → Prop
  | .inl _ => True
  | .inr (.inl (e, _, _)) => e.val < i.val
  | .inr (.inr (j, _, _)) => j.val < i.val

theorem birthAddressBeforeVisit_mono (i j) (hij : i.val ≤ j.val)
    (a)
    (ha : birthAddressBeforeVisit (H := H) i a) :
    birthAddressBeforeVisit (H := H) j a := by
  cases a with
  | inl x => trivial
  | inr a =>
    cases a with
    | inl x => exact lt_of_lt_of_le ha hij
    | inr x => exact lt_of_lt_of_le ha hij

theorem liveValue_origin_before (hH : H.Valid) (hd : H.DistinctBirths)
    (i) (p) (hp : p ∈ liveValues (H.before i)) :
    ∃ a,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p ∧
        birthAddressBeforeVisit (H := H) i a := by
  classical
  revert p
  induction i using Fin.induction with
  | zero =>
      intro p hp
      rw [H.initial_liveValues hH] at hp
      simp only [MemoryHistory.initialBirthValues, Multiset.mem_sum, Finset.mem_univ,
        true_and, Multiset.mem_sum, Finset.mem_univ, true_and,
        Multiset.mem_singleton] at hp
      obtain ⟨g, j, rfl⟩ := hp
      exact ⟨.inl (g, j), True.intro, rfl, True.intro⟩
  | succ i ih =>
      intro p hp
      rcases Multiset.mem_add.mp (Multiset.mem_of_le (by
              calc
                _ ≤ _ :=
                  H.edge_liveValues_le EdgeLiveConservationTask_proof hH i
                _ ≤ _ :=
                  add_le_add (H.ghost_liveValues_le hH i.castSucc) (le_refl _)) hp) with hpOld | hpFresh
      · rcases Multiset.mem_add.mp hpOld with hpOld | hpGhost
        · grind [birthAddressBeforeVisit_mono]
        · simp only [MemoryHistory.ghostBirthValues, Multiset.mem_sum, Finset.mem_univ,
            true_and, Multiset.mem_sum, Finset.mem_univ, true_and,
            Multiset.mem_singleton] at hpGhost
          obtain ⟨g, h, rfl⟩ := hpGhost
          let hB : Fin H.birthBound :=
            ⟨h.val, lt_of_lt_of_le h.isLt (H.ghostBatch_le H.birthBound (H.distinct_truncated hH hd) i.castSucc g)⟩
          refine ⟨.inr (.inr (i.castSucc, g, hB)), h.isLt, ?_, ?_⟩
          · simp [MemoryHistory.addressValue, hB]
          · simp [birthAddressBeforeVisit]
      · simp only [MemoryHistory.freshBirthValues, Multiset.mem_sum, Finset.mem_univ,
          true_and, Multiset.mem_sum, Finset.mem_univ,
          true_and, Multiset.mem_singleton] at hpFresh
        obtain ⟨g, h, hh, rfl⟩ := hpFresh
        refine ⟨.inr (.inl (i, g, h)), hh, rfl, ?_⟩
        simp [birthAddressBeforeVisit]

theorem memoryEntry_mem_delete_iff {g : P.Group} (z : P.Memory g)
    (B) (hz : (pendingPrimes z).Nodup)
    (i : Fin z.card) :
    memoryEntry z i ∈ deleteMemoryIndices z B ↔ i ∉ B := by
  rw [deleteMemoryIndices_eq_map]
  constructor
  · intro hi
    rcases Multiset.mem_map.mp hi with ⟨j, hj, hEntry⟩
    have hji := memoryEntry_prime_injective z hz (show (memoryEntry z j).1 = (memoryEntry z i).1 by grind)
    grind
  · intro hi
    apply Multiset.mem_map.mpr
    grind

theorem ghostChoice_selected_iff_not_target {M }
    {s t : P.MemoryState M} (c : GhostChoice s t)
    (hc : ghostChoiceValid c) (g)
    (hsrc : (pendingPrimes (s.2.2 g)).Nodup)
    (hfresh : ∀ h : Fin (c.2.1 g).val,
      c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (i) :
    i ∈ c.1 g ↔ memoryEntry (s.2.2 g) i ∉ t.2.2 g := by
  classical
  let z := memoryEntry (s.2.2 g) i
  have hdelete := memoryEntry_mem_delete_iff _ (c.1 g) hsrc i
  constructor
  · intro hi htarget
    rcases Multiset.mem_add.mp (by
        rwa [(hc g).2]) with hdel | hbatch
    · grind
    · have hprime : z.1 ∈ pendingPrimes (zeroBirthBatch (c.2.2 g)) :=
        Multiset.mem_map.mpr ⟨z, hbatch, rfl⟩
      rw [pendingPrimes_birthBatch] at hprime
      simp only [Multiset.mem_sum, Finset.mem_univ, true_and,
        Multiset.mem_singleton] at hprime
      obtain ⟨j, hj⟩ := hprime
      have hsrcMem : z.1 ∈ pendingPrimes (s.2.2 g) :=
        Multiset.mem_map.mpr ⟨z, memoryEntry_mem (s.2.2 g) i, rfl⟩
      grind
  · intro hnotTarget
    by_contra hnotSelected
    have hleft : z ∈ deleteMemoryIndices (s.2.2 g) (c.1 g) +
        zeroBirthBatch (c.2.2 g) := by grind
    rw [(hc g).2] at hleft
    exact hnotTarget hleft

theorem batch_perm_of_map_eq {α : Type*} {b₁ b₂ : ℕ}
    (p : Fin b₁ → α) (q : Fin b₂ → α) (hcount : b₁ = b₂)
    (hrange : (Finset.univ : Finset (Fin b₁)).val.map p =
      (Finset.univ : Finset (Fin b₂)).val.map q)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ sigma : Equiv.Perm (Fin b₂),
      ∀ i, q (sigma i) = p (Fin.cast hcount.symm i) := by
  classical
  cases hcount
  have hmatch (i : Fin b₁) : ∃ j : Fin b₁, q j = p i := by
    rcases Multiset.mem_map.mp (show p i ∈ (Finset.univ : Finset (Fin b₁)).val.map q by
        rw [← hrange]
        simp) with ⟨j, _, hqj⟩
    grind
  let f : Fin b₁ → Fin b₁ := fun i => Classical.choose (hmatch i)
  refine ⟨Equiv.ofBijective f (by
      constructor
      · intro i j hij
        grind
      · intro j
        rcases Multiset.mem_map.mp (show q j ∈ Finset.univ.val.map p by
            rw [hrange]
            simp) with ⟨i, _, hpi⟩
        refine ⟨i, ?_⟩
        grind), ?_⟩
  grind

theorem canonical_ghost_batch_injective (Q : ResiduePath A n)
    (S) (i) (g) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  intro h k he
  have hlist := (Q.ghostBirthPrimes S i g).nodup_toList
  have hget : (Q.ghostBirthPrimes S i g).toList.get
      ⟨h.val, by simp⟩ = (Q.ghostBirthPrimes S i g).toList.get
      ⟨k.val, by simp⟩ := by
    simpa [ResiduePath.ghostBatchLabels] using congrArg Subtype.val he
  grind

theorem ghostChoice_reorder_heq {M } {s s' t t' : P.MemoryState M}
    (hs : s = s') (ht : t = t')
    (c : GhostChoice s t) (d : GhostChoice s' t')
    (hc : ghostChoiceValid c) (hd : ghostChoiceValid d)
    (hsrc : ∀ g : P.BigGroup, (pendingPrimes (s.2.2 g)).Nodup)
    (hfc : ∀ g h, c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hfd : ∀ g h, d.2.2 g h ∉ pendingPrimes (s'.2.2 g))
    (hic : ∀ g, Function.Injective (c.2.2 g))
    (hid : ∀ g, Function.Injective (d.2.2 g)) :
    ∃ sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)),
      HEq c (reorderGhostChoice d sigma) := by
  cases hs
  cases ht
  obtain ⟨sigma, he⟩ := show ∃ sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)), c = reorderGhostChoice d sigma by
      classical
      have hdelete := show c.1 = d.1 by grind [ghostChoice_selected_iff_not_target]
      have hcount : c.2.1 = d.2.1 := by
        funext g
        apply Fin.ext
        have hcCard := ghostChoiceValid_memory_card c hc g
        have hdCard := ghostChoiceValid_memory_card d hd g
        rw [hdelete] at hcCard
        omega
      have hbatch (g : P.BigGroup) :
          zeroBirthBatch (c.2.2 g) = zeroBirthBatch (d.2.2 g) := by
        have hsum := (hc g).2.trans ((hd g).2).symm
        rw [hdelete] at hsum
        exact add_left_cancel hsum
      have hrange (g : P.BigGroup) :
          Finset.univ.val.map (c.2.2 g) =
            Finset.univ.val.map (d.2.2 g) := by
        calc
          _ = _ :=
            (sum_singletons_eq_map Finset.univ (c.2.2 g)).symm
          _ = _ :=
            (pendingPrimes_birthBatch (c.2.2 g)).symm
          _ = _ :=
            congrArg (pendingPrimes (P := P)) (hbatch g)
          _ = _ :=
            pendingPrimes_birthBatch (d.2.2 g)
          _ = _ := sum_singletons_eq_map Finset.univ (d.2.2 g)
      have hperm (g : P.BigGroup) :
          ∃ sigma : Equiv.Perm (Fin ((d.2.1 g).val)),
            ∀ i, d.2.2 g (sigma i) =
              c.2.2 g (Fin.cast (congrArg Fin.val (congrFun hcount g)).symm i) :=
        batch_perm_of_map_eq _ _
          (congrArg Fin.val (congrFun hcount g)) (hrange g) (hic g) (hid g)
      let sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)) :=
        fun g => Classical.choose (hperm g)
      have hsigma (g : P.BigGroup) :
          ∀ i, d.2.2 g (sigma g i) =
            c.2.2 g (Fin.cast (congrArg Fin.val (congrFun hcount g)).symm i) :=
        Classical.choose_spec (hperm g)
      refine ⟨sigma, ?_⟩
      rcases c with ⟨cDel, ⟨cCount, cBatch⟩⟩
      rcases d with ⟨dDel, ⟨dCount, dBatch⟩⟩
      cases hcount
      unfold reorderGhostChoice
      apply Prod.ext
      · exact hdelete
      · apply Sigma.ext
        · rfl
        · have hbatchEq : cBatch = fun g i => dBatch g (sigma g i) := by
            funext g i
            exact (hsigma g i).symm
          exact heq_of_eq hbatchEq
  grind

theorem memoryHistory_eq_of_fields {H K : MemoryHistory A n}
    (hbefore : H.before = K.before) (hafter : H.after = K.after)
    (hghost : ∀ i, HEq (H.ghost i) (K.ghost i))
    (hedge : ∀ i, HEq (H.edge i) (K.edge i)) : H = K := by
  cases H with
  | mk before after ghost edge =>
    cases K with
    | mk before' after' ghost' edge' =>
      have hbefore' : before = before' := hbefore
      have hafter' : after = after' := hafter
      subst before'
      subst after'
      have hghost' : ghost = ghost' := by grind
      subst ghost'
      have hedge' : edge = edge' := by grind
      subst edge'
      rfl

section
variable {M : ℕ}

theorem activePrimes_mem_of_index (a : P.Labels M)
    (g : P.Group) (i : Fin M) : a g i ∈ activePrimes a g := by
  simp [activePrimes]

theorem slotPrimes_mem_iff {g : P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) (p : P.Prime g) :
    p ∈ slotPrimes a B ↔ ∃ i, i ∈ B ∧ a i = p := by
  rw [slotPrimes_eq_val_map]
  simp

end

theorem history_edge_pending_primes_eq (hH : H.Valid) (i : Fin n) (g : P.BigGroup) :
    pendingPrimes ((H.before i.succ).2.2 g) =
      pendingPrimes (deleteMemoryIndices ((H.after i.castSucc).2.2 g)
        (retrievedIndices (H.edge i).2.2.2.2 g)) +
        slotPrimes ((permuteActive (H.edge i).1 (H.after i.castSucc)).2.1 g.val)
          ((H.edge i).2.2.2.2.1 g) := by
  obtain ⟨_, _, _, _, _, hgroups⟩ := (hH.2.2.2 i).1
  obtain ⟨_, _, _, _, hmem⟩ := hgroups g
  have hp := congrArg (pendingPrimes (P := P) (g := g.val)) hmem
  rwa [pendingPrimes_translate, pendingPrimes_add, pendingPrimes_stored] at hp

theorem history_edge_promotion_slots_eq (hH : H.Valid) (hd : H.DistinctBirths)
    (S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i) :
    (H.edge i).2.2.2.2.2.1 = H.toResiduePath.promotionSlots S i := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let source := permuteActive (H.edge i).1 (H.after i.castSucc)
  let target := permuteActive (H.edge i).2.1 (H.before i.succ)
  have hsourceLabels : source.2.1 = Q.source i := by
    change P.act (H.edge i).1 (H.after i.castSucc).2.1 =
      P.act (H.edge i).1 (H.before i.castSucc).2.1
    exact congrArg (P.act (H.edge i).1) ((hH.2.2.1 i.castSucc).2.1).symm
  have htargetLabels : target.2.1 = Q.target i := rfl
  obtain ⟨_, _, hcompat, _, _, hgroups⟩ := by simpa [source, target, c] using (hH.2.2.2 i).1
  have hLiveSource : (liveValues source).Nodup := by
    rw [show liveValues source = liveValues (H.after i.castSucc) from by
      simp [source, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2
  have hLiveTarget : (liveValues target).Nodup := by
    rw [show liveValues target = liveValues (H.before i.succ) from by
      simp [target, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.succ).1
  have hPrimeUpdate := history_edge_pending_primes_eq (H := H) hH i
  rw [hsourceLabels] at hPrimeUpdate
  have hPrimeUpdate' (g : P.BigGroup) :
      pendingPrimes (target.2.2 g) =
        pendingPrimes (deleteMemoryIndices (source.2.2 g) (retrievedIndices c g)) +
          slotPrimes (Q.source i g.val) (c.1 g) := by
    simpa [source, target, c, permuteActive] using hPrimeUpdate g
  apply funext
  intro g
  obtain ⟨_, hPromotionAllowed, _, hRet, _⟩ := hgroups g
  have hSourceStruct := big_live_structure source hLiveSource g
  have hTargetStruct := big_live_structure target hLiveTarget g
  have hSourceInj : Function.Injective (Q.source i g.val) := by
    intro j k hEq
    apply hSourceStruct.1
    simpa [hsourceLabels] using hEq
  have hPromActual (j : Fin (J + F.ell)) :
      j ∈ c.2.1 g ↔ Q.target i g.val j ∈ pendingPrimes ((H.after i.castSucc).2.2 g) := by
    constructor
    · intro hj
      let u : {k : Fin (J + F.ell) // k ∈ c.2.1 g} := ⟨j, hj⟩
      have hEntryMem := memoryEntry_mem (source.2.2 g) (c.2.2 g u)
      have hPrimeMem : (memoryEntry (source.2.2 g) (c.2.2 g u)).1 ∈
          pendingPrimes (source.2.2 g) :=
        Multiset.mem_map.mpr ⟨_, hEntryMem, rfl⟩
      rw [(hRet u).1, htargetLabels] at hPrimeMem
      simpa [source, permuteActive] using hPrimeMem
    · intro hp
      have hpSource : Q.target i g.val j ∈ pendingPrimes (source.2.2 g) := by
        simpa [source, permuteActive] using hp
      obtain ⟨k, hEntryPrime⟩ :=
        (pendingPrime_mem_iff (source.2.2 g) (Q.target i g.val j)).mp hpSource
      have hkRetrieved : k ∈ retrievedIndices c g := by
        by_contra hk
        have hEntryDelete : memoryEntry (source.2.2 g) k ∈
            deleteMemoryIndices (source.2.2 g) (retrievedIndices c g) :=
          (memoryEntry_mem_delete_iff _ _
            hSourceStruct.2.1 k).2 hk
        have hpTarget : Q.target i g.val j ∈ pendingPrimes (target.2.2 g) := by
          rw [hPrimeUpdate' g]
          exact Multiset.mem_add.mpr (Or.inl (by simpa [hEntryPrime] using show (memoryEntry (source.2.2 g) k).1 ∈ pendingPrimes (deleteMemoryIndices (source.2.2 g) (retrievedIndices c g)) from Multiset.mem_map.mpr ⟨_, hEntryDelete, rfl⟩))
        exact (Multiset.disjoint_left.mp (by
            rw [← htargetLabels]
            exact hTargetStruct.2.2) (activePrimes_mem_of_index _ g.val j)) hpTarget
      rcases Finset.mem_image.mp hkRetrieved with ⟨u, _, hidx⟩
      have huEq : u.val = j := (show Function.Injective (Q.target i g.val) by
          intro j k hEq
          apply hTargetStruct.1
          simpa [htargetLabels] using hEq) (by
              calc
                _ = _ := (congrFun (congrFun htargetLabels g.val) u.val).symm
                _ = _ := by
                  exact (hRet u).1.symm
                _ = _ :=
                  congrArg (fun a => (memoryEntry (source.2.2 g) a).1) hidx
                _ = _ := hEntryPrime)
      simpa [huEq] using u.property
  apply Finset.ext
  intro j
  have hPendFin : Q.target i g.val j ∈ Q.pendingAfterPrimes S i.castSucc g ↔
      Q.target i g.val j ∈ pendingPrimes ((H.after i.castSucc).2.2 g) := Iff.trans (by simp [ResiduePath.pendingAfterPrimes]) (show Q.pendingAfter g (Q.target i g.val j) (S g (Q.target i g.val j)) i.castSucc ↔ Q.target i g.val j ∈ pendingPrimes ((H.after i.castSucc).2.2 g) by
          constructor
          · intro hp
            have hpCanon : Q.target i g.val j ∈ pendingPrimes (Q.memoryAfter S i.castSucc g) := by
              rw [Q.pendingPrimes_memoryAfter]
              exact Finset.mem_val.mpr (by simpa [ResiduePath.pendingAfterPrimes] using hp)
            grind
          · intro hp
            have hpCanon : Q.target i g.val j ∈ pendingPrimes (Q.memoryAfter S i.castSucc g) := by
              grind
            rw [Q.pendingPrimes_memoryAfter] at hpCanon
            simpa [ResiduePath.pendingAfterPrimes] using Finset.mem_val.mp hpCanon)
  rw [ResiduePath.promotionSlots, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hj
    refine ⟨hPromotionAllowed j hj, ?_⟩
    exact hPendFin.mpr (hPromActual j |>.mp hj)
  · rintro ⟨_, hpending⟩
    exact hPromActual j |>.mpr (hPendFin.mp hpending)

theorem memoryEntry_cast_eq {g : P.Group} {z w : P.Memory g} (h : z = w)
    (i : Fin z.card) :
    memoryEntry w (Fin.cast (congrArg Multiset.card h) i) = memoryEntry z i := by
  cases h
  rfl

def finsetSubtypeCast {α } {s t : Finset α} (h : s = t)
    (x : {x // x ∈ s}) : {x // x ∈ t} := ⟨x.val, h ▸ x.property⟩

theorem transferChoice_heq_of_components {M }
    {s s' : P.MemoryState M} (c : TransferChoice s) (d : TransferChoice s')
    (hMem : s.2.2 = s'.2.2) (hStore : c.1 = d.1) (hProm : c.2.1 = d.2.1)
    (hIndex : ∀ g (j : {j : Fin M // j ∈ c.2.1 g}),
      c.2.2 g j = Fin.cast (congrArg Multiset.card (congrFun hMem g)).symm
        (d.2.2 g (finsetSubtypeCast (congrFun hProm g) j))) : HEq c d := by
  rcases s with ⟨sSmall, sLabels, sMem⟩
  rcases s' with ⟨sSmall', sLabels', sMem'⟩
  rcases c with ⟨cStore, ⟨cPromotion, cIndex⟩⟩
  rcases d with ⟨dStore, ⟨dPromotion, dIndex⟩⟩
  cases hStore
  cases hProm
  cases hMem
  have hindex : cIndex = dIndex := by
    funext g j
    simpa [finsetSubtypeCast] using hIndex g j
  grind

universe u v

theorem prod_heq_of_components {α α' : Type u} {β β' : Type v}
    (a : α) (b : β) (a' : α') (b' : β')
    (ha : HEq a a') (hb : HEq b b') : HEq (a, b) (a', b') := by
  cases ha
  cases hb
  rfl

theorem HistoryReconstructionTask_proof : HistoryReconstructionTask := by
  classical
  intro hClass hAnchor F P J m n A H hn hH hd hk
  let Q := H.toResiduePath
  obtain ⟨S, hS, hm⟩ := hClass hAnchor F P J m n A H hH hd
  let K := Q.reconstructedHistory S hS (H.before 0).1
  obtain ⟨sigma, hGhost⟩ :=
    show ∃ sigma : (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).BatchOrders, ∀ i, HEq (H.ghost i) (reorderGhostChoice ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).ghost i) (sigma i)) by
        classical
        let Q := H.toResiduePath
        let K := Q.reconstructedHistory S hS (H.before 0).1
        have hghost (i : Fin (n + 1)) :
            ∃ sigma : (g : P.BigGroup) →
                Equiv.Perm (Fin ((K.ghost i).2.1 g).val),
              HEq (H.ghost i) (reorderGhostChoice (K.ghost i) sigma) := by
          have hbefore := reconstructed_before_eq (H := H) hH S hS hm i
          obtain ⟨sigma, hEq⟩ := ghostChoice_reorder_heq hbefore.symm (reconstructed_after_eq (H := H) hH S hS hm i).symm
            _ _
            ((hH.2.2.1 i).2.2) (Q.reconstructedGhostChoice_valid S hS (H.before 0).1 i)
            (show ∀ g : P.BigGroup, (pendingPrimes ((H.before i).2.2 g)).Nodup from fun g => (big_live_structure (H.before i) (H.liveValues_nodup_of_distinct hH hd i).1 g).2.1) (fun g h => by
                classical
                intro hmem
                obtain ⟨a, haPerf, haVal, haBefore⟩ :=
                  liveValue_origin_before (H := H) hH hd i _ (by
                      simp only [liveValues, Multiset.mem_sum, Finset.mem_univ, true_and,
                        Multiset.mem_map]
                      refine ⟨g, (H.ghost i).2.snd g h, ?_, rfl⟩
                      simp only [groupLivePrimes, Multiset.mem_add]
                      exact Or.inr hmem)
                have htr := H.distinct_truncated hH hd
                let hB : Fin H.birthBound :=
                  ⟨h.val, lt_of_lt_of_le h.isLt (H.ghostBatch_le H.birthBound htr i g)⟩
                let a' : BirthAddress P (J + F.ell) n H.birthBound := .inr (.inr (i, g, hB))
                have heq := ((H.distinctBirths_iff_addresses H.birthBound htr).mp hd)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haPerf⟩)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show H.addressPerformed H.birthBound a' from h.isLt⟩)
                  (haVal.trans (show H.addressValue H.birthBound a' = ((H.ghost i).2.2 g h).val by simp [a', MemoryHistory.addressValue, hB]).symm)
                have hbad : ¬ birthAddressBeforeVisit (H := H) i a' := by
                  simp [a', birthAddressBeforeVisit]
                grind) (show ∀ g h, (K.ghost i).2.2 g h ∉ pendingPrimes ((K.before i).2.2 g) by
                intro g h
                have hpBirth : Q.ghostBatchLabels S i g h ∈ Q.ghostBirthPrimes S i g := by
                  have hget : Q.ghostBatchLabels S i g h ∈
                      List.ofFn (Q.ghostBatchLabels S i g) :=
                    by grind
                  rw [Q.ghostBatchLabels_enumeration] at hget
                  exact Finset.mem_toList.mp hget
                change Q.ghostBatchLabels S i g h ∉ pendingPrimes (Q.memoryBefore S i g)
                classical
                intro hmem
                rw [Q.pendingPrimes_memoryBefore] at hmem
                have hbefore : Q.pendingBefore g (Q.ghostBatchLabels S i g h) (S g (Q.ghostBatchLabels S i g h)) i := by
                  simpa [ResiduePath.pendingBeforePrimes] using Finset.mem_val.mp hmem
                have hborn := (Finset.mem_filter.mp hpBirth).2
                cases hs : S g (Q.ghostBatchLabels S i g h) with
                | none =>
                    simp [ResiduePath.ghostBirthAt, hs] at hborn
                | some pair =>
                    rcases pair with ⟨b, e⟩
                    rw [hs] at hbefore hborn
                    simp only [ResiduePath.pendingBefore, ResiduePath.ghostBirthAt] at hbefore hborn
                    omega)
            (by
                intro g
                classical
                intro h k he
                have htr := H.distinct_truncated hH hd
                let embed (j : Fin ((H.ghost i).2.1 g).val) : Fin H.birthBound :=
                  ⟨j.val, lt_of_lt_of_le j.isLt (H.ghostBatch_le H.birthBound htr i g)⟩
                let addr (j : Fin ((H.ghost i).2.1 g).val) :
                    BirthAddress P (J + F.ell) n H.birthBound := .inr (.inr (i, g, embed j))
                have hperf (j : Fin ((H.ghost i).2.1 g).val) :
                    H.addressPerformed H.birthBound (addr j) := by
                  change (embed j).val < ((H.ghost i).2.1 g).val
                  grind
                have hval (j : Fin ((H.ghost i).2.1 g).val) :
                    H.addressValue H.birthBound (addr j) = ((H.ghost i).2.2 g j).val := by
                  simp [addr, embed, MemoryHistory.addressValue]
                have hinj := (H.distinctBirths_iff_addresses H.birthBound htr).mp hd
                have haddr := hinj
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf h⟩)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf k⟩)
                  ((hval h).trans ((congrArg Subtype.val he).trans (hval k).symm))
                grind)
            (canonical_ghost_batch_injective Q S i)
          exact ⟨sigma, hEq⟩
        let sigma : K.BatchOrders := fun i => Classical.choose (hghost i)
        refine ⟨sigma, ?_⟩
        intro i
        exact Classical.choose_spec (hghost i)
  let K' := K.reorderBatches sigma
  refine ⟨S, hS, by
      intro i
      have hs := H.smallPhysical_before hn hH i
      rw [H.small_residue_translation hH i] at hs
      simpa [MemoryHistory.toResiduePath] using hs, ⟨sigma, ?_⟩⟩
  exact memoryHistory_eq_of_fields (by simpa [K', MemoryHistory.reorderBatches] using (show K.before = H.before by grind [reconstructed_before_eq]).symm) (by simpa [K', MemoryHistory.reorderBatches] using (show K.after = H.after by grind [reconstructed_after_eq]).symm) (by
      intro i
      simpa [K', MemoryHistory.reorderBatches] using hGhost i) (by
      intro i
      simpa [K', MemoryHistory.reorderBatches] using
        show HEq (H.edge i) ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).edge i) from prod_heq_of_components _ _ _ _ (heq_of_eq rfl)
                  (prod_heq_of_components _ _ _ _ (heq_of_eq rfl)
                    (prod_heq_of_components _ _ _ _ (heq_of_eq rfl)
                      (prod_heq_of_components _ _ _ _ (heq_of_eq rfl) (by
                          classical
                          let Q := H.toResiduePath
                          let c := (H.edge i).2.2.2.2
                          let d := Q.reconstructedTransferChoice S (H.before 0).1 i
                          have hPromAll := history_edge_promotion_slots_eq (H := H) hH hd S hm
                          have hProm := hPromAll i
                          have hSourceMem : (H.after i.castSucc).2.2 = Q.memoryAfter S i.castSucc := by
                            grind
                          have hIndex (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ c.2.1 g}) :
                              c.2.2 g j =
                                Fin.cast (congrArg Multiset.card (congrFun hSourceMem g)).symm
                                  (d.2.2 g (finsetSubtypeCast (congrFun hProm g) j)) := by
                            simpa [Q, c, d, ResiduePath.reconstructedTransferChoice, finsetSubtypeCast] using by
                                classical
                                let Q := H.toResiduePath
                                let c := (H.edge i).2.2.2.2
                                let source := permuteActive (H.edge i).1 (H.after i.castSucc)
                                let target := permuteActive (H.edge i).2.1 (H.before i.succ)
                                have htargetLabels : target.2.1 = Q.target i := rfl
                                obtain ⟨_, _, _, _, _, hgroups⟩ := by simpa [source, target, c] using (hH.2.2.2 i).1
                                obtain ⟨_, _, _, hRet, _⟩ := hgroups g
                                let jCan : {k : Fin (J + F.ell) // k ∈ Q.promotionSlots S i g} :=
                                  ⟨j.val, by
                                      rw [← congrFun (hPromAll i) g]
                                      exact j.property⟩
                                exact memoryEntry_prime_injective ((H.after i.castSucc).2.2 g)
                                  (big_live_structure source (by
                                          rw [show liveValues source = liveValues (H.after i.castSucc) from by
                                            simp [source, liveValues_permActive]]
                                          exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2) g).2.1 (show (memoryEntry ((H.after i.castSucc).2.2 g) (c.2.2 g j)).1 = (memoryEntry ((H.after i.castSucc).2.2 g) (Fin.cast (congrArg Multiset.card (hm i.castSucc g).2) (Q.promotionIndex S i g jCan))).1 by
                                      calc
                                        _ = Q.target i g.val j.val := by
                                          simpa [source, target, c, htargetLabels, permuteActive, Q,
                                            MemoryHistory.toResiduePath, ResiduePath.target] using (hRet j).1
                                        _ = (memoryEntry (Q.memoryAfter S i.castSucc g)
                                            (Q.promotionIndex S i g jCan)).1 :=
                                          (Q.promotionIndex_spec S i g jCan).symm
                                        _ = _ := by
                                          rw [memoryEntry_cast_eq (hm i.castSucc g).2 _])
                          exact transferChoice_heq_of_components c d hSourceMem (show (H.edge i).2.2.2.2.1 = H.toResiduePath.storeSlots S i by
                              classical
                              let Q := H.toResiduePath
                              let c := (H.edge i).2.2.2.2
                              let source := permuteActive (H.edge i).1 (H.after i.castSucc)
                              let target := permuteActive (H.edge i).2.1 (H.before i.succ)
                              have hsourceLabels : source.2.1 = Q.source i := by
                                change P.act (H.edge i).1 (H.after i.castSucc).2.1 =
                                  P.act (H.edge i).1 (H.before i.castSucc).2.1
                                exact congrArg (P.act (H.edge i).1) ((hH.2.2.1 i.castSucc).2.1).symm
                              obtain ⟨_, _, _, _, _, hgroups⟩ := by simpa [source, target, c] using (hH.2.2.2 i).1
                              have hPrimeUpdate := history_edge_pending_primes_eq (H := H) hH i
                              rw [hsourceLabels] at hPrimeUpdate
                              apply funext
                              intro g
                              obtain ⟨hStoreAllowed, _, _, _, _⟩ := hgroups g
                              have hSourceStruct := big_live_structure source (by
                                  rw [show liveValues source = liveValues (H.after i.castSucc) from by
                                    simp [source, liveValues_permActive]]
                                  exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2) g
                              apply Finset.ext
                              intro j
                              have hStoreActual : j ∈ c.1 g ↔
                                  Q.source i g.val j ∈ pendingPrimes ((H.before i.succ).2.2 g) := by
                                constructor
                                · intro hj
                                  rw [hPrimeUpdate g]
                                  exact Multiset.mem_add.mpr (Or.inr
                                    ((slotPrimes_mem_iff _ _ _).2 ⟨j, hj, rfl⟩))
                                · intro hp
                                  rw [hPrimeUpdate g] at hp
                                  rcases Multiset.mem_add.mp hp with hpDel | hpStore
                                  · exact False.elim ((Multiset.disjoint_left.mp (by
                                              rw [← hsourceLabels]
                                              exact hSourceStruct.2.2) (activePrimes_mem_of_index _ g.val j)) (Multiset.mem_of_le (by
                                                  calc
                                                    _ ≤ _ := Multiset.le_add_right _ _
                                                    _ = _ := (pendingPrimes_delete_add ((H.after i.castSucc).2.2 g) (Erdos821.S2Core.retrievedIndices (H.edge i).2.2.2.2 g)).symm) hpDel))
                                  · obtain ⟨k, hk, hEq⟩ :=
                                      (slotPrimes_mem_iff _ _ _).mp hpStore
                                    have hkj : k = j := (show Function.Injective (Q.source i g.val) by
                                        intro k l he
                                        apply hSourceStruct.1
                                        simpa [hsourceLabels] using he) hEq
                                    subst k
                                    exact hk
                              have hPend := show Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i.succ ↔ Q.source i g.val j ∈ pendingPrimes ((H.before i.succ).2.2 g) by
                                  constructor
                                  · intro hp
                                    have hpCanon : Q.source i g.val j ∈ pendingPrimes (Q.memoryBefore S i.succ g) := by
                                      rw [Q.pendingPrimes_memoryBefore]
                                      exact Finset.mem_val.mpr (by simpa [ResiduePath.pendingBeforePrimes] using hp)
                                    grind
                                  · intro hp
                                    have hpCanon : Q.source i g.val j ∈ pendingPrimes (Q.memoryBefore S i.succ g) := by
                                      grind
                                    rw [Q.pendingPrimes_memoryBefore] at hpCanon
                                    simpa [ResiduePath.pendingBeforePrimes] using Finset.mem_val.mp hpCanon
                              rw [ResiduePath.storeSlots, Finset.mem_filter]
                              simp only [Finset.mem_univ, true_and]
                              constructor
                              · intro hj
                                refine ⟨(hStoreAllowed j hj).1, ?_⟩
                                exact hPend.mpr (hStoreActual.mp hj)
                              · rintro ⟨hshared, hpending⟩
                                exact hStoreActual.mpr (hPend.mp hpending)) hProm hIndex)))))
