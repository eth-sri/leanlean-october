module

public import Erdos821.S2.SpanEdgeMemoryTask
public import Erdos821.S2.PhysicalCompatibility
public import Erdos821.S2.HistoryProjection

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Stored memory as a finset map. -/
theorem storedMemory_eq_map {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) :
    storedMemory (P := P) a B =
      B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
  unfold storedMemory
  rw [← Multiset.map_coe, Finset.coe_toList]

section
variable (delta : ℤ) {g : P.Group}

/-- Translation distributes over addition. -/
theorem translateMemory_add (a b : P.Memory g) :
    translateMemory delta (a + b) = translateMemory delta a + translateMemory delta b := by
  unfold translateMemory
  simp

/-- Translation of a finset map. -/
theorem translateMemory_map {α : Type*}
    (s : Finset α) (f : α → P.Particle g) :
    translateMemory delta (s.val.map f) = s.val.map (fun x => translateParticle delta (f x)) := by
  simp only [translateMemory, Multiset.map_map, Function.comp_def]

end

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)

/-- Source labels cover exactly the active visit at `castSucc`. -/
theorem source_active_iff :
    (∃ j, Q.source i g.val j = p) ↔
      i.castSucc ∈ Q.activeVisits g p := by
  simp only [activeVisits, ResiduePath.source, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(Q.sourcePerm i g.val) j, hj⟩
  · rintro ⟨j₀, hj₀⟩
    refine ⟨(Q.sourcePerm i g.val).symm j₀, ?_⟩
    have he : (Q.sourcePerm i g.val) ((Q.sourcePerm i g.val).symm j₀) = j₀ :=
      Equiv.apply_symm_apply _ _
    simp only [PrimeGroups.act] at hj₀ ⊢
    grind

/-- Target labels cover exactly the active visit at `succ`. -/
theorem target_active_iff :
    (∃ j, Q.target i g.val j = p) ↔
      i.succ ∈ Q.activeVisits g p := by
  simp only [activeVisits, ResiduePath.target, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(Q.targetPerm i g.val) j, hj⟩
  · rintro ⟨j₀, hj₀⟩
    refine ⟨(Q.targetPerm i g.val).symm j₀, ?_⟩
    have he : (Q.targetPerm i g.val) ((Q.targetPerm i g.val).symm j₀) = j₀ :=
      Equiv.apply_symm_apply _ _
    simp only [PrimeGroups.act] at hj₀ ⊢
    grind

end

variable (S : LifespanAssignment P n)

/-- When neither endpoint is active, pending before/after coincide. -/
theorem pending_edge_iff_inactive (i : Fin n)
    (g) (p)
    (h0 : i.castSucc ∉ Q.activeVisits g p) (h1 : i.succ ∉ Q.activeVisits g p) :
    Q.pendingAfter g p (S g p) i.castSucc ↔
      Q.pendingBefore g p (S g p) i.succ := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [pendingAfter, pendingBefore]
  · simp only [pendingAfter, pendingBefore, h0, h1, not_false_eq_true,
      and_true]
    grind

variable (i : Fin (n + 1)) (g : P.BigGroup) (p : P.Prime g.val)

/-- Pending-after implies inactive at that visit. -/
theorem pendingAfter_not_active
    (h : Q.pendingAfter g p (S g p) i) : i ∉ Q.activeVisits g p := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    simp only [pendingAfter] at h
  · rw [he] at h
    exact h.2.2

/-- Pending-before implies inactive at that visit. -/
theorem pendingBefore_not_active
    (h : Q.pendingBefore g p (S g p) i) : i ∉ Q.activeVisits g p := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    simp only [pendingBefore] at h
  · rw [he] at h
    exact h.2.2

end ResiduePath

theorem SpanEdgeMemoryTask_proof : SpanEdgeMemoryTask := by
  intro F P J m n A Q S hValid hLife hk i g
  -- abbreviations
  set i0 : Fin (n + 1) := i.castSucc with hi0
  set i1 : Fin (n + 1) := i.succ with hi1
  set off0 : ℤ := Q.offset i0 with hoff0
  set off1 : ℤ := Q.offset i1 with hoff1
  set delta : ℤ := Q.step i with hdelta
  have hOff := residuePath_offset_succ Q i
  have hCompat := (hValid.2 i).1
  set memAfter : P.Memory g.val := Q.memoryAfter S i0 g with hmemAfter
  set memBeforeNext : P.Memory g.val := Q.memoryBefore S i1 g with hmemBefore
  set store : Finset (Fin (J + F.ell)) := Q.storeSlots S i g with hstore
  set prom : Finset (Fin (J + F.ell)) := Q.promotionSlots S i g with hprom
  set Pafter : Finset (P.Prime g.val) := Q.pendingAfterPrimes S i0 g with hPafter
  set Pbefore : Finset (P.Prime g.val) := Q.pendingBeforePrimes S i1 g with hPbefore
  -- Nodup of pending primes
  have hAfterNodup : (pendingPrimes memAfter).Nodup := by
    rw [hmemAfter, Q.pendingPrimes_memoryAfter]
    exact Finset.nodup _
  set srcEmb : Fin (J + F.ell) ↪ P.Prime g.val := ⟨Q.source i g.val, Q.source_injective hValid i g.val⟩ with hsrcEmb
  set tgtEmb : Fin (J + F.ell) ↪ P.Prime g.val := ⟨Q.target i g.val, Q.target_injective hValid i g.val⟩ with htgtEmb
  set StoreVals : Finset (P.Prime g.val) := store.map srcEmb with hStoreVals
  set PromVals : Finset (P.Prime g.val) := prom.map tgtEmb with hPromVals
  -- particle maps
  set f0 : P.Prime g.val → P.Particle g.val :=
    fun p => ⟨p, (off0 - Q.spanAnchor (S g p) : ℤ)⟩ with hf0
  set f1 : P.Prime g.val → P.Particle g.val :=
    fun p => ⟨p, (off1 - Q.spanAnchor (S g p) : ℤ)⟩ with hf1
  set TR : TransferChoice (Q.stateAfter S (fun _ _ => 0) i0) :=
    Q.reconstructedTransferChoice S (fun _ _ => 0) i with hTR
  have hRdef : retrievedIndices TR g = Finset.univ.image (Q.promotionIndex S i g) := rfl
  -- promotion prime membership
  have hPromMem := Q.promotion_prime_mem S i g
  -- Step 1: PromVals ⊆ Pafter, StoreVals ⊆ Pbefore
  have hPromSub : PromVals ⊆ Pafter := by
    intro p hp
    obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hp
    have hTgtMem : Q.target i g.val j ∈ Pafter :=
      (Finset.mem_filter.mp hjProm).2.2
    -- heq : tgtEmb j = p, i.e. target j = p
    have heq' : Q.target i g.val j = p := heq
    grind
  have hStoreSub : StoreVals ⊆ Pbefore := by
    intro p hp
    obtain ⟨j, hjStore, heq⟩ := Finset.mem_map.mp hp
    have hPend : Q.pendingBefore g (Q.source i g.val j) (S g _) i1 :=
      (Finset.mem_filter.mp hjStore).2.2
    have hMem : Q.source i g.val j ∈ Pbefore := by
      apply Finset.mem_filter.mpr
      grind
    have heq' : Q.source i g.val j = p := heq
    grind
  -- Step 2: promotion/store values are exactly single-active pending primes
  -- If `p ∈ Pafter` and active next, then its target slot is unshared, hence in `prom`.
  have hPromOfActive : ∀ p : P.Prime g.val,
      p ∈ Pafter → i1 ∈ Q.activeVisits g p → p ∈ PromVals := by
    intro p hPafterMem hActive
    obtain ⟨j, hjt⟩ := (Q.target_active_iff i g p).mpr hActive
    have hTgtMem : Q.target i g.val j ∈ Pafter := hjt ▸ hPafterMem
    -- unshared: shared would force source active, contradicting `p ∈ Pafter`
    have hNotShared : ¬ (A.pattern (Q.pattern i)).shared g.val j := by
      intro hSh
      have hEq := hCompat g.val j hSh
      rw [hjt] at hEq
      exact (Q.pendingAfter_not_active S i0 g p (Finset.mem_filter.mp hPafterMem).2) (by
          rw [← hEq]
          exact Q.source_activeVisit i g j)
    apply Finset.mem_map.mpr
    exact ⟨j, by
        apply Finset.mem_filter.mpr
        grind, hjt⟩
  -- If `p ∈ Pbefore` and active before, then its source slot is unshared, hence in `store`.
  have hStoreOfActive : ∀ p : P.Prime g.val,
      p ∈ Pbefore → i0 ∈ Q.activeVisits g p → p ∈ StoreVals := by
    intro p hPbeforeMem hActive
    obtain ⟨j, hjs⟩ := (Q.source_active_iff i g p).mpr hActive
    have hPend : Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i1 := by
      rw [hjs]
      exact (Finset.mem_filter.mp hPbeforeMem).2
    have hNotShared : ¬ (A.pattern (Q.pattern i)).shared g.val j := by
      intro hSh
      have hEq := hCompat g.val j hSh
      rw [hjs] at hEq
      exact (Q.pendingBefore_not_active S i1 g p (Finset.mem_filter.mp hPbeforeMem).2) (by
          rw [hEq]
          exact Q.target_activeVisit i g j)
    apply Finset.mem_map.mpr
    exact ⟨j, by
        apply Finset.mem_filter.mpr
        grind, hjs⟩
  -- Step 3: characterizations via active visits
  have hPromIff : ∀ p : P.Prime g.val,
      p ∈ PromVals ↔ p ∈ Pafter ∧ i1 ∈ Q.activeVisits g p := by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hp
      have hTgtEq := heq
      have hP : p ∈ Pafter := hTgtEq ▸ by grind
      have hAct : i1 ∈ Q.activeVisits g p := hTgtEq ▸ Q.target_activeVisit i g j
      grind
    grind
  have hStoreIff : ∀ p : P.Prime g.val,
      p ∈ StoreVals ↔ p ∈ Pbefore ∧ i0 ∈ Q.activeVisits g p := by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hjStore, heq⟩ := Finset.mem_map.mp hp
      have hP : p ∈ Pbefore := by
        grind
      have hAct : i0 ∈ Q.activeVisits g p := heq ▸ Q.source_activeVisit i g j
      grind
    grind
  -- Step 4: pending-before splits into survivors plus stores
  have hRetFilter : retrievedIndices TR g =
      Finset.univ.filter (fun k =>
        (memoryEntry memAfter k).1 ∈ PromVals) := by
    ext k
    constructor
    · intro hkMem
      obtain ⟨a, _, haEq⟩ := Finset.mem_image.mp (hRdef ▸ hkMem)
      -- a : {j // j ∈ prom}, promotionIndex a = k
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (show (memoryEntry memAfter k).1 = Q.target i g.val a.val by
          rw [← haEq]
          exact Q.promotionIndex_spec S i g a) ▸ by
          exact Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩
    · intro hkMem
      obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp ((Finset.mem_filter.mp hkMem).2)
      -- heq : target j = prime k
      apply hRdef ▸ Finset.mem_image.mpr
      exact ⟨⟨j, hjProm⟩, Finset.mem_univ _, primeIndex_unique memAfter hAfterNodup _ (Q.promotion_prime_mem S i g ⟨j, hjProm⟩) k heq.symm⟩
  -- Step 6: deletion keeps exactly the surviving pending primes (via index-prime bijection)
  -- Every old index particle equals `f0` of its prime.
  set primeEmb : Fin memAfter.card ↪ P.Prime g.val :=
    ⟨fun k => (memoryEntry memAfter k).1, memoryEntry_prime_injective memAfter hAfterNodup⟩ with hprimeEmb
  have hUnivMap : Finset.univ.map primeEmb = Pafter := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, heq⟩
      -- prime k = p, need p ∈ Pafter (since prime k ∈ Pafter via pendingPrimes)
      exact heq ▸ by
          have hpend : (memoryEntry memAfter k).1 ∈ pendingPrimes memAfter := Multiset.mem_map.mpr ⟨memoryEntry memAfter k, memoryEntry_mem memAfter k, rfl⟩
          rwa [Q.pendingPrimes_memoryAfter] at hpend
    · intro hPafterMem
      -- p ∈ Pafter = pendingPrimes, so ∃ k with prime k = p
      obtain ⟨k, hk⟩ := (pendingPrime_mem_iff memAfter p).mp (by
          rw [Q.pendingPrimes_memoryAfter]
          exact Finset.mem_val.mpr hPafterMem)
      exact ⟨k, hk⟩
  -- Retrieved image is exactly promotion values.
  have hRMap : (retrievedIndices TR g).map primeEmb = PromVals := by
    ext p
    constructor
    · intro hp
      obtain ⟨k, hkR, heq⟩ := Finset.mem_map.mp hp
      -- k ∈ R, prime k = p, need p ∈ PromVals (since k ∈ R → prime k ∈ PromVals via hRetFilter)
      exact heq ▸ (Finset.mem_filter.mp (show k ∈ Finset.univ.filter (fun k => (memoryEntry memAfter k).1 ∈ PromVals) by grind)).2
    · intro hPromMem
      obtain ⟨j, hjProm, heqTgt⟩ := Finset.mem_map.mp (hPromVals ▸ hPromMem)
      -- j ∈ prom, target j = p, need k ∈ R with prime k = p
      -- Use promotionIndex for j: k = promotionIndex ⟨j, hjProm⟩ ∈ R with prime = target j = p.
      apply Finset.mem_map.mpr
      refine ⟨Q.promotionIndex S i g ⟨j, hjProm⟩, ?_, (Q.promotionIndex_spec S i g ⟨j, hjProm⟩).trans heqTgt⟩
      · -- promotionIndex ∈ R via image
        apply hRdef ▸ Finset.mem_image.mpr
        simp
      
  -- Survivors as a mapped image.
  have hMapSdiff : (Finset.univ \ retrievedIndices TR g).map primeEmb =
      Finset.univ.map primeEmb \ (retrievedIndices TR g).map primeEmb :=
    Finset.map_sdiff _ _
  have hStorePt : ∀ j ∈ store,
      translateParticle delta ⟨Q.source i g.val j, 0⟩ =
        f1 (Q.source i g.val j) := by
    intro j _
    rw [show translateParticle delta ⟨Q.source i g.val j, 0⟩ = ⟨Q.source i g.val j, 0 + (delta : ℤ)⟩ from rfl, show f1 (Q.source i g.val j) = ⟨Q.source i g.val j, (off1 - Q.spanAnchor (S g (Q.source i g.val j)) : ℤ)⟩ from rfl]
    exact congrArg (fun r =>
      (⟨Q.source i g.val j, r⟩ : P.Particle g.val)) (by
          rw [← (fun j => Q.span_active_hit S hLife i0 g _ (Q.source_activeVisit i g j)) j, ← Int.cast_add]
          congr 1
          linear_combination -hOff)
  rw [show memBeforeNext = Pbefore.val.map f1 from Q.memoryBefore_eq_map S i1 g, translateMemory_add, show deleteMemoryIndices memAfter (retrievedIndices TR g) = (Pafter \ PromVals).val.map f0 by
      rw [show deleteMemoryIndices memAfter (retrievedIndices TR g) = (Finset.univ \ retrievedIndices TR g).val.map (memoryEntry memAfter) from deleteMemoryIndices_eq_map _ _]
      have hMapEntry : (Finset.univ \ retrievedIndices TR g).val.map (memoryEntry memAfter) =
          ((Finset.univ \ retrievedIndices TR g).map primeEmb).val.map f0 := by
        rw [show ((Finset.univ \ retrievedIndices TR g).map primeEmb).val = (Finset.univ \ retrievedIndices TR g).val.map ⇑primeEmb from Finset.map_val _ _, show ((Finset.univ \ retrievedIndices TR g).val.map ⇑primeEmb).map f0 = (Finset.univ \ retrievedIndices TR g).val.map (f0 ∘ ⇑primeEmb) from Multiset.map_map _ _ _]
        apply Multiset.map_congr rfl
        intro k _
        exact (show ∀ k : Fin memAfter.card, memoryEntry memAfter k = f0 _ by
            intro k
            obtain ⟨p, hpPafter, heq⟩ := Q.memoryAfter_member_form S i0 g _ (memoryEntry_mem memAfter k)
            have heqF0 : memoryEntry memAfter k = f0 p := by
              omega
            calc memoryEntry memAfter k = f0 p := heqF0
              _ = f0 ((memoryEntry memAfter k).1) := by rw [← show p = (memoryEntry memAfter k).1 by grind]) k
      grind, show translateMemory delta ((Pafter \ PromVals).val.map f0) = (Pafter \ PromVals).val.map f1 by
          rw [translateMemory_map]
          apply Multiset.map_congr rfl
          intro p _
          show translateParticle delta (f0 p) = f1 p
          rw [show f0 p = ⟨p, (off0 - Q.spanAnchor (S g p) : ℤ)⟩ from rfl, show f1 p = ⟨p, (off1 - Q.spanAnchor (S g p) : ℤ)⟩ from rfl, show translateParticle delta ⟨p, (off0 - Q.spanAnchor (S g p) : ℤ)⟩ = ⟨p, (off0 - Q.spanAnchor (S g p) : ℤ) + delta⟩ from rfl]
          exact congrArg (fun r => (⟨p, r⟩ : P.Particle g.val)) (by
              rw [show off1 - Q.spanAnchor (S g p) = off0 - Q.spanAnchor (S g p) + delta by linear_combination hOff, Int.cast_add]), show translateMemory delta (storedMemory (Q.source i g.val) store) = StoreVals.val.map f1 by
      rw [storedMemory_eq_map, translateMemory_map]
      have hSV : StoreVals.val = store.val.map ⇑srcEmb := Finset.map_val _ _
      rw [hStoreVals] at hSV
      rw [hSV, Multiset.map_map _ _ _]
      apply Multiset.map_congr rfl
      intro j hj
      exact hStorePt j (Finset.mem_val.mp hj),
    ← Multiset.map_add, show (Pafter \ PromVals).val + StoreVals.val = Pbefore.val by
        rw [show Pbefore = Pafter \ PromVals ∪ StoreVals by
            ext p
            constructor
            · intro hPmem
              have hPendBefore := (Finset.mem_filter.mp hPmem).2
              have hNot1 : i1 ∉ Q.activeVisits g p :=
                Q.pendingBefore_not_active S i1 g p hPendBefore
              by_cases h0 : i0 ∈ Q.activeVisits g p
              · -- active before: a store
                grind
              · -- inactive both: a survivor
                have hPafterMem : p ∈ Pafter := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Q.pending_edge_iff_inactive S i g p h0 hNot1).mpr hPendBefore⟩
                grind
            · intro hMem
              rcases Finset.mem_union.mp hMem with hSurv | hStore
              · -- survivor: pending-after + inactive both gives pending-before
                have hNotProm := (Finset.mem_sdiff.mp hSurv).2
                have hPendAfter := (Finset.mem_filter.mp ((Finset.mem_sdiff.mp hSurv).1)).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Q.pending_edge_iff_inactive S i g p (Q.pendingAfter_not_active S i0 g p hPendAfter) (by grind)).mp hPendAfter⟩
              grind, Finset.union_val]
        apply Multiset.add_eq_union_iff_disjoint.mpr
        apply Multiset.disjoint_left.mpr
        intro p hp ht
        exact Finset.disjoint_left.mp (show Disjoint (Pafter \ PromVals) StoreVals by
            apply Finset.disjoint_left.mpr
            intro p hSurv hStore
            have hNot0 : i0 ∉ Q.activeVisits g p :=
              Q.pendingAfter_not_active S i0 g p ((Finset.mem_filter.mp ((Finset.mem_sdiff.mp hSurv).1)).2)
            grind) hp ht]
