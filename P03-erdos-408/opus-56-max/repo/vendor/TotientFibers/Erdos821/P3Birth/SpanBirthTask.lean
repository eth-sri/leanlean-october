module

public import Erdos821.S2.SpanBirthTask
public import Erdos821.S2.HistoryBirths

/-! Birth addresses in a reconstructed lifespan history are globally injective. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Birth

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable {A : Model F P J m} {n : ℕ}

namespace MemoryHistory

variable (H : Erdos821.S2Core.MemoryHistory A n)

/-- A finite cutoff large enough for every memory and every ghost batch. -/
def birthCutoff  :=
  ∑ i : Fin (n + 1),
    (P.memorySize (H.before i) + P.memorySize (H.after i) +
      ∑ g : P.BigGroup, ((H.ghost i).2.1 g).val)

theorem birthCutoff_truncated : H.Truncated (birthCutoff H) := by
  intro i
  have hterm' :
      P.memorySize (H.before i) + P.memorySize (H.after i) +
        ∑ g : P.BigGroup, ((H.ghost i).2.1 g).val ≤ birthCutoff H := by
    simpa [birthCutoff] using Finset.single_le_sum
          (f := fun j =>
            P.memorySize (H.before j) + P.memorySize (H.after j) +
              ∑ g : P.BigGroup, ((H.ghost j).2.1 g).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end MemoryHistory

/-- The ghost batch enumerates each selected prime at most once. -/
theorem ghostBatchLabels_injective
    (Q : Erdos821.S2Core.ResiduePath A n) (S)
    (i) (g) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  let ps := Q.ghostBirthPrimes S i g
  let idx : Fin ps.card → Fin ps.toList.length := fun h =>
    ⟨h.val, by simp⟩
  have hnodup : ps.toList.Nodup := Finset.nodup_toList ps
  intro h k he
  have hvalues : (ps.toList.get (idx h)).val = (ps.toList.get (idx k)).val :=
    congrArg Subtype.val he
  grind

section
variable (B : ℕ)

def ghostAddress : BirthAddress P (J + F.ell) n B → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def addressVisit : BirthAddress P (J + F.ell) n B → Fin (n + 1)
  | .inl _ => 0
  | .inr (.inl (i, _, _)) => i.succ
  | .inr (.inr (i, _, _)) => i

end

variable (Q : Erdos821.S2Core.ResiduePath A n) (S : LifespanAssignment P n)

/-- The prime identity recorded by an address; ghost addresses are partial
outside the performed domain. -/
def addressPrime
    (B) : BirthAddress P (J + F.ell) n B → Option (Σ g : P.BigGroup, P.Prime g.val)
  | .inl (g, h) => some ⟨g, Q.labels 0 g.val h⟩
  | .inr (.inl (i, g, h)) => some ⟨g, Q.target i g.val h⟩
  | .inr (.inr (i, g, h)) =>
      if hh : h.val < (Q.ghostBirthPrimes S i g).card then
        some ⟨g, Q.ghostBatchLabels S i g ⟨h.val, hh⟩⟩
      else none

variable (hQ : Q.Valid) (hS : Q.lifespanValid S) (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) (y : P.SmallResidues) (B : ℕ)
include hQ hk

/-- Every performed address records its prime's assigned start and whether
that start is active or ghosted. -/
theorem address_birth_classification
    (a)
    (ha : (Q.reconstructedHistory S hS y).addressPerformed B a) :
    ∃ g, ∃ p, ∃ b,
      addressPrime Q S B a = some ⟨g, p⟩ ∧
      (Q.reconstructedHistory S hS y).addressValue B a = p.val ∧
      (∃ stop, S g p = some (b, stop)) ∧
      b = addressVisit (P := P) (J := J) (F := F) (n := n) B a ∧
      (ghostAddress (P := P) (J := J) (F := F) (n := n) B a ↔
        b ∉ Q.activeVisits g p) := by
  cases a with
  | inl addr =>
      rcases addr with ⟨g, h⟩
      let p := Q.labels 0 g.val h
      obtain ⟨stop, hspan⟩ := show ∃ stop, S g (Q.labels 0 g.val h) = some (0, stop) by
          let p := Q.labels 0 g.val h
          have hactive : 0 ∈ Q.activeVisits g p := by
            apply Finset.mem_filter.mpr
            grind
          rcases hs : S g p with _ | ⟨birth, stop⟩
          · have hnone : Q.activeVisits g p = ∅ := by
              simpa [ResiduePath.spanValid, hs] using hS g p
            grind
          · have hbirth := ((show Q.spanValid g p (some (birth, stop)) by simpa [hs] using hS g p).2.2.1 0 hactive).1
            have hb0 : birth = 0 := by
              grind
            grind
      refine ⟨g, p, 0, ?_, ?_, ⟨stop, hspan⟩, rfl, ?_⟩
      · rfl
      · rfl
      · simp [ghostAddress, show 0 ∈ Q.activeVisits g p by
          apply Finset.mem_filter.mpr
          grind]
  | inr rest =>
      cases rest with
      | inl addr =>
          rcases addr with ⟨i, g, h⟩
          obtain ⟨stop, hspan⟩ := show ∃ stop, S g (Q.target i g.val h) = some (i.succ, stop) by
              let p := Q.target i g.val h
              have hactiveTarget := Q.target_activeVisit i g h
              have hfreshParts :
                  ¬ (A.pattern (Q.pattern i)).shared g.val h ∧ h ∉ Q.promotionSlots S i g := by
                simpa [ResiduePath.reconstructedHistory, ResiduePath.reconstructedTransferChoice] using (Finset.mem_filter.mp ha).2
              rcases hs : S g p with _ | ⟨birth, stop⟩
              · have hnone : Q.activeVisits g p = ∅ := by
                  simpa [ResiduePath.spanValid, hs] using hS g p
                grind
              · have hspan : Q.spanValid g p (some (birth, stop)) := by
                  simpa [hs] using hS g p
                have hbirth_le := (hspan.2.2.1 i.succ hactiveTarget).1
                by_cases hb : birth = i.succ
                · grind
                · by_cases hactive : i.castSucc ∈ Q.activeVisits g p
                  · obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hactive).2
                    let j : Fin (J + F.ell) := (Q.sourcePerm i g.val).symm j₀
                    have hsource : Q.source i g.val j = p := by
                      dsimp [j]
                      simp [ResiduePath.source, PrimeGroups.act, hj₀]
                    let κ : ℤ := if edgeForward i then A.k else -A.k
                    let D : ℕ := (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i)
                    have hshared := active_both_shared (A.pattern (Q.pattern i))
                      (Q.source i) (Q.target i) (Q.free i)
                      (Q.source_injective hQ i)
                      (Q.target_injective hQ i)
                      (hQ.2 i).1 (hQ.2 i).2 g.val j h (by omega)
                      (Q.offset i.castSucc - Q.spanAnchor (S g p)) κ
                      (by simpa [hsource] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Q.span_active_hit S hS i.castSucc g p hactive)) (by simpa [hsource] using (by
                          rw [show Q.offset i.castSucc - Q.spanAnchor (S g p) + κ * D = Q.offset i.succ - Q.spanAnchor (S g p) by
                              rw [residuePath_offset_succ, show Q.step i = κ * D by
                                  dsimp [κ, D, ResiduePath.step, edgeDelta]
                                  simp]
                              ring]
                          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Q.span_active_hit S hS i.succ g p hactiveTarget))) (by simpa [hsource] using (by
                          dsimp [κ]
                          by_cases hf : edgeForward i
                          · grind
                          · simpa [hf] using hk g p))
                    exact (hfreshParts.1 hshared.2.1).elim
                  · have hpendingSpan : Q.pendingAfter g p (S g p) i.castSucc := by
                      rw [hs]
                      exact ⟨by grind, by
                          have hle : i.succ ≤ stop := (hspan.2.2.1 i.succ hactiveTarget).2
                          grind, hactive⟩
                    have hpending : p ∈ Q.pendingAfterPrimes S i.castSucc g := by
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpendingSpan⟩
                    have hpromotion : h ∈ Q.promotionSlots S i g := by
                      apply Finset.mem_filter.mpr
                      grind
                    grind
          let p := Q.target i g.val h
          refine ⟨g, p, i.succ, ?_, ?_, ⟨stop, hspan⟩, rfl, ?_⟩
          · rfl
          · simp [MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
              ResiduePath.target, ResiduePath.stateBefore, permuteActive,
              PrimeGroups.act, p]
          · simp [ghostAddress, show i.succ ∈ Q.activeVisits g p from Q.target_activeVisit i g h]
      | inr addr =>
          rcases addr with ⟨i, g, h⟩
          have hindex : h.val < (Q.ghostBirthPrimes S i g).card := by
            simpa [ResiduePath.reconstructedHistory,
              ResiduePath.reconstructedGhostChoice] using show h.val < (((Q.reconstructedHistory S hS y).ghost i).2.1 g).val by simpa [MemoryHistory.addressPerformed] using ha
          let p := Q.ghostBatchLabels S i g ⟨h.val, hindex⟩
          have hborn := (Finset.mem_filter.mp (show p ∈ Q.ghostBirthPrimes S i g by
              exact Finset.mem_toList.mp (List.get_mem _ _))).2
          rcases hs : S g p with _ | ⟨birth, stop⟩
          · simp [ResiduePath.ghostBirthAt, hs] at hborn
          · rcases by simpa [hs, ResiduePath.ghostBirthAt] using hborn with ⟨hbirth, hnotactive⟩
            exact ⟨g, p, i, by simp [addressPrime, hindex, p], by
                simp [MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                  ResiduePath.reconstructedGhostChoice, hindex, p,
                  ResiduePath.ghostBatchLabels],
              ⟨stop, by grind⟩, rfl, by simp [ghostAddress, hnotactive]⟩

/-- Equal numerical birth values come from the same performed address. -/
theorem performed_address_value_injective :
    Set.InjOn (fun a =>
      (Q.reconstructedHistory S hS y).addressValue B a)
      (Finset.univ.filter ((Q.reconstructedHistory S hS y).addressPerformed B)) := by
  let H := Q.reconstructedHistory S hS y
  intro a ha b hb hab
  have haPerf : H.addressPerformed B a := by grind
  have hbPerf : H.addressPerformed B b := by grind
  obtain ⟨ga, pa, ba, hprimeA, hvalA, hspanA, hvisitA, hghostA⟩ :=
    address_birth_classification Q S hQ hS hk y B a (by grind)
  obtain ⟨gb, pb, bb, hprimeB, hvalB, hspanB, hvisitB, hghostB⟩ :=
    address_birth_classification Q S hQ hS hk y B b (by grind)
  have hval : pa.val = pb.val := by
    grind
  have hgroups : ga = gb := by
    apply Subtype.ext
    exact prime_group_eq pa pb hval
  subst gb
  have hprimes : pa = pb := Subtype.ext hval
  subst pb
  rcases hspanA with ⟨sa, hsa⟩
  rcases hspanB with ⟨sb, hsb⟩
  have hbirth : ba = bb := congrArg Prod.fst (show (ba, sa) = (bb, sb) by grind)
  have hvisitEq : addressVisit (P := P) (J := J) (F := F) (n := n) B a =
      addressVisit (P := P) (J := J) (F := F) (n := n) B b := by
    omega
  have hsameGhost : ghostAddress (P := P) (J := J) (F := F) (n := n) B a ↔
      ghostAddress (P := P) (J := J) (F := F) (n := n) B b := by
    grind
  have hprimeAddress : addressPrime Q S B a = addressPrime Q S B b :=
    hprimeA.trans hprimeB.symm
  cases a with
  | inl xa =>
      rcases xa with ⟨ga', haSlot⟩
      cases b with
      | inl xb =>
          rcases xb with ⟨gb', hbSlot⟩
          have hraw : (Q.labels 0 ga'.val haSlot).val =
              (Q.labels 0 gb'.val hbSlot).val := by
            simpa [H, MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
              ResiduePath.stateBefore] using hab
          have hgroup : ga' = gb' := by
            apply Subtype.ext
            exact prime_group_eq (Q.labels 0 ga'.val haSlot)
              (Q.labels 0 gb'.val hbSlot) hraw
          subst gb'
          have hslot := (hQ.1 0 ga'.val) (Subtype.ext hraw)
          subst hbSlot
          rfl
      | inr rb =>
          cases rb with
          | inl xb =>
              rcases xb with ⟨i, gb', hbSlot⟩
              change 0 = i.succ at hvisitEq
              grind
          | inr xb =>
              exact (show False by simp [ghostAddress] at hsameGhost).elim
  | inr ra =>
      cases ra with
      | inl xa =>
          rcases xa with ⟨i, ga', haSlot⟩
          cases b with
          | inl xb =>
              rcases xb with ⟨gb', hbSlot⟩
              change i.succ = 0 at hvisitEq
              grind
          | inr rb =>
              cases rb with
              | inl xb =>
                  rcases xb with ⟨j, gb', hbSlot⟩
                  simp [addressVisit] at hvisitEq
                  have hij : i = j := by
                    omega
                  have hraw : (Q.target i ga'.val haSlot).val =
                      (Q.target j gb'.val hbSlot).val := by
                    simpa [H, MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                      ResiduePath.stateBefore, ResiduePath.target, permuteActive,
                      PrimeGroups.act] using hab
                  have hgroup : ga' = gb' := by
                    apply Subtype.ext
                    exact prime_group_eq (Q.target i ga'.val haSlot)
                      (Q.target j gb'.val hbSlot) hraw
                  subst gb'
                  subst j
                  have hslot := Q.target_injective hQ i ga'.val (Subtype.ext hraw)
                  subst hbSlot
                  rfl
              | inr xb =>
                  exact (show False by simp [ghostAddress] at hsameGhost).elim
      | inr xa =>
          rcases xa with ⟨i, ga', haSlot⟩
          cases b with
          | inl xb =>
              exact (show False by simpa [ghostAddress] using hsameGhost.symm).elim
          | inr rb =>
              cases rb with
              | inl xb =>
                  exact (show False by simpa [ghostAddress] using hsameGhost.symm).elim
              | inr xb =>
                  rcases xb with ⟨j, gb', hbSlot⟩
                  have htime := hvisitEq
                  have hij : i = j := htime
                  have hindexA : haSlot.val < (Q.ghostBirthPrimes S i ga').card := by
                    simpa [H, MemoryHistory.addressPerformed,
                      ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice]
                      using haPerf
                  have hindexB : hbSlot.val < (Q.ghostBirthPrimes S j gb').card := by
                    simpa [H, MemoryHistory.addressPerformed,
                      ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice]
                      using hbPerf
                  have hraw :
                      (Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩).val =
                        (Q.ghostBatchLabels S j gb' ⟨hbSlot.val, hindexB⟩).val := by
                    simpa [H, MemoryHistory.addressValue, ResiduePath.reconstructedHistory,
                      ResiduePath.reconstructedGhostChoice, hindexA, hindexB,
                      ResiduePath.ghostBatchLabels] using hab
                  have hgroup : ga' = gb' := by
                    apply Subtype.ext
                    exact prime_group_eq
                      (Q.ghostBatchLabels S i ga' ⟨haSlot.val, hindexA⟩)
                      (Q.ghostBatchLabels S j gb' ⟨hbSlot.val, hindexB⟩) hraw
                  subst gb'
                  subst j
                  grind [ghostBatchLabels_injective]
