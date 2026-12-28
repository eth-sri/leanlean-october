/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlySource
public import VaughtConjecture.Knight.LowSeparatorRank
public import VaughtConjecture.Knight.PaddedTower

/-! # Two layer cells of the gap grade activate the LOW clause -/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnlySource
open Transform Value ExtOrd CappedDonor LowOnly LowSeparator SharpWitnessComposition
  PairedSlotComparison SourcePrefixRows
open LadderScalarRendering (fieldRank rank_mono values)
noncomputable section

section Scalar
variable {X : Type*} [Fintype X] (N : X → Prop) [DecidablePred N] {k : ℕ} {σ : ExtOrd → ExtOrd}
  (hσ : BoundedMap k σ) {a s : X → ExtOrd} (hf : ∀ f, σ (a f) = s f)
include hσ hf

theorem map_donorMax : σ (donorMax N a) = donorMax N s := by
  refine le_antisymm ?_ (donorMax_le _ fun d hd => (hf d).symm.trans_le
    (hσ.mono (le_donorMax N a hd)))
  rcases donorMax_cases N a with hz | ⟨d, hd, he⟩
  · rw [hz, hσ.bot]; simp
  rw [← he, hf]; exact le_donorMax N s hd

theorem map_cutoffCut : σ (cutoffCut k N a) = cutoffCut k N s := by
  rw [cutoffCut, hσ.comm _ k k le_rfl le_rfl, map_donorMax N hσ hf, cutoffCut]

end Scalar

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n t : ℕ}
  (I : WholeDonorBoundary.Input A B C R m n n) (F : LowOnly.Family I.left I.right (t + 1))
  (hroot : Rooted I F) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A) (ht : t + 1 ≤ A.card)

theorem exists_separator {j : ℕ} (hj) {S}
    (hS : F.Admissible j S) (hp : ∀ d, S.profile d ≠ ⊤) {G : Finset ExtOrd} {H : ExtOrd}
    (hG : ∀ z ∈ G, SelfVis (t + 1) z) (hH : SelfVis (t + 1) H) (hb : ∀ d, S.profile d ≤ H)
    (hlt : cutoffCut (t + 1) (donorField F) S.profile < S.b) :
    let P := Padded.build (source I F hroot) hA hB hC t ht
    ∃ lo hi : P.carrier.below (A, t + 1),
      P.render hj S.profile ⟨S, hS, rfl⟩ hp G H lo.1 ≤
        cutoffCut (t + 1) (donorField F) S.profile ∧
      P.render hj S.profile ⟨S, hS, rfl⟩ hp G H hi.1 = H ∧
      ∀ q : Cell P.carrier → ExtOrd, RespectsSemanticsBelow P.rows (A, t + 1) (fun d => q d.1) →
        q (P.original (I.rightFace.map F.gap.c)) = ⊤ →
        q (P.original (I.rightFace.map F.gap.r.1)) = ⊤ → q lo.1 < q hi.1 →
        ∀ d, F.p d = ⊤ → q (P.original (I.leftFace.map d)) = ⊤ := by
  intro P
  have hle (d : Cell I.boundary) (hd : I.boundary.grade d ≤ t + 1) :
      GradedLe (P.carrier.cell (P.original d)) (A, t + 1) := by
    rw [P.original_index]
    exact ⟨I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan _), hd⟩
  have hgr (d) :=
    congrArg Prod.snd (I.rightFace.index d)
  have hgl (d) :=
    congrArg Prod.snd (I.leftFace.index d)
  have hlc := hle _ ((hgr F.gap.c).trans F.gap.c_grade).le
  have hlr := hle _ ((hgr F.gap.r.1).trans_le (F.gap.r.2.2.trans F.gap.c_grade.le))
  have hld (d) (hd ) := hle _ ((hgl d).trans_le (F.top_grade d hd))
  cases t with
  | zero =>
    let X := Field I.left I.right
    let _ := (source I F hroot).finAnchor 1
    let f := RelativeLadderLayer.ranks ((source I F hroot).fields 1)
    have hlt' := (donorMax_le_cutoffCut _ _ _).trans_lt hlt
    have hS₁ := down F hj hj hS
    obtain ⟨b, hb₁⟩ : ∃ b , f b =
        fieldRank (LowSeparatorRank.rankPartner (donorField F) cutoffField S.profile) := by
      have hT : F.Admissible 1 ⟨S.u, S.v, donorMax (donorField F) S.profile⟩ :=
        { hS₁ with
          cutoff := by
            rcases donorMax_cases (donorField F) S.profile with hz | ⟨d, _, hd⟩
            · rw [hz]; rfl
            · rw [← hd]; exact visible F hj hS d
          low := fun _ hm => by
            change F.maximum S < _ at hm
            rw [maximum_eq_donorMax] at hm
            exact absurd hm (lt_irrefl _) }
      obtain ⟨b, h⟩ := (source I F hroot).exists_rank_anchor le_rfl ⟨_, hT, rfl⟩
      refine ⟨b, (funext h).trans (congrArg fieldRank (funext fun d => ?_))⟩
      rcases d with d | d | d
      all_goals rfl
    let a : (source I F hroot).Anchor 1 := Padded.Source.normalized le_rfl hj ⟨S, hS, rfl⟩ hp
    have ha : f a = fieldRank S.profile :=
      funext (ReceivingCatalogueRanks.fieldRank_normalize 1 _ hp)
    have hr (c ) : P.render hj S.profile _ hp G H
        (RelativeLadderLayer.leafOccurrence I.boundary hA c).1 = LadderScalarRendering.render f a
          S.profile H (SupportLadderRows.leaf (Nat.succ_pos _) c) :=
      congrArg (LadderScalarRendering.level _ H) (RelativeLadderLayer.rankIndex_added ..)
    refine ⟨RelativeLadderLayer.leafOccurrence I.boundary hA b,
      RelativeLadderLayer.leafOccurrence I.boundary hA a, ?_, ?_, fun q hq hqc hqr hsep d hd => ?_⟩
    · rw [hr, LowSeparatorRank.render_tip_partner (donorField F) cutoffField f _ hlt'
        (Nat.le_succ _) ha hb₁]
      exact donorMax_le_cutoffCut _ _ _
    · rw [hr, LowSeparatorRank.render_tip_self f _ _ (Nat.lt_succ_self _)]
    · obtain ⟨c, τ, hτ, _, hread⟩ : ∃ c τ, Witness (gTop 1) τ ∧ (∀ x, τ x ≤ ⊤) ∧
          ∀ d : P.carrier.below (A, 1), τ (RelativeLadderLayer.image I.boundary hA
            _ _ c
              (SupportLadderRows.source (RelativeLadderLayer.rungs (X := X))) d.1) =
                min (q d.1) ⊤ :=
        RelativeLadderLayer.exists_capped_leaf_chart I.boundary I.rows hA _ _
          _ a hq rfl
      simp only [min_top_right] at hread
      have hg := hτ.mono.comp (SupportLadderRows.source_mono (RelativeLadderLayer.rungs (X := X)))
      have hleaf (b ) := (hread
        (RelativeLadderLayer.leafOccurrence I.boundary hA b)).symm.trans (congrArg (τ ∘
          SupportLadderRows.source RelativeLadderLayer.rungs)
            ((RelativeLadderLayer.rankIndex_added I.boundary hA _ _ c _).trans
              (SupportLadderRows.index_leaf (profile := f) (Nat.succ_pos _) c b)))
      have hcut := lt_of_not_ge fun hh => not_lt.mpr (hg hh)
        ((hleaf b).symm.trans_lt (hsep.trans_eq (hleaf a)))
      rw [ha, hb₁] at hcut
      obtain ⟨hlo, hhi⟩ := LowSeparatorRank.activation_of_cut_lt (donorField F) cutoffField hlt'
        (Nat.le_succ _) hcut
      have hact := LowSeparatorRank.activation_of_source (donorField F) cutoffField c.1 hlo hhi
      obtain ⟨T, hT, hT'⟩ := c.2.2
      have hold (e : Cell I.boundary) (he ) :=
        (hread ⟨P.original e, he⟩).symm.trans (congrArg (τ ∘
          SupportLadderRows.source RelativeLadderLayer.rungs)
            (RelativeLadderLayer.rankIndex_old I.boundary hA _ _ c e))
      have hv (d) (hd : GradedLe (P.carrier.cell (P.original (I.rightFace.map d))) (A, 1)) :
          q (P.original (I.rightFace.map d)) = (τ ∘ SupportLadderRows.source
            (RelativeLadderLayer.rungs (X := X)))
              (LadderScalarRendering.rank (values c.1) (T.v d)) := by
        rw [hold _ hd, ← read_right I hroot hT.shared d, hT']; rfl
      have hu : q (P.original (I.leftFace.map d)) = (τ ∘ SupportLadderRows.source
          (RelativeLadderLayer.rungs (X := X)))
            (LadderScalarRendering.rank (values c.1) (T.u d)) := by
        rw [hold _ (hld d hd), ← read_left I T d, hT']; rfl
      rw [hv _ hlc] at hqc
      rw [hv _ hlr] at hqr
      rw [hu]
      rcases min_le_iff.mp (LowSeparatorRank.low_min_le F hT (by
        rw [maximum_eq_donorMax, hT']
        exact hact.trans_eq (congrFun hT' cutoffField).symm) d hd) with h | h
      · exact top_le_iff.mp (hqc ▸ hg (rank_mono _ h))
      · exact top_le_iff.mp (hqr ▸ hg (rank_mono _ h))
  | succ t =>
    let P₀ := Padded.build (source I F hroot) hA hB hC t (Nat.le_of_succ_le ht)
    let a := Padded.Layer.nextAnchor (F := source I F hroot) hj S.profile ⟨S, hS, rfl⟩ hp
    let σ := PairedSlotDecoder.decode (t + 2) (PairedSlotEncoding.values S.profile) G H
    have hσ : BoundedMap (t + 2) σ := boundedMap_of_witness (PairedSlotDecoder.decode_witness hG hH)
    have hf (f) := PairedSlotDecoder.decode_normalize hG hH hp f
    have hcut := map_cutoffCut (donorField F) hσ hf
    obtain ⟨S', hS', he⟩ := a.2.2
    have hlt' : cutoffCut (t + 2) (donorField F) S'.profile < S'.b := by
      rw [he]
      refine lt_of_not_ge fun h => not_le_of_gt hlt ?_
      rw [← hcut]
      exact (hf cutoffField).symm.trans_le (hσ.mono ((congrFun he cutoffField).symm.trans_le h))
    have hcan := he ▸ a.2.1
    let p : (source I F hroot).Anchor (t + 2) := ⟨(partnerState F S').profile,
      partnerState_mem F hcan, _, partnerState_admissible F hS' hlt' (by omega), rfl⟩
    have hleaf (b c ) :
        P₀.source t.succ_pos ht b (P₀.controller ht c).1 =
          cut (grid (X := Field I.left I.right) (t + 2)) b.1 c.1 := by
      refine ((P₀.data t.succ_pos ht).profile_new _ _).trans ?_
      change cut _ ((P₀.memberEquiv t.succ_pos ht).symm (P₀.memberEquiv t.succ_pos ht b)).1
        ((P₀.memberEquiv t.succ_pos ht).symm (P₀.memberEquiv t.succ_pos ht c)).1 = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    let leaf (c ) : P.carrier.below (A, t + 2) :=
      ⟨(P₀.controller ht c).1, (P₀.controller ht c).2.symm ▸ GradedLe.refl _⟩
    refine ⟨leaf p, leaf a, ?_, ?_, fun q hq hqc hqr hsep d hd => ?_⟩
    · refine (congrArg σ (hleaf a p)).trans_le ?_
      change σ (cut _ a.1 (partnerState F S').profile) ≤ _
      rw [← he, partnerState_profile, cut_partner (t + 2) (donorField F) cutoffField hcan hlt', he]
      exact hcut.le
    · refine (congrArg σ (hleaf a a)).trans ?_
      rw [cut_refl (sourceGrid_endpoint le_rfl) fun z hz => CanonicalFieldLayer.grid_bound _ _ hz]
      exact decode_reserved_ceiling hH hb
    · obtain ⟨b, τ, M, hτ, hM, hr⟩ := P₀.exists_chart t.succ_pos ht hq
      obtain rfl : M = ⊤ := top_le_iff.mp (hqc.ge.trans (hM ⟨_, hlc⟩
        ((congrArg Prod.snd (P.original_index _)).trans ((hgr _).trans F.gap.c_grade))))
      simp only [min_top_right] at hr
      obtain ⟨T, hT, hb'⟩ := b.2.2
      have hv (d) (hd : GradedLe (P.carrier.cell (P.original (I.rightFace.map d))) (A, t + 2)) :
          τ (T.v d) = q (P.original (I.rightFace.map d)) := by
        rw [← hr ⟨_, hd⟩, ← read_right I hroot hT.shared d, hb']
        exact congrArg τ (P₀.source_original t.succ_pos ht b _).symm
      refine (hr ⟨_, hld d hd⟩).symm.trans ((congrArg τ
        ((P₀.source_original t.succ_pos ht b _).trans ?_)).trans
          (serving_readback F hT hcan hlt' hτ ?_ ((hv _ hlc).trans hqc) ((hv _ hlr).trans hqr) d hd))
      · rw [← hb']; exact read_left I T d
      · rw [hb', he]
        exact ((congrArg τ (hleaf b p)).symm.trans (hr (leaf p))).trans_lt
          (hsep.trans_eq ((hr (leaf a)).symm.trans (congrArg τ (hleaf b a))))

end
end VaughtConjecture.Knight.LowOnlySource
