/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyCertificate
public import VaughtConjecture.Knight.LowOnlyActualState
public import VaughtConjecture.Knight.GrowthAttachedCarrier
public import VaughtConjecture.Knight.FiniteCoverReceivingCore
public import VaughtConjecture.Knight.FirstLossLowFamilyCore
public import VaughtConjecture.Knight.TopSupportReceiving
public import VaughtConjecture.Knight.ActualOccurrence

/-! # Receiving a coface of the same root through a LOW family -/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.LowOnlyCofaceAttachment
open TypeTower StageType KnightRealization Value ExtOrd CappedDonor LowOnly LowOnlySource
open CellScheme.restrictFace FirstLossLowFamily AmalgamationPlan
noncomputable section
universe w

/-- The boundary face-map is the literal visible-face map, transported along
the chosen equality of the restricted schemes. -/
theorem faceMap_eq {m n} (D Q)
    (f : Fin m ↪ Fin n) (hv h d) :
    SemSchemeBoundaryInput.faceMap D Q f hv h d =
      toCell D.scheme f hv (SemScheme.castCell h.symm d) := by
  aesop

variable {α : LimitStage} {k K : ℕ} {p : StageType α.1 k}
  {P C : StageType α.1 (k + 1)} (hP : IsCoface p P) (hC : IsCoface p C)

/-- The one-point attachment of two cofaces of the same root. -/
abbrev boundary := GrowthAttachedCarrier.boundary C.scheme P.scheme p.scheme Fin.castSuccEmb
  hC.extendsDomain.visible hP.extendsDomain.visible hC.extendsDomain.restrict
  hP.extendsDomain.restrict

local notation "I" => boundary hP hC

/-- The canonical semantic root is the literal shared face of the boundary. -/
theorem rooted (F : LowOnly.Family P.scheme C.scheme K)
    (hF : F.root = commonRoot_of_cofaces hP hC) : Rooted (I) F := by
  intro i
  have hrootcard : (rootFace k).card = k := by
    grind [Finset.card_image_of_injective, Fintype.card_fin]
  let a : P.scheme.scheme.below (rootFace k, (rootFace k).card) :=
    ⟨(I).shared.f i, SemSchemeBoundaryInput.faceMap_index P.scheme p.scheme Fin.castSuccEmb
      hP.extendsDomain.visible hP.extendsDomain.restrict i ▸
        ⟨by grind,
          by grind [FiniteCoverReceiving.grade_le_points]⟩⟩
  have hi : rootCell hP a = i := congrArg _
    ((toCell P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible).injective
      ((toCell_rootCell hP a).trans (faceMap_eq P.scheme p.scheme Fin.castSuccEmb
        hP.extendsDomain.visible hP.extendsDomain.restrict i)))
  rw [hF]
  refine ⟨a, rfl, (faceOf_val hP hC a).trans ?_⟩
  rw [hi]
  exact (faceMap_eq C.scheme p.scheme Fin.castSuccEmb hC.extendsDomain.visible
    hC.extendsDomain.restrict i).symm

theorem receive_of_receiving {M : Type w} {W} (hcons :
    W.IsExactParentConsistent)
    (hFC : FiniteCutReceiving W)
    (u) (hu : W.eval u = some C)
    (F : LowOnly.Family P.scheme C.scheme K)
    (hF : F.root = commonRoot_of_cofaces hP hC) (hp : F.p = P.label)
    (hc : C.label F.gap.c = ⊤) (hr : C.label F.gap.r.1 = ⊤) :
    ∃ t : Fin _ ↪ M,
      W.eval t = some P ∧ Fin.castSuccEmb.trans t = Fin.castSuccEmb.trans u := by
  have hB : WholeDonorAttachment.donorScope Fin.castSuccEmb ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr (WholeDonorAttachment.donor_proper _ k.lt_succ_self)
  have hD := GrowthAttachedCarrier.private_proper (J := k + 1)
  have h2 : 2 ≤ (Finset.univ : Finset (Fin (k + 2))).card := by simp
  have hroot := rooted hP hC F hF
  have hcov := covered (I) F hroot hB hD
  let E := GrowthReplicatedLegal.semScheme _ h2 hB hD hcov
  obtain ⟨b, hb, hadm, hactive⟩ := LowOnlyActualState.exists_active F C.label C.respects
    (by simp_all [shared_of_cofaces])
    fun d hd => by rw [hp] at hd ⊢; exact (P.label_bound d).resolve_right hd
  obtain ⟨w, hw, hwC, hread⟩ := exists_certificate (I) F hroot (Nat.zero_lt_of_lt h2) hB hD
    (Nat.sub_add_cancel h2) (hadm _) rfl hc hactive
  have hle {D : CellScheme (Finset.univ : Finset (Fin (k + 2)))} (d : Cell D) :
      GradedLe (D.cell d) (Finset.univ, Finset.univ.card) :=
    ⟨Finset.subset_univ _, (D.grade_le_card_scope d).trans (Finset.card_le_univ _)⟩
  let Q := ofRespects α.2 E _
    ((ScopeReplicationSemantics.duplicateBelow_respects _ _ _ (GrowthReplicatedRows.proper_covered _)
      _ (fun d => hle _) (hw.toBelow _)).toRespects hle)
  let fP : Padded.Face (I) := .left (I) hB
  let fC : Padded.Face (I) := .right (I) hD
  let face (f ) := GrowthReplicatedLegal.face _ h2 hB hD hcov f
  have hface (f ) (hf) {r : StageType α.1 _} (hr : r.scheme = E) :
      ∃ s, typeMap f.place r = some s ∧ ∃ h : s.scheme = f.O, ∀ d,
        s.label (SemScheme.castCell h.symm d) =
          r.label (SemScheme.castCell hr.symm ((face f hf).map d)) := by
    obtain ⟨s, hs, h, hm⟩ := exists_restriction_with_map f.place
      _
      (GrowthReplicatedLegal.restrict _ h2 hB hD hcov f hf) _
      (GrowthReplicatedLegal.occurrence _ h2 hB hD hcov f hf) hr
    exact ⟨s, hs, h, fun d => (label_mapCell hs _).symm.trans (congrArg r.label (hm d))⟩
  let old (d) : Cell E.scheme := GrowthReplicatedRows.old _ d
  have her (d) : w (GrowthReplicatedRows.erase _ (old d)) = w d :=
    congrArg w (ScopeReplicationCarrier.erase_old _ _ _ _)
  obtain ⟨C', hQ, hCs, hCl⟩ := hface fC (.inr le_rfl) (r := Q) rfl
  obtain rfl := (StageType.eq_of_label hCs fun d => (hCl d).trans ((congrArg (truncExt α.1)
    ((her _).trans (hwC d))).trans (truncExt_id_of_bound (C.label_bound d)))).symm
  obtain ⟨v, Q', hv, hev, hq, hcap⟩ := FiniteCoverReceiving.finiteCoverReceiving_of_receiving hcons
    hFC Q fC.place u _ hQ hu b (bot_le.trans_lt hactive) hb
  obtain ⟨P', hP', hPs, hPl⟩ := hface fP (.inl le_rfl) hq
  obtain ⟨C'', hC', hCs', hCl'⟩ := hface fC (.inr le_rfl) hq
  obtain rfl : C = C'' := Option.some_injective _
    (hu.symm.trans ((congrArg _ hv).symm.trans ((hcons v Q' _ hev).trans hC')))
  have hd := hread _
    ((ScopeReplicationSemantics.restrict_respects _ _ _ (GrowthReplicatedRows.proper_covered _) _
      ((respects_castCell hq Q'.respects).toBelow _)).toRespects hle)
    ((hCl' _).symm.trans hc) ((hCl' _).symm.trans hr) fun d => (hcap _).trans
      ((FiniteCoverReceiving.min_truncExt_of_lt hb _).trans (congrArg (min · b) (her d)))
  obtain rfl : P = P' := (StageType.eq_of_label hPs fun d =>
    (hPl d).trans ((hd d).trans (congrFun hp d))).symm
  refine ⟨fP.place.trans v, (hcons v Q' _ hev).trans hP', ?_⟩
  rw [← hv, ← Function.Embedding.trans_assoc, ← Function.Embedding.trans_assoc]
  exact congrArg (·.trans v) (I).commute

end
end VaughtConjecture.Knight.LowOnlyCofaceAttachment
