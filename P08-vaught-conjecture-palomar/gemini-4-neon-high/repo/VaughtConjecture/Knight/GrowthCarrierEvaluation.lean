/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedExtension
public import VaughtConjecture.Knight.EffectiveGradeLifting
public import VaughtConjecture.Knight.OrderedFaceRestriction
public import VaughtConjecture.Knight.WholeDonorAttachment
public import VaughtConjecture.Knight.ActualLabelling
public import VaughtConjecture.Knight.TopSupportReceiving
public import VaughtConjecture.Knight.ActualOccurrence

@[expose] public section

namespace VaughtConjecture.Knight.GrowthCarrierEvaluation

open TypeTower StageType KnightRealization Value ExtOrd AmalgamationPlan CappedDonor
open Growth GrowthHigherMixed GrowthPaddedTower CellScheme.restrictFace
open CoatomBoundaryExtension

noncomputable section

private theorem bountiful {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
    (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
    (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
    (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)
    (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A) (hsmall : n + 1 < X.req.N) :
    (rows I X T hA hB hC (A.card - 2) (by omega)).IsBountiful := by
  apply EffectiveGradeLifting.bountiful_of_same_grade
  intro S V j hS hV hSV
  have hp : (carrier I X T hA hB hC (A.card - 2) (by omega)).plan = R := build_plan I X T hA hB hC _ _
  rw [hp] at hS hV
  have hjt : j ≤ A.card - 2 + 2 := by
    have := (Plan.mem_gradedPlan.mp hV).2.2
    have := Finset.card_le_card (I.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hV).1); omega
  by_cases htarget : V ⊆ B ∨ V ⊆ C
  · exact GrowthReplicatedRows.inherited_lift (A.card - 2) (by omega) hS hV _ htarget
  have hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V := .inr ⟨fun hb => htarget (.inl hb), fun hc => htarget (.inr hc)⟩
  by_cases hs : S ⊆ B ∨ S ⊆ C
  · have hVA : V ⊆ A := I.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hV).1
    have hfull : CappedLift (rows I X T hA hB hC (A.card - 2) (by omega))
        (show GradedLe (S, j) (A, j) from ⟨hSV.trans hVA, le_rfl⟩) :=
      hs.elim (fun hb => GrowthReplicatedRows.lift_to_full _ _ (.inl hb) (donor_subface I X T hA hB hC hsmall _ _ hS hb le_rfl hjt))
        (fun hc => GrowthReplicatedRows.lift_to_full _ _ (.inr hc) (private_subface I X T hA hB hC _ _ hS hc le_rfl hjt))
    intro p q γ hp' hq hγ hag
    let hvA : GradedLe (V, j) (A, j) := ⟨hVA, le_rfl⟩
    obtain ⟨q', hq', hqeq⟩ := lawfulExtension I X T hA hB hC (A.card - 2) (by omega)
      V (Plan.mem_gradedPlan.mp hV).1 hmV j (Plan.mem_gradedPlan.mp hV).2.2 (Plan.mem_gradedPlan.mp hS).2.1 hjt A hVA q hq
    obtain ⟨r, hr, hcap, hread⟩ := hfull p q' γ hp' hq' hγ fun d =>
      (congrArg (min · γ) (hqeq (CellScheme.below.mono (show GradedLe (S, j) (V, j) from ⟨hSV, le_rfl⟩) d))).trans (hag d)
    exact ⟨fun d => r (CellScheme.below.mono hvA d), hr.mono hvA,
      fun d => (hcap (CellScheme.below.mono hvA d)).trans (congrArg (min · γ) (hqeq d)), hread⟩
  · exact cappedLift I X T hA hB hC (A.card - 2) (by omega) S (Plan.mem_gradedPlan.mp hS).1
      (.inr ⟨fun hb => hs (.inl hb), fun hc => hs (.inr hc)⟩)
      j (Plan.mem_gradedPlan.mp hS).2.2 (Plan.mem_gradedPlan.mp hS).2.1 hjt
      V (Plan.mem_gradedPlan.mp hV).1 hmV (Plan.mem_gradedPlan.mp hV).2.2 hSV

private theorem full_correct {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
    (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
    (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
    (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)
    (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A) (hsmall : n + 1 < X.req.N)
    {v : Cell (carrier I X T hA hB hC (A.card - 2) (by omega)) → ExtOrd}
    (hv : RespectsSemantics (rows I X T hA hB hC (A.card - 2) (by omega)) v)
    (lab : Cell I.right.scheme → ExtOrd) (hclass : InClass X.ZA lab) (hcap : lab X.req.C ≠ ⊥)
    (hpriv : ∀ d, v ((GrowthReplicatedRows.privateFace I X T hA hB hC (A.card - 2) (by omega)).map d) = lab d) :
    X.req.Correct (X.req.sec lab)
      (fun d => v ((GrowthReplicatedRows.donorFace I X T hA hB hC (A.card - 2) (by omega)).map d)) := by
  let t := A.card - 2
  have ht : t + 2 ≤ A.card := by omega
  have hfull : A.card ≤ t + 2 := by omega
  let P := tower I X T hA hB hC t ht
  have hAmem : A ∈ R := by have h := P.carrier.isPlan.domain_mem; rwa [build_plan] at h
  have hN : X.req.N ≤ A.card := by
    have hg := I.right.scheme.grade_le_card_scope X.req.C; rw [X.grade_C] at hg
    have h1 := Finset.card_le_card (Finset.subset_univ (I.right.scheme.scope X.req.C))
    have h2 : (Finset.univ : Finset (Fin J)).card = C.card := by rw [← I.imageRight, Finset.card_image_of_injective _ I.placeRight.injective]
    have h3 := Finset.card_le_card hC.subset; omega
  have hdp (d : Cell I.right.scheme) : I.right.scheme.grade d ≤ A.card := by
    have h1 := (I.right.scheme.grade_le_card_scope d).trans (Finset.card_le_card (Finset.subset_univ _))
    have h2 : (Finset.univ : Finset (Fin J)).card = C.card := by rw [← I.imageRight, Finset.card_image_of_injective _ I.placeRight.injective]
    have h3 := Finset.card_le_card hC.subset; omega
  have hdd (d : Cell I.left.scheme) : I.left.scheme.grade d ≤ X.req.N := (X.below_top d).2.trans X.top_le_N
  let origAt (d : Cell I.boundary) (hd : GradedLe (I.boundary.cell d) (A, A.card)) :
      (carrier I X T hA hB hC t ht).below (A, A.card) :=
    ScopeReplicationCarrier.oldBelow P.carrier B C (A, A.card) ⟨original I X T hA hB hC t ht d, by rw [original_index]; exact hd⟩
  let privAt (d : Cell I.right.scheme) : (carrier I X T hA hB hC t ht).below (A, A.card) :=
    origAt (I.rightFace.map d) (by
      rw [show I.boundary.cell (I.rightFace.map d) = ((I.right.scheme.scope d).image I.placeRight, I.right.scheme.grade d) from I.rightFace.index d]
      exact ⟨((Finset.image_subset_image (Finset.subset_univ _)).trans (Finset.subset_of_eq I.imageRight)).trans hC.subset, hdp d⟩)
  let donAt (d : Cell I.left.scheme) : (carrier I X T hA hB hC t ht).below (A, A.card) :=
    origAt (I.leftFace.map d) (by
      rw [show I.boundary.cell (I.leftFace.map d) = ((I.left.scheme.scope d).image I.placeLeft, I.left.scheme.grade d) from I.leftFace.index d]
      exact ⟨((Finset.image_subset_image (Finset.subset_univ _)).trans (Finset.subset_of_eq I.imageLeft)).trans hB.subset, (hdd d).trans hN⟩)
  have hp_map (d : Cell I.right.scheme) : v (privAt d).1 = lab d := by
    have he : (GrowthReplicatedRows.privateFace I X T hA hB hC t ht).map d = (privAt d).1 :=
      congrArg (ScopeReplicationCarrier.old P.carrier B C) (face_map I X T hA hB hC I.rightFace hC.not_ge t ht d)
    exact he ▸ hpriv d
  have hd_map (d : Cell I.left.scheme) : v (donAt d).1 = v ((GrowthReplicatedRows.donorFace I X T hA hB hC t ht).map d) :=
    congrArg v (congrArg (ScopeReplicationCarrier.old P.carrier B C) (face_map I X T hA hB hC I.leftFace hB.not_ge t ht d)).symm
  let p := fun d : (carrier I X T hA hB hC t ht).below (A, A.card) => v d.1
  have hp : RespectsSemanticsBelow (rows I X T hA hB hC t ht) (A, A.card) p := hv.toBelow (A, A.card)
  let H := gradeMax I X T hA hB hC t ht A A.card p X.req.N
  have hH_eq : height I X T hA hB hC t ht A A.card p X.req.N = H := by
    simp only [height, ite_eq_right (by omega : ¬ X.req.N ≤ 1), ite_eq_left hN]; rfl
  have hH_le (k : ℕ) (hk : k ≤ X.req.N) : H ≤ height I X T hA hB hC t ht A A.card p k :=
    hH_eq ▸ height_antitone I X T hA hB hC t ht A hAmem (.inl rfl) A.card le_rfl hp hfull hk
  have hreadP (d : Cell I.right.scheme) : p (privAt d) = min (shadowSup I X T hA hB hC t ht A hAmem (.inl rfl) A.card le_rfl (by omega) p
      (GrowthOrderedBase.field I (I.rightFace.map d))) (height I X T hA hB hC t ht A A.card p (I.right.scheme.grade d)) := by
    have h := projection_readback I X T hA hB hC t ht A hAmem (.inl rfl) A.card le_rfl (by omega) hp hfull (privAt d) (I.rightFace.map d)
      (ScopeReplicationCarrier.erase_old P.carrier B C _)
    rwa [show I.boundary.grade (I.rightFace.map d) = I.right.scheme.grade d from congrArg Prod.snd (I.rightFace.index d)] at h
  have hreadD (d : Cell I.left.scheme) : p (donAt d) = min (shadowSup I X T hA hB hC t ht A hAmem (.inl rfl) A.card le_rfl (by omega) p
      (GrowthOrderedBase.field I (I.leftFace.map d))) (height I X T hA hB hC t ht A A.card p (I.left.scheme.grade d)) := by
    have h := projection_readback I X T hA hB hC t ht A hAmem (.inl rfl) A.card le_rfl (by omega) hp hfull (donAt d) (I.leftFace.map d)
      (ScopeReplicationCarrier.erase_old P.carrier B C _)
    rwa [show I.boundary.grade (I.leftFace.map d) = I.left.scheme.grade d from congrArg Prod.snd (I.leftFace.index d)] at h
  obtain ⟨S, hS, hprof⟩ := exists_admitted_at I X T hA hB hC t ht A hAmem (.inl rfl) A.card le_rfl (by omega) hp X.req.N (by omega) hN (hN.trans hfull)
  have hbound : lab X.req.C ≤ H := by
    rw [← hp_map X.req.C]; change p (privAt X.req.C) ≤ H
    rw [hreadP X.req.C, X.grade_C, hH_eq]; exact min_le_right _ _
  have hpos : H ≠ ⊥ := fun hz => hcap (le_bot_iff.mp (hbound.trans_eq hz))
  have hprivS (d : Cell I.right.scheme) (hd : I.right.scheme.grade d ≤ X.req.N) : S.privateValues d = min (lab d) H := by
    rw [← hp_map d]; change S.privateValues d = min (p (privAt d)) H
    rw [hreadP d, min_assoc, min_eq_right (hH_le _ hd)]
    exact (GrowthOrderedBase.field_private I X T hS d).symm.trans (hprof _)
  have hdonS (d : Cell I.left.scheme) : S.donorValues d = min (v ((GrowthReplicatedRows.donorFace I X T hA hB hC t ht).map d)) H := by
    rw [← hd_map d]; change S.donorValues d = min (p (donAt d)) H
    rw [hreadD d, min_assoc, min_eq_right (hH_le _ (hdd d))]
    exact (GrowthOrderedBase.field_donor I S d).symm.trans (hprof _)
  have hcS : S.privateValues X.req.C = lab X.req.C := by rw [hprivS _ X.grade_C.le, min_eq_left hbound]
  have hin : InClass X.ZA S.privateValues := fun d => by
    rw [hprivS d.1 (d.2.2.trans_eq X.grade_C)]
    exact ⟨fun h => (hclass d).mp (eq_of_min_eq_of_lt' h (bot_lt_iff_ne_bot.mpr hpos)),
      fun h => by rw [(hclass d).mpr h, min_eq_left bot_le]⟩
  have hvis : SelfVis X.req.N (lab X.req.C) := by
    rw [← hcS]
    have ho := (hS.private_lawful.orderly (capAt X le_rfl X.req.capCell)).symm
    change SelfVis (I.right.scheme.grade X.req.C) (S.privateValues X.req.C) at ho; rwa [X.grade_C] at ho
  have hcorr := hS.correct le_rfl hin
  have hminP (d : I.right.scheme.below (I.right.scheme.cell X.req.C)) : min (S.privateValues d.1) (lab X.req.C) = min (lab d.1) (lab X.req.C) := by
    rw [hprivS d.1 (d.2.2.trans_eq X.grade_C), min_assoc, min_eq_right hbound]
  have hminD (d : Cell I.left.scheme) : min (S.donorValues d) (lab X.req.C) = min (v ((GrowthReplicatedRows.donorFace I X T hA hB hC t ht).map d)) (lab X.req.C) := by
    rw [hdonS d, min_assoc, min_eq_right hbound]
  refine ⟨fun z hz => (hminD z).symm.trans (hcS ▸ hcorr.1 z hz), fun f hf => ?_, fun y hy => ?_⟩
  · have h1 := hcorr.2.1 f hf
    change min (S.donorValues f) (S.privateValues X.req.C) = min (extVisibilityReplace (S.privateValues (X.req.ρ f).1) X.req.N (X.req.off f)) (S.privateValues X.req.C) at h1
    rw [hcS, hminD f, ← evr_min_of_selfVis hvis le_rfl (X.off_lt f hf), hminP (X.req.ρ f), evr_min_of_selfVis hvis le_rfl (X.off_lt f hf)] at h1
    exact h1
  · have h1 := hcorr.2.2 y hy
    change min (extVisibilityReplace (S.privateValues X.req.a.1) X.req.N X.req.R) (S.privateValues X.req.C) ≤ min (S.donorValues y) (S.privateValues X.req.C) at h1
    rw [hcS, hminD y, ← evr_min_of_selfVis hvis le_rfl X.req.R_lt_N.le, hminP X.req.a, evr_min_of_selfVis hvis le_rfl X.req.R_lt_N.le] at h1
    exact h1

universe w

theorem exists_correct_donor {M : Type w} {α : LimitStage} {W : KnightRealization α M}
    {n J : ℕ} (C : S α.1 J) (P : SemScheme (n + 1)) (Q : SemScheme n) (e : Fin n ↪ Fin J)
    (hvC : Finset.univ.image e ∈ C.scheme.scheme.plan) (hvP : Finset.univ.image Fin.castSuccEmb ∈ P.scheme.plan)
    (hC : C.scheme.restrictFace e hvC = Q) (hP : P.restrictFace Fin.castSuccEmb hvP = Q)
    (X : RelativeData C.scheme.scheme C.scheme.rows P.scheme P.rows)
    (T : RootAttachment Q Fin.castSuccEmb hvP hP e hvC hC X)
    (hsmall : n + 1 < X.req.N) (L : W.ActualLabelling) (hM : W.IsModel) {u : Fin J ↪ M}
    (hu : W.eval u = some C) (hclass : InClass X.ZA (L.label u C)) :
    ∃ (y : M) (_hy : y ∉ Set.range u) (hyRoot : y ∉ Set.range (e.trans u))
      (s : S α.1 (n + 1)), W.eval (snoc (e.trans u) y hyRoot) = some s ∧
      ∃ hs : s.scheme = P,
        X.req.Correct (X.req.sec (L.label u C))
          (fun d => L.label (snoc (e.trans u) y hyRoot) s (SemScheme.castCell hs.symm d)) := by
  let I : WholeDonorBoundary.Input Finset.univ (WholeDonorAttachment.donorScope e) WholeDonorAttachment.privateScope
      (WholeDonorAttachment.plan e C.scheme P Q hvC hvP hC hP) n (n + 1) J :=
    { isPlan := (WholeDonorAttachment.plan_spec e C.scheme P Q hvC hvP hC hP).1, left := P, right := C.scheme, common := Q,
      placeLeft := onePointProj e, placeRight := Fin.castSuccEmb, imageLeft := rfl, imageRight := rfl,
      commonLeft := Fin.castSuccEmb, commonRight := e, visibleLeft := hvP, visibleRight := hvC, faceLeft := hP, faceRight := hC,
      commute := (WholeDonorAttachment.commute e).symm,
      intersection := (WholeDonorAttachment.root_right_image e).trans ((WholeDonorAttachment.intersection e).symm.trans (Finset.inter_comm _ _)),
      planLeft := (WholeDonorAttachment.plan_spec e C.scheme P Q hvC hvP hC hP).2.2.2.2,
      planRight := (WholeDonorAttachment.plan_spec e C.scheme P Q hvC hvP hC hP).2.2.1 }
  have hNJ : X.req.N ≤ J := by
    have hg := C.scheme.scheme.grade_le_card_scope X.req.C; rw [X.grade_C] at hg
    simpa only [Finset.card_univ, Fintype.card_fin] using hg.trans (Finset.card_le_card (Finset.subset_univ _))
  have hA : 2 ≤ (Finset.univ : Finset (Fin (J + 1))).card := by simp only [Finset.card_univ, Fintype.card_fin]; omega
  have hB : WholeDonorAttachment.donorScope e ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, WholeDonorAttachment.donor_proper e (hsmall.trans_le hNJ)⟩
  have hD : WholeDonorAttachment.privateScope (N := J) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, WholeDonorAttachment.private_proper⟩
  let E : SemScheme (J + 1) :=
    { scheme := carrier I X T hA hB hD ((Finset.univ : Finset (Fin (J + 1))).card - 2) (by omega)
      rows := rows I X T hA hB hD ((Finset.univ : Finset (Fin (J + 1))).card - 2) (by omega)
      rows_coded := GrowthReplicatedRows.build_coded I X T hA hB hD _ _
      consistent := GrowthReplicatedRows.build_consistent I X T hA hB hD _ _
      bountiful := bountiful I X T hA hB hD hsmall
      complete := GrowthReplicatedRows.complete }
  have hplan : E.scheme.plan = WholeDonorAttachment.plan e C.scheme P Q hvC hvP hC hP := build_plan I X T hA hB hD _ _
  have hplanL : Plan.restrictPlan E.scheme.plan (WholeDonorAttachment.donorScope e) = P.scheme.plan.image (Finset.image (onePointProj e)) :=
    hplan.symm ▸ I.planLeft
  have hplanR : Plan.restrictPlan E.scheme.plan WholeDonorAttachment.privateScope = C.scheme.scheme.plan.image (Finset.image Fin.castSuccEmb) :=
    hplan.symm ▸ I.planRight
  let F := GrowthReplicatedRows.privateFace I X T hA hB hD ((Finset.univ : Finset (Fin (J + 1))).card - 2) (by omega)
  let G := GrowthReplicatedRows.donorFace I X T hA hB hD ((Finset.univ : Finset (Fin (J + 1))).card - 2) (by omega)
  have hvL := OrderedFaceRestriction.visible P E.scheme (onePointProj e) rfl hplanL
  have hvR := OrderedFaceRestriction.visible C.scheme E.scheme Fin.castSuccEmb rfl hplanR
  have hresL : E.restrictFace (onePointProj e) hvL = P :=
    OrderedFaceRestriction.restrict_eq_of_face P E (onePointProj e) rfl G (GrowthReplicatedRows.donor_order I X T hA hB hD _ _) hplanL
  have hresR : E.restrictFace Fin.castSuccEmb hvR = C.scheme :=
    OrderedFaceRestriction.restrict_eq_of_face C.scheme E Fin.castSuccEmb rfl F (GrowthReplicatedRows.private_order I X T hA hB hD _ _) hplanR
  have hoccL (d : Cell P.scheme) : toCell E.scheme (onePointProj e) hvL (SemScheme.castCell hresL.symm d) = G.map d :=
    OrderedFaceRestriction.toCell_eq P E.scheme E.rows (onePointProj e) rfl G (GrowthReplicatedRows.donor_order I X T hA hB hD _ _) hplanL d
  have hoccR (d : Cell C.scheme.scheme) : toCell E.scheme Fin.castSuccEmb hvR (SemScheme.castCell hresR.symm d) = F.map d :=
    OrderedFaceRestriction.toCell_eq C.scheme E.scheme E.rows Fin.castSuccEmb rfl F (GrowthReplicatedRows.private_order I X T hA hB hD _ _) hplanR d
  have hext : ExtendsDomain C E := ⟨hvR, hresR⟩
  obtain ⟨y, hy, r, hr, hco, hev⟩ := hM.genSat u C hu E hext
  have hprivL (d : Cell C.scheme.scheme) : L.label (snoc u y hy) r (SemScheme.castCell hr.symm (F.map d)) = L.label u C d := by
    obtain ⟨Er, v, hb, hv'⟩ := r; change Er = E at hr; subst hr
    rw [← hoccR d]; exact L.mapCell hev (castSuccEmb_trans_snoc u y hy) hco d
  have hc := full_correct I X T hA hB hD hsmall (respects_castCell hr (L.lawful hev)) (L.label u C) hclass (X.cap_ne_bot hclass) hprivL
  obtain ⟨s, hs, he, hmap⟩ := exists_restriction_with_map (onePointProj e) hvL hresL G.map hoccL hr
  obtain ⟨hyRoot, htup, heval⟩ := restrict_actual_extension hM.consistent e rfl hy hev hs
  have hval (d : Cell P.scheme) : L.label (snoc (e.trans u) y hyRoot) s (SemScheme.castCell he.symm d) =
      L.label (snoc u y hy) r (SemScheme.castCell hr.symm (G.map d)) := by
    rw [← hmap d]; exact (L.mapCell hev htup hs _).symm
  exact ⟨y, hy, hyRoot, s, heval, he, by simpa only [hval] using hc⟩

end
end VaughtConjecture.Knight.GrowthCarrierEvaluation
