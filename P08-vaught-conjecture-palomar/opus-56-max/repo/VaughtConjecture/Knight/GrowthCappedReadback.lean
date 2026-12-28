/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedProjection
public import VaughtConjecture.Knight.GrowthSource

/-! # Physical correctness with a positive, possibly proper private cap

Recognition at the activation grade gives a capped admitted state. It need
not be the uncapped vector. Every original agrees with that state below the
grade maximum, which dominates the actual private cap. Correctness depends
only on these cap readings, so it transfers back to the actual originals.
No top-cap or supplied-admission hypothesis is needed.
-/

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd
noncomputable section

namespace Requests
variable {ιA ιQ : Type*} [DecidableEq ιA] [DecidableEq ιQ]
  {A : Finset ιA} {Q : Finset ιQ} {DA : CellScheme A} {DQ : CellScheme Q}
  (r : Requests DA DQ)

/-- Correctness depends only on the donor cap readings, active references and
the marker when a high request is present. Internal source choices need not agree. -/
theorem correct_of_observed_readings
    {s s' v v'}
    (hobs : ∀ d, d ∈ r.Z ∨ d ∈ r.F ∨ d ∈ r.T →
      min (v d) (s r.capCell) = min (v' d) (s' r.capCell))
    (href : ∀ d ∈ r.F, r.tOf s d = r.tOf s' d)
    (hmark : r.T.Nonempty → r.dOf s = r.dOf s')
    (h : r.Correct s v) : r.Correct s' v' := ⟨fun d hd => (hobs d (Or.inl hd)).symm.trans (h.1 d hd), fun d hd => (hobs d (by grind)).symm.trans
      ((h.2.1 d hd).trans (by grind)), by
    intro d hd
    calc
      r.dOf s' = r.dOf s := (hmark ⟨d, hd⟩).symm
      _ ≤ min .. := h.2.2 d hd
      _ = min .. := by grind⟩

/-- Correctness reads only the private and donor vectors below its own
visible cap. Agreement is required on the actual cap domain, not future cells. -/
theorem correct_of_cap_agreement
    {s s' v v'}
    (hoff : ∀ f ∈ r.F, r.off f ≤ r.N)
    (hvis : SelfVis r.N (s' r.capCell)) (hc : s r.capCell = s' r.capCell)
    (hs : ∀ d, min (s d) (s' r.capCell) = min (s' d) (s' r.capCell))
    (hv : ∀ d, min (v d) (s' r.capCell) = min (v' d) (s' r.capCell))
    (h : r.Correct s v) : r.Correct s' v' := by
  have href (f) (hf : f ∈ r.F) : r.tOf s f = r.tOf s' f := by
    unfold tOf
    rw [hc, ← evr_min_of_selfVis hvis le_rfl (by grind), hs,
      evr_min_of_selfVis hvis le_rfl (by grind)]
  have hmark : r.dOf s = r.dOf s' := by
    unfold dOf
    rw [hc, ← evr_min_of_selfVis hvis le_rfl r.R_lt_N.le, hs,
      evr_min_of_selfVis hvis le_rfl r.R_lt_N.le]
  exact r.correct_of_observed_readings (by grind)
    href (by grind) h

end Requests

namespace GrowthCappedReadback
open GrowthHigherMixed Padded

section Capped
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A)
  (hC : C ⊂ A) (t : ℕ) (ht : t + 2 ≤ A.card)

/-- The inherited occurrence of a boundary cell in the replicated layer. -/
abbrev occurrence (d : Cell I.boundary) : Cell (carrier F hA hB hC t ht) :=
  GrowthReplicatedRows.old _ (Layer.original _ d)

theorem occurrence_index (d) :
    (carrier F hA hB hC t ht).cell (occurrence F hA hB hC t ht d) = I.boundary.cell d :=
  by grind [ScopeReplicationCarrier.old_index, Layer.original_index]

/-- Below a grade cut, the boundary readings of a full lawful labelling, capped at the maximum of
that grade, form an admissible profile. -/
theorem exists_capped_profile (hfull : A.card ≤ t + 2)
    {v : Cell (carrier F hA hB hC t ht) → ExtOrd} (hv : RespectsSemantics (rows F hA hB hC t ht) v)
    {N} (h2 : 2 ≤ N) (hN : N ≤ A.card) :
    ∃ S H, F.Adm N S ∧ (∀ d, I.boundary.grade d ≤ N →
      S (F.field d) = min (v (occurrence F hA hB hC t ht d)) H) ∧
      ∀ d, I.boundary.grade d = N → v (occurrence F hA hB hC t ht d) ≤ H := by
  have hp := hv.toBelow (A, A.card)
  have hle (d) : GradedLe ((carrier F hA hB hC t ht).cell (occurrence F hA hB hC t ht d))
      (A, A.card) := by
    have := (carrier F hA hB hC t ht).isPlan.subset_of_mem
      ((carrier F hA hB hC t ht).scope_mem_plan (occurrence F hA hB hC t ht d))
    exact ⟨this, ((carrier F hA hB hC t ht).grade_le_card_scope _).trans (Finset.card_le_card this)⟩
  refine ⟨_, gradeMax F hA hB hC t ht A A.card (fun d => v d.1) N, exists_admitted_at F hA hB hC t ht A I.isPlan.domain_mem (.inl rfl) A.card le_rfl hA hp N h2 hN
    (hN.trans hfull), fun d hd => ?_, fun d hd => ?_⟩
  · have h := projection_readback F hA hB hC t ht A I.isPlan.domain_mem
      (.inl rfl) A.card le_rfl hA hp hfull ⟨_, hle d⟩ d (by aesop)
    have hh := height_antitone F hA hB hC t ht A I.isPlan.domain_mem (.inl rfl) A.card le_rfl hp hfull hd
    grind [height]
  exact le_gradeMax F hA hB hC t ht A A.card (fun d => v d.1) N ⟨_, hle d⟩
    ((congrArg Prod.snd (by grind [occurrence_index])).trans hd)

end Capped

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : Growth.RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft
    I.commonRight I.visibleRight I.faceRight X)
  (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A) (t : ℕ) (ht : t + 2 ≤ A.card)
  (hsmall : n + 1 < X.req.N)
  {v : Cell (carrier (GrowthSource.source I X T) hA hB hC t ht) → ExtOrd}

include hsmall in
/-- Correctness on the full physical carrier with any positive retained
private cap. The cap may be proper in an independently lawful stable labelling. -/
theorem full_correct (hfull : A.card ≤ t + 2)
    (hv : RespectsSemantics (rows _ hA hB hC t ht) v)
    (lab) (hclass : InClass X.ZA lab)
    (hcap : lab X.req.C ≠ ⊥)
    (hpriv : ∀ d, v ((GrowthReplicatedRows.sideFace _ hA hB hC t ht (.right I hC) (.inr le_rfl)).map d) =
      lab d) :
    X.req.Correct (X.req.sec lab) fun d =>
      v ((GrowthReplicatedRows.sideFace _ hA hB hC t ht (.left I hB) (.inl le_rfl)).map d) := by
  have hN := X.grade_C.ge.trans ((CappedDonor.gradeC_le X.req.C).trans (by
    simpa [← I.imageRight, Finset.card_image_of_injective _ I.placeRight.injective] using
      Finset.card_le_card hC.subset))
  obtain ⟨_, H, ⟨S, hS, rfl⟩, hr, hH⟩ := exists_capped_profile _ hA hB hC
    t ht hfull hv (by omega) hN
  have hgr (d) :=
    congrArg Prod.snd (I.rightFace.index d)
  have hgl (d) :=
    congrArg Prod.snd (I.leftFace.index d)
  have hp (d hd ) : S.privateValues d = min _ H :=
    (pairField_right I Sum.inr Sum.inl (GrowthSource.shared I X T hS) d).symm.trans
      ((hr _ ((hgr d).trans_le hd)).trans (congrArg (min · H) (hpriv d)))
  have hd (d) := (pairField_left I Sum.inr Sum.inl S.profile d).symm.trans
    (hr _ ((hgl d).trans_le ((X.below_top d).2.trans X.top_le_N)))
  have hbound := (hpriv _).symm.trans_le (hH _ ((hgr _).trans X.grade_C))
  have hc := (hp _ X.grade_C.le).trans (min_eq_left hbound)
  have hgc (d : I.right.scheme.below _) := d.2.2.trans_eq X.grade_C
  exact X.req.correct_of_cap_agreement X.off_lt (by
    have ho := (hS.private_lawful.orderly (Growth.capAt X le_rfl X.req.capCell)).symm
    change SelfVis (I.right.scheme.grade X.req.C) (S.privateValues X.req.C) at ho
    rwa [X.grade_C, hc] at ho) hc (fun d => by
    change min (S.privateValues d.1) (lab X.req.C) = min (lab d.1) (lab X.req.C)
    rw [hp d.1 (hgc d), min_assoc, min_eq_right hbound]) (fun d => by
    change min (S.donorValues d) (lab X.req.C) = _
    rw [show S.donorValues d = _ from hd d, min_assoc, min_eq_right hbound]
    rfl)
    (hS.correct le_rfl fun d => by
    rw [hp d.1 (hgc d), ← hclass d]
    exact ⟨fun h => (min_eq_bot.mp h).resolve_right
      (fun h => hcap (le_bot_iff.mp (hbound.trans_eq h))), fun h => by rw [h, min_eq_left bot_le]⟩)

end GrowthCappedReadback
end
end VaughtConjecture.Knight
