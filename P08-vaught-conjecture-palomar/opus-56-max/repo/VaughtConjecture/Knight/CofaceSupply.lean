/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.FreeSource
public import VaughtConjecture.Knight.GrowthAttachedCarrier
public import VaughtConjecture.Knight.FiniteTupleGeometry
public import VaughtConjecture.Knight.Model
public import VaughtConjecture.Knight.OnePointSuccessor

/-! # Extending cofaces along visible faces

A one-point extension of a visible face of a stage type extends to a one-point extension of the
whole type. The two types are amalgamated over the legal scheme of the free source.
-/

@[expose] public section

namespace VaughtConjecture.Knight.FixedHeight
open Transform Value ExtOrd AmalgamationPlan StageType TypeTower
noncomputable section

/-- The labels of a restriction are read at the literal occurrences of its cells. -/
theorem label_faceMap {α m n} {q : S α n} {p : S α m} {f}
    (h : typeMap f q = some p) (hv hs d) :
    q.label (SemSchemeBoundaryInput.faceMap q.scheme p.scheme f hv hs d) = p.label d := by
  obtain rfl : q.restrictFace f hv = p :=
    by grind [typeMap_eq_some]
  rfl

theorem visible {α n} (q : S α n) (d) : SelfVis 1 (q.label d) :=
  (show SelfVis .. from (q.respects.orderly d).symm).mono (q.scheme.scheme.grade_pos d)

/-- A coface of a visible proper face extends to a coface with a dominating full cell. -/
theorem exists_coface {α} (hα : Order.IsSuccLimit α) {n N} (h : n < N)
    (P) (g) (p : S α n) (hg : typeMap g P = some p) (q)
    (hq : IsCoface p q) :
    ∃ Q : S α (N + 1), IsCoface P Q ∧ typeMap (onePointProj g) Q = some q ∧
      ∃ c, Q.scheme.scheme.grade c = N + 1 ∧ ∀ d, Q.label d ≤ Q.label c := by
  have hvP := visible_of_typeMap_eq_some hg
  have hsP := congrArg scheme (restrictFace_eq_of_typeMap_eq_some hg)
  let I := GrowthAttachedCarrier.boundary P.scheme q.scheme p.scheme g hvP hq.extendsDomain.visible
    hsP hq.extendsDomain.restrict
  have hB :=
    Finset.ssubset_univ_iff.mpr (WholeDonorAttachment.donor_proper g h)
  have hD := GrowthAttachedCarrier.private_proper (J := N)
  have h2 : 2 ≤ (Finset.univ : Finset (Fin (N + 1))).card := by simp; omega
  let F := FreeSource.source I
  have hcov := FreeSource.covered I hB hD
  have hS : F.Adm ((Finset.univ : Finset (Fin (N + 1))).card - 2 + 1 + 1) (Sum.elim q.label P.label) :=
    ⟨q.respects.toBelow _, P.respects.toBelow _, fun d => (label_faceMap hq _ _ d).trans
      (label_faceMap hg _ _ d).symm, by grind [visible]⟩
  obtain ⟨a, δ, hδ, hread, hreflect⟩ := Padded.Source.exists_decoder (Nat.succ_pos _) hS
  let L := Padded.build F (Nat.zero_lt_of_lt h2) hB hD _
    (Nat.le_of_succ_le (Nat.sub_add_cancel h2).le)
  have hw := L.decoded_lawful (Nat.succ_pos _) (by omega) a hδ hreflect
    (by simpa [hread] using F.lawful hS)
  have hg' (d : Cell (L.nextCarrier (by omega))) :=
    ((CellScheme.grade_le_card_scope _ d).trans (Finset.card_le_univ _)).trans_eq
      ((Finset.card_univ).symm.trans (Nat.sub_add_cancel h2).symm)
  obtain ⟨r, hr, hl, hm⟩ := GrowthReplicatedLegal.exists_type F h2 hB hD hcov hα
    (hw.toRespects fun d => ⟨Finset.subset_univ _, hg' d⟩)
  have ho (d) :=
    (hl _).trans (congrArg _ ((congrArg δ
      (L.source_original _ _ a d)).trans (hread _)))
  refine ⟨r, GrowthReplicatedLegal.typeMap_side F h2 hB hD hcov (.right I hD) (.inr le_rfl) hr rfl fun d => ?_,
    GrowthReplicatedLegal.typeMap_side F h2 hB hD hcov (.left I hB) (.inl le_rfl) hr rfl fun d => ?_,
    SemScheme.castCell hr.symm (GrowthReplicatedLegal.cell F h2 hB hD hcov
      (L.controller (by omega) a).1),
    ?_, fun d => ?_⟩
  · refine Eq.symm ((ho _).trans ((congrArg _ ?_).trans
      (truncExt_id_of_bound (P.label_bound d))))
    exact Padded.pairField_right I Sum.inl Sum.inr hS.shared d
  · refine Eq.symm ((ho _).trans ((congrArg _ ?_).trans
      (truncExt_id_of_bound (q.label_bound d))))
    exact Padded.pairField_left I Sum.inl Sum.inr _ d
  · refine (CappedDonor.castCell_grade hr.symm _).trans ((congrArg Prod.snd
      ((ScopeReplicationCarrier.old_index ..).trans (L.controller _ a).2)).trans ?_)
    exact (Nat.sub_add_cancel h2).trans (Finset.card_fin _)
  · obtain ⟨e, he⟩ := hm d
    refine he.trans_le (LE.le.trans_eq (truncExt_mono α (hδ.mono ?_)) (hl _).symm)
    exact (L.source_bound _ _ a e).trans_eq
      (Padded.source_diagonal F _ hB hD _ _ a).symm

/-- The pinned form of the coface supply, including permutations of the whole type. -/
theorem pinnedCofaceLift {α} (hα : Order.IsSuccLimit α) {N n} (P g) (p : S α n) (hg : typeMap g P = some p) (q)
    (hq : IsCoface p q) : ∃ Q : S α (N + 1), IsCoface P Q ∧ typeMap (onePointProj g) Q = some q := by
  have hn := by simpa using Fintype.card_le_of_embedding g
  obtain h | rfl := hn.lt_or_eq
  · obtain := exists_coface hα h P g p hg q hq
    grind
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
  let τ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (onePointProj g).injective)
  have hv : Finset.univ.image τ.symm.toEmbedding ∈ q.scheme.scheme.plan :=
    by simp [q.scheme.scheme.isPlan.domain_mem]
  have hQ := typeMap_eq_some τ.symm.toEmbedding q hv
  exact ⟨q.restrictFace _ hv, by
    rw [IsCoface, typeMap_trans _ _ q _ hQ, show Fin.castSuccEmb.trans τ.symm.toEmbedding =
      σ.symm.toEmbedding.trans Fin.castSuccEmb from ?_, ← typeMap_trans _ _ q p hq,
      typeMap_trans _ _ P p hg, show σ.symm.toEmbedding.trans g = .refl _ from
        Function.Embedding.ext σ.apply_symm_apply, typeMap_refl]
    refine Function.Embedding.ext fun j => τ.injective ?_
    obtain := σ.surjective j
    aesop, by
  rw [typeMap_trans _ _ q _ hQ, show (onePointProj g).trans τ.symm.toEmbedding = .refl _ from
    Function.Embedding.ext τ.symm_apply_apply, typeMap_refl]⟩

theorem image_fin_zero_mem_plan {n} (f : Fin 0 ↪ Fin n)
    (C : CellScheme Finset.univ) : Finset.univ.image f ∈ C.plan := C.isPlan.empty_mem

theorem typeMap_zero {α n} (f) (q : S α n) (p : S α 0) :
    typeMap f q = some p :=
  (typeMap_eq_some _ q (image_fin_zero_mem_plan ..)).trans (congrArg some (Subsingleton.elim ..))

/-- Every type has a coface with a full cell and a cell of any prescribed label. -/
theorem exists_label_coface {β : LimitStage} {n} (p) {γ}
    (hγ : γ < β.1) : ∃ q : S β.1 (n + 1), IsCoface p q ∧ (∃ d, q.label d = ofOrd (γ + 1)) ∧
      ∃ c, q.scheme.scheme.grade c = n + 1 ∧ ofOrd (γ + 1) ≤ q.label c := by
  obtain ⟨r, d, hr⟩ := exists_successorOneType_of_lt β.2 hγ
  cases n with
  | zero =>
    refine ⟨r, typeMap_zero .., by grind, d, le_antisymm ?_ (r.scheme.scheme.grade_pos d), hr.ge⟩
    exact (r.scheme.scheme.grade_le_card_scope d).trans ((Finset.card_le_univ _).trans (by simp))
  | succ n =>
    obtain ⟨q, hq, hqr, c, hc, hm⟩ := exists_coface β.2 n.succ_pos p Function.Embedding.ofIsEmpty
      (r.restrictFace _ (image_fin_zero_mem_plan (Fin.castSuccEmb) _)) (typeMap_zero ..) r
      (typeMap_zero ..)
    have hl := (label_mapCell hqr d).trans hr
    grind

theorem exists_uniformity_coface {β : LimitStage} {n} (p : S β.1 n) {γ}
    (hγ : γ < β.1) : ∃ q ∈ UniformityFamily γ, IsCoface p q := by
  obtain ⟨q, hq, ⟨d, hd⟩, -⟩ := exists_label_coface p hγ
  exact ⟨q, ⟨d, by simp_all,
    by simp_all⟩, hq⟩

theorem exists_highGrade_coface {β : LimitStage} {n} (p : S β.1 n) {γ}
    (hγ : γ < β.1) : ∃ q ∈ HighGradeDominanceFamily γ, IsCoface p q := by
  obtain ⟨q, hq, -, c, hc, hl⟩ := exists_label_coface p hγ
  exact ⟨q, ⟨c, hc, (ofOrd_lt_ofOrd.mpr (Order.lt_add_one_iff.mpr le_rfl)).trans_le hl⟩, hq⟩

end
end VaughtConjecture.Knight.FixedHeight
