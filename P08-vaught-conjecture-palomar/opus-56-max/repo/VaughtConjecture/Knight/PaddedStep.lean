/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedLayer
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.PairedCoupledSections
public import VaughtConjecture.Knight.RelativeLadderTableDecode
public import VaughtConjecture.Knight.CanonicalCodingSupport
public import VaughtConjecture.Knight.SeparatedLayerFace

/-! # The successor of a padded layer

A fresh ceiling leaf is installed for each member of the next canonical catalogue; its row is
the previous rendering of that member. Proper old owners keep their rows.
-/

@[expose] public section

namespace VaughtConjecture.Knight.Padded
open Transform Value ExtOrd CappedDonor SourcePrefixRows SharpWitnessComposition
  PairedSlotComparison
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} {F : Source I} {hA : 0 < A.card} {hB : B ⊂ A}
  {hC : C ⊂ A} {k : ℕ} (P : Layer F hA hB hC k) (hk : 1 ≤ k) (hnext : k + 1 ≤ A.card)

namespace Layer

theorem grid_mono {X} [Fintype X] (z) (hz : z ∈ sourceGrid (k + 1) (Fintype.card X)) :
    SelfVis k z := (sourceGrid_visible hz).mono k.le_succ

theorem ceiling_mono {X} [Fintype X] :
    SelfVis k (CanonicalFieldLayer.ceiling (k + 1) X) := grid_mono _ (sourceGrid_endpoint le_rfl)

/-- The previous rendering of a member of the next catalogue. -/
def selected (a : F.Anchor (k + 1)) : Cell P.carrier → ExtOrd :=
  P.render k.le_succ a.1 a.2.2 a.ne_top (sourceGrid (k + 1) (Fintype.card F.Field))
    (CanonicalFieldLayer.ceiling (k + 1) F.Field)

theorem selected_bound (a d) :
    P.selected a d ≤ CanonicalFieldLayer.ceiling (k + 1) F.Field :=
  P.bound _ _ _ _ ceiling_mono a.bound d

theorem selected_agreement (a b) {h}
    (hh : h ∈ sourceGrid (k + 1) (Fintype.card F.Field)) (hab : Agree a.1 b.1 h) :
    Agree (P.selected a) (P.selected b) h :=
  P.agreement _ _ _ _ _ _ _ grid_mono ceiling_mono a.bound b.bound hh
    (CanonicalFieldLayer.grid_bound _ _ hh) hab

abbrev nextCarrier := SourceLayerCarrier.scheme P.carrier (F.Anchor (k + 1)) (k + 1) k.succ_pos hnext
abbrev old (d) :=
  SourceLayerCarrier.toCell P.carrier (F.Anchor (k + 1)) (k + 1) k.succ_pos hnext (.inl d)
abbrev controller :=
  SourceLayerCarrier.controller P.carrier (F.Anchor (k + 1)) (k + 1) k.succ_pos hnext
abbrev ownerEquiv := SeparatedSourceLayerCarrier.ownerEquiv P.carrier (F.Anchor (k + 1)) (k + 1)
  k.succ_pos hnext (P.separated hk)
abbrev memberEquiv := SeparatedSourceLayerCarrier.controllerEquiv P.carrier (F.Anchor (k + 1))
  (k + 1) k.succ_pos hnext (P.separated hk)

include hk in
theorem old_not_full (d) :
    (P.nextCarrier hnext).cell (P.old hnext d) ≠ (A, k + 1) :=
  SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ (P.separated hk) d

theorem exists_old {c : Cell _} (hc : (P.nextCarrier hnext).cell c ≠ (A, k + 1)) :
    ∃ d, c = P.old hnext d := by
  obtain := SourceLayerCarrier.old_occurrence _ _ _ k.succ_pos hnext c hc
  grind

def lower (a : F.Anchor (k + 1)) (d : Cell (P.nextCarrier hnext)) : ExtOrd :=
  match SourceLayerCarrier.toOcc P.carrier _ (k + 1) k.succ_pos hnext d with
  | .inl x => P.selected a x
  | .inr _ => ⊥

theorem lower_old (a d) :
    P.lower hnext a (P.old hnext d) = P.selected a d := by
  simp [lower]

def data : ScopedSourcePrefixLayer.Data (P.nextCarrier hnext) (k + 1) F.Field where
  base := SeparatedSourceLayerCarrier.base P.carrier _ (k + 1)
    k.succ_pos hnext (P.separated hk) P.rows
  separated c hc := by
    obtain ⟨d, rfl⟩ := P.exists_old hnext hc
    rw [SourceLayerCarrier.cell_toCell]
    exact P.separated hk d
  grid := sourceGrid ..
  bot_mem := sourceGrid_bot ..
  ceiling := CanonicalFieldLayer.ceiling _ F.Field
  ceiling_mem := sourceGrid_endpoint le_rfl
  grid_bound _ := CanonicalFieldLayer.grid_bound _ _
  grid_visible _ := sourceGrid_visible
  boundary c := ((P.memberEquiv hk hnext).symm c).1
  lower c := P.lower hnext ((P.memberEquiv hk hnext).symm c)
  lower_bound c d _ hd := by
    obtain ⟨x, rfl⟩ := P.exists_old hnext hd
    exact (P.lower_old hnext _ x).trans_le (P.selected_bound _ x)
  lower_lawful c d hg hd := by
    obtain ⟨x, rfl⟩ := P.exists_old hnext hd
    apply (SeparatedSourceLayerCarrier.base_respects_iff _ _ _ _ _ _ P.rows x _).mpr
    simpa only [Function.comp_def, SeparatedSourceLayerCarrier.ownerEquiv_val,
      lower_old, selected, CellScheme.below.mono] using (P.lawful k.le_succ _ _ _ grid_mono ceiling_mono
        ((P.memberEquiv hk hnext).symm c).bound).mono ⟨P.carrier.isPlan.subset_of_mem (P.carrier.scope_mem_plan x), by
        grind [CellScheme.grade, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index]⟩
  grid_agreement p q h hh hag d _ hd := by
    obtain ⟨x, rfl⟩ := P.exists_old hnext hd
    simpa [lower_old] using P.selected_agreement _ _ hh hag x

abbrev nextRows := (P.data hk hnext).rows
abbrev source (a : F.Anchor (k + 1)) := (P.data hk hnext).profile (P.controller hnext a)

theorem source_old (a d) :
    P.source hk hnext a (P.old hnext d) = P.selected a d := by
  rw [source, ScopedSourcePrefixLayer.Data.profile_old _ _ (P.old_not_full hk hnext d)]
  change P.lower hnext ((P.memberEquiv hk hnext).symm (P.memberEquiv hk hnext a)) _ = _
  simp [lower_old]

theorem source_supported (a d) :
    OrbitPrefixSupport.Supported (k + 1) (sourceGrid (k + 1) (Fintype.card F.Field))
      a.1 (P.source hk hnext a d) := by
  by_cases hd : (P.nextCarrier hnext).cell d = (A, k + 1)
  · rw [source, show d = (⟨d, hd⟩ : SourcePrefixLayer.Controller ..).1 from rfl,
      ScopedSourcePrefixLayer.Data.profile_new]
    exact .inr (.inl (cut_mem (sourceGrid_bot ..) ..))
  obtain ⟨x, rfl⟩ := P.exists_old hnext hd
  rw [source_old]
  exact P.supported _ _ _ _ k.le_succ (sourceGrid_endpoint le_rfl) x

theorem source_short (a d) : Short (k + 1) (P.source hk hnext a d) :=
  PairedCoupledSections.supported_short (by grind [CanonicalFieldLayer.grid_short])
    a.short (P.source_supported hk hnext a d)

theorem source_agreement (a b) {h}
    (hh : h ∈ sourceGrid (k + 1) (Fintype.card F.Field)) (hab : Agree a.1 b.1 h) :
    Agree (P.source hk hnext a) (P.source hk hnext b) h := by
  intro d
  by_cases hd : (P.nextCarrier hnext).cell d = (A, k + 1)
  · refine (P.data hk hnext).profile_prefix hh ?_ ⟨d, hd.symm ▸ GradedLe.refl _⟩
    change Agree ((P.memberEquiv hk hnext).symm (P.memberEquiv hk hnext a)).1
      ((P.memberEquiv hk hnext).symm (P.memberEquiv hk hnext b)).1 h
    grind
  obtain ⟨x, rfl⟩ := P.exists_old hnext hd
  simpa [source_old] using P.selected_agreement a b hh hab x

theorem inherited_row (c d) :
    (P.nextRows hk hnext).E (P.old hnext c) (P.ownerEquiv hk hnext c d) = P.rows.E c d := by
  rw [ScopedSourcePrefixLayer.Data.row_old _ (P.old_not_full hk hnext c)]
  exact SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ c d

theorem old_respects (c) (p : Cell _ → ExtOrd) :
    RespectsSemanticsBelow (P.nextRows hk hnext) ((P.nextCarrier hnext).cell (P.old hnext c))
      (fun d => p d.1) ↔
      RespectsSemanticsBelow P.rows (P.carrier.cell c) fun d => p (P.old hnext d.1) := by
  rw [(P.data hk hnext).old_respects_iff (P.old_not_full hk hnext c)]
  exact SeparatedSourceLayerCarrier.base_respects_iff _ _ _ _ _ (P.separated hk) P.rows c _

theorem next_consistent : (P.nextRows hk hnext).IsConsistent := by
  apply (P.data hk hnext).consistent
  intro c hc
  obtain ⟨x, rfl⟩ := P.exists_old hnext hc
  apply (SeparatedSourceLayerCarrier.base_respects_iff _ _ _ _ _ _ P.rows x _).mpr
  rw [show (P.data hk hnext).base.E _ ∘ P.ownerEquiv hk hnext x = P.rows.E x from
    funext (SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ x)]
  exact P.consistent x

theorem next_base_index (d) :
    (P.nextCarrier hnext).cell (P.old hnext (P.baseMap d)) = (base F hA).cell d :=
  (SourceLayerCarrier.cell_toCell ..).trans (P.base_index d)

theorem next_base_respects (c) (p : Cell _ → ExtOrd) :
    RespectsSemanticsBelow (P.nextRows hk hnext)
      ((P.nextCarrier hnext).cell (P.old hnext (P.baseMap c))) (fun d => p d.1) ↔
      RespectsSemanticsBelow (baseRows F hA hB hC) ((base F hA).cell c)
        fun d => p (P.old hnext (P.baseMap d.1)) :=
  (P.old_respects hk hnext _ p).trans (P.base_respects c fun d => p _)

include hk in
theorem next_cases (d : Cell (P.nextCarrier hnext)) :
    (∃ c, d = P.old hnext (P.baseMap c)) ∨ (P.nextCarrier hnext).scope d = A ∧
      2 ≤ (P.nextCarrier hnext).grade d ∧ (P.nextCarrier hnext).grade d ≤ k + 1 := by
  by_cases hd : (P.nextCarrier hnext).cell d = (A, k + 1)
  · simp_all
  obtain ⟨x, rfl⟩ := P.exists_old hnext hd
  have he := SourceLayerCarrier.cell_toCell P.carrier (F.Anchor (k + 1)) _ k.succ_pos hnext
    (.inl x)
  exact (P.cases x).imp (by grind) fun ⟨hs, hl, hu⟩ =>
    ⟨(congrArg Prod.fst he).trans hs, hl.trans_eq (congrArg Prod.snd he).symm,
      (congrArg Prod.snd he).le.trans (hu.trans k.le_succ)⟩

theorem row_source (c : SourcePrefixLayer.Controller ..) (d) :
    (P.nextRows hk hnext).E c.1 d = P.source hk hnext ((P.memberEquiv hk hnext).symm c) d.1 :=
  ((P.data hk hnext).row_new c d).trans (congrArg (fun c => (P.data hk hnext).profile c d.1)
    ((P.memberEquiv hk hnext).apply_symm_apply c).symm)

theorem next_short (c) (hc : (P.nextCarrier hnext).scope c = A)
    (hg : 2 ≤ (P.nextCarrier hnext).grade c)
    (d) :
    Short ((P.nextCarrier hnext).grade c) ((P.nextRows hk hnext).E c d) := by
  by_cases he : (P.nextCarrier hnext).cell c = (A, k + 1)
  · rw [P.row_source hk hnext ⟨c, he⟩ d, show (P.nextCarrier hnext).grade c = k + 1 from
      by simp_all]
    exact P.source_short hk hnext ..
  obtain ⟨x, rfl⟩ := P.exists_old hnext he
  obtain ⟨e, rfl⟩ := (P.ownerEquiv hk hnext x).surjective d
  have hi := SourceLayerCarrier.cell_toCell P.carrier (F.Anchor (k + 1)) _ k.succ_pos hnext
    (.inl x)
  rw [inherited_row, show (P.nextCarrier hnext).grade _ = P.carrier.grade x from
    congrArg Prod.snd hi]
  exact P.higher_short x ((congrArg Prod.fst hi).symm.trans hc)
    (hg.trans_eq (congrArg Prod.snd hi)) e

section Render
variable {j : ℕ} (hj : k + 1 ≤ j) (S) (hS : F.Adm j S) (hp : ∀ d, S d ≠ ⊤)

abbrev nextAnchor : F.Anchor (k + 1) := Source.normalized k.succ_pos hj hS hp

def nextBirth : F.Anchor 1 :=
  P.birth k.le_succ _ (by grind) (nextAnchor hj S hS hp).ne_top

theorem nextBirth_ranks (d) : RelativeLadderLayer.ranks (F.fields 1)
    (P.nextBirth hj S hS hp) d = LadderScalarRendering.fieldRank S d :=
  (P.birth_ranks _ _ _ _ d).trans (ReceivingCatalogueRanks.fieldRank_normalize _ S hp d)

def nextRender (G : Finset ExtOrd) (H : ExtOrd) (d : Cell (P.nextCarrier hnext)) : ExtOrd :=
  PairedSlotDecoder.decode (k + 1) (PairedSlotEncoding.values S) G H
    (P.source hk hnext (nextAnchor hj S hS hp) d)

variable {G : Finset ExtOrd} {H : ExtOrd} (hG : ∀ z ∈ G, SelfVis (k + 1) z)
  (hH : SelfVis (k + 1) H) (hb : ∀ d, S d ≤ H)

include hG hH hb

theorem nextRender_base (d) :
    P.nextRender hk hnext hj S hS hp G H (P.old hnext (P.baseMap d)) =
      RelativeLadderLayer.renderWith I.boundary hA F.field (F.fields 1)
        (P.nextBirth hj S hS hp) S H d := by
  rw [nextRender, source_old]
  exact (congrArg _ (P.render_base k.le_succ _ _ _ grid_mono ceiling_mono
    (nextAnchor hj S hS hp).bound d)).trans (RelativeLadderLayer.renderWith_decode_normalized
      _ _ _ _ _ _ S hp hG hH (decode_reserved_ceiling hH hb) d)

theorem nextRender_base_lawful (c) (hc : (base F hA).grade c ≤ j) :
    RespectsSemanticsBelow (P.nextRows hk hnext)
      ((P.nextCarrier hnext).cell (P.old hnext (P.baseMap c)))
      fun d => P.nextRender hk hnext hj S hS hp G H d.1 := by
  apply (P.next_base_respects hk hnext c _).mpr
  simp [P.nextRender_base hk hnext hj S hS hp hG hH hb]
  exact (RelativeLadderLayer.renderWith_respects I.boundary I.rows hA F.field _ _
    _ S (P.nextBirth_ranks hj S hS hp) hb (F.visible (k.succ_pos.trans_le hj) hS)
    (hH.mono k.succ_pos) (F.lawful hS)).mono
      ⟨(base F hA).isPlan.subset_of_mem ((base F hA).scope_mem_plan c), hc⟩

theorem nextRender_lawful :
    RespectsSemanticsBelow (P.nextRows hk hnext) (A, j)
      fun d => P.nextRender hk hnext hj S hS hp G H d.1 := by
  apply ScopedSourcePrefixLayer.respects_below_of_lower
  intro c
  rcases P.next_cases hk hnext c.1 with ⟨b, he⟩ | ⟨_, _, hu⟩
  · have hb' := by
      simpa only [he, next_base_index] using c.2.2
    rcases c with ⟨c, hc⟩
    obtain rfl := he
    exact P.nextRender_base_lawful hk hnext hj S hS hp hG hH hb b hb'
  refine (map_respects_of_short_or_local ((P.data hk hnext).profile_respects _) (fun d => d.2.2)
    (PairedSlotDecoder.decode_witness hG hH) fun c => ?_).mono
    ⟨by simp_all, hu⟩
  rcases P.next_cases hk hnext c.1 with ⟨b, he⟩ | ⟨hs, hl, _⟩
  · right
    have hb' := by
      simpa only [he, next_base_index] using c.2.2.trans hj
    rcases c with ⟨c, hc⟩
    obtain rfl := he
    exact (P.nextRender_base_lawful hk hnext hj S hS hp hG hH hb b hb').locality
      ⟨_, GradedLe.refl _⟩
  exact .inl (P.next_short hk hnext c.1 hs hl)

theorem nextRender_ceiling (i) (hi : 1 ≤ i) (hik : i ≤ k + 1) :
    ∃ c, (P.nextCarrier hnext).cell c = (A, i) ∧ P.nextRender hk hnext hj S hS hp G H c = H := by
  rcases hik.eq_or_lt with rfl | hil
  · refine ⟨_, (P.controller hnext (nextAnchor hj S hS hp)).2, ?_⟩
    rw [nextRender, source, ScopedSourcePrefixLayer.Data.profile_diagonal]
    exact decode_reserved_ceiling hH hb
  obtain ⟨c, hc, hv⟩ := P.ceiling_at k.le_succ _ _
    _ (grid_mono (X := F.Field)) (by grind [ceiling_mono])
    (nextAnchor hj S hS hp).bound i hi
    (Nat.le_of_lt_succ hil)
  refine ⟨P.old hnext c, (SourceLayerCarrier.cell_toCell ..).trans hc, ?_⟩
  rw [nextRender, source_old]
  exact (congrArg _ hv).trans (decode_reserved_ceiling hH hb)

end Render

/-- The next layer. -/
abbrev successor : Layer F hA hB hC (k + 1) where
  carrier := P.nextCarrier hnext
  rows := P.nextRows hk hnext
  consistent := P.next_consistent hk hnext
  baseMap d := P.old hnext _
  base_mono := (SourceLayerCarrier.old_order ..).comp P.base_mono
  base_index := P.next_base_index hnext
  base_row c d := (P.inherited_row hk hnext _
    ⟨P.baseMap d.1, by simpa only [P.base_index] using d.2⟩).trans (P.base_row c d)
  base_respects := P.next_base_respects hk hnext
  cases := P.next_cases hk hnext
  higher_short := P.next_short hk hnext
  render := P.nextRender hk hnext
  birth := P.nextBirth
  birth_ranks := P.nextBirth_ranks
  render_base := P.nextRender_base hk hnext
  lawful := P.nextRender_lawful hk hnext
  bound _ _ _ _ _ _ hH hb _ := PairedSlotDecoder.decode_le hH (fun _ ha => by
    obtain := PairedSlotEncoding.mem_values.mp ha
    grind) _
  supported _ _ _ _ _ _ _ hl hH _ := PairedSlotDecoder.decode_supported hl hH _
  agreement _ _ _ _ _ hp ht _ _ _ hG hH _ _ hh hhH hab := by
    obtain ⟨e, heG, he, hpe, hqe, hcompare⟩ := exists_common_cut hG hH hH hh hhH hhH hp ht hab
    exact Agree.decode (P.source_agreement hk hnext _ _ heG he)
      (PairedSlotDecoder.decode_witness hG hH).mono (PairedSlotDecoder.decode_witness hG hH).mono
      hpe hqe (by grind)
  ceiling_at := P.nextRender_ceiling hk hnext

end Layer

/-- All layers through a given grade. -/
def build (F : Source I) (hA hB hC) :
    (t : ℕ) → t + 1 ≤ A.card → Layer F hA hB hC (t + 1)
  | 0, _ => first F hA hB hC
  | t + 1, ht => (build F hA hB hC t (Nat.le_of_succ_le ht)).successor t.succ_pos ht

end
end VaughtConjecture.Knight.Padded
