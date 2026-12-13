module

public import VaughtConjecture.Knight.LadderWeightedSuccessor
public import VaughtConjecture.Knight.RelativeLadderTableDecode
public import VaughtConjecture.Knight.OwnerwiseDecoding
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.ReceivingCatalogueRanks
public import VaughtConjecture.Knight.RecursiveRungRendering
public import VaughtConjecture.Knight.GradeCutLayerRows
public import VaughtConjecture.Knight.CanonicalFieldLayer

@[expose] public section

namespace VaughtConjecture.Knight.PaddedLadder
open Transform Value ExtOrd SourcePrefixRows SharpWitnessComposition PairedSlotComparison
noncomputable section

/-- Shared interface for the padded successor/iteration towers (instantiated by both
`LowOnly` and `Growth`). -/
structure Ctx {ι : Type*} [DecidableEq ι] (A : Finset ι) where
  D : CellScheme A
  sem : Semantics D
  hcons : sem.IsConsistent
  hproper : ∀ d : Cell D, D.scope d ≠ A
  hA : 2 ≤ A.card
  Fld : Type
  fintypeFld : Fintype Fld
  field : Cell D → Fld
  State : Type 1
  profile : State → Fld → ExtOrd
  Adm : ℕ → State → Prop
  Anchor : ℕ → Type 1
  fintypeAnchor : ∀ k, Fintype (Anchor k)
  fields : ∀ k, Anchor k → Fld → ExtOrd
  anchor_inv : ∀ k (a : Anchor k), fields k a ∈ CanonicalPairedProfiles.inventory Fld k
  anchor_state : ∀ k, Anchor k → State
  anchor_state_adm : ∀ k (a : Anchor k), Adm k (anchor_state k a)
  anchor_state_prof : ∀ k (a : Anchor k), profile (anchor_state k a) = fields k a
  normAnchor : ∀ {k j : ℕ}, 1 ≤ k → k ≤ j → ∀ S, Adm j S → (∀ d, profile S d ≠ ⊤) → Anchor k
  normAnchor_fields : ∀ {k j : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) S (hS : Adm j S) hp,
    fields k (normAnchor hk hkj S hS hp) = PairedSlotEncoding.normalize k (profile S)
  profile_vis_one : ∀ {j : ℕ}, 1 ≤ j → ∀ {S}, Adm j S → ∀ d, SelfVis 1 (profile S d)
  boundary_lawful : ∀ j S, Adm j S → RespectsSemanticsBelow sem (A, j) (fun d => profile S (field d.1))

attribute [instance] Ctx.fintypeFld Ctx.fintypeAnchor

namespace Ctx
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (C : Ctx A)

include C in
theorem hA_pos : 0 < A.card := by have := C.hA; omega

theorem anchor_proper (k : ℕ) (a : C.Anchor k) (d : C.Fld) : C.fields k a d ≠ ⊤ :=
  (C.anchor_inv k a).2 d

theorem anchor_state_proper (k : ℕ) (a : C.Anchor k) (d : C.Fld) :
    C.profile (C.anchor_state k a) d ≠ ⊤ := by
  rw [C.anchor_state_prof]; exact C.anchor_proper k a d

theorem anchor_bound (k : ℕ) (a : C.Anchor k) (d : C.Fld) :
    C.fields k a d ≤ CanonicalFieldLayer.ceiling k C.Fld :=
  (CanonicalPairedProfiles.inventory_bound _ _ (C.anchor_inv k a) d).trans
    (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; omega) le_rfl))

theorem anchor_short (k : ℕ) (a : C.Anchor k) (d : C.Fld) : Short k (C.fields k a d) :=
  CanonicalPairedProfiles.inventory_short _ _ (C.anchor_inv k a) d

theorem anchor_vis_one {k : ℕ} (hk : 1 ≤ k) (a : C.Anchor k) (d : C.Fld) :
    SelfVis 1 (C.fields k a d) := by
  rw [← C.anchor_state_prof]; exact C.profile_vis_one hk (C.anchor_state_adm k a) d

theorem anchor_lawful (k : ℕ) (a : C.Anchor k) :
    RespectsSemanticsBelow C.sem (A, k) (fun d => C.fields k a (C.field d.1)) := by
  simpa only [C.anchor_state_prof] using C.boundary_lawful k _ (C.anchor_state_adm k a)

def baseAnchor (a : C.Anchor 2) : C.Anchor 1 :=
  C.normAnchor (by decide) (by decide) (C.anchor_state 2 a) (C.anchor_state_adm 2 a)
    (C.anchor_state_proper 2 a)

theorem baseAnchor_fields (a : C.Anchor 2) :
    C.fields 1 (C.baseAnchor a) = PairedSlotEncoding.normalize 1 (C.fields 2 a) := by
  rw [baseAnchor, C.normAnchor_fields, C.anchor_state_prof]

theorem baseAnchor_ranks (a : C.Anchor 2) (d : C.Fld) :
    RelativeLadderLayer.ranks (C.fields 1) (C.baseAnchor a) d =
      LadderScalarRendering.fieldRank (C.fields 2 a) d := by
  change LadderScalarRendering.fieldRank (C.fields 1 (C.baseAnchor a)) d = _
  rw [baseAnchor_fields]
  exact ReceivingCatalogueRanks.fieldRank_normalize 1 _ (C.anchor_proper 2 a) d

/-! ## Grade-two padded successor -/

def input : LadderWeightedSuccessor.Input (X := C.Fld) (Q := C.Anchor 1)
    (U := C.Anchor 2) (V := Empty) C.D where
  sem := C.sem
  proper := C.hproper
  height := C.hA
  field := C.field
  fields := C.fields 1
  birth := C.anchor_lawful 1
  anchor := C.baseAnchor
  upper := C.fields 2
  rank_match := C.baseAnchor_ranks
  incoming := C.anchor_lawful 2
  visible := C.anchor_vis_one (by decide)
  grid := RecursiveRungRendering.grid C.Fld 2
  bot_mem := sourceGrid_bot _ _
  ceiling := RecursiveRungRendering.ceiling C.Fld 2
  ceiling_mem := sourceGrid_endpoint le_rfl
  grid_bound _ hz := CanonicalFieldLayer.grid_bound _ _ hz
  grid_visible _ hz := sourceGrid_visible hz
  bounded := C.anchor_bound 2
  nodeField v := Empty.elim v
  node_visible _ v := Empty.elim v

abbrev carrier := C.input.carrier
abbrev rows := C.input.rows
abbrev source := C.input.source
abbrev old := C.input.old
abbrev leaf (a : C.Anchor 2) := C.input.added (a, none)
abbrev original (d : Cell C.D) := C.old (RelativeLadderLayer.old C.D C.hA_pos d)
abbrev base := C.input.lower
abbrev baseRows := C.input.lowerRows

theorem cell_cases (d : Cell C.carrier) : (∃ x, d = C.old x) ∨ ∃ a, d = C.leaf a := by
  obtain ⟨x, hx⟩ := (SourceLayerCarrier.enumeration C.base
    (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty))
    2 (by decide) C.hA).surjective d
  rcases x with x | ⟨a, v⟩
  · exact Or.inl ⟨x, hx.symm⟩
  · cases v with
    | none => exact Or.inr ⟨a, hx.symm⟩
    | some v => exact Empty.elim v

theorem leaf_index (a : C.Anchor 2) : C.carrier.cell (C.leaf a) = (A, 2) :=
  SourceLayerCarrier.cell_toCell _ _ _ _ _ _

theorem original_index (d : Cell C.D) : C.carrier.cell (C.original d) = C.D.cell d :=
  (SourceLayerCarrier.cell_toCell _ _ _ _ _ _).trans (RelativeLadderLayer.old_index _ _ d)

theorem consistent : C.rows.IsConsistent := C.input.consistent C.hcons

theorem source_lawful (a : C.Anchor 2) :
    RespectsSemanticsBelow C.rows (A, 2) (fun d => C.source a d.1) := C.input.source_lawful a

theorem inherited_row (c : Cell C.base) (d : C.base.below (C.base.cell c)) :
    C.rows.E (C.old c) (SeparatedSourceLayerCarrier.ownerEquiv C.base
      (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty))
      2 (by decide) C.hA C.input.separation c d) = C.baseRows.E c d :=
  C.input.inherited_row c d

theorem original_readback (a : C.Anchor 2) (d : Cell C.D) :
    C.source a (C.original d) = C.fields 2 a (C.field d) := C.input.source_original a d

theorem source_ceiling (a : C.Anchor 2) :
    C.source a (C.leaf a) = RecursiveRungRendering.ceiling C.Fld 2 := C.input.source_parent a

theorem source_prefix (a b : C.Anchor 2) {h : ExtOrd}
    (hh : h ∈ RecursiveRungRendering.grid C.Fld 2)
    (hab : Agree (C.fields 2 a) (C.fields 2 b) h) (d : Cell C.carrier) :
    min (C.source a d) h = min (C.source b d) h := C.input.source_prefix_all a b hh hab d

theorem source_supported (a : C.Anchor 2) (d : Cell C.carrier) :
    OrbitPrefixSupport.Supported 2 (RecursiveRungRendering.grid C.Fld 2 : Set ExtOrd)
      (C.fields 2 a) (C.source a d) := C.input.source_supported_all a d

theorem leaf_row (a : C.Anchor 2) (d : C.carrier.below (C.carrier.cell (C.leaf a))) :
    C.rows.E (C.leaf a) d = C.source a d.1 := by
  have he := WeightedSourcePrefixLayer.row_new C.input.data C.input.weight
    C.input.weight_visible (C.input.controller (a, none)) d
  have hw : C.input.weight (C.input.controller (a, none)) = C.input.ceiling := by
    simp only [LadderWeightedSuccessor.Input.weight,
      LadderWeightedSuccessor.Input.member_controller, LadderWeightedSuccessor.Input.nodeWeight]
  exact he.trans ((congrArg (min (C.source a d.1)) hw).trans (min_eq_left (C.input.source_bound_all a d.1)))

theorem source_leaf (a b : C.Anchor 2) :
    C.source a (C.leaf b) = cut (RecursiveRungRendering.grid C.Fld 2) (C.fields 2 a) (C.fields 2 b) := by
  change WeightedSourcePrefixLayer.master C.input.data C.input.weight
    (C.input.controller (a, none)) (C.input.controller (b, none)).1 = _
  rw [WeightedSourcePrefixLayer.master_new]
  simp only [LadderWeightedSuccessor.Input.data, LadderWeightedSuccessor.Input.member_controller,
    LadderWeightedSuccessor.Input.weight, LadderWeightedSuccessor.Input.nodeWeight]
  exact min_eq_left (cut_le C.input.grid_bound _ _)

theorem base_full_grade (c : Cell C.base) (hc : C.base.scope c = A) : C.base.grade c = 1 := by
  rcases RelativeLadderLayer.cell_cases C.D C.hA_pos c with ⟨d, rfl⟩ | ⟨v, rfl⟩
  · exact False.elim (C.hproper d ((congrArg Prod.fst (RelativeLadderLayer.old_index _ _ d)).symm.trans hc))
  · exact congrArg Prod.snd (RelativeLadderLayer.added_index _ _ v)

/-! ## Grade-two incoming rendering -/

theorem source_short (a : C.Anchor 2) (d : Cell C.carrier) : Short 2 (C.source a d) := by
  rcases C.cell_cases d with ⟨x, rfl⟩ | ⟨b, rfl⟩
  · change Short 2 (C.input.source a (C.input.old x))
    rw [C.input.source_old]
    rcases RelativeLadderLayer.renderWith_supported C.D C.input.one C.field (C.fields 1)
        (C.baseAnchor a) (C.fields 2 a) C.input.ceiling x with hz | ⟨f, hf⟩ | hh
    · exact Or.inl hz
    · exact (congrArg (Short 2) hf).mpr (C.anchor_short 2 a f)
    · exact (congrArg (Short 2) hh).mpr (CanonicalFieldLayer.grid_short 2 C.Fld (sourceGrid_endpoint le_rfl))
  · rw [C.source_leaf]
    exact CanonicalFieldLayer.grid_short 2 C.Fld (cut_mem (sourceGrid_bot _ _) _ _)

section BaseRender
variable {j : ℕ} (hj : 2 ≤ j) (S : C.State) (hS : C.Adm j S) (hp : ∀ d, C.profile S d ≠ ⊤)

def anchor2 : C.Anchor 2 := C.normAnchor (by decide) hj S hS hp

theorem anchor2_fields : C.fields 2 (C.anchor2 hj S hS hp) =
    PairedSlotEncoding.normalize 2 (C.profile S) := C.normAnchor_fields (by decide) hj S hS hp

theorem birth_ranks2 (d : C.Fld) :
    RelativeLadderLayer.ranks (C.fields 1) (C.baseAnchor (C.anchor2 hj S hS hp)) d =
      LadderScalarRendering.fieldRank (C.profile S) d := by
  rw [C.baseAnchor_ranks, C.anchor2_fields]
  exact ReceivingCatalogueRanks.fieldRank_normalize 2 _ hp d

def render2 (G : Finset ExtOrd) (H : ExtOrd) (d : Cell C.carrier) : ExtOrd :=
  PairedSlotDecoder.decode 2 (PairedSlotEncoding.values (C.profile S)) G H
    (C.source (C.anchor2 hj S hS hp) d)

def baseRender2 (H : ExtOrd) : Cell C.base → ExtOrd :=
  RelativeLadderLayer.renderWith C.D C.input.one C.field (C.fields 1)
    (C.baseAnchor (C.anchor2 hj S hS hp)) (C.profile S) H

variable {G : Finset ExtOrd} {H : ExtOrd}

theorem render2_old (hG : ∀ z ∈ G, SelfVis 2 z) (hH : SelfVis 2 H)
    (hb : ∀ d, C.profile S d ≤ H) (d : Cell C.base) :
    C.render2 hj S hS hp G H (C.old d) = C.baseRender2 hj S hS hp H d := by
  have he := congrArg (PairedSlotDecoder.decode 2 (PairedSlotEncoding.values (C.profile S)) G H)
    (C.input.source_old (C.anchor2 hj S hS hp) d)
  refine he.trans ?_
  change PairedSlotDecoder.decode 2 (PairedSlotEncoding.values (C.profile S)) G H
    (RelativeLadderLayer.renderWith C.D C.input.one C.field (C.fields 1)
      (C.baseAnchor (C.anchor2 hj S hS hp)) (C.fields 2 (C.anchor2 hj S hS hp)) C.input.ceiling d) = _
  rw [C.anchor2_fields]
  exact RelativeLadderLayer.renderWith_decode_normalized C.D C.input.one C.field (C.fields 1) 2
    _ (C.profile S) hp hG hH (decode_reserved_ceiling hH hb) d

theorem baseRender2_lawful (hH : SelfVis 2 H) (hb : ∀ d, C.profile S d ≤ H) :
    RespectsSemanticsBelow C.baseRows (A, j) (fun d => C.baseRender2 hj S hS hp H d.1) :=
  RelativeLadderLayer.renderWith_respects C.D C.sem C.input.one C.field (C.fields 1) C.hproper
    _ _ (C.birth_ranks2 hj S hS hp) hb (C.profile_vis_one (by omega) hS)
    (hH.mono (by decide)) (C.boundary_lawful j S hS)

theorem render2_below_old (hG : ∀ z ∈ G, SelfVis 2 z) (hH : SelfVis 2 H)
    (hb : ∀ d, C.profile S d ≤ H) (c : Cell C.base) (hc : GradedLe (C.base.cell c) (A, j)) :
    RespectsSemanticsBelow C.rows (C.carrier.cell (C.old c))
      (fun d => C.render2 hj S hS hp G H d.1) := by
  apply (WeightedSourcePrefixLayer.old_respects_iff C.input.data C.input.weight
    C.input.weight_visible (SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ C.input.separation c)).mpr
  apply (SeparatedSourceLayerCarrier.base_respects_iff C.base
    (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty))
    2 (by decide) C.hA C.input.separation C.baseRows c _).mpr
  simpa only [Function.comp_def, SeparatedSourceLayerCarrier.ownerEquiv_val,
    C.render2_old hj S hS hp hG hH hb, CellScheme.below.mono] using
    (C.baseRender2_lawful hj S hS hp hH hb).mono hc

theorem render2_lawful_two (hG : ∀ z ∈ G, SelfVis 2 z) (hH : SelfVis 2 H)
    (hb : ∀ d, C.profile S d ≤ H) :
    RespectsSemanticsBelow C.rows (A, 2) (fun d => C.render2 hj S hS hp G H d.1) := by
  let a := C.anchor2 hj S hS hp
  have hr := C.source_lawful a
  have hν := PairedSlotDecoder.decode_witness (S := PairedSlotEncoding.values (C.profile S)) hG hH
  refine ⟨fun d => (congrArg _ (hr.orderly d)).trans
      (hν.clause5 _ _ (le_top.trans_eq (gTop_of_le d.2.2).symm) _ le_rfl), ?_,
    fun c t hs hg => let ⟨w, hw, hle⟩ := hr.availability c t hs hg; ⟨w, hw, hν.mono hle⟩⟩
  intro ⟨c, h⟩
  rcases C.cell_cases c with ⟨x, rfl⟩ | ⟨b, rfl⟩
  · have hg : C.base.grade x ≤ 2 := by
      simpa only [CellScheme.grade, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using h.2
    exact (C.render2_below_old hj S hS hp hG hH hb x
      ⟨C.base.isPlan.subset_of_mem (C.base.scope_mem_plan x), hg.trans hj⟩).locality
      ⟨C.old x, GradedLe.refl _⟩
  · exact map_capped_locality
      (grade := fun d : C.carrier.below (C.carrier.cell (C.leaf b)) => C.carrier.grade d.1)
      (E := C.rows.E (C.leaf b)) (c := ⟨C.leaf b, GradedLe.refl _⟩) (p := fun d => C.source a d.1)
      (fun d => d.2.2) (by simp only [CellScheme.grade, leaf_index, le_refl])
      (fun d => by simpa only [CellScheme.grade, leaf_index, leaf_row] using C.source_short b d.1)
      (hr.orderly ⟨C.leaf b, h⟩).symm (hr.locality ⟨C.leaf b, h⟩) hν

theorem render2_lawful (hG : ∀ z ∈ G, SelfVis 2 z) (hH : SelfVis 2 H)
    (hb : ∀ d, C.profile S d ≤ H) :
    RespectsSemanticsBelow C.rows (A, j) (fun d => C.render2 hj S hS hp G H d.1) := by
  apply SourcePrefixLayer.respects_below_of_lower
  intro ⟨c, hc⟩
  rcases C.cell_cases c with ⟨x, rfl⟩ | ⟨a, rfl⟩
  · exact C.render2_below_old hj S hS hp hG hH hb x
      (by simpa only [SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using hc)
  · exact GradeCutLayerRows.cast_respects _ _ (C.leaf_index a).symm
      (C.render2_lawful_two hj S hS hp hG hH hb)

theorem render2_bound (hH : SelfVis 2 H) (hb : ∀ d, C.profile S d ≤ H) (d : Cell C.carrier) :
    C.render2 hj S hS hp G H d ≤ H := by
  apply PairedSlotDecoder.decode_le hH
  intro _ hv
  obtain ⟨x, hx⟩ := PairedSlotEncoding.mem_values.mp hv
  simpa only [hx] using hb x

theorem render2_supported {l : ℕ} (hl : 2 ≤ l) (hH : H ∈ G) (d : Cell C.carrier) :
    OrbitPrefixSupport.Supported l (G : Set ExtOrd) (C.profile S) (C.render2 hj S hS hp G H d) :=
  PairedSlotDecoder.decode_supported hl hH _

theorem render2_prefix {T : C.State} (hT : C.Adm j T) (ht : ∀ d, C.profile T d ≠ ⊤)
    {h : ExtOrd} (hG : ∀ z ∈ G, SelfVis 2 z) (hH : SelfVis 2 H) (hh : h ∈ G) (hhH : h ≤ H)
    (hag : Agree (C.profile S) (C.profile T) h) :
    Agree (C.render2 hj S hS hp G H) (C.render2 hj T hT ht G H) h := by
  obtain ⟨e, heG, he, hpe, hqe, hcompare⟩ := exists_common_cut hG hH hH hh hhH hhH hp ht hag
  have hs := C.source_prefix (C.anchor2 hj S hS hp) (C.anchor2 hj T hT ht) heG
    (by rw [C.anchor2_fields, C.anchor2_fields]; exact he)
  exact Agree.decode hs (PairedSlotDecoder.decode_witness hG hH).mono
    (PairedSlotDecoder.decode_witness hG hH).mono hpe hqe (fun _ _ => hcompare _)

theorem render2_ceiling (hH : SelfVis 2 H) (hb : ∀ d, C.profile S d ≤ H) :
    C.render2 hj S hS hp G H (C.leaf (C.anchor2 hj S hS hp)) = H := by
  unfold render2; rw [C.source_ceiling]; exact decode_reserved_ceiling hH hb

theorem render2_base_ceiling (hG : ∀ z ∈ G, SelfVis 2 z) (hH : SelfVis 2 H)
    (hb : ∀ d, C.profile S d ≤ H) :
    ∃ c : Cell C.carrier, C.carrier.cell c = (A, 1) ∧ C.render2 hj S hS hp G H c = H := by
  let a := C.baseAnchor (C.anchor2 hj S hS hp)
  let v := SupportLadderRows.leaf (H := RelativeLadderLayer.rungs (X := C.Fld))
    (X := C.Fld) (by unfold RelativeLadderLayer.rungs; omega) a
  let c := RelativeLadderLayer.added C.D C.input.one v
  refine ⟨C.old c, (SourceLayerCarrier.cell_toCell _ _ _ _ _ _).trans
    (RelativeLadderLayer.added_index C.D C.input.one v), ?_⟩
  rw [C.render2_old hj S hS hp hG hH hb]
  change LadderScalarRendering.level (LadderScalarRendering.values (C.profile S)) H
    (RelativeLadderLayer.rankIndex C.D C.input.one C.field (C.fields 1) a c) = H
  rw [RelativeLadderLayer.rankIndex_added, SupportLadderRows.index_leaf,
    FiniteProfileControllers.cut_refl]
  exact ite_eq_left (by have := LadderScalarRendering.values_card_le (C.profile S); unfold RelativeLadderLayer.rungs; omega)

end BaseRender

end Ctx

/-! ## Inductive Layer contract -/

structure Layer {ι : Type*} [DecidableEq ι] {A : Finset ι} (C : Ctx A) (k : ℕ) where
  carrier : CellScheme A
  rows : Semantics carrier
  consistent : rows.IsConsistent
  baseMap : Cell C.base → Cell carrier
  base_mono : StrictMono baseMap
  base_index : ∀ c, carrier.cell (baseMap c) = C.base.cell c
  base_row : ∀ c (d : C.base.below (C.base.cell c)),
    rows.E (baseMap c) ⟨baseMap d.1, by simpa only [base_index] using d.2⟩ = C.baseRows.E c d
  base_respects : ∀ c (p : Cell carrier → ExtOrd),
    RespectsSemanticsBelow rows (carrier.cell (baseMap c)) (fun d => p d.1) ↔
      RespectsSemanticsBelow C.baseRows (C.base.cell c) (fun d => p (baseMap d.1))
  cases : ∀ d, (∃ c, d = baseMap c) ∨
    carrier.scope d = A ∧ 2 ≤ carrier.grade d ∧ carrier.grade d ≤ k
  higher_short : ∀ c, carrier.scope c = A → 2 ≤ carrier.grade c →
    ∀ d : carrier.below (carrier.cell c), Short (carrier.grade c) (rows.E c d)
  render : ∀ {j : ℕ}, k ≤ j → ∀ S : C.State, C.Adm j S → (∀ d, C.profile S d ≠ ⊤) →
    Finset ExtOrd → ExtOrd → Cell carrier → ExtOrd
  birth : ∀ {j : ℕ}, k ≤ j → ∀ S : C.State, C.Adm j S → (∀ d, C.profile S d ≠ ⊤) → C.Anchor 1
  birth_ranks : ∀ {j} (hj : k ≤ j) S hS hp d,
    RelativeLadderLayer.ranks (C.fields 1) (birth hj S hS hp) d =
      LadderScalarRendering.fieldRank (C.profile S) d
  render_base : ∀ {j} (hj : k ≤ j) S hS hp {G H},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → (∀ d, C.profile S d ≤ H) → ∀ d,
    render hj S hS hp G H (baseMap d) =
      RelativeLadderLayer.renderWith C.D C.hA_pos
        C.field (C.fields 1) (birth hj S hS hp) (C.profile S) H d
  lawful : ∀ {j} (hj : k ≤ j) S hS hp {G H},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → (∀ d, C.profile S d ≤ H) →
      RespectsSemanticsBelow rows (A, j) (fun d => render hj S hS hp G H d.1)
  bound : ∀ {j} (hj : k ≤ j) S hS hp {G H},
    SelfVis k H → (∀ d, C.profile S d ≤ H) → ∀ d, render hj S hS hp G H d ≤ H
  supported : ∀ {j} (hj : k ≤ j) S hS hp {G : Finset ExtOrd} {H : ExtOrd} {l : ℕ},
    k ≤ l → H ∈ G → ∀ d,
    OrbitPrefixSupport.Supported l (G : Set ExtOrd) (C.profile S) (render hj S hS hp G H d)
  agreement : ∀ {j} (hj : k ≤ j) S T hS hT hp ht {G H h},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → h ∈ G → h ≤ H →
    Agree (C.profile S) (C.profile T) h → Agree (render hj S hS hp G H) (render hj T hT ht G H) h
  ceiling_at : ∀ {j} (hj : k ≤ j) S hS hp {G H},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → (∀ d, C.profile S d ≤ H) →
    ∀ i, 1 ≤ i → i ≤ k → ∃ c, carrier.cell c = (A, i) ∧ render hj S hS hp G H c = H

namespace Layer
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {C : Ctx A} {k : ℕ} (P : Layer C k)

theorem full_grade (hk : 1 ≤ k) (d : Cell P.carrier) (hd : P.carrier.scope d = A) :
    P.carrier.grade d ≤ k := by
  rcases P.cases d with ⟨c, rfl⟩ | ⟨_, _, hg⟩
  · exact (congrArg Prod.snd (P.base_index c)).le.trans
      ((C.base_full_grade c ((congrArg Prod.fst (P.base_index c)).symm.trans hd)).le.trans hk)
  · exact hg

theorem separated (hk : 1 ≤ k) (d : Cell P.carrier) :
    ¬ GradedLe (A, k + 1) (P.carrier.cell d) := fun hd => by
  have hg := P.full_grade hk d (Finset.Subset.antisymm
    (P.carrier.isPlan.subset_of_mem (P.carrier.scope_mem_plan d)) hd.1)
  have hk' : k + 1 ≤ P.carrier.grade d := hd.2
  omega

theorem original_readback {j : ℕ} (hj : k ≤ j) (S : C.State) (hS : C.Adm j S)
    (hp : ∀ d, C.profile S d ≠ ⊤) {G H} (hG : ∀ z ∈ G, SelfVis k z) (hH : SelfVis k H)
    (hb : ∀ d, C.profile S d ≤ H) (d : Cell C.D) :
    P.render hj S hS hp G H (P.baseMap (RelativeLadderLayer.old C.D C.hA_pos d)) =
      C.profile S (C.field d) := by
  rw [P.render_base hj S hS hp hG hH hb]
  exact RelativeLadderLayer.renderWith_old C.D C.hA_pos C.field (C.fields 1) _ _ _
    (P.birth_ranks hj S hS hp) d

/-! ## Step rows and step rendering -/

abbrev stepGrid (_P : Layer C k) := sourceGrid (k + 1) (Fintype.card C.Fld)
abbrev stepCeiling (_P : Layer C k) := CanonicalFieldLayer.ceiling (k + 1) C.Fld

def selected (a : C.Anchor (k + 1)) : Cell P.carrier → ExtOrd :=
  P.render (Nat.le_succ k) (C.anchor_state (k + 1) a) (C.anchor_state_adm (k + 1) a)
    (C.anchor_state_proper (k + 1) a) P.stepGrid P.stepCeiling

theorem selected_lawful (a : C.Anchor (k + 1)) :
    RespectsSemanticsBelow P.rows (A, k + 1) (fun d => P.selected a d.1) :=
  P.lawful (Nat.le_succ k) _ _ _ (fun _ hz => (sourceGrid_visible hz).mono (Nat.le_succ k))
    ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
    (fun d => by rw [C.anchor_state_prof]; exact C.anchor_bound (k + 1) a d)

theorem selected_bound (a : C.Anchor (k + 1)) (d : Cell P.carrier) :
    P.selected a d ≤ P.stepCeiling :=
  P.bound (Nat.le_succ k) _ _ _
    ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
    (fun f => by rw [C.anchor_state_prof]; exact C.anchor_bound (k + 1) a f) d

theorem selected_supported (a : C.Anchor (k + 1)) (d : Cell P.carrier) :
    OrbitPrefixSupport.Supported (k + 1) (P.stepGrid : Set ExtOrd) (C.fields (k + 1) a)
      (P.selected a d) := by
  simpa only [selected, C.anchor_state_prof] using P.supported (Nat.le_succ k)
    (C.anchor_state (k + 1) a) (C.anchor_state_adm (k + 1) a) (C.anchor_state_proper (k + 1) a)
    (Nat.le_succ k) (G := P.stepGrid) (H := P.stepCeiling) (sourceGrid_endpoint le_rfl) d

theorem selected_agreement (a b : C.Anchor (k + 1)) {h : ExtOrd}
    (hh : h ∈ P.stepGrid) (hab : Agree (C.fields (k + 1) a) (C.fields (k + 1) b) h) :
    Agree (P.selected a) (P.selected b) h :=
  P.agreement (Nat.le_succ k) _ _ _ _ _ _
    (fun _ hz => (sourceGrid_visible hz).mono (Nat.le_succ k))
    ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
    hh (CanonicalFieldLayer.grid_bound _ _ hh) (by simpa only [C.anchor_state_prof] using hab)

section Step
variable (hk : 2 ≤ k) (hnext : k + 1 ≤ A.card)

abbrev stepCarrier := SourceLayerCarrier.scheme P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext
abbrev stepOld (d : Cell P.carrier) :=
  SourceLayerCarrier.toCell P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext (.inl d)
abbrev stepController :=
  SourceLayerCarrier.controller P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext
abbrev stepOwnerEquiv := SeparatedSourceLayerCarrier.ownerEquiv P.carrier (C.Anchor (k + 1))
  (k + 1) (Nat.succ_pos k) hnext (P.separated (by omega))
abbrev stepMember := (SeparatedSourceLayerCarrier.controllerEquiv P.carrier (C.Anchor (k + 1))
  (k + 1) (Nat.succ_pos k) hnext (P.separated (by omega))).symm

theorem stepMember_controller (a : C.Anchor (k + 1)) :
    P.stepMember hk hnext (P.stepController hnext a) = a :=
  (SeparatedSourceLayerCarrier.controllerEquiv _ _ _ _ _ _).symm_apply_apply a

def stepLower (a : C.Anchor (k + 1)) (d : Cell (P.stepCarrier hnext)) : ExtOrd :=
  match SourceLayerCarrier.toOcc P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext d with
  | .inl x => P.selected a x
  | .inr _ => ⊥

theorem stepLower_old (a : C.Anchor (k + 1)) (d : Cell P.carrier) :
    P.stepLower hnext a (P.stepOld hnext d) = P.selected a d := by
  simp only [stepLower, stepOld, SourceLayerCarrier.toOcc_toCell]

include hk in
theorem stepOld_not_full (d : Cell P.carrier) :
    (P.stepCarrier hnext).cell (P.stepOld hnext d) ≠ (A, k + 1) :=
  SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ (P.separated (by omega)) d

def stepData : SourcePrefixLayer.Data (P.stepCarrier hnext) (k + 1) C.Fld where
  base := SeparatedSourceLayerCarrier.base P.carrier (C.Anchor (k + 1)) (k + 1)
    (Nat.succ_pos k) hnext (P.separated (by omega)) P.rows
  separated c hc := by
    obtain ⟨d, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c hc
    rw [SourceLayerCarrier.cell_toCell]; exact P.separated (by omega) d
  grid := P.stepGrid
  bot_mem := sourceGrid_bot _ _
  ceiling := P.stepCeiling
  ceiling_mem := sourceGrid_endpoint le_rfl
  grid_bound _ hh := CanonicalFieldLayer.grid_bound _ _ hh
  grid_visible _ hh := sourceGrid_visible hh
  boundary c := C.fields (k + 1) (P.stepMember hk hnext c)
  lower c := P.stepLower hnext (P.stepMember hk hnext c)
  lower_bound c d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    rw [P.stepLower_old]; exact P.selected_bound _ x
  lower_lawful c d hg hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    apply (SeparatedSourceLayerCarrier.base_respects_iff P.carrier (C.Anchor (k + 1))
      (k + 1) (Nat.succ_pos k) hnext (P.separated (by omega)) P.rows x _).mpr
    have hx : GradedLe (P.carrier.cell x) (A, k + 1) :=
      ⟨P.carrier.isPlan.subset_of_mem (P.carrier.scope_mem_plan x), by
        simpa only [CellScheme.grade, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index] using hg⟩
    simpa only [Function.comp_def, SeparatedSourceLayerCarrier.ownerEquiv_val,
      stepLower_old, CellScheme.below.mono] using (P.selected_lawful _).mono hx
  grid_agreement _ _ _ hh hag d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    simpa only [stepLower_old] using P.selected_agreement _ _ hh hag x

abbrev stepRows := (P.stepData hk hnext).rows
abbrev stepSource (a : C.Anchor (k + 1)) := (P.stepData hk hnext).profile (P.stepController hnext a)

theorem stepSource_old (a : C.Anchor (k + 1)) (d : Cell P.carrier) :
    P.stepSource hk hnext a (P.stepOld hnext d) = P.selected a d := by
  rw [stepSource, SourcePrefixLayer.Data.profile_old _ _ (P.stepOld_not_full hk hnext d)]
  change P.stepLower hnext (P.stepMember hk hnext (P.stepController hnext a)) _ = _
  rw [P.stepMember_controller, P.stepLower_old]

theorem stepSource_new (a b : C.Anchor (k + 1)) :
    P.stepSource hk hnext a (P.stepController hnext b).1 =
      cut P.stepGrid (C.fields (k + 1) a) (C.fields (k + 1) b) := by
  change (P.stepData hk hnext).profile _ _ = _
  rw [SourcePrefixLayer.Data.profile_new]
  simp only [stepData, stepMember_controller]

theorem stepSource_lawful (a : C.Anchor (k + 1)) :
    RespectsSemanticsBelow (P.stepRows hk hnext) (A, k + 1) (fun d => P.stepSource hk hnext a d.1) :=
  (P.stepData hk hnext).profile_respects _

theorem stepSource_supported (a : C.Anchor (k + 1)) (d : Cell (P.stepCarrier hnext)) :
    OrbitPrefixSupport.Supported (k + 1) (P.stepGrid : Set ExtOrd) (C.fields (k + 1) a)
      (P.stepSource hk hnext a d) := by
  by_cases hd : (P.stepCarrier hnext).cell d = (A, k + 1)
  · change OrbitPrefixSupport.Supported _ _ _ ((P.stepData hk hnext).profile _ d)
    rw [show d = (⟨d, hd⟩ : SourcePrefixLayer.Controller _ (k + 1)).1 from rfl,
      SourcePrefixLayer.Data.profile_new]
    exact Or.inr (Or.inl (cut_mem (sourceGrid_bot _ _) _ _))
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    rw [P.stepSource_old]; exact P.selected_supported a x

theorem stepSource_short (a : C.Anchor (k + 1)) (d : Cell (P.stepCarrier hnext)) :
    Short (k + 1) (P.stepSource hk hnext a d) :=
  CanonicalFieldLayer.supported_short (fun _ hh => CanonicalFieldLayer.grid_short _ _ hh)
    (C.anchor_short (k + 1) a) (P.stepSource_supported hk hnext a d)

theorem stepSource_bound (a : C.Anchor (k + 1)) (d : Cell (P.stepCarrier hnext)) :
    P.stepSource hk hnext a d ≤ P.stepCeiling := by
  by_cases hd : (P.stepCarrier hnext).cell d = (A, k + 1)
  · exact (P.stepData hk hnext).profile_bound _ d (congrArg Prod.snd hd).le
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    rw [P.stepSource_old]; exact P.selected_bound a x

theorem stepSource_agreement (a b : C.Anchor (k + 1)) {h : ExtOrd}
    (hh : h ∈ P.stepGrid) (hab : Agree (C.fields (k + 1) a) (C.fields (k + 1) b) h) :
    Agree (P.stepSource hk hnext a) (P.stepSource hk hnext b) h := fun d => by
  by_cases hd : (P.stepCarrier hnext).cell d = (A, k + 1)
  · exact (P.stepData hk hnext).profile_prefix hh
      (by simpa only [stepData, stepMember_controller] using hab) ⟨d, hd.symm ▸ GradedLe.refl _⟩
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    simpa only [stepSource_old] using P.selected_agreement a b hh hab x

theorem stepInherited_row (c : Cell P.carrier) (d : P.carrier.below (P.carrier.cell c)) :
    (P.stepRows hk hnext).E (P.stepOld hnext c) (P.stepOwnerEquiv hk hnext c d) = P.rows.E c d := by
  rw [SourcePrefixLayer.Data.row_old _ (P.stepOld_not_full hk hnext c)]
  exact SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ c d

theorem stepOld_respects (c : Cell P.carrier) (p : Cell (P.stepCarrier hnext) → ExtOrd) :
    RespectsSemanticsBelow (P.stepRows hk hnext) ((P.stepCarrier hnext).cell (P.stepOld hnext c))
      (fun d => p d.1) ↔
      RespectsSemanticsBelow P.rows (P.carrier.cell c) (fun d => p (P.stepOld hnext d.1)) := by
  rw [(P.stepData hk hnext).old_respects_iff (P.stepOld_not_full hk hnext c)]
  exact SeparatedSourceLayerCarrier.base_respects_iff P.carrier (C.Anchor (k + 1))
    (k + 1) (Nat.succ_pos k) hnext (P.separated (by omega)) P.rows c _

theorem stepConsistent : (P.stepRows hk hnext).IsConsistent := by
  apply (P.stepData hk hnext).consistent
  intro c hc
  obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c hc
  apply (SeparatedSourceLayerCarrier.base_respects_iff P.carrier (C.Anchor (k + 1))
    (k + 1) (Nat.succ_pos k) hnext (P.separated (by omega)) P.rows x _).mpr
  have he : (P.stepData hk hnext).base.E (P.stepOld hnext x) ∘ P.stepOwnerEquiv hk hnext x = P.rows.E x :=
    funext (SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ x)
  rw [he]; exact P.consistent x

abbrev stepBaseMap (d : Cell C.base) := P.stepOld hnext (P.baseMap d)

theorem stepBase_index (d : Cell C.base) :
    (P.stepCarrier hnext).cell (P.stepBaseMap hnext d) = C.base.cell d :=
  (SourceLayerCarrier.cell_toCell _ _ _ _ _ _).trans (P.base_index d)

theorem stepBase_row (c : Cell C.base) (d : C.base.below (C.base.cell c)) :
    (P.stepRows hk hnext).E (P.stepBaseMap hnext c)
      ⟨P.stepBaseMap hnext d.1, by simpa only [stepBase_index] using d.2⟩ = C.baseRows.E c d :=
  (P.stepInherited_row hk hnext (P.baseMap c)
    ⟨P.baseMap d.1, by simpa only [P.base_index] using d.2⟩).trans (P.base_row c d)

theorem stepBase_respects (c : Cell C.base) (p : Cell (P.stepCarrier hnext) → ExtOrd) :
    RespectsSemanticsBelow (P.stepRows hk hnext)
      ((P.stepCarrier hnext).cell (P.stepBaseMap hnext c)) (fun d => p d.1) ↔
      RespectsSemanticsBelow C.baseRows (C.base.cell c) (fun d => p (P.stepBaseMap hnext d.1)) :=
  (P.stepOld_respects hk hnext (P.baseMap c) p).trans
    (P.base_respects c (fun d => p (P.stepOld hnext d)))

include hk in
theorem stepCell_cases (d : Cell (P.stepCarrier hnext)) :
    (∃ c, d = P.stepBaseMap hnext c) ∨
      (P.stepCarrier hnext).scope d = A ∧ 2 ≤ (P.stepCarrier hnext).grade d ∧
        (P.stepCarrier hnext).grade d ≤ k + 1 := by
  obtain ⟨x, rfl⟩ := (SourceLayerCarrier.enumeration P.carrier (C.Anchor (k + 1))
    (k + 1) (Nat.succ_pos k) hnext).surjective d
  rcases x with x | a
  · rcases P.cases x with ⟨c, rfl⟩ | ⟨hs, hl, hu⟩
    · exact Or.inl ⟨c, rfl⟩
    · have he := SourceLayerCarrier.cell_toCell P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext (.inl x)
      exact Or.inr ⟨(congrArg Prod.fst he).trans hs, hl.trans_eq (congrArg Prod.snd he).symm,
        (congrArg Prod.snd he).le.trans (hu.trans (Nat.le_succ k))⟩
  · have he := SourceLayerCarrier.cell_toCell P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext (.inr a)
    exact Or.inr ⟨congrArg Prod.fst he,
      (Nat.le_succ k |>.trans' hk).trans_eq (congrArg Prod.snd he).symm,
      (congrArg Prod.snd he).le⟩

theorem stepHigher_short (c : Cell (P.stepCarrier hnext))
    (hc : (P.stepCarrier hnext).scope c = A) (hg : 2 ≤ (P.stepCarrier hnext).grade c)
    (d : (P.stepCarrier hnext).below ((P.stepCarrier hnext).cell c)) :
    Short ((P.stepCarrier hnext).grade c) ((P.stepRows hk hnext).E c d) := by
  by_cases he : (P.stepCarrier hnext).cell c = (A, k + 1)
  · let a := P.stepMember hk hnext ⟨c, he⟩
    have ha : P.stepController hnext a = ⟨c, he⟩ :=
      (SeparatedSourceLayerCarrier.controllerEquiv _ _ _ _ _ _).apply_symm_apply _
    rw [(P.stepData hk hnext).row_new ⟨c, he⟩ d,
      show (P.stepCarrier hnext).grade c = k + 1 from congrArg Prod.snd he]
    simpa only [stepSource, ha] using P.stepSource_short hk hnext a d.1
  · obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c he
    obtain ⟨e, rfl⟩ := (P.stepOwnerEquiv hk hnext x).surjective d
    rw [P.stepInherited_row]
    have hi := SourceLayerCarrier.cell_toCell P.carrier (C.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext (.inl x)
    change Short ((P.stepCarrier hnext).grade (P.stepOld hnext x)) _
    rw [show (P.stepCarrier hnext).grade (P.stepOld hnext x) = P.carrier.grade x from congrArg Prod.snd hi]
    exact P.higher_short x ((congrArg Prod.fst hi).symm.trans hc) (hg.trans_eq (congrArg Prod.snd hi)) e

section StepRender
variable {j : ℕ} (hj : k + 1 ≤ j) (S : C.State) (hS : C.Adm j S) (hp : ∀ d, C.profile S d ≠ ⊤)

def stepBirth : C.Anchor 1 :=
  P.birth (Nat.le_succ k) (C.anchor_state (k + 1) (C.normAnchor (Nat.succ_pos k) hj S hS hp))
    (C.anchor_state_adm _ _) (C.anchor_state_proper _ _)

theorem stepBirth_ranks (d : C.Fld) :
    RelativeLadderLayer.ranks (C.fields 1) (P.stepBirth hj S hS hp) d =
      LadderScalarRendering.fieldRank (C.profile S) d := by
  rw [stepBirth, P.birth_ranks, C.anchor_state_prof, C.normAnchor_fields]
  exact ReceivingCatalogueRanks.fieldRank_normalize (k + 1) _ hp d

def stepRender (G : Finset ExtOrd) (H : ExtOrd) (d : Cell (P.stepCarrier hnext)) : ExtOrd :=
  PairedSlotDecoder.decode (k + 1) (PairedSlotEncoding.values (C.profile S)) G H
    (P.stepSource hk hnext (C.normAnchor (Nat.succ_pos k) hj S hS hp) d)

variable {G : Finset ExtOrd} {H : ExtOrd}

theorem stepRender_base (hG : ∀ z ∈ G, SelfVis (k + 1) z) (hH : SelfVis (k + 1) H)
    (hb : ∀ d, C.profile S d ≤ H) (d : Cell C.base) :
    P.stepRender hk hnext hj S hS hp G H (P.stepBaseMap hnext d) =
      RelativeLadderLayer.renderWith C.D C.hA_pos
        C.field (C.fields 1) (P.stepBirth hj S hS hp) (C.profile S) H d := by
  unfold stepRender stepBaseMap
  rw [P.stepSource_old]
  unfold selected
  have he := P.render_base (Nat.le_succ k) _ (C.anchor_state_adm (k + 1) (C.normAnchor (Nat.succ_pos k) hj S hS hp))
    (C.anchor_state_proper _ _) (G := P.stepGrid) (H := P.stepCeiling)
    (fun _ hz => (sourceGrid_visible hz).mono (Nat.le_succ k))
    ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
    (fun f => by rw [C.anchor_state_prof]; exact C.anchor_bound (k + 1) _ f) d
  refine (congrArg _ he).trans ?_
  change PairedSlotDecoder.decode (k + 1) (PairedSlotEncoding.values (C.profile S)) G H
    (RelativeLadderLayer.renderWith C.D C.hA_pos C.field (C.fields 1)
      (P.stepBirth hj S hS hp) (C.profile (C.anchor_state (k + 1) (C.normAnchor (Nat.succ_pos k) hj S hS hp)))
      P.stepCeiling d) = _
  rw [C.anchor_state_prof, C.normAnchor_fields]
  exact RelativeLadderLayer.renderWith_decode_normalized C.D C.hA_pos C.field (C.fields 1)
    (k + 1) _ (C.profile S) hp hG hH (decode_reserved_ceiling hH hb) d

theorem stepRender_base_lawful (hG : ∀ z ∈ G, SelfVis (k + 1) z) (hH : SelfVis (k + 1) H)
    (hb : ∀ d, C.profile S d ≤ H) (c : Cell C.base) (hc : C.base.grade c ≤ j) :
    RespectsSemanticsBelow (P.stepRows hk hnext)
      ((P.stepCarrier hnext).cell (P.stepBaseMap hnext c))
      (fun d => P.stepRender hk hnext hj S hS hp G H d.1) := by
  apply (P.stepBase_respects hk hnext c _).mpr
  simp only [P.stepRender_base hk hnext hj S hS hp hG hH hb]
  exact (RelativeLadderLayer.renderWith_respects C.D C.sem C.hA_pos
    C.field (C.fields 1) C.hproper (P.stepBirth hj S hS hp) (C.profile S)
    (P.stepBirth_ranks hj S hS hp) hb (C.profile_vis_one (by omega) hS)
    (hH.mono (Nat.succ_pos k)) (C.boundary_lawful j S hS)).mono
    ⟨C.base.isPlan.subset_of_mem (C.base.scope_mem_plan c), hc⟩

theorem stepRender_native_lawful (hG : ∀ z ∈ G, SelfVis (k + 1) z) (hH : SelfVis (k + 1) H)
    (hb : ∀ d, C.profile S d ≤ H) :
    RespectsSemanticsBelow (P.stepRows hk hnext) (A, k + 1)
      (fun d => P.stepRender hk hnext hj S hS hp G H d.1) := by
  apply map_respects_of_short_or_local (P.stepSource_lawful hk hnext (C.normAnchor (Nat.succ_pos k) hj S hS hp))
    (fun d => d.2.2) (PairedSlotDecoder.decode_witness (S := PairedSlotEncoding.values (C.profile S)) hG hH)
  intro ⟨c, hc⟩
  rcases P.stepCell_cases hk hnext c with ⟨b, rfl⟩ | ⟨hs, hl, _⟩
  · right
    have hb' : C.base.grade b ≤ j := by
      simpa only [CellScheme.grade, stepBase_index] using hc.2.trans hj
    exact (P.stepRender_base_lawful hk hnext hj S hS hp hG hH hb b hb').locality
      ⟨P.stepBaseMap hnext b, GradedLe.refl _⟩
  · exact Or.inl (P.stepHigher_short hk hnext c hs hl)

theorem stepRender_lawful (hG : ∀ z ∈ G, SelfVis (k + 1) z) (hH : SelfVis (k + 1) H)
    (hb : ∀ d, C.profile S d ≤ H) :
    RespectsSemanticsBelow (P.stepRows hk hnext) (A, j)
      (fun d => P.stepRender hk hnext hj S hS hp G H d.1) := by
  apply SourcePrefixLayer.respects_below_of_lower
  intro ⟨c, hc⟩
  rcases P.stepCell_cases hk hnext c with ⟨b, rfl⟩ | ⟨_, _, hu⟩
  · exact P.stepRender_base_lawful hk hnext hj S hS hp hG hH hb b
      (by simpa only [CellScheme.grade, stepBase_index] using hc.2)
  · exact (P.stepRender_native_lawful hk hnext hj S hS hp hG hH hb).mono
      ⟨(P.stepCarrier hnext).isPlan.subset_of_mem ((P.stepCarrier hnext).scope_mem_plan c), hu⟩

theorem stepRender_bound (hH : SelfVis (k + 1) H) (hb : ∀ d, C.profile S d ≤ H)
    (d : Cell (P.stepCarrier hnext)) : P.stepRender hk hnext hj S hS hp G H d ≤ H := by
  apply PairedSlotDecoder.decode_le hH
  intro _ ha
  obtain ⟨f, hf⟩ := PairedSlotEncoding.mem_values.mp ha
  simpa only [hf] using hb f

theorem stepRender_supported {l : ℕ} (hl : k + 1 ≤ l) (hH : H ∈ G)
    (d : Cell (P.stepCarrier hnext)) :
    OrbitPrefixSupport.Supported l (G : Set ExtOrd) (C.profile S)
      (P.stepRender hk hnext hj S hS hp G H d) :=
  PairedSlotDecoder.decode_supported hl hH _

theorem stepRender_agreement {T : C.State} (hT : C.Adm j T) (ht : ∀ d, C.profile T d ≠ ⊤)
    {h : ExtOrd} (hG : ∀ z ∈ G, SelfVis (k + 1) z) (hH : SelfVis (k + 1) H)
    (hh : h ∈ G) (hhH : h ≤ H) (hab : Agree (C.profile S) (C.profile T) h) :
    Agree (P.stepRender hk hnext hj S hS hp G H) (P.stepRender hk hnext hj T hT ht G H) h := by
  obtain ⟨e, heG, he, hpe, hqe, hcompare⟩ := exists_common_cut hG hH hH hh hhH hhH hp ht hab
  exact Agree.decode (P.stepSource_agreement hk hnext _ _ heG
      (by rw [C.normAnchor_fields, C.normAnchor_fields]; exact he))
    (PairedSlotDecoder.decode_witness hG hH).mono (PairedSlotDecoder.decode_witness hG hH).mono
    hpe hqe (fun _ _ => hcompare _)

theorem stepRender_ceiling (hH : SelfVis (k + 1) H) (hb : ∀ d, C.profile S d ≤ H) :
    P.stepRender hk hnext hj S hS hp G H
      (P.stepController hnext (C.normAnchor (Nat.succ_pos k) hj S hS hp)).1 = H := by
  unfold stepRender stepSource
  rw [SourcePrefixLayer.Data.profile_diagonal]
  exact decode_reserved_ceiling hH hb

theorem stepRender_ceiling_at (_hG : ∀ z ∈ G, SelfVis (k + 1) z) (hH : SelfVis (k + 1) H)
    (hb : ∀ d, C.profile S d ≤ H) (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 1) :
    ∃ c : Cell (P.stepCarrier hnext), (P.stepCarrier hnext).cell c = (A, i) ∧
      P.stepRender hk hnext hj S hS hp G H c = H := by
  by_cases he : i = k + 1
  · subst i
    exact ⟨_, (P.stepController hnext (C.normAnchor (Nat.succ_pos k) hj S hS hp)).2,
      P.stepRender_ceiling hk hnext hj S hS hp hH hb⟩
  · let a := C.normAnchor (Nat.succ_pos k) hj S hS hp
    obtain ⟨c, hc, hv⟩ := P.ceiling_at (Nat.le_succ k) (C.anchor_state (k + 1) a)
      (C.anchor_state_adm (k + 1) a) (C.anchor_state_proper (k + 1) a)
      (fun _ (hz : _ ∈ P.stepGrid) => (sourceGrid_visible hz).mono (Nat.le_succ k))
      ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
      (fun d => by rw [C.anchor_state_prof]; exact C.anchor_bound (k + 1) a d) i hi (by omega)
    refine ⟨P.stepOld hnext c, (SourceLayerCarrier.cell_toCell _ _ _ _ _ _).trans hc, ?_⟩
    unfold stepRender; rw [P.stepSource_old]
    exact (congrArg _ hv).trans (decode_reserved_ceiling hH hb)

end StepRender

def successor : Layer C (k + 1) where
  carrier := P.stepCarrier hnext
  rows := P.stepRows hk hnext
  consistent := P.stepConsistent hk hnext
  baseMap := P.stepBaseMap hnext
  base_mono := (SourceLayerCarrier.old_order _ _ _ _ _).comp P.base_mono
  base_index := P.stepBase_index hnext
  base_row := P.stepBase_row hk hnext
  base_respects := P.stepBase_respects hk hnext
  cases := P.stepCell_cases hk hnext
  higher_short := P.stepHigher_short hk hnext
  render := P.stepRender hk hnext
  birth := P.stepBirth
  birth_ranks := P.stepBirth_ranks
  render_base := P.stepRender_base hk hnext
  lawful := P.stepRender_lawful hk hnext
  bound := P.stepRender_bound hk hnext
  supported := P.stepRender_supported hk hnext
  agreement {_j} hj S _T hS hT hp ht := P.stepRender_agreement hk hnext hj S hS hp hT ht
  ceiling_at := P.stepRender_ceiling_at hk hnext

end Step
end Layer

namespace Ctx
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (C : Ctx A)

def initial : Layer C 2 where
  carrier := C.carrier
  rows := C.rows
  consistent := C.consistent
  baseMap := C.old
  base_mono := SourceLayerCarrier.old_order _ _ _ _ _
  base_index _ := SourceLayerCarrier.cell_toCell _ _ _ _ _ _
  base_row := C.inherited_row
  base_respects c _ := by
    rw [WeightedSourcePrefixLayer.old_respects_iff C.input.data C.input.weight
      C.input.weight_visible (SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ C.input.separation c)]
    exact SeparatedSourceLayerCarrier.base_respects_iff C.base
      (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty))
      2 (by decide) C.hA C.input.separation C.baseRows c _
  cases d := by
    rcases C.cell_cases d with h | ⟨a, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨congrArg Prod.fst (C.leaf_index a), (congrArg Prod.snd (C.leaf_index a)).ge,
        (congrArg Prod.snd (C.leaf_index a)).le⟩
  higher_short c hc hg d := by
    rcases C.cell_cases c with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · have hi := SourceLayerCarrier.cell_toCell C.base
        (LadderWeightedSuccessor.Input.Node (U := C.Anchor 2) (V := Empty)) 2 (by decide) C.hA (.inl b)
      have he : C.carrier.grade (C.old b) = 1 :=
        (congrArg Prod.snd hi).trans (C.base_full_grade b ((congrArg Prod.fst hi).symm.trans hc))
      omega
    · simpa only [CellScheme.grade, leaf_index, leaf_row] using C.source_short a d.1
  render := C.render2
  birth hj S hS hp := C.baseAnchor (C.anchor2 hj S hS hp)
  birth_ranks := C.birth_ranks2
  render_base := C.render2_old
  lawful := C.render2_lawful
  bound := C.render2_bound
  supported := C.render2_supported
  agreement {j} hj S _T hS hT hp ht := C.render2_prefix hj S hS hp hT ht
  ceiling_at {j} hj S hS hp {G H} hG hH hb i hi hik := by
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl
    · exact C.render2_base_ceiling hj S hS hp hG hH hb
    · exact ⟨_, C.leaf_index _, C.render2_ceiling hj S hS hp hH hb⟩

def build : (t : ℕ) → t + 2 ≤ A.card → Layer C (t + 2)
  | 0, _ => C.initial
  | t + 1, ht => (build t (by omega)).successor (by omega) (by omega)

theorem build_plan (t : ℕ) (ht : t + 2 ≤ A.card) : (C.build t ht).carrier.plan = C.D.plan := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih (by omega)

end Ctx
end
end VaughtConjecture.Knight.PaddedLadder
