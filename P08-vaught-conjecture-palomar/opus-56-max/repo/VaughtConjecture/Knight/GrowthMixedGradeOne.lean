/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GradeCutLayerRows
public import VaughtConjecture.Knight.GrowthLeafRecognition
public import VaughtConjecture.Knight.GrowthReplicatedRows
public import VaughtConjecture.Knight.ScopeReplicationCharts
public import VaughtConjecture.Knight.GrowthSpareRecognition
public import VaughtConjecture.Knight.ScopeReplicationRestriction
public import VaughtConjecture.Knight.CappedLifting
public import VaughtConjecture.Knight.CappedLiftingUnique

/-! # The grade-one mixed case on the replicated growth carrier

On the replicated growth carrier over **any** installed layer `P` (the grade-one lower domain is
the literal padded base on every layer, through `P.baseMap`), for an eligible mixed scope `U`
(`U = A` or `Mixed B C U`, `U` in the plan) and an **arbitrary** lawful section `p` below
`(U, 1)`:

* **Recognition** (`exists_spare_chart`, `shadowSup_eq_spare`, `original_readback_one`): the
  maximal spare copy at `U` carries a chart `τ` through grade one reading every padded copy
  exactly and every present original as the rank-coded source of its field; the uncapped
  complete-field vector `B_p f` is `τ (source rungs (rank_a f))` on every field, present, hidden
  or future.
* **Extension** (`extension`, `extension_lawful`, `extension_original`, `extension_auxiliary`,
  `extension_restrict`): the section `τ ∘ ladderRow (spare a)` on the padded base — hidden
  originals receive their recognized field values, every auxiliary receives the value of its
  actual `U`-copy — is lawful on the base (`RelativeLadderLayer.ladder_respects` transported
  by finite bottom reflection), hence on `P` (`base_respects`), hence duplicated on the whole
  replicated carrier (`ScopeReplicationLifting.duplicate_lawful`); it restricts to `p` literally.
* **Uniqueness** (`eq_of_restriction`): two lawful sections below `(A, 1)` agreeing on the
  `U`-copies agree everywhere: auxiliaries by `ScopeReplicationRestriction.auxiliary_eq`,
  originals through the full-scope recognition of each.
* **The capped lift** (`cappedLift`, `cappedLift_built`): `ExtensionInjectivity` gives
  `CoatomBoundaryExtension.CappedLift` for `(U, 1) ≤ (A, 1)` at every permitted cap, bottom and
  top included, on every installed layer and in particular on every built carrier.

The zero section, literal top, unused rungs and long tips are covered: nothing is assumed of `p`
beyond lawfulness, and no admission or activation hypothesis enters. -/

@[expose] public section


namespace VaughtConjecture.Knight.GrowthMixedGradeOne

open AmalgamationPlan Transform Value ExtOrd Padded
open SupportLadderRows LadderScalarRendering SharpWitnessComposition
open ScopeReplicationCarrier

noncomputable section

theorem one_le_card {ι} {A B C U : Finset ι} (hA : 0 < A.card)
    (hm : U = A ∨ Mixed B C U) : 1 ≤ U.card := by
  rcases hm with rfl | hm
  · omega
  exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    fun h => hm.1 (by grind))

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
  {k : ℕ} (P : Layer F hA hB hC k)

local notation "Fld" => F.Field
local notation "Pt" => RelativeLadderLayer.Point (X := Fld) (Q := F.Anchor 1)
local notation "ranks₁" => RelativeLadderLayer.ranks (F.fields 1)
local notation "rungs" => RelativeLadderLayer.rungs (X := Fld)
local notation "spare" => SupportLadderRows.leaf (GrowthLeafRecognition.rungs_pos F)
local notation "Base" => Padded.base F hA
local notation "BaseRows" => Padded.baseRows F hA hB hC
local notation "Carrier" => GrowthReplicatedRows.carrier P
local notation "Rows" => GrowthReplicatedRows.rows P
local notation "eraseP" => GrowthReplicatedRows.erase P
local notation "coverP" => GrowthReplicatedRows.proper_covered P
local notation "addedB" => RelativeLadderLayer.added I.boundary hA
local notation "oldB" => RelativeLadderLayer.old I.boundary hA
local notation "ladderRow₁" =>
  RelativeLadderLayer.ladderRow I.boundary hA
    (F.field) (F.fields 1)

/-! ## The grade-one geometry of an installed layer -/

theorem base_added_cell (v) : CellScheme.cell Base (addedB v) = (A, 1) :=
  RelativeLadderLayer.added_index I.boundary hA v

theorem base_old_cell (d : Cell I.boundary) : CellScheme.cell Base (oldB d) = I.boundary.cell d :=
  RelativeLadderLayer.old_index I.boundary hA d

theorem carrier_added_cell (v) : P.carrier.cell (P.baseMap (addedB v)) = (A, 1) :=
  (P.base_index _).trans (base_added_cell F hA v)

theorem carrier_old_cell (d) :
    P.carrier.cell (P.baseMap (oldB d)) = I.boundary.cell d :=
  (P.base_index _).trans (base_old_cell F hA d)

/-- Every cell of grade at most one is a base cell. -/
theorem eq_baseMap_of_grade_le_one (c : Cell P.carrier) (hc : P.carrier.grade c ≤ 1) :
    ∃ b, c = P.baseMap b := by
  rcases P.cases c with h | ⟨_, hg, _⟩
  · exact h
  · omega

/-- Every full-scope grade-one cell is the image of a padded point. -/
theorem eq_added_of_full_one (c : Cell P.carrier) (hc : P.carrier.cell c = (A, 1)) :
    ∃ v : Pt, c = P.baseMap (addedB v) := by
  obtain ⟨b, rfl⟩ := eq_baseMap_of_grade_le_one F hA hB hC P c
    (by change (P.carrier.cell _).2 ≤ 1; rw [hc])
  rcases RelativeLadderLayer.cell_cases I.boundary hA b with
    ⟨d, rfl⟩ | ⟨v, rfl⟩
  · exfalso
    apply proper I hB hC d
    exact (congrArg Prod.fst (carrier_old_cell F hA hB hC P d)).symm.trans
      (congrArg Prod.fst hc)
  · exact ⟨v, rfl⟩

/-! ## Occurrences at an eligible mixed scope -/

variable (U : Finset ι) (hU : U ∈ P.carrier.plan) (hm : U = A ∨ Mixed B C U)

theorem scope_added (v) : P.carrier.scope (P.baseMap (addedB v)) = A := by
  change (P.carrier.cell _).1 = A
  rw [carrier_added_cell]

theorem grade_added (v) : P.carrier.grade (P.baseMap (addedB v)) = 1 := by
  change (P.carrier.cell _).2 = 1
  rw [carrier_added_cell]

include hm in
theorem grade_added_le (v) : P.carrier.grade (P.baseMap (addedB v)) ≤ U.card := by
  grind [grade_added, one_le_card]

/-- The copy at `U` of a padded point. -/
def ladderAt (v : Pt) : CellScheme.below Carrier (U, 1) :=
  ⟨atScope P.carrier B C U hU hm _ (scope_added F hA hB hC P v)
      (grade_added_le F hA hB hC P U hm v), by
    grind [atScope_index, grade_added, GradedLe.refl]⟩

theorem ladder_index (v) :
    CellScheme.cell Carrier (ladderAt F hA hB hC P U hU hm v).1 = (U, 1) := by
  unfold ladderAt
  rw [atScope_index, grade_added]

theorem erase_ladder (v) :
    eraseP (ladderAt F hA hB hC P U hU hm v).1 = P.baseMap (addedB v) :=
  erase_atScope P.carrier B C U hU hm _ (by simp [scope_added])
    (by simp_all [grade_added_le])

/-- A padded copy below a padded copy. -/
def ladderBelow (c v : Pt) :
    CellScheme.below Carrier (CellScheme.cell Carrier (ladderAt F hA hB hC P U hU hm c).1) :=
  ⟨(ladderAt F hA hB hC P U hU hm v).1, by
    grind [ladder_index]⟩

/-- The inherited row of a padded copy at a padded copy is the actual ladder row. -/
theorem row_ladder (c v) :
    Semantics.E Rows _
      (ladderBelow F hA hB hC P U hU hm c v) = SupportLadderRows.row ranks₁ c v := by
  have hv : GradedLe (CellScheme.cell Base (addedB v)) (CellScheme.cell Base (addedB c)) := by
    grind [base_added_cell, GradedLe.refl]
  have h1 : Semantics.E Rows _
      (ladderBelow F hA hB hC P U hU hm c v) =
      P.rows.E (P.baseMap _) ⟨P.baseMap _,
        by simpa only [P.base_index] using hv⟩ :=
    P.rows.E_congr (by simp [erase_ladder])
      (erase_ladder F hA hB hC P U hU hm v)
  rw [h1, P.base_row _ ⟨addedB v, hv⟩]
  have h2 : ladderRow₁ c (addedB v) = SupportLadderRows.row ranks₁ c v := by
    change SupportLadderRows.source .. = _
    aesop
  grind [RelativeLadderLayer.row_added]

/-- The inherited row of a padded copy at a present original is the rank-coded source. -/
theorem row_ladder_original (v) (z : CellScheme.below Carrier (U, 1)) (d)
    (hz : eraseP z.1 = P.baseMap (oldB d)) :
    Semantics.E Rows (ladderAt F hA hB hC P U hU hm v).1
      ⟨z.1, by rw [ladder_index]; exact z.2⟩ =
      SupportLadderRows.source (SupportLadderRows.ceiling ranks₁ v)
        (ranks₁ (SupportLadderRows.parent v) (F.field d)) := by
  have hgd : I.boundary.grade d ≤ 1 := by
    have he := erase_grade P.carrier B C z.1
    change P.carrier.grade (eraseP z.1) = CellScheme.grade Carrier z.1 at he
    rw [hz] at he
    have h1 := congrArg Prod.snd (carrier_old_cell F hA hB hC P d)
    change P.carrier.grade _ = I.boundary.grade d at h1
    have h2 : CellScheme.grade Carrier z.1 ≤ 1 := z.2.2
    omega
  have hd : GradedLe (CellScheme.cell Base (oldB d)) (CellScheme.cell Base (addedB v)) := by
    rw [base_old_cell, base_added_cell]
    exact ⟨I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan d), hgd⟩
  have h1 : Semantics.E Rows (ladderAt F hA hB hC P U hU hm v).1
      ⟨z.1, by grind [ladder_index]⟩ =
      P.rows.E (P.baseMap _) ⟨P.baseMap _,
        by simpa only [P.base_index] using hd⟩ :=
    P.rows.E_congr (by simp [erase_ladder]) hz
  rw [h1, P.base_row _ ⟨oldB d, hd⟩]
  have h2 : ladderRow₁ v (oldB d) = SupportLadderRows.source (SupportLadderRows.ceiling ranks₁ v)
      (ranks₁ (SupportLadderRows.parent v) (F.field d)) := by
    change SupportLadderRows.source _
      _ = _
    simp
  grind [RelativeLadderLayer.row_added]

/-! ## Recognition at grade one -/

variable {p : CellScheme.below (GrowthReplicatedRows.carrier P) (U, 1) → ExtOrd}

theorem ladder_lawful (hp : RespectsSemanticsBelow Rows _ p) :
    Lawful ranks₁ fun v => p (ladderAt F hA hB hC P U hU hm v) := by
  constructor
  · intro v
    have hv := hp.orderly (ladderAt F hA hB hC P U hU hm v)
    change p _ = extVisibilityReplace _ (CellScheme.cell Carrier _).2
      (CellScheme.cell Carrier _).2 at hv
    grind [ladder_index]
  intro c
  exact transformsTo_congr
    (funext fun v => congrArg Prod.snd (ladder_index F hA hB hC P U hU hm v))
    (by grind [row_ladder]) rfl ((hp.locality _).reindex
    (ladderBelow F hA hB hC P U hU hm c))

variable (p)

/-- The maximum of `p` over the copies at `U` of the shadows of a field. -/
def shadowSup (f : Fld) : ExtOrd :=
  Finset.univ.sup fun b =>
    p (ladderAt F hA hB hC P U hU hm (shadow b f))

/-- The maximum of `p` over the copies at `U` of the spare rungs. -/
def spareSup : ExtOrd :=
  Finset.univ.sup fun b =>
    p (ladderAt F hA hB hC P U hU hm (spare b))

variable {p}

theorem ladder_le_spareSup (hp : RespectsSemanticsBelow Rows _ p) (v) :
    p (ladderAt F hA hB hC P U hU hm v) ≤ spareSup F hA hB hC P U hU hm p :=
  ((ladder_lawful F hA hB hC P U hU hm hp).le_parent
    (GrowthLeafRecognition.rank_le_rungs F) _ v).trans
    (Finset.le_sup (f := fun b => p (ladderAt F hA hB hC P U hU hm _))
      (Finset.mem_univ _))

/-- Availability bounds every grade-one value at `U` by the spare maximum. -/
theorem grade_one_le (hp : RespectsSemanticsBelow Rows _ p)
    (z) (hz : CellScheme.grade Carrier z.1 = 1) :
    p z ≤ spareSup F hA hB hC P U hU hm p := by
  let a₀ := GrowthLeafRecognition.zeroMember F 1 le_rfl
  obtain ⟨w, hw, hzw⟩ := hp.availability z (ladderAt F hA hB hC P U hU hm (spare a₀))
    (by change CellScheme.scope Carrier z.1 ⊆ (CellScheme.cell Carrier _).1
        rw [ladder_index]; exact z.2.1)
    (hz.trans (congrArg Prod.snd (ladder_index F hA hB hC P U hU hm _)).symm)
  obtain ⟨v, hv⟩ := eq_added_of_full_one F hA hB hC P _ (ScopeReplicationCharts.erase_index P.carrier B C coverP hm w.1 (by grind [ladder_index]))
  have he : p w = p (ladderAt F hA hB hC P U hU hm v) :=
    GrowthReplicatedRows.copy_eq P hp w _
      (by change (CellScheme.cell Carrier w.1).1 ⊆ (CellScheme.cell Carrier _).1
          grind [ladder_index])
      (by grind [erase_ladder])
  exact hzw.trans (by simp_all [ladder_le_spareSup])

/-- **The maximal spare chart at `U`**: it reads every padded copy exactly and every present
original as the rank-coded source of its field. -/
theorem exists_spare_chart (hp : RespectsSemanticsBelow Rows _ p) :
    ∃ (a : F.Anchor 1) (τ : ExtOrd → ExtOrd), Witness (gTop 1) τ ∧
      p (ladderAt F hA hB hC P U hU hm (spare a)) = spareSup F hA hB hC P U hU hm p ∧
      (∀ x, τ x ≤ spareSup F hA hB hC P U hU hm p) ∧
      (∀ v : Pt, τ (SupportLadderRows.row ranks₁ (spare a) v) =
        p (ladderAt F hA hB hC P U hU hm v)) ∧
      ∀ (z d),
        eraseP z.1 = P.baseMap (oldB d) →
        τ (SupportLadderRows.source rungs (ranks₁ a (F.field d))) = p z := by
  obtain ⟨a, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun b => p _)
    ⟨GrowthLeafRecognition.zeroMember F 1 le_rfl, Finset.mem_univ _⟩
  let c := ladderAt F hA hB hC P U hU hm (spare a)
  have hpc :=
    le_antisymm (Finset.le_sup
      (Finset.mem_univ a)) (Finset.sup_le hmax)
  let self : CellScheme.below Carrier _ := ⟨c.1, GradedLe.refl _⟩
  obtain ⟨τ, hτ, hb, hr⟩ := exists_bounded_exact_capped_witness
    (c := self) (fun d => d.2.2) (hp.orderly c).symm (hp.locality c)
  have hgrade : CellScheme.grade Carrier c.1 = 1 :=
    congrArg Prod.snd (ladder_index F hA hB hC P U hU hm _)
  refine ⟨a, τ, hgrade ▸ hτ, hpc, fun x => (hb x).trans_eq hpc, ?_, ?_⟩
  · intro v
    have h := hr (ladderBelow F hA hB hC P U hU hm _ v)
    rw [row_ladder] at h
    exact h.trans (min_eq_left
      ((ladder_le_spareSup F hA hB hC P U hU hm hp v).trans_eq hpc.symm))
  · intro z d hz
    let e : CellScheme.below Carrier (CellScheme.cell Carrier c.1) :=
      ⟨z.1, by grind [ladder_index]⟩
    have h := hr e
    rw [row_ladder_original F hA hB hC P U hU hm _ z d hz,
      SupportLadderRows.ceiling_leaf] at h
    exact h.trans (min_eq_left
      ((grade_one_le F hA hB hC P U hU hm hp z (by
      have h1 : CellScheme.grade Carrier z.1 ≤ 1 := z.2.2
      grind [CellScheme.grade_pos])).trans_eq hpc.symm))

section Chart

variable {a : F.Anchor 1} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop 1) τ)
  (hread : ∀ v : RelativeLadderLayer.Point (X := F.Field)
      (Q := F.Anchor 1),
    τ (SupportLadderRows.row (RelativeLadderLayer.ranks (F.fields 1))
      (SupportLadderRows.leaf (GrowthLeafRecognition.rungs_pos F) a) v) =
        p (ladderAt F hA hB hC P U hU hm v))

include hτ hread

/-- **Uncapped complete-field recognition at `U`**, on every field. -/
theorem shadowSup_eq_spare (f) :
    shadowSup F hA hB hC P U hU hm p f =
      τ (SupportLadderRows.source rungs (ranks₁ a f)) := by
  have he := SupportLadderRows.readout_image
    (GrowthLeafRecognition.rank_le_rungs F) a (SupportLadderRows.source_mono rungs) f
  simp [SupportLadderRows.readout] at he
  rw [← he, Finset.apply_sup_eq_sup_comp_of_linearOrder τ hτ.mono hτ.bot, shadowSup]
  congr
  funext
  rw [Function.comp_apply, ← hread, GrowthSpareRecognition.row_spare]
  rfl

/-- **Finite bottom reflection** on every ladder value of the maximal spare, when `M₁ p ≠ ⊥`. -/
theorem spare_bottom_reflection (hp : RespectsSemanticsBelow Rows _ p)
    (hmax : p (ladderAt F hA hB hC P U hU hm (spare a)) =
      spareSup F hA hB hC P U hU hm p)
    (hne : spareSup F hA hB hC P U hU hm p ≠ ⊥) (v : Pt) :
    τ (SupportLadderRows.row ranks₁ (spare a) v) = ⊥ ↔
      SupportLadderRows.row ranks₁ (spare a) v = ⊥ := by
  have : Nonempty _ := ⟨GrowthLeafRecognition.zeroMember F 1 le_rfl⟩
  have hread' (w ) : τ (SupportLadderRows.row ranks₁ (spare a) w) =
      min (p (ladderAt F hA hB hC P U hU hm w)) (spareSup F hA hB hC P U hU hm p) := by
    rw [hread, min_eq_left (ladder_le_spareSup F hA hB hC P U hU hm hp w)]
  exact SupportLadderRows.bottom_reflection (GrowthLeafRecognition.rank_le_rungs F)
    (GrowthLeafRecognition.rungs_pos F) (by grind [ladder_lawful])
    _ hτ.bot hne hread' (by grind) v

end Chart

/-- **Exact readback of present originals at `U`**: uncapped. -/
theorem original_readback_one (hp : RespectsSemanticsBelow Rows _ p)
    (z d)
    (hz : eraseP z.1 = P.baseMap (oldB d)) :
    p z = shadowSup F hA hB hC P U hU hm p (F.field d) := by
  grind [exists_spare_chart, shadowSup_eq_spare]

/-! ## The lawful extension to the full scope -/

section Extension

variable {a : F.Anchor 1} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop 1) τ)
  (hp : RespectsSemanticsBelow (GrowthReplicatedRows.rows P) (U, 1) p)
  (hmax : p (ladderAt F hA hB hC P U hU hm (SupportLadderRows.leaf
    (GrowthLeafRecognition.rungs_pos F) a)) = spareSup F hA hB hC P U hU hm p)
  (hb : ∀ x, τ x ≤ spareSup F hA hB hC P U hU hm p)
  (hread : ∀ v : RelativeLadderLayer.Point (X := F.Field)
      (Q := F.Anchor 1),
    τ (SupportLadderRows.row (RelativeLadderLayer.ranks (F.fields 1))
      (SupportLadderRows.leaf (GrowthLeafRecognition.rungs_pos F) a) v) =
        p (ladderAt F hA hB hC P U hU hm v))

include hτ hp hmax hb hread

/-- The chart transports the spare's whole ladder row on the padded base. -/
theorem base_section_lawful :
    RespectsSemanticsBelow BaseRows (A, 1) fun d => τ (ladderRow₁ (spare a) d.1) := by
  by_cases hne : spareSup F hA hB hC P U hU hm p = ⊥
  · grind [respectsBelow_bot]
  · refine map_respects_of_bottom_reflection (RelativeLadderLayer.ladder_respects I.boundary I.rows
    hA _ _
    _ (fun a => F.lawful a.2.2) (spare a)) (fun d => d.2.2) (boundedMap_of_witness hτ)
      fun d => ?_
    rcases RelativeLadderLayer.cell_cases I.boundary hA d.1 with
      ⟨e, he⟩ | ⟨v, hv⟩
    · rw [he, GrowthSpareRecognition.ladderRow_spare_old,
        ← GrowthLeafRecognition.index_shadow_self, ← GrowthSpareRecognition.row_spare]
      exact spare_bottom_reflection F hA hB hC P U hU hm hτ hread hp hmax hne _
    · rw [hv, GrowthSpareRecognition.ladderRow_spare_added]
      exact spare_bottom_reflection F hA hB hC P U hU hm hτ hread hp hmax hne v

end Extension

/-- The extension's values on the installed layer: the chart's reading of the spare's row at
base cells, `⊥` elsewhere (no other cell lies below grade one). -/
def layerSection (a : F.Anchor 1) (τ : ExtOrd → ExtOrd) (c : Cell P.carrier) : ExtOrd := by
  classical
  exact if h : ∃ b, c = P.baseMap b then τ (ladderRow₁ (spare a) h.choose) else ⊥

theorem layerSection_baseMap (a τ b) :
    layerSection F hA hB hC P a τ (P.baseMap b) = τ (ladderRow₁ (spare a) b) := by
  classical
  unfold layerSection
  split_ifs with h
  · exact congrArg (fun x => τ _) (P.base_mono.injective h.choose_spec.symm)
  grind

section Extension

variable {a : F.Anchor 1} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop 1) τ)
  (hp : RespectsSemanticsBelow (GrowthReplicatedRows.rows P) (U, 1) p)
  (hmax : p (ladderAt F hA hB hC P U hU hm (SupportLadderRows.leaf
    (GrowthLeafRecognition.rungs_pos F) a)) = spareSup F hA hB hC P U hU hm p)
  (hb : ∀ x, τ x ≤ spareSup F hA hB hC P U hU hm p)
  (hread : ∀ v : RelativeLadderLayer.Point (X := F.Field)
      (Q := F.Anchor 1),
    τ (SupportLadderRows.row (RelativeLadderLayer.ranks (F.fields 1))
      (SupportLadderRows.leaf (GrowthLeafRecognition.rungs_pos F) a) v) =
        p (ladderAt F hA hB hC P U hU hm v))

include hτ hp hmax hb hread

/-- The layer section is lawful through grade one on the installed layer. -/
theorem layerSection_lawful :
    RespectsSemanticsBelow P.rows (A, 1) fun d => layerSection F hA hB hC P a τ d.1 := by
  have hc := GradeCutLayerRows.cast_respects P.carrier P.rows
    (carrier_added_cell F hA hB hC P _) ((P.base_respects ..).mpr (by
    have hc := GradeCutLayerRows.cast_respects Base BaseRows
      (base_added_cell F hA (spare a)).symm (base_section_lawful F hA hB hC P U hU hm hτ hp hmax hb hread)
    rwa [← (funext (by simp [layerSection_baseMap]) : (fun d : CellScheme.below Base _ =>
        τ (ladderRow₁ (spare a) d.1)) =
        fun d => layerSection F hA hB hC P a τ _)]))
  assumption

end Extension

/-! ## The extension on the replicated carrier -/

/-! ## Uniqueness -/

/-! ## The grade-one mixed capped lift -/

end
end VaughtConjecture.Knight.GrowthMixedGradeOne
