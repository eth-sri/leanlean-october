/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthReplicatedRows
public import VaughtConjecture.Knight.AmbientGradeCharts
public import VaughtConjecture.Knight.SupportLadderBottomReflection
public import VaughtConjecture.Knight.GradePrefixProjection
public import VaughtConjecture.Knight.RelativeLadderAmbient
public import VaughtConjecture.Knight.CappedLifting
public import VaughtConjecture.Knight.CappedLiftingUnique

@[expose] public section

namespace VaughtConjecture.Knight

open AmalgamationPlan Transform Value ExtOrd Growth GrowthHigherSources
open SupportLadderRows LadderScalarRendering SharpWitnessComposition
open GrowthPaddedTower ScopeReplicationCarrier

noncomputable section

namespace GrowthLeafRecognition

theorem card_pos {ι : Type*} {A : Finset ι} (h : 2 ≤ A.card) : 0 < A.card := by omega

theorem cap_sup {Y : Type*} [Fintype Y] (g : Y → ExtOrd) (h : ExtOrd) :
    min (Finset.univ.sup g) h = Finset.univ.sup fun y => min (g y) h :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x => min x h) (fun _ _ hxy => min_le_min_right _ hxy) (min_bot_left _)

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)

theorem rungs_pos : 0 < RelativeLadderLayer.rungs (X := Field I.right.scheme I.left.scheme) := Nat.succ_pos _

theorem rank_le_rungs (a : Catalogue X 1) (f : Field I.right.scheme I.left.scheme) :
    RelativeLadderLayer.ranks (fields X 1) a f ≤ RelativeLadderLayer.rungs (X := Field I.right.scheme I.left.scheme) :=
  (RelativeLadderLayer.rank_bound (fields X 1) a f).le

theorem index_shadow_self (a : Catalogue X 1) (f : Field I.right.scheme I.left.scheme) :
    SupportLadderRows.index (H := RelativeLadderLayer.rungs (X := Field I.right.scheme I.left.scheme))
      (RelativeLadderLayer.ranks (fields X 1)) a (shadow a f) = RelativeLadderLayer.ranks (fields X 1) a f := by
  dsimp only [SupportLadderRows.index, SupportLadderRows.parent, SupportLadderRows.ceiling, SupportLadderRows.shadow]
  rw [FiniteProfileControllers.cut_refl]
  exact min_eq_right (rank_le_rungs I X a f)

def zeroMember (j : ℕ) (hj : 1 ≤ j) : Catalogue X j := Growth.zeroMember X j hj

end GrowthLeafRecognition

namespace GrowthSpareRecognition
open GrowthLeafRecognition

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (hA : 2 ≤ A.card)

theorem ladderRow_spare_added (a : Catalogue X 1)
    (v : RelativeLadderLayer.Point (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)) :
    RelativeLadderLayer.ladderRow I.boundary (card_pos hA) (GrowthOrderedBase.field I) (fields X 1)
      (SupportLadderRows.leaf (rungs_pos I) a) (RelativeLadderLayer.added I.boundary (card_pos hA) v) =
      SupportLadderRows.row (RelativeLadderLayer.ranks (fields X 1)) (SupportLadderRows.leaf (rungs_pos I) a) v := by
  change SupportLadderRows.source _ (RelativeLadderLayer.rankIndex _ _ _ _ _ (RelativeLadderLayer.added _ _ v)) = _
  rw [RelativeLadderLayer.rankIndex_added]; rfl

theorem ladderRow_spare_old (a : Catalogue X 1) (d : Cell I.boundary) :
    RelativeLadderLayer.ladderRow I.boundary (card_pos hA) (GrowthOrderedBase.field I) (fields X 1)
      (SupportLadderRows.leaf (rungs_pos I) a) (RelativeLadderLayer.old I.boundary (card_pos hA) d) =
      SupportLadderRows.source (RelativeLadderLayer.rungs (X := Field I.right.scheme I.left.scheme))
        (RelativeLadderLayer.ranks (fields X 1) a (GrowthOrderedBase.field I d)) := by
  change SupportLadderRows.source _ (RelativeLadderLayer.rankIndex _ _ _ _ _ (RelativeLadderLayer.old _ _ d)) = _
  rw [RelativeLadderLayer.rankIndex_old, SupportLadderRows.ceiling_leaf]; rfl

theorem row_spare (a : Catalogue X 1)
    (v : RelativeLadderLayer.Point (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)) :
    SupportLadderRows.row (RelativeLadderLayer.ranks (fields X 1)) (SupportLadderRows.leaf (rungs_pos I) a) v =
      SupportLadderRows.source (RelativeLadderLayer.rungs (X := Field I.right.scheme I.left.scheme))
        (SupportLadderRows.index (RelativeLadderLayer.ranks (fields X 1)) a v) := by
  rw [SupportLadderRows.row, SupportLadderRows.ceiling_leaf]; rfl

theorem respectsBelow_zero {ιS : Type*} [DecidableEq ιS] {S : Finset ιS} {DS : CellScheme S}
    (semS : Semantics DS) (r : DS.below (S, 0) → ExtOrd) : RespectsSemanticsBelow semS (S, 0) r :=
  have hno (d : DS.below (S, 0)) : False := by have := d.2.2; have := DS.grade_pos d.1; change DS.grade d.1 ≤ 0 at *; omega
  ⟨fun d => (hno d).elim, fun d => (hno d).elim, fun d => (hno d).elim⟩

end GrowthSpareRecognition

namespace GrowthMixedGradeOne
open GrowthLeafRecognition GrowthSpareRecognition

theorem one_le_card {ι : Type*} {A B C U : Finset ι} (hA : 2 ≤ A.card) (hm : U = A ∨ Mixed B C U) : 1 ≤ U.card := by
  rcases hm with rfl | hm
  · omega
  · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h => hm.1 (h ▸ Finset.empty_subset _))

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)
  (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A) {k : ℕ} (P : Layer I X T hA hB hC k)

local notation "Fld" => Field I.right.scheme I.left.scheme
local notation "Pt" => RelativeLadderLayer.Point (X := Fld) (Q := Catalogue X 1)
local notation "ranks₁" => RelativeLadderLayer.ranks (fields X 1)
local notation "rungs" => RelativeLadderLayer.rungs (X := Fld)
local notation "spare" => SupportLadderRows.leaf (rungs_pos I)
local notation "Base" => GrowthPaddedTower.base I X T hA hB hC
local notation "BaseRows" => GrowthPaddedTower.baseRows I X T hA hB hC
local notation "Carrier" => GrowthReplicatedRows.carrier P
local notation "Rows" => GrowthReplicatedRows.rows P
local notation "eraseP" => GrowthReplicatedRows.erase P
local notation "coverP" => GrowthReplicatedRows.proper_covered P
local notation "addedB" => RelativeLadderLayer.added I.boundary (card_pos hA)
local notation "oldB" => RelativeLadderLayer.old I.boundary (card_pos hA)
local notation "ladderRow₁" => RelativeLadderLayer.ladderRow I.boundary (card_pos hA) (GrowthOrderedBase.field I) (fields X 1)

theorem eq_baseMap_of_grade_le_one (c : Cell P.carrier) (hc : P.carrier.grade c ≤ 1) : ∃ b, c = P.baseMap b :=
  (P.cases c).elim id fun ⟨_, hg, _⟩ => by omega

variable (U : Finset ι) (hU : U ∈ P.carrier.plan) (hm : U = A ∨ Mixed B C U)

theorem carrier_added_cell (v : Pt) : P.carrier.cell (P.baseMap (addedB v)) = (A, 1) :=
  (P.base_index _).trans (RelativeLadderLayer.added_index I.boundary (card_pos hA) v)

def ladderAt (v : Pt) : CellScheme.below Carrier (U, 1) :=
  ⟨atScope P.carrier B C U hU hm (P.baseMap (addedB v))
      (show P.carrier.scope (P.baseMap (addedB v)) = A from congrArg Prod.fst (carrier_added_cell I X T hA hB hC P v))
      (show P.carrier.grade (P.baseMap (addedB v)) ≤ U.card from
        (congrArg Prod.snd (carrier_added_cell I X T hA hB hC P v)).le.trans (one_le_card hA hm)),
   by rw [atScope_index, show P.carrier.grade (P.baseMap (addedB v)) = 1 from congrArg Prod.snd (carrier_added_cell I X T hA hB hC P v)]
      exact GradedLe.refl _⟩

private theorem ladder_index (v : Pt) : CellScheme.cell Carrier (ladderAt I X T hA hB hC P U hU hm v).1 = (U, 1) :=
  (atScope_index P.carrier B C U hU hm _
    (show P.carrier.scope (P.baseMap (addedB v)) = A from congrArg Prod.fst (carrier_added_cell I X T hA hB hC P v))
    (show P.carrier.grade (P.baseMap (addedB v)) ≤ U.card from
      (congrArg Prod.snd (carrier_added_cell I X T hA hB hC P v)).le.trans (one_le_card hA hm))).trans
    (congrArg (Prod.mk U) (congrArg Prod.snd (carrier_added_cell I X T hA hB hC P v)))

private theorem erase_ladder (v : Pt) : eraseP (ladderAt I X T hA hB hC P U hU hm v).1 = P.baseMap (addedB v) :=
  erase_atScope P.carrier B C U hU hm _
    (show P.carrier.scope (P.baseMap (addedB v)) = A from congrArg Prod.fst (carrier_added_cell I X T hA hB hC P v))
    (show P.carrier.grade (P.baseMap (addedB v)) ≤ U.card from
      (congrArg Prod.snd (carrier_added_cell I X T hA hB hC P v)).le.trans (one_le_card hA hm))

private def ladderBelow (c v : Pt) : CellScheme.below Carrier (CellScheme.cell Carrier (ladderAt I X T hA hB hC P U hU hm c).1) :=
  ⟨(ladderAt I X T hA hB hC P U hU hm v).1, by rw [ladder_index, ladder_index]; exact GradedLe.refl _⟩

private theorem row_ladder (c v : Pt) :
    Semantics.E Rows (ladderAt I X T hA hB hC P U hU hm c).1 (ladderBelow I X T hA hB hC P U hU hm c v) = SupportLadderRows.row ranks₁ c v := by
  have hv : GradedLe (CellScheme.cell Base (addedB v)) (CellScheme.cell Base (addedB c)) := by
    rw [RelativeLadderLayer.added_index, RelativeLadderLayer.added_index]; exact GradedLe.refl _
  refine (P.rows.E_congr (erase_ladder I X T hA hB hC P U hU hm c) (erase_ladder I X T hA hB hC P U hU hm v)).trans
    ((P.base_row (addedB c) ⟨addedB v, hv⟩).trans
      ((RelativeLadderLayer.row_added I.boundary I.rows (card_pos hA) (GrowthOrderedBase.field I) (fields X 1)
        (GrowthOrderedBase.proper I hB hC) c ⟨addedB v, hv⟩).trans ?_))
  change SupportLadderRows.source _ (RelativeLadderLayer.rankIndex _ _ _ _ _ (addedB v)) = _
  rw [RelativeLadderLayer.rankIndex_added]; rfl

variable {p : CellScheme.below (GrowthReplicatedRows.carrier P) (U, 1) → ExtOrd}

theorem ladder_lawful (hp : RespectsSemanticsBelow Rows (U, 1) p) :
    Lawful ranks₁ (fun v => p (ladderAt I X T hA hB hC P U hU hm v)) :=
  ⟨fun v => by
    have hv := hp.orderly (ladderAt I X T hA hB hC P U hU hm v)
    change p _ = extVisibilityReplace (p _) (CellScheme.cell Carrier _).2 (CellScheme.cell Carrier _).2 at hv
    rw [ladder_index] at hv; exact hv.symm,
   fun c => transformsTo_congr (funext fun v => congrArg Prod.snd (ladder_index I X T hA hB hC P U hU hm v))
     (funext fun v => row_ladder I X T hA hB hC P U hU hm c v) rfl
     ((hp.locality (ladderAt I X T hA hB hC P U hU hm c)).reindex (ladderBelow I X T hA hB hC P U hU hm c))⟩

variable (p)
def shadowSup (f : Fld) : ExtOrd := (Finset.univ : Finset (Catalogue X 1)).sup fun b => p (ladderAt I X T hA hB hC P U hU hm (shadow b f))
def spareSup : ExtOrd := (Finset.univ : Finset (Catalogue X 1)).sup fun b => p (ladderAt I X T hA hB hC P U hU hm (spare b))
variable {p}

private theorem ladder_le_spareSup (hp : RespectsSemanticsBelow Rows (U, 1) p) (v : Pt) :
    p (ladderAt I X T hA hB hC P U hU hm v) ≤ spareSup I X T hA hB hC P U hU hm p :=
  ((ladder_lawful I X T hA hB hC P U hU hm hp).le_parent (rank_le_rungs I X) (rungs_pos I) v).trans
    (Finset.le_sup (f := fun b => p (ladderAt I X T hA hB hC P U hU hm (spare b))) (Finset.mem_univ _))

theorem exists_spare_chart (hp : RespectsSemanticsBelow Rows (U, 1) p) :
    ∃ (a : Catalogue X 1) (τ : ExtOrd → ExtOrd), Witness (gTop 1) τ ∧
      p (ladderAt I X T hA hB hC P U hU hm (spare a)) = spareSup I X T hA hB hC P U hU hm p ∧
      (∀ x, τ x ≤ spareSup I X T hA hB hC P U hU hm p) ∧
      (∀ v : Pt, τ (SupportLadderRows.row ranks₁ (spare a) v) = p (ladderAt I X T hA hB hC P U hU hm v)) ∧
      ∀ (z : CellScheme.below Carrier (U, 1)) (d : Cell I.boundary),
        eraseP z.1 = P.baseMap (oldB d) → τ (SupportLadderRows.source rungs (ranks₁ a (GrowthOrderedBase.field I d))) = p z := by
  obtain ⟨a, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Catalogue X 1))
    (fun b => p (ladderAt I X T hA hB hC P U hU hm (spare b))) ⟨zeroMember I X 1 le_rfl, Finset.mem_univ _⟩
  let c := ladderAt I X T hA hB hC P U hU hm (spare a)
  have hpc : p c = spareSup I X T hA hB hC P U hU hm p :=
    le_antisymm (Finset.le_sup (f := fun b => p (ladderAt I X T hA hB hC P U hU hm (spare b))) (Finset.mem_univ a)) (Finset.sup_le hmax)
  obtain ⟨τ, hτ, hb, hr⟩ := exists_bounded_exact_capped_witness
    (grade := fun d : CellScheme.below Carrier (CellScheme.cell Carrier c.1) => CellScheme.grade Carrier d.1)
    (E := Semantics.E Rows c.1) (p := fun d : CellScheme.below Carrier (CellScheme.cell Carrier c.1) => p ⟨d.1, d.2.trans c.2⟩)
    (c := ⟨c.1, GradedLe.refl _⟩) (fun d => d.2.2) (hp.orderly c).symm (hp.locality c)
  have hgrade : CellScheme.grade Carrier c.1 = 1 := congrArg Prod.snd (ladder_index I X T hA hB hC P U hU hm _)
  refine ⟨a, τ, hgrade ▸ hτ, hpc, fun x => (hb x).trans_eq hpc,
    fun v => by
      have h := hr (ladderBelow I X T hA hB hC P U hU hm (spare a) v); rw [row_ladder] at h
      exact h.trans (min_eq_left ((ladder_le_spareSup I X T hA hB hC P U hU hm hp v).trans_eq hpc.symm)),
    fun z d hz => ?_⟩
  have hgz : CellScheme.grade Carrier z.1 = 1 := by
    have h1 : CellScheme.grade Carrier z.1 ≤ 1 := z.2.2; have h2 := CellScheme.grade_pos Carrier z.1; omega
  have hgd : I.boundary.grade d ≤ 1 := by
    have he : P.carrier.grade (eraseP z.1) = CellScheme.grade Carrier z.1 := erase_grade P.carrier B C z.1
    rw [hz] at he; have h1 : P.carrier.grade (P.baseMap (oldB d)) = I.boundary.grade d :=
      congrArg Prod.snd ((P.base_index (oldB d)).trans (RelativeLadderLayer.old_index I.boundary (card_pos hA) d))
    omega
  have hd : GradedLe (CellScheme.cell Base (oldB d)) (CellScheme.cell Base (addedB (spare a))) := by
    rw [RelativeLadderLayer.old_index, RelativeLadderLayer.added_index]
    exact ⟨I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan d), hgd⟩
  have hrow : Semantics.E Rows c.1 ⟨z.1, by rw [ladder_index]; exact z.2⟩ = SupportLadderRows.source rungs (ranks₁ a (GrowthOrderedBase.field I d)) := by
    refine (P.rows.E_congr (erase_ladder I X T hA hB hC P U hU hm (spare a)) hz).trans
      ((P.base_row (addedB (spare a)) ⟨oldB d, hd⟩).trans
        ((RelativeLadderLayer.row_added I.boundary I.rows (card_pos hA) (GrowthOrderedBase.field I) (fields X 1)
          (GrowthOrderedBase.proper I hB hC) (spare a) ⟨oldB d, hd⟩).trans (ladderRow_spare_old I X hA a d)))
  have hle : p z ≤ spareSup I X T hA hB hC P U hU hm p := by
    obtain ⟨w, hw, hzw⟩ := hp.availability z (ladderAt I X T hA hB hC P U hU hm (spare (zeroMember I X 1 le_rfl)))
      (by change CellScheme.scope Carrier z.1 ⊆ (CellScheme.cell Carrier _).1; rw [ladder_index]; exact z.2.1)
      (hgz.trans (congrArg Prod.snd (ladder_index I X T hA hB hC P U hU hm _)).symm)
    have hw' := hw.trans (ladder_index I X T hA hB hC P U hU hm _)
    have hei := ScopeReplicationCharts.erase_index P.carrier B C coverP hm w.1 hw'
    obtain ⟨b, hb'⟩ := eq_baseMap_of_grade_le_one I X T hA hB hC P _ (by change (P.carrier.cell _).2 ≤ 1; rw [hei])
    obtain ⟨v, rfl⟩ : ∃ v : Pt, b = addedB v := by
      rcases RelativeLadderLayer.cell_cases I.boundary (card_pos hA) b with ⟨e, rfl⟩ | ⟨v, rfl⟩
      · exact (GrowthOrderedBase.proper I hB hC e ((congrArg Prod.fst ((P.base_index _).trans (RelativeLadderLayer.old_index I.boundary (card_pos hA) e))).symm.trans (congrArg Prod.fst (hb' ▸ hei)))).elim
      · exact ⟨v, rfl⟩
    have he := GrowthReplicatedRows.copy_eq P hp w (ladderAt I X T hA hB hC P U hU hm v)
      (by change (CellScheme.cell Carrier w.1).1 ⊆ (CellScheme.cell Carrier _).1; rw [hw', ladder_index])
      (hb'.trans (erase_ladder I X T hA hB hC P U hU hm v).symm)
    exact hzw.trans (he.trans_le (ladder_le_spareSup I X T hA hB hC P U hU hm hp v))
  have h := hr ⟨z.1, by rw [ladder_index]; exact z.2⟩; rw [hrow] at h
  exact h.trans (min_eq_left (hle.trans_eq hpc.symm))

theorem shadowSup_eq_spare {a : Catalogue X 1} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop 1) τ)
    (hread : ∀ v : Pt, τ (SupportLadderRows.row ranks₁ (spare a) v) = p (ladderAt I X T hA hB hC P U hU hm v)) (f : Fld) :
    shadowSup I X T hA hB hC P U hU hm p f = τ (SupportLadderRows.source rungs (ranks₁ a f)) := by
  have he := SupportLadderRows.readout_image (H := rungs) (rank_le_rungs I X) a (SupportLadderRows.source_mono rungs) f
  simp only [SupportLadderRows.readout] at he
  rw [show Fintype.ofFinite (Catalogue X 1) = (inferInstance : Fintype (Catalogue X 1)) from Subsingleton.elim _ _] at he
  rw [← he, Finset.apply_sup_eq_sup_comp_of_linearOrder τ hτ.mono hτ.bot, shadowSup]
  congr 1; funext b; rw [Function.comp_apply, ← hread, row_spare]; rfl

theorem spare_bottom_reflection {a : Catalogue X 1} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop 1) τ)
    (hread : ∀ v : Pt, τ (SupportLadderRows.row ranks₁ (spare a) v) = p (ladderAt I X T hA hB hC P U hU hm v))
    (hp : RespectsSemanticsBelow Rows (U, 1) p)
    (hmax : p (ladderAt I X T hA hB hC P U hU hm (spare a)) = spareSup I X T hA hB hC P U hU hm p)
    (hne : spareSup I X T hA hB hC P U hU hm p ≠ ⊥) (v : Pt) :
    τ (SupportLadderRows.row ranks₁ (spare a) v) = ⊥ ↔ SupportLadderRows.row ranks₁ (spare a) v = ⊥ :=
  have : Nonempty (Catalogue X 1) := ⟨zeroMember I X 1 le_rfl⟩
  SupportLadderRows.bottom_reflection (rank_le_rungs I X) (rungs_pos I) (ladder_lawful I X T hA hB hC P U hU hm hp) (spare a) hτ.bot hne
    (fun w => (hread w).trans (min_eq_left (ladder_le_spareSup I X T hA hB hC P U hU hm hp w)).symm) ((hread _).trans hmax) v

theorem original_readback_one (hp : RespectsSemanticsBelow Rows (U, 1) p)
    (z : CellScheme.below Carrier (U, 1)) (d : Cell I.boundary) (hz : eraseP z.1 = P.baseMap (oldB d)) :
    p z = shadowSup I X T hA hB hC P U hU hm p (GrowthOrderedBase.field I d) := by
  obtain ⟨a, τ, hτ, -, -, hread, horig⟩ := exists_spare_chart I X T hA hB hC P U hU hm hp
  exact (horig z d hz).symm.trans (shadowSup_eq_spare I X T hA hB hC P U hU hm hτ hread _).symm

def layerSection (a : Catalogue X 1) (τ : ExtOrd → ExtOrd) (c : Cell P.carrier) : ExtOrd := by
  classical exact if h : ∃ b, c = P.baseMap b then τ (ladderRow₁ (spare a) h.choose) else ⊥

theorem layerSection_baseMap (a : Catalogue X 1) (τ : ExtOrd → ExtOrd) (b : Cell Base) :
    layerSection I X T hA hB hC P a τ (P.baseMap b) = τ (ladderRow₁ (spare a) b) := by
  classical unfold layerSection; split_ifs with h
  · exact congrArg (fun x => τ (ladderRow₁ (spare a) x)) (P.base_mono.injective h.choose_spec.symm)
  · exact absurd ⟨b, rfl⟩ h

theorem layerSection_lawful {a : Catalogue X 1} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop 1) τ)
    (hp : RespectsSemanticsBelow Rows (U, 1) p)
    (hmax : p (ladderAt I X T hA hB hC P U hU hm (spare a)) = spareSup I X T hA hB hC P U hU hm p)
    (hb : ∀ x, τ x ≤ spareSup I X T hA hB hC P U hU hm p)
    (hread : ∀ v : Pt, τ (SupportLadderRows.row ranks₁ (spare a) v) = p (ladderAt I X T hA hB hC P U hU hm v)) :
    RespectsSemanticsBelow P.rows (A, 1) (fun d => layerSection I X T hA hB hC P a τ d.1) := by
  have hbase : RespectsSemanticsBelow BaseRows (A, 1) (fun d => τ (ladderRow₁ (spare a) d.1)) := by
    have hlad := RelativeLadderLayer.ladder_respects I.boundary I.rows (card_pos hA) (GrowthOrderedBase.field I) (fields X 1)
      (GrowthOrderedBase.proper I hB hC) (GrowthOrderedBase.anchor_lawful I X T) (spare a)
    by_cases hne : spareSup I X T hA hB hC P U hU hm p = ⊥
    · simp only [show ∀ x, τ x = ⊥ from fun x => le_bot_iff.mp ((hb x).trans_eq hne)]; exact respectsBelow_bot _ (A, 1)
    · refine map_respects_of_bottom_reflection hlad (fun d => d.2.2) (boundedMap_of_witness hτ) fun d => ?_
      rcases RelativeLadderLayer.cell_cases I.boundary (card_pos hA) d.1 with ⟨e, he⟩ | ⟨v, hv⟩
      · rw [he, ladderRow_spare_old I X hA a e, ← index_shadow_self I X a, ← row_spare I X a]
        exact spare_bottom_reflection I X T hA hB hC P U hU hm hτ hread hp hmax hne _
      · rw [hv, ladderRow_spare_added I X hA a v]
        exact spare_bottom_reflection I X T hA hB hC P U hU hm hτ hread hp hmax hne v
  have hrhs : RespectsSemanticsBelow BaseRows (CellScheme.cell Base (addedB (spare a)))
      (fun d => layerSection I X T hA hB hC P a τ (P.baseMap d.1)) := by
    have he : (fun d : CellScheme.below Base (CellScheme.cell Base (addedB (spare a))) => τ (ladderRow₁ (spare a) d.1)) =
        fun d => layerSection I X T hA hB hC P a τ (P.baseMap d.1) :=
      funext fun d => (layerSection_baseMap I X T hA hB hC P a τ d.1).symm
    exact he ▸ GradeCutLayerRows.cast_respects Base BaseRows (RelativeLadderLayer.added_index I.boundary (card_pos hA) (spare a)).symm hbase
  exact GradeCutLayerRows.cast_respects P.carrier P.rows (carrier_added_cell I X T hA hB hC P (spare a))
    ((P.base_respects (addedB (spare a)) (layerSection I X T hA hB hC P a τ)).mpr hrhs)

end GrowthMixedGradeOne

end
end VaughtConjecture.Knight
