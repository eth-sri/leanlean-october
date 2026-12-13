/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthPaddedOwnerProvenance
public import VaughtConjecture.Knight.GrowthReplicatedRows
public import VaughtConjecture.Knight.GrowthMixedGradeOne

@[expose] public section

namespace VaughtConjecture.Knight.GrowthHigherMixed

open AmalgamationPlan Transform Value ExtOrd Growth GrowthHigherSources
open GrowthPaddedTower SupportLadderRows LadderScalarRendering SharpWitnessComposition

noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft
    I.commonRight I.visibleRight I.faceRight X)
  (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A) (t : ℕ) (ht : t + 2 ≤ A.card)

abbrev tower := build I X T hA hB hC t ht
abbrev carrier := GrowthReplicatedRows.carrier (tower I X T hA hB hC t ht)
abbrev rows := GrowthReplicatedRows.rows (tower I X T hA hB hC t ht)
abbrev erase := GrowthReplicatedRows.erase (tower I X T hA hB hC t ht)

local notation "P" => tower I X T hA hB hC t ht
local notation "D" => carrier I X T hA hB hC t ht
local notation "Rows" => rows I X T hA hB hC t ht
local notation "Fld" => Field I.right.scheme I.left.scheme
local notation "Pt" => RelativeLadderLayer.Point (X := Fld) (Q := Catalogue X 1)
local notation "ranks₁" => RelativeLadderLayer.ranks (fields X 1)
local notation "rungs" => RelativeLadderLayer.rungs (X := Fld)

def original (d : Cell I.boundary) : Cell (P).carrier :=
  (P).baseMap (RelativeLadderLayer.old I.boundary (by omega : 0 < A.card) d)

theorem original_index (d : Cell I.boundary) :
    (P).carrier.cell (original I X T hA hB hC t ht d) = I.boundary.cell d :=
  ((P).base_index _).trans (RelativeLadderLayer.old_index _ _ d)

def place (U : Finset ι) (hU : U ∈ R) (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
    (j : ℕ) (hj : j ≤ U.card) (c : Cell (P).carrier) (hc : (P).carrier.scope c = A)
    (hg : (P).carrier.grade c ≤ j) : (D).below (U, j) :=
  ⟨ScopeReplicationCarrier.atScope (P).carrier B C U
      (by rw [GrowthPaddedTower.build_plan]; exact hU) hm c hc (hg.trans hj),
    by rw [ScopeReplicationCarrier.atScope_index]; exact ⟨le_rfl, hg⟩⟩

def ladderAt (U : Finset ι) (hU : U ∈ R) (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
    (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j) (v : Pt) : (D).below (U, j) :=
  place I X T hA hB hC t ht U hU hm j hj (GrowthPaddedNativeRows.ladder I X T hA hB hC t ht v)
    (congrArg Prod.fst (GrowthPaddedNativeRows.ladder_index I X T hA hB hC t ht v))
    ((congrArg Prod.snd (GrowthPaddedNativeRows.ladder_index I X T hA hB hC t ht v)).le.trans hj0)

def shadowSup (U : Finset ι) (hU : U ∈ R) (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
    (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j) (p : (D).below (U, j) → ExtOrd) (f : Fld) : ExtOrd :=
  Finset.univ.sup fun a : Catalogue X 1 => p (ladderAt I X T hA hB hC t ht U hU hm j hj hj0 (shadow a f))

def gradeMax (U : Finset ι) (j : ℕ) (p : (D).below (U, j) → ExtOrd) (i : ℕ) : ExtOrd := by
  classical
  letI := Fintype.ofFinite ((D).below (U, j))
  exact (Finset.univ : Finset ((D).below (U, j))).sup fun z => if (D).grade z.1 = i then p z else ⊥

def height (U : Finset ι) (j : ℕ) (p : (D).below (U, j) → ExtOrd) (k : ℕ) : ExtOrd :=
  if k ≤ 1 then ⊤ else if k ≤ j then gradeMax I X T hA hB hC t ht U j p k else ⊥

end

/-! ## Bundled internal context -/

noncomputable section

structure SCtx (ι : Type*) [DecidableEq ι] where
  A : Finset ι
  B : Finset ι
  C : Finset ι
  R : Finset (Finset ι)
  m : ℕ
  n : ℕ
  J : ℕ
  I : WholeDonorBoundary.Input A B C R m (n + 1) J
  X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows
  T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X
  hA : 2 ≤ A.card
  hB : B ⊂ A
  hC : C ⊂ A
  t : ℕ
  ht : t + 2 ≤ A.card
  U : Finset ι
  hU : U ∈ R
  hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U
  j : ℕ
  hj : j ≤ U.card

namespace SCtx

variable {ι : Type*} [DecidableEq ι] (K : SCtx ι)

abbrev tow := tower K.I K.X K.T K.hA K.hB K.hC K.t K.ht
abbrev car := carrier K.I K.X K.T K.hA K.hB K.hC K.t K.ht
abbrev rws := rows K.I K.X K.T K.hA K.hB K.hC K.t K.ht
abbrev fld := Field K.I.right.scheme K.I.left.scheme
abbrev pt := RelativeLadderLayer.Point (X := K.fld) (Q := Catalogue K.X 1)
abbrev orig (d : Cell K.I.boundary) := original K.I K.X K.T K.hA K.hB K.hC K.t K.ht d
abbrev ers := erase K.I K.X K.T K.hA K.hB K.hC K.t K.ht
abbrev lad (v : K.pt) := GrowthPaddedNativeRows.ladder K.I K.X K.T K.hA K.hB K.hC K.t K.ht v

theorem orig_idx (d : Cell K.I.boundary) : K.tow.carrier.cell (K.orig d) = K.I.boundary.cell d :=
  original_index K.I K.X K.T K.hA K.hB K.hC K.t K.ht d

theorem lad_idx (v : K.pt) : K.tow.carrier.cell (K.lad v) = (K.A, 1) :=
  GrowthPaddedNativeRows.ladder_index K.I K.X K.T K.hA K.hB K.hC K.t K.ht v

theorem orig_or_full (c : Cell K.tow.carrier) :
    (∃ d : Cell K.I.boundary, c = K.orig d) ∨ K.tow.carrier.scope c = K.A := by
  rcases K.tow.cases c with ⟨b, rfl⟩ | ⟨hs, _, _⟩
  · rcases RelativeLadderLayer.cell_cases K.I.boundary (by have := K.hA; omega : 0 < K.A.card) b with ⟨d, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨d, rfl⟩
    · exact Or.inr (congrArg Prod.fst (K.lad_idx v))
  · exact Or.inr hs

theorem orig_inj : Function.Injective K.orig :=
  (K.tow.base_mono.comp (SourceLayerCarrier.old_order K.I.boundary K.pt 1 Nat.one_pos (by have := K.hA; omega))).injective

def natArg (c : Cell K.tow.carrier) (hc : K.tow.carrier.scope c = K.A)
    (z : K.car.below (K.U, K.j)) (hz : K.car.grade z.1 ≤ K.tow.carrier.grade c) : K.tow.carrier.below (K.tow.carrier.cell c) :=
  ⟨K.ers z.1, (K.tow.carrier.isPlan.subset_of_mem (K.tow.carrier.scope_mem_plan _)).trans hc.symm.le,
    (ScopeReplicationCarrier.erase_grade K.tow.carrier K.B K.C z.1).le.trans hz⟩

theorem le_gmax (p : K.car.below (K.U, K.j) → ExtOrd) (i : ℕ)
    (z : K.car.below (K.U, K.j)) (hz : K.car.grade z.1 = i) :
    p z ≤ gradeMax K.I K.X K.T K.hA K.hB K.hC K.t K.ht K.U K.j p i := by
  classical
  let _ := Fintype.ofFinite (K.car.below (K.U, K.j))
  simpa only [gradeMax, ite_eq_left hz] using Finset.le_sup
    (s := (Finset.univ : Finset (K.car.below (K.U, K.j))))
    (f := fun w => if K.car.grade w.1 = i then p w else ⊥) (Finset.mem_univ z)

abbrev pl (c : Cell K.tow.carrier) (hc : K.tow.carrier.scope c = K.A)
    (hg : K.tow.carrier.grade c ≤ K.j) : K.car.below (K.U, K.j) :=
  place K.I K.X K.T K.hA K.hB K.hC K.t K.ht K.U K.hU K.hm K.j K.hj c hc hg

abbrev lat (hj0 : 1 ≤ K.j) (v : K.pt) : K.car.below (K.U, K.j) :=
  ladderAt K.I K.X K.T K.hA K.hB K.hC K.t K.ht K.U K.hU K.hm K.j K.hj hj0 v

abbrev ssup (hj0 : 1 ≤ K.j) (p : K.car.below (K.U, K.j) → ExtOrd) (f : K.fld) : ExtOrd :=
  shadowSup K.I K.X K.T K.hA K.hB K.hC K.t K.ht K.U K.hU K.hm K.j K.hj hj0 p f

abbrev gmax (p : K.car.below (K.U, K.j) → ExtOrd) (i : ℕ) : ExtOrd :=
  gradeMax K.I K.X K.T K.hA K.hB K.hC K.t K.ht K.U K.j p i

abbrev ht' (p : K.car.below (K.U, K.j) → ExtOrd) (k : ℕ) : ExtOrd :=
  height K.I K.X K.T K.hA K.hB K.hC K.t K.ht K.U K.j p k

theorem pl_idx (c) (hc) (hg) : K.car.cell (K.pl c hc hg).1 = (K.U, K.tow.carrier.grade c) :=
  ScopeReplicationCarrier.atScope_index K.tow.carrier K.B K.C K.U _ K.hm c hc (hg.trans K.hj)

theorem ers_pl (c) (hc) (hg) : K.ers (K.pl c hc hg).1 = c :=
  ScopeReplicationCarrier.erase_atScope K.tow.carrier K.B K.C K.U _ K.hm c hc (hg.trans K.hj)

theorem lat_idx (hj0 : 1 ≤ K.j) (v : K.pt) : K.car.cell (K.lat hj0 v).1 = (K.U, 1) :=
  (K.pl_idx _ _ _).trans (congrArg (fun k => (K.U, k)) (congrArg Prod.snd (K.lad_idx v)))

theorem ers_lat (hj0 : 1 ≤ K.j) (v : K.pt) : K.ers (K.lat hj0 v).1 = K.lad v :=
  K.ers_pl _ _ _

theorem owner_chart {p : K.car.below (K.U, K.j) → ExtOrd} (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p)
    (c : Cell K.tow.carrier) (hc : K.tow.carrier.scope c = K.A) (hg : K.tow.carrier.grade c ≤ K.j) :
    ∃ τ : ExtOrd → ExtOrd, Witness (gTop (K.tow.carrier.grade c)) τ ∧
      ∀ (z : K.car.below (K.U, K.j)) (hz : K.car.grade z.1 ≤ K.tow.carrier.grade c),
        τ (K.tow.rows.E c (K.natArg c hc z hz)) = min (p z) (p (K.pl c hc hg)) := by
  let q := K.pl c hc hg
  obtain ⟨τ, hτ, -, hr⟩ := exists_bounded_exact_capped_witness
    (c := (⟨q.1, GradedLe.refl _⟩ : K.car.below (K.car.cell q.1))) (fun d => d.2.2) (hp.orderly q).symm (hp.locality q)
  have hgrade := congrArg Prod.snd (K.pl_idx c hc hg)
  change K.car.grade q.1 = K.tow.carrier.grade c at hgrade
  change Witness (gTop (K.car.grade q.1)) τ at hτ; rw [hgrade] at hτ
  refine ⟨τ, hτ, fun z hz => ?_⟩
  let d : K.car.below (K.car.cell q.1) := ⟨z.1, by rw [K.pl_idx]; exact ⟨z.2.1, hz⟩⟩
  exact (congrArg τ (K.tow.rows.E_congr (K.ers_pl c hc hg) rfl).symm).trans (hr d)

theorem owner_rec (hj0 : 1 ≤ K.j) {p : K.car.below (K.U, K.j) → ExtOrd}
    {c : Cell K.tow.carrier} {hc : K.tow.carrier.scope c = K.A} {hg : K.tow.carrier.grade c ≤ K.j}
    (O : GrowthPaddedOwnerProvenance.Origin K.I K.X K.T K.hA K.hB K.hC K.t K.ht c)
    {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop (K.tow.carrier.grade c)) τ)
    (hread : ∀ (z : K.car.below (K.U, K.j)) (hz : K.car.grade z.1 ≤ K.tow.carrier.grade c),
      τ (K.tow.rows.E c (K.natArg c hc z hz)) = min (p z) (p (K.pl c hc hg))) (f : K.fld) :
    τ (fields K.X (O.birth + 2) O.member f) = min (K.ssup hj0 p f) (p (K.pl c hc hg)) := by
  rw [← O.row_shadow_sup f, Finset.apply_sup_eq_sup_comp_of_linearOrder τ hτ.mono hτ.bot,
    ssup, shadowSup, GrowthLeafRecognition.cap_sup]
  refine Finset.sup_congr rfl fun a _ => ?_
  have hz : K.car.grade (K.lat hj0 (shadow a f)).1 ≤ K.tow.carrier.grade c :=
    (congrArg Prod.snd (K.lat_idx hj0 _)).le.trans (K.tow.carrier.grade_pos c)
  exact (congrArg τ (K.tow.rows.E_congr rfl (K.ers_lat hj0 (shadow a f))).symm).trans (hread _ hz)

theorem owner_ceil {p : K.car.below (K.U, K.j) → ExtOrd}
    {c : Cell K.tow.carrier} {hc : K.tow.carrier.scope c = K.A} {hg : K.tow.carrier.grade c ≤ K.j}
    (O : GrowthPaddedOwnerProvenance.Origin K.I K.X K.T K.hA K.hB K.hC K.t K.ht c)
    {τ : ExtOrd → ExtOrd}
    (hread : ∀ (z : K.car.below (K.U, K.j)) (hz : K.car.grade z.1 ≤ K.tow.carrier.grade c),
      τ (K.tow.rows.E c (K.natArg c hc z hz)) = min (p z) (p (K.pl c hc hg))) :
    τ (GrowthPaddedNativeRows.ceiling K.I O.birth) = p (K.pl c hc hg) := by
  have hz : K.car.grade (K.pl c hc hg).1 ≤ K.tow.carrier.grade c := (congrArg Prod.snd (K.pl_idx c hc hg)).le
  have hr := hread (K.pl c hc hg) hz
  have he : K.tow.rows.E c (K.natArg c hc (K.pl c hc hg) hz) = GrowthPaddedNativeRows.ceiling K.I O.birth :=
    (K.tow.rows.E_congr rfl (K.ers_pl c hc hg)).trans O.row_diagonal
  rwa [he, min_self] at hr

theorem max_owner {p : K.car.below (K.U, K.j) → ExtOrd} (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p)
    (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ K.j) (hit : i ≤ K.t + 2) :
    ∃ (c : Cell K.tow.carrier) (hc : K.tow.carrier.scope c = K.A) (hg : K.tow.carrier.grade c = i),
      p (K.pl c hc (hg.le.trans hij)) = K.gmax p i := by
  obtain ⟨c₀, hc₀⟩ := GrowthReplicatedRows.complete_through K.I K.X K.T K.hA K.hB K.hC K.t K.ht
    (V := (K.U, i)) (Plan.mem_gradedPlan.mpr ⟨K.hU, hi, hij.trans K.hj⟩) hit
  obtain ⟨Ch⟩ := AmbientGradeCharts.exists_chart hp ⟨⟨c₀, by rw [hc₀]; exact ⟨le_rfl, hij⟩⟩, hc₀⟩
  have he := ScopeReplicationCharts.erase_index K.tow.carrier K.B K.C
    (GrowthReplicatedRows.proper_covered K.tow) K.hm Ch.owner.1 Ch.index
  let c := K.ers Ch.owner.1
  have hc : K.tow.carrier.scope c = K.A := congrArg Prod.fst he
  have hg : K.tow.carrier.grade c = i := congrArg Prod.snd he
  refine ⟨c, hc, hg, ?_⟩
  have hv := GrowthReplicatedRows.copy_eq K.tow hp Ch.owner (K.pl c hc (hg.le.trans hij))
    (by change (K.car.cell Ch.owner.1).1 ⊆ (K.car.cell _).1; rw [Ch.index, K.pl_idx]) (K.ers_pl c hc (hg.le.trans hij)).symm
  refine hv.symm.trans (le_antisymm (K.le_gmax p i _ Ch.grade) ?_)
  classical let _ := Fintype.ofFinite (K.car.below (K.U, K.j))
  exact Finset.sup_le fun z _ => by split_ifs with hz; exacts [Ch.dominates z hz, bot_le]

theorem gmax_anti {p : K.car.below (K.U, K.j) → ExtOrd} (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p)
    (i k : ℕ) (hi : 1 ≤ i) (hk : 2 ≤ k) (hik : i ≤ k) (hkj : k ≤ K.j) (hkt : k ≤ K.t + 2) :
    K.gmax p k ≤ K.gmax p i := by
  obtain ⟨c, hc, hg, hmax⟩ := K.max_owner hp k (by omega) hkj hkt
  let O := GrowthPaddedOwnerProvenance.origin K.I K.X K.T K.hA K.hB K.hC K.t K.ht c hc (hk.trans_eq hg.symm)
  obtain ⟨τ, -, hr⟩ := K.owner_chart hp c hc (hg.le.trans hkj)
  have hbirth : K.tow.carrier.grade c = O.birth + 2 := congrArg Prod.snd O.owner_index
  obtain ⟨d, hd, hv⟩ := O.row_ceiling_at i hi ((hik.trans_eq hg.symm).trans_eq hbirth)
  let z := K.pl d.1 (congrArg Prod.fst hd) ((congrArg Prod.snd hd).le.trans ((hik.trans_eq hg.symm).trans (hg.le.trans hkj)))
  have hzi : K.car.grade z.1 = i := (congrArg Prod.snd (K.pl_idx _ _ _)).trans (congrArg Prod.snd hd)
  have hzg : K.car.grade z.1 ≤ K.tow.carrier.grade c := hzi.le.trans (hik.trans_eq hg.symm)
  have hrz := hr z hzg
  have he : K.tow.rows.E c (K.natArg c hc z hzg) = GrowthPaddedNativeRows.ceiling K.I O.birth :=
    (K.tow.rows.E_congr rfl (K.ers_pl _ _ _)).trans hv
  rw [he, K.owner_ceil O hr] at hrz
  exact hmax.symm.le.trans ((min_eq_right_iff.mp hrz.symm).trans (K.le_gmax p i z hzi))

theorem owner_bot_refl (hj0 : 1 ≤ K.j) {p : K.car.below (K.U, K.j) → ExtOrd}
    (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p)
    {c : Cell K.tow.carrier} {hc : K.tow.carrier.scope c = K.A} {hg : K.tow.carrier.grade c ≤ K.j}
    (O : GrowthPaddedOwnerProvenance.Origin K.I K.X K.T K.hA K.hB K.hC K.t K.ht c)
    {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop (K.tow.carrier.grade c)) τ)
    (hread : ∀ (z : K.car.below (K.U, K.j)) (hz : K.car.grade z.1 ≤ K.tow.carrier.grade c),
      τ (K.tow.rows.E c (K.natArg c hc z hz)) = min (p z) (p (K.pl c hc hg)))
    (hne : p (K.pl c hc hg) ≠ ⊥) (f : K.fld) :
    τ (fields K.X (O.birth + 2) O.member f) = ⊥ → fields K.X (O.birth + 2) O.member f = ⊥ := by
  let a := GrowthPaddedNativeRows.anchor K.I K.X K.T K.hA K.hB K.hC O.birth O.height O.member
  let H := GrowthPaddedNativeRows.ceiling K.I O.birth
  have hceil := K.owner_ceil O hread
  have hHne : H ≠ ⊥ := fun hz => hne (hceil.symm.trans ((congrArg τ hz).trans hτ.bot))
  have : Nonempty (Catalogue K.X 1) := ⟨GrowthLeafRecognition.zeroMember K.I K.X 1 le_rfl⟩
  have hspare : τ (LadderScalarRendering.level (values (fields K.X (O.birth + 2) O.member)) H
      (RelativeLadderLayer.rungs (X := K.fld))) = p (K.pl c hc hg) := by
    have he := O.row_ladder (SupportLadderRows.leaf (GrowthLeafRecognition.rungs_pos K.I) a)
    rw [O.row_spare, SupportLadderRows.image, SupportLadderRows.index_leaf, FiniteProfileControllers.cut_refl] at he
    exact (congrArg τ he.symm).trans hceil
  have hlad := GrowthMixedGradeOne.ladder_lawful K.I K.X K.T K.hA K.hB K.hC K.tow K.U
    (by rw [GrowthPaddedTower.build_plan]; exact K.hU) K.hm (hp.mono (show GradedLe (K.U, 1) (K.U, K.j) from ⟨le_rfl, hj0⟩))
  have hr (v : K.pt) : τ (SupportLadderRows.image (RelativeLadderLayer.ranks (fields K.X 1)) a
      (LadderScalarRendering.level (values (fields K.X (O.birth + 2) O.member)) H) v) =
      min (p (K.lat hj0 v)) (p (K.pl c hc hg)) := by
    have hz : K.car.grade (K.lat hj0 v).1 ≤ K.tow.carrier.grade c := (congrArg Prod.snd (K.lat_idx hj0 v)).le.trans (K.tow.carrier.grade_pos c)
    exact (congrArg τ ((K.tow.rows.E_congr rfl (K.ers_lat hj0 v)).trans (O.row_ladder v)).symm).trans (hread _ hz)
  have hrefl := SupportLadderRows.bottom_reflection_image (GrowthLeafRecognition.rank_le_rungs K.I K.X)
    (GrowthLeafRecognition.rungs_pos K.I) hlad a (level_zero _ _)
    (fun i hi _ => level_pos (bot_not_values _) (values_bound (anchor_bound K.X O.member)) hHne hi)
    hne hr hspare (shadow a f)
  rw [SupportLadderRows.image, GrowthLeafRecognition.index_shadow_self, GrowthPaddedNativeRows.anchor_ranks, field_readback] at hrefl
  exact hrefl.mp

theorem admitted_at (hj0 : 1 ≤ K.j) {p : K.car.below (K.U, K.j) → ExtOrd}
    (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p) (k : ℕ) (hk : 2 ≤ k) (hkj : k ≤ K.j) (hkt : k ≤ K.t + 2) :
    ∃ St : State K.I.right.scheme K.I.left.scheme, Admitted K.X k St ∧
      ∀ f, St.profile f = min (K.ssup hj0 p f) (K.gmax p k) := by
  by_cases hz : K.gmax p k = ⊥
  · exact ⟨zero, zero_admitted K.X k, fun f => by rw [hz, min_bot_right]; cases f <;> rfl⟩
  obtain ⟨c, hc, hg, hmax⟩ := K.max_owner hp k (by omega) hkj hkt
  let O := GrowthPaddedOwnerProvenance.origin K.I K.X K.T K.hA K.hB K.hC K.t K.ht c hc (hk.trans_eq hg.symm)
  obtain ⟨τ, hτ, hr⟩ := K.owner_chart hp c hc (hg.le.trans hkj)
  have hb : O.birth + 2 = k := (congrArg Prod.snd O.owner_index).symm.trans hg
  have hτ' : Witness (gTop (O.birth + 2)) τ := hb.symm ▸ (hg ▸ hτ)
  refine ⟨(state K.X O.member).map τ, hb ▸ Admitted.map_on_profile K.X (state_admitted K.X O.member) hτ' (by omega)
    (fun f hf => by rw [state_profile] at hf ⊢; exact K.owner_bot_refl hj0 hp O hτ hr (fun he => hz (hmax.symm.trans he)) f hf),
    fun f => by rw [State.profile_map, state_profile, ← hmax]; exact K.owner_rec hj0 O hτ hr f⟩

theorem ht_anti {p : K.car.below (K.U, K.j) → ExtOrd}
    (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p) (hjt : K.j ≤ K.t + 2) : Antitone (K.ht' p) := by
  intro a b hab
  by_cases hb : b ≤ 1
  · simp only [ht', height, ite_eq_left hb, ite_eq_left (hab.trans hb), le_refl]
  by_cases ha : a ≤ 1
  · rw [ht', ht', height, height, ite_eq_left ha]; exact le_top
  by_cases hbj : b ≤ K.j
  · simp only [ht', height, ite_eq_right hb, ite_eq_right ha, ite_eq_left hbj, ite_eq_left (hab.trans hbj)]
    exact K.gmax_anti hp a b (by omega) (by omega) hab hbj (hbj.trans hjt)
  · simp only [ht', height, ite_eq_right hb, ite_eq_right hbj, bot_le]

theorem proj_rb (hj0 : 1 ≤ K.j) {p : K.car.below (K.U, K.j) → ExtOrd}
    (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p) (hjt : K.j ≤ K.t + 2)
    (z : K.car.below (K.U, K.j)) (d : Cell K.I.boundary) (hz : K.ers z.1 = K.orig d) :
    p z = min (K.ssup hj0 p (GrowthOrderedBase.field K.I d)) (K.ht' p (K.I.boundary.grade d)) := by
  have hg : K.I.boundary.grade d = K.car.grade z.1 :=
    (congrArg Prod.snd (K.orig_idx d)).symm.trans ((congrArg K.tow.carrier.grade hz).symm.trans (ScopeReplicationCarrier.erase_grade _ K.B K.C z.1))
  have hpos := K.car.grade_pos z.1; have hle : K.car.grade z.1 ≤ K.j := z.2.2
  rw [ht', height, hg]
  by_cases h1 : K.car.grade z.1 ≤ 1
  · rw [ite_eq_left h1, min_top_right]
    exact GrowthMixedGradeOne.original_readback_one K.I K.X K.T K.hA K.hB K.hC K.tow K.U
      (by rw [GrowthPaddedTower.build_plan]; exact K.hU) K.hm
      (hp.mono (show GradedLe (K.U, 1) (K.U, K.j) from ⟨le_rfl, hj0⟩)) ⟨z.1, z.2.1, h1⟩ d hz
  · rw [ite_eq_right h1, ite_eq_left hle]
    obtain ⟨c, hc, hcg, hmax⟩ := K.max_owner hp (K.car.grade z.1) (by omega) hle (hle.trans hjt)
    let O := GrowthPaddedOwnerProvenance.origin K.I K.X K.T K.hA K.hB K.hC K.t K.ht c hc (by rw [hcg]; omega)
    obtain ⟨τ, hτ, hr⟩ := K.owner_chart hp c hc (hcg.le.trans hle)
    have hdg : K.I.boundary.grade d ≤ O.birth + 2 :=
      hg.le.trans (hcg.symm.le.trans_eq (congrArg Prod.snd O.owner_index))
    have h1' := (hr z hcg.symm.le).symm.trans ((congrArg τ ((K.tow.rows.E_congr rfl hz).trans
      (O.row_original d ⟨K.I.boundary.isPlan.subset_of_mem (K.I.boundary.scope_mem_plan d), hdg⟩))).trans (K.owner_rec hj0 O hτ hr _))
    rwa [hmax, min_eq_left (K.le_gmax p _ z rfl)] at h1'

theorem bdry_proj (hj0 : 1 ≤ K.j) {p : K.car.below (K.U, K.j) → ExtOrd}
    (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p) (hjt : K.j ≤ K.t + 2) :
    RespectsSemanticsBelow K.I.rows (K.A, K.j) (fun d => min (K.ssup hj0 p (GrowthOrderedBase.field K.I d.1)) (K.ht' p (K.I.boundary.grade d.1))) := by
  refine GradePrefixProjection.respectsBelow (sem := K.I.rows) (BJ := (K.A, K.j))
    (ρ := fun d => K.ssup hj0 p (GrowthOrderedBase.field K.I d)) (K.ht_anti hp hjt) fun k hkj => ?_
  by_cases hk0 : k = 0
  · subst k; exact GrowthSpareRecognition.respectsBelow_zero K.I.rows _
  by_cases hk1 : k = 1
  · subst k; simp only [ht', height, ite_eq_left (le_refl 1), min_top_right]
    have hplan : K.U ∈ K.tow.carrier.plan := by rw [GrowthPaddedTower.build_plan]; exact K.hU
    let q : K.car.below (K.U, 1) → ExtOrd := fun d => p (CellScheme.below.mono (show GradedLe (K.U, 1) (K.U, K.j) from ⟨le_rfl, hj0⟩) d)
    have hq : RespectsSemanticsBelow K.rws (K.U, 1) q := hp.mono (show GradedLe (K.U, 1) (K.U, K.j) from ⟨le_rfl, hj0⟩)
    obtain ⟨a, τ, hτ, hmax, hb, hread, -⟩ := GrowthMixedGradeOne.exists_spare_chart K.I K.X K.T K.hA K.hB K.hC K.tow K.U hplan K.hm hq
    have hl := RelativeLadderLayer.rank_respects K.I.boundary K.I.rows (GrowthOrderedBase.field K.I)
      (fields K.X 1) a (GrowthHigherSources.anchor_lawful_at K.I K.X K.T a) (RelativeLadderLayer.rungs (X := K.fld))
    have he : (fun d : K.I.boundary.below (K.A, 1) => K.ssup hj0 p (GrowthOrderedBase.field K.I d.1)) =
        fun d => τ (SupportLadderRows.source (RelativeLadderLayer.rungs (X := K.fld))
          (RelativeLadderLayer.ranks (fields K.X 1) a (GrowthOrderedBase.field K.I d.1))) :=
      funext fun d => GrowthMixedGradeOne.shadowSup_eq_spare K.I K.X K.T K.hA K.hB K.hC K.tow K.U hplan K.hm hτ hread _
    rw [he]
    by_cases hz : GrowthMixedGradeOne.spareSup K.I K.X K.T K.hA K.hB K.hC K.tow K.U hplan K.hm q = ⊥
    · simp only [fun x => le_bot_iff.mp ((hb x).trans_eq hz)]; exact respectsBelow_bot K.I.rows (K.A, 1)
    · refine map_respects_of_bottom_reflection hl (fun d => d.2.2) (boundedMap_of_witness hτ) fun d => ?_
      have hr := GrowthMixedGradeOne.spare_bottom_reflection K.I K.X K.T K.hA K.hB K.hC K.tow K.U hplan K.hm hτ hread hq hmax hz
        (shadow a (GrowthOrderedBase.field K.I d.1))
      rwa [GrowthSpareRecognition.row_spare, GrowthLeafRecognition.index_shadow_self] at hr
  · obtain ⟨St, hSt, he⟩ := K.admitted_at hj0 hp k (by omega) hkj (hkj.trans hjt)
    simpa only [ht', height, ite_eq_right (by omega : ¬ k ≤ 1), ite_eq_left hkj, ← he] using boundary_lawful_at K.I K.X K.T hSt

def bVal (hj0 : 1 ≤ K.j) (p : K.car.below (K.U, K.j) → ExtOrd) (d : Cell K.I.boundary) : ExtOrd :=
  min (K.ssup hj0 p (GrowthOrderedBase.field K.I d)) (K.ht' p (K.I.boundary.grade d))

def nVal (hj0 : 1 ≤ K.j) (p : K.car.below (K.U, K.j) → ExtOrd) (c : Cell K.tow.carrier) : ExtOrd := by
  classical
  exact if ho : ∃ d, c = K.orig d then K.bVal hj0 p ho.choose
    else if ha : K.tow.carrier.scope c = K.A ∧ K.tow.carrier.grade c ≤ K.j then p (K.pl c ha.1 ha.2)
    else ⊥

theorem nVal_orig (hj0 : 1 ≤ K.j) (p : K.car.below (K.U, K.j) → ExtOrd) (d : Cell K.I.boundary) :
    K.nVal hj0 p (K.orig d) = K.bVal hj0 p d := by
  classical unfold nVal; split_ifs with ho
  · exact congrArg (K.bVal hj0 p) (K.orig_inj ho.choose_spec.symm)
  all_goals exact (ho ⟨d, rfl⟩).elim

theorem nVal_full (hj0 : 1 ≤ K.j) (p : K.car.below (K.U, K.j) → ExtOrd) (c : Cell K.tow.carrier)
    (hc : K.tow.carrier.scope c = K.A) (hg : K.tow.carrier.grade c ≤ K.j) :
    K.nVal hj0 p c = p (K.pl c hc hg) := by
  classical unfold nVal; split_ifs with ho ha
  · obtain ⟨d, rfl⟩ := ho
    exact (GrowthOrderedBase.proper K.I K.hB K.hC d ((congrArg Prod.fst (K.orig_idx d)).symm.trans hc)).elim
  · rfl
  · exact (ha ⟨hc, hg⟩).elim

theorem nat_lawful (hj0 : 1 ≤ K.j) {p : K.car.below (K.U, K.j) → ExtOrd}
    (hp : RespectsSemanticsBelow K.rws (K.U, K.j) p) (hjt : K.j ≤ K.t + 2) :
    RespectsSemanticsBelow K.tow.rows (K.A, K.j) (fun d => K.nVal hj0 p d.1) where
  orderly d := by
    dsimp only
    rcases K.orig_or_full d.1 with ⟨e, he⟩ | hd
    · have hh : GradedLe (K.I.boundary.cell e) (K.A, K.j) := (K.orig_idx e) ▸ (he ▸ d.2)
      simpa only [he, K.nVal_orig, bVal, CellScheme.grade, K.orig_idx] using (K.bdry_proj hj0 hp hjt).orderly ⟨e, hh⟩
    · rw [K.nVal_full hj0 p d.1 hd d.2.2]
      have hv := hp.orderly (K.pl d.1 hd d.2.2)
      have hi := congrArg Prod.snd (K.pl_idx d.1 hd d.2.2)
      change K.car.grade (K.pl d.1 hd d.2.2).1 = K.tow.carrier.grade d.1 at hi
      change _ = extVisibilityReplace _ (K.car.grade _) (K.car.grade _) at hv; rwa [hi] at hv
  locality c := by
    by_cases hc1 : K.tow.carrier.grade c.1 ≤ 1
    · have hplan : K.U ∈ K.tow.carrier.plan := by rw [GrowthPaddedTower.build_plan]; exact K.hU
      let q : K.car.below (K.U, 1) → ExtOrd := fun d => p (CellScheme.below.mono (show GradedLe (K.U, 1) (K.U, K.j) from ⟨le_rfl, hj0⟩) d)
      have hq : RespectsSemanticsBelow K.rws (K.U, 1) q := hp.mono (show GradedLe (K.U, 1) (K.U, K.j) from ⟨le_rfl, hj0⟩)
      obtain ⟨a, τ, hτ, hmax, hb, hread, -⟩ := GrowthMixedGradeOne.exists_spare_chart K.I K.X K.T K.hA K.hB K.hC K.tow K.U hplan K.hm hq
      have hl := GrowthMixedGradeOne.layerSection_lawful K.I K.X K.T K.hA K.hB K.hC K.tow K.U hplan K.hm hτ hq hmax hb hread
      have he : (fun d : K.tow.carrier.below (K.A, 1) => K.nVal hj0 p d.1) =
          fun d => GrowthMixedGradeOne.layerSection K.I K.X K.T K.hA K.hB K.hC K.tow a τ d.1 := funext fun d => by
        obtain ⟨b, hb'⟩ := GrowthMixedGradeOne.eq_baseMap_of_grade_le_one K.I K.X K.T K.hA K.hB K.hC K.tow d.1 d.2.2
        rcases RelativeLadderLayer.cell_cases K.I.boundary (by have := K.hA; omega : 0 < K.A.card) b with ⟨e, rfl⟩ | ⟨v, rfl⟩
        · have hge : K.I.boundary.grade e ≤ 1 := (congrArg Prod.snd (K.orig_idx e)).symm.le.trans ((congrArg K.tow.carrier.grade hb').symm.le.trans d.2.2)
          rw [hb']; change K.nVal hj0 p (K.orig e) = _
          rw [K.nVal_orig, bVal, ht', height, ite_eq_left hge, min_top_right,
            GrowthMixedGradeOne.layerSection_baseMap, GrowthSpareRecognition.ladderRow_spare_old K.I K.X K.hA a e]
          exact GrowthMixedGradeOne.shadowSup_eq_spare K.I K.X K.T K.hA K.hB K.hC K.tow K.U hplan K.hm hτ hread _
        · rw [hb', K.nVal_full hj0 p _ (congrArg Prod.fst (K.lad_idx v)) ((congrArg Prod.snd (K.lad_idx v)).le.trans hj0),
            GrowthMixedGradeOne.layerSection_baseMap, GrowthSpareRecognition.ladderRow_spare_added K.I K.X K.hA a v]
          exact (hread v).symm
      exact (he.symm ▸ hl).locality ⟨c.1, c.2.1, hc1⟩
    rcases c with ⟨c, hcut⟩
    have hge2 : 2 ≤ K.tow.carrier.grade c := by change ¬ K.tow.carrier.grade c ≤ 1 at hc1; omega
    rcases K.orig_or_full c with ⟨d, hd⟩ | hc
    · have hgd : K.I.boundary.grade d ≤ K.j := (congrArg Prod.snd (K.orig_idx d)).symm.le.trans ((congrArg K.tow.carrier.grade hd).symm.le.trans hcut.2)
      subst c
      have hresp : RespectsSemanticsBelow K.tow.rows (K.tow.carrier.cell (K.orig d)) (fun x => K.nVal hj0 p x.1) :=
        (K.tow.base_respects (RelativeLadderLayer.old K.I.boundary (by have := K.hA; omega : 0 < K.A.card) d) _).mpr
          ((RelativeLadderLayer.old_respects_iff K.I.boundary K.I.rows (by have := K.hA; omega : 0 < K.A.card)
            (GrowthOrderedBase.field K.I) (fields K.X 1) (GrowthOrderedBase.proper K.I K.hB K.hC) d _).mpr
            (by
              have hl := (K.bdry_proj hj0 hp hjt).mono
                (show GradedLe (K.I.boundary.cell d) (K.A, K.j) from ⟨K.I.boundary.isPlan.subset_of_mem (K.I.boundary.scope_mem_plan d), hgd⟩)
              convert hl using 1; funext x; exact K.nVal_orig hj0 p x.1))
      exact hresp.locality ⟨K.orig d, GradedLe.refl _⟩
    · let O := GrowthPaddedOwnerProvenance.origin K.I K.X K.T K.hA K.hB K.hC K.t K.ht c hc hge2
      obtain ⟨τ, hτ, hr⟩ := K.owner_chart hp c hc hcut.2
      refine hτ.transformsTo fun d => ?_
      dsimp only [CellScheme.below.incl]
      rw [gTop_of_le (show K.tow.carrier.grade d.1 ≤ K.tow.carrier.grade c from d.2.2), min_top_right, K.nVal_full hj0 p c hc hcut.2]
      rcases K.orig_or_full d.1 with ⟨e, he⟩ | hdf
      · have hed : GradedLe (K.I.boundary.cell e) (K.tow.carrier.cell c) := (K.orig_idx e) ▸ (he ▸ d.2)
        have hle_h : p (K.pl c hc hcut.2) ≤ K.ht' p (K.I.boundary.grade e) := by
          unfold ht' height; by_cases hi1 : K.I.boundary.grade e ≤ 1
          · rw [ite_eq_left hi1]; exact le_top
          · have hltj : K.I.boundary.grade e ≤ K.j := hed.2.trans hcut.2
            rw [ite_eq_right hi1, ite_eq_left hltj]
            exact (K.le_gmax p _ _ (congrArg Prod.snd (K.pl_idx c hc hcut.2))).trans
              (K.gmax_anti hp _ _ (by omega) hge2 hed.2 hcut.2 (hcut.2.trans hjt))
        have hs : K.tow.rows.E c d = fields K.X (O.birth + 2) O.member (GrowthOrderedBase.field K.I e) :=
          (K.tow.rows.E_congr rfl he).trans (O.row_original e (O.owner_index ▸ hed))
        rw [hs, K.owner_rec hj0 O hτ hr, he, K.nVal_orig, bVal, min_assoc, min_eq_right hle_h]
      · have hgd := d.2.2.trans hcut.2
        have hz : K.car.grade (K.pl d.1 hdf hgd).1 ≤ K.tow.carrier.grade c := (congrArg Prod.snd (K.pl_idx d.1 hdf hgd)).le.trans d.2.2
        rw [K.nVal_full hj0 p d.1 hdf hgd]
        exact (hr _ hz).symm.trans (congrArg τ (K.tow.rows.E_congr rfl (K.ers_pl d.1 hdf hgd)))
  availability c v hs hg := by
    rcases K.orig_or_full v.1 with ⟨e, he⟩ | hv
    · have hev : K.tow.carrier.cell v.1 = K.I.boundary.cell e := he ▸ K.orig_idx e
      rcases K.orig_or_full c.1 with ⟨d, hd⟩ | hc
      · have hdc : K.tow.carrier.cell c.1 = K.I.boundary.cell d := hd ▸ K.orig_idx d
        obtain ⟨w, hw, hle⟩ := (K.bdry_proj hj0 hp hjt).availability ⟨d, hdc ▸ c.2⟩ ⟨e, hev ▸ v.2⟩
          ((congrArg Prod.fst hdc).symm.le.trans (hs.trans (congrArg Prod.fst hev).le))
          ((congrArg Prod.snd hdc).symm.trans (hg.trans (congrArg Prod.snd hev)))
        exact ⟨⟨K.orig w.1, (K.orig_idx w.1) ▸ w.2⟩, (K.orig_idx w.1).trans (hw.trans hev.symm),
          by simpa only [hd, K.nVal_orig, bVal] using hle⟩
      · exact (GrowthOrderedBase.proper K.I K.hB K.hC e (le_antisymm (K.I.boundary.isPlan.subset_of_mem (K.I.boundary.scope_mem_plan e))
          (hc.symm.le.trans (hs.trans (congrArg Prod.fst hev).le)))).elim
    · obtain ⟨w, hw, hwg, hmax⟩ := K.max_owner hp (K.tow.carrier.grade v.1) (K.tow.carrier.grade_pos v.1) v.2.2 (v.2.2.trans hjt)
      refine ⟨⟨w, hw.le, hwg.le.trans v.2.2⟩, Prod.ext (hw.trans hv.symm) hwg, ?_⟩
      rw [K.nVal_full hj0 p w hw (hwg.le.trans v.2.2), hmax, ← hg]
      rcases K.orig_or_full c.1 with ⟨e, he⟩ | hf
      · have he' : K.tow.carrier.grade c.1 = K.I.boundary.grade e := he ▸ congrArg Prod.snd (K.orig_idx e)
        rw [he', he, K.nVal_orig, bVal, ht', height]
        split_ifs with he1
        · rw [min_top_right, le_antisymm he1 (K.I.boundary.grade_pos e)]
          exact Finset.sup_le fun _ _ => K.le_gmax p 1 _ (congrArg Prod.snd (K.lat_idx hj0 _))
        · exact min_le_right _ _
        · exact (min_le_right _ _).trans bot_le
      · rw [K.nVal_full hj0 p c.1 hf c.2.2]
        have hi := congrArg Prod.snd (K.pl_idx c.1 hf c.2.2)
        exact K.le_gmax p (K.tow.carrier.grade c.1) (K.pl c.1 hf c.2.2) hi

end SCtx

/-! ## Public theorems consumed by replicated readback and bountifulness -/

section Public

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft
    I.commonRight I.visibleRight I.faceRight X)
  (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A) (t : ℕ) (ht : t + 2 ≤ A.card)

local notation "D" => carrier I X T hA hB hC t ht
local notation "Rows" => rows I X T hA hB hC t ht

abbrev mkSCtx (U : Finset ι) (hU : U ∈ R)
    (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U) (j : ℕ) (hj : j ≤ U.card) : SCtx ι :=
  ⟨A, B, C, R, m, n, J, I, X, T, hA, hB, hC, t, ht, U, hU, hm, j, hj⟩

theorem exists_admitted_at (U : Finset ι) (hU : U ∈ R)
    (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U) (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
    {p : (D).below (U, j) → ExtOrd} (hp : RespectsSemanticsBelow Rows (U, j) p)
    (k : ℕ) (hk : 2 ≤ k) (hkj : k ≤ j) (hkt : k ≤ t + 2) :
    ∃ St : State I.right.scheme I.left.scheme, Admitted X k St ∧
      ∀ f, St.profile f = min (shadowSup I X T hA hB hC t ht U hU hm j hj hj0 p f)
        (gradeMax I X T hA hB hC t ht U j p k) :=
  (mkSCtx I X T hA hB hC t ht U hU hm j hj).admitted_at hj0 hp k hk hkj hkt

theorem height_antitone (U : Finset ι) (hU : U ∈ R)
    (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U) (j : ℕ) (hj : j ≤ U.card)
    {p : (D).below (U, j) → ExtOrd} (hp : RespectsSemanticsBelow Rows (U, j) p) (hjt : j ≤ t + 2) :
    Antitone (height I X T hA hB hC t ht U j p) :=
  (mkSCtx I X T hA hB hC t ht U hU hm j hj).ht_anti hp hjt

theorem projection_readback (U : Finset ι) (hU : U ∈ R)
    (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U) (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
    {p : (D).below (U, j) → ExtOrd} (hp : RespectsSemanticsBelow Rows (U, j) p) (hjt : j ≤ t + 2)
    (z : (D).below (U, j)) (d : Cell I.boundary)
    (hz : erase I X T hA hB hC t ht z.1 = original I X T hA hB hC t ht d) :
    p z = min (shadowSup I X T hA hB hC t ht U hU hm j hj hj0 p (GrowthOrderedBase.field I d))
      (height I X T hA hB hC t ht U j p (I.boundary.grade d)) :=
  (mkSCtx I X T hA hB hC t ht U hU hm j hj).proj_rb hj0 hp hjt z d hz

theorem lawfulExtension (U : Finset ι) (hU : U ∈ R)
    (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U) (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
    (hjt : j ≤ t + 2) (V : Finset ι) (hUV : U ⊆ V) :
    ExtensionInjectivity.LawfulExtension Rows (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) := by
  let K := mkSCtx I X T hA hB hC t ht U hU hm j hj
  intro p hp
  refine ⟨fun z => K.nVal hj0 p (K.ers z.1),
    ScopeReplicationSemantics.duplicateBelow_respects K.tow.carrier B C
      (GrowthReplicatedRows.proper_covered K.tow) K.tow.rows (J := (V, j)) (K := (A, j))
      (fun d => ⟨K.tow.carrier.isPlan.subset_of_mem (K.tow.carrier.scope_mem_plan _),
        (ScopeReplicationCarrier.erase_grade K.tow.carrier B C d.1).le.trans d.2.2⟩)
      (K.nat_lawful hj0 hp hjt),
    fun z => ?_⟩
  change K.nVal hj0 p (K.ers z.1) = p z
  rcases K.orig_or_full (K.ers z.1) with ⟨d, hd⟩ | hz
  · rw [hd, K.nVal_orig]; exact (K.proj_rb hj0 hp hjt z d hd).symm
  · rw [K.nVal_full hj0 p _ hz ((ScopeReplicationCarrier.erase_grade K.tow.carrier B C z.1).le.trans z.2.2)]
    exact (GrowthReplicatedRows.copy_eq K.tow hp z _
      (z.2.1.trans (congrArg Prod.fst (K.pl_idx _ _ _)).symm.le) (K.ers_pl _ _ _).symm).symm

theorem cappedLift (U : Finset ι) (hU : U ∈ R)
    (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U) (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
    (hjt : j ≤ t + 2) (V : Finset ι) (hV : V ∈ R)
    (hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V) (hjV : j ≤ V.card) (hUV : U ⊆ V) :
    CoatomBoundaryExtension.CappedLift Rows (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) := by
  let SV := mkSCtx I X T hA hB hC t ht V hV hmV j hjV
  refine (ExtensionInjectivity.allCapsExtension_of_extension_injective
    (lawfulExtension I X T hA hB hC t ht U hU hm j hj hj0 hjt V hUV) fun r s hr hs hag z => ?_).cappedLift
  have haux (w : SV.car.below (V, j)) (hw : SV.tow.carrier.scope (SV.ers w.1) = A) : r w = s w :=
    ScopeReplicationRestriction.auxiliary_eq SV.tow.carrier B C (GrowthReplicatedRows.proper_covered SV.tow) SV.tow.rows
      (by rw [GrowthPaddedTower.build_plan]; exact hU) hm hj
      (by rw [GrowthPaddedTower.build_plan]; exact hV) hmV hjV hUV hr hs hag w hw
  rcases SV.orig_or_full (SV.ers z.1) with ⟨d, hd⟩ | hz
  · rw [SV.proj_rb hj0 hr hjt z d hd, SV.proj_rb hj0 hs hjt z d hd]
    congr 1
    · exact Finset.sup_congr rfl fun _ _ => haux _ (by rw [SV.ers_lat]; exact congrArg Prod.fst (SV.lad_idx _))
    · unfold SCtx.ht' height; split_ifs with hk hkj
      · rfl
      · have hle {a b : SV.car.below (V, j) → ExtOrd} (ha : RespectsSemanticsBelow SV.rws (V, j) a)
            (heq : ∀ w : SV.car.below (V, j), SV.tow.carrier.scope (SV.ers w.1) = A → a w = b w) :
            SV.gmax a (I.boundary.grade d) ≤ SV.gmax b (I.boundary.grade d) := by
          obtain ⟨c, hc, hg, hmax⟩ := SV.max_owner ha _ (by omega) hkj (hkj.trans hjt)
          rw [← hmax, heq _ (by rw [SV.ers_pl]; exact hc)]
          exact SV.le_gmax b _ _ ((congrArg Prod.snd (SV.pl_idx _ _ _)).trans hg)
        exact le_antisymm (hle hr haux) (hle hs fun w hw => (haux w hw).symm)
      · rfl
  · exact haux z hz

end Public

end
end VaughtConjecture.Knight.GrowthHigherMixed
