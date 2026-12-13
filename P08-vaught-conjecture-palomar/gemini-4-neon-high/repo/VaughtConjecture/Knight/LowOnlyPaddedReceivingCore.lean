/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyOrderedSources
public import VaughtConjecture.Knight.PaddedLadder
public import VaughtConjecture.Knight.OwnerwiseDecoding
public import VaughtConjecture.Knight.AmalgamatedBoundaryPlan
public import VaughtConjecture.Knight.CappedLiftComposition
public import VaughtConjecture.Knight.PaddedLifts
public import VaughtConjecture.Knight.OrderedFaceRestriction
public import VaughtConjecture.Knight.FiniteCoverReceivingCore
public import VaughtConjecture.Knight.TopSupportReceiving

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd CappedDonor LowOnly LowOnlyOrderedLadder
open AmalgamationPlan CoatomBoundaryExtension GradeTailRestoration TargetGradeLifting
open SourcePrefixRows SharpWitnessComposition PairedSlotComparison LadderScalarRendering LowSeparator

noncomputable section

/-! ## Anchor and scalar helper lemmas -/

namespace LowOnlyPaddedInternal

def aState {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K) {j : ℕ} (a : F.Anchor j) : State P C :=
  State.ofProfile a.val

theorem aState_adm {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K) {j : ℕ} (a : F.Anchor j) :
    F.Admissible j (aState F a) := by
  obtain ⟨St, hSt, he⟩ := a.property.2
  have hs : aState F a = St := State.profile_injective ((State.profile_ofProfile a.val).trans he.symm)
  exact hs.symm ▸ hSt

theorem aState_prof {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K) {j : ℕ} (a : F.Anchor j) :
    (aState F a).profile = F.fields j a := State.profile_ofProfile a.val

theorem aState_prop {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K) {j : ℕ} (a : F.Anchor j)
    (d : Field P C) : (aState F a).profile d ≠ ⊤ := by
  rw [aState_prof]; exact F.anchor_proper a d

theorem map_donorMax {X : Type*} [Fintype X] (N : X → Prop) [DecidablePred N] {k : ℕ} {σ : ExtOrd → ExtOrd}
    (hσ : BoundedMap k σ) {a s : X → ExtOrd} (hf : ∀ f, σ (a f) = s f) :
    σ (donorMax N a) = donorMax N s := by
  apply le_antisymm
  · rcases donorMax_cases N a with hz | ⟨d, hd, he⟩
    · rw [hz, hσ.bot]; exact bot_le
    · rw [← he, hf]; exact le_donorMax N s hd
  · apply donorMax_le; intro d hd; rw [← hf]; exact hσ.mono (le_donorMax N a hd)

theorem effC_iff {n : ℕ} {E : SemScheme n} (j : ℕ) (d : Cell E.scheme) :
    E.scheme.grade d ≤ (effC n j).2 ↔ E.scheme.grade d ≤ j :=
  ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h (gradeC_le d)⟩

theorem sep_of_cap {D : Type*} {w q : D → ExtOrd} {lo hi : D} {a δ : ExtOrd}
    (hwlo : w lo = a) (hwhi : w hi = ⊤) (hδ : a < δ)
    (hcap : ∀ d, min (q d) δ = min (w d) δ) : q lo < q hi := by
  have hlo : q lo = a := (AmbientGradeCharts.eq_of_cap_below (hcap lo) (hwlo.trans_lt hδ)).trans hwlo
  have hhi : δ ≤ q hi := min_eq_right_iff.mp (by have he := hcap hi; rwa [hwhi, min_top_left] at he)
  exact hlo.trans_lt (hδ.trans_le hhi)

theorem exact_of_cap_top {D X : Type*} {w q : D → ExtOrd} {p : X → ExtOrd}
    (f : X → D) {δ : ExtOrd} (hw : ∀ d, w (f d) = p d) (hcap : ∀ d, min (q d) δ = min (w d) δ)
    (hproper : ∀ d, p d ≠ ⊤ → p d < δ) (htop : ∀ d, p d = ⊤ → q (f d) = ⊤) (d : X) :
    q (f d) = p d := by
  by_cases hd : p d = ⊤
  · exact (htop d hd).trans hd.symm
  · exact (AmbientGradeCharts.eq_of_cap_below (hcap (f d)) ((hw d).trans_lt (hproper d hd))).trans (hw d)

/-! ## Bundled context for the padded LOW tower and readback -/

structure LCtx (ι : Type*) [DecidableEq ι] (K : ℕ) where
  A : Finset ι
  B : Finset ι
  C : Finset ι
  R : Finset (Finset ι)
  m : ℕ
  n : ℕ
  I : WholeDonorBoundary.Input A B C R m n n
  F : LowOnly.Family I.left I.right K
  hroot : ∀ i : Cell I.common.scheme,
    ∃ a : I.left.scheme.below (F.root.A, F.root.A.card),
      a.1 = I.shared.f i ∧ (F.root.face a).1 = I.shared.g i
  hA : 2 ≤ A.card
  hB : B ⊂ A
  hC : C ⊂ A

namespace LCtx

variable {ι : Type*} [DecidableEq ι] {K : ℕ} (L : LCtx ι K)

abbrev pctx : PaddedLadder.Ctx L.A where
  D := L.I.boundary
  sem := L.I.rows
  hcons := L.I.consistent
  hproper := proper L.I L.hB L.hC
  hA := L.hA
  Fld := Field L.I.left L.I.right
  fintypeFld := inferInstance
  field := field L.I
  State := State L.I.left L.I.right
  profile := State.profile
  Adm := L.F.Admissible
  Anchor := L.F.Anchor
  fintypeAnchor _ := inferInstance
  fields := L.F.fields
  anchor_inv _ a := a.property.1
  anchor_state _ a := aState L.F a
  anchor_state_adm _ a := aState_adm L.F a
  anchor_state_prof _ a := aState_prof L.F a
  normAnchor hk hkj _ hS hp := L.F.normalizedAnchor hk hkj hS hp
  normAnchor_fields hk hkj _ hS hp := L.F.normalizedAnchor_fields hk hkj hS hp
  profile_vis_one hj _ hS := L.F.profile_visible_one hj hS
  boundary_lawful j St hSt := boundary_lawful_at L.I L.F L.hroot j St hSt

abbrev build (t : ℕ) (ht : t + 2 ≤ L.A.card) : PaddedLadder.Layer L.pctx (t + 2) := L.pctx.build t ht

def orig (t : ℕ) (ht : t + 2 ≤ L.A.card) (d : Cell L.I.boundary) : Cell (L.build t ht).carrier :=
  (L.build t ht).baseMap (RelativeLadderLayer.old L.I.boundary (by have := L.hA; omega) d)

theorem orig_idx (t : ℕ) (ht : t + 2 ≤ L.A.card) (d : Cell L.I.boundary) :
    (L.build t ht).carrier.cell (L.orig t ht d) = L.I.boundary.cell d :=
  ((L.build t ht).base_index _).trans (RelativeLadderLayer.old_index L.I.boundary (by have := L.hA; omega) d)

def donorFace (t : ℕ) (ht : t + 2 ≤ L.A.card) : ExactSemanticFace L.I.leftRows (L.build t ht).rows :=
  PaddedLifts.buildFace L.pctx L.I.leftFace L.hB.not_ge t ht

def privFace (t : ℕ) (ht : t + 2 ≤ L.A.card) : ExactSemanticFace L.I.rightRows (L.build t ht).rows :=
  PaddedLifts.buildFace L.pctx L.I.rightFace L.hC.not_ge t ht

/-! ### Charts and lifting -/

theorem chart_two {q : L.pctx.carrier.below (L.A, 2) → ExtOrd}
    (hq : RespectsSemanticsBelow L.pctx.rows (L.A, 2) q) :
    ∃ a : L.F.Anchor 2, ∃ σ : ExtOrd → ExtOrd, ∃ M : ExtOrd,
      Witness (gTop 2) σ ∧ (∀ d, L.pctx.carrier.grade d.1 = 2 → q d ≤ M) ∧
      ∀ d, σ (L.pctx.source a d.1) = min (q d) M := by
  obtain ⟨a₀, _⟩ := L.F.exists_rank_anchor (by decide : 1 ≤ 2) (L.F.zero_admissible 2)
  exact PaddedLifts.exists_chart_two L.pctx a₀ hq

theorem chart_step {k : ℕ} (P : PaddedLadder.Layer L.pctx k) (hk : 2 ≤ k) (hnext : k + 1 ≤ L.A.card)
    {q : (P.stepCarrier hnext).below (L.A, k + 1) → ExtOrd}
    (hq : RespectsSemanticsBelow (P.stepRows hk hnext) (L.A, k + 1) q) :
    ∃ a : L.F.Anchor (k + 1), ∃ σ : ExtOrd → ExtOrd, ∃ M : ExtOrd,
      Witness (gTop (k + 1)) σ ∧ (∀ d, (P.stepCarrier hnext).grade d.1 = k + 1 → q d ≤ M) ∧
      ∀ d, σ (P.stepSource hk hnext a d.1) = min (q d) M := by
  obtain ⟨a₀, _⟩ := L.F.exists_rank_anchor (Nat.succ_pos k) (L.F.zero_admissible (k + 1))
  exact PaddedLifts.exists_chart_step P hk hnext a₀ hq

private def sideAt {k : ℕ} {E : SemScheme L.n} {D : CellScheme L.A} (o : Cell L.I.boundary → Cell D)
    (ho : ∀ d, D.cell (o d) = L.I.boundary.cell d) {V : Finset ι} {e : Fin L.n ↪ ι} {he : Finset.univ.image e = V}
    (G : ExactSemanticFace (PointImageSemantics.rows E.scheme e he E.rows) L.I.rows)
    (d : E.scheme.below (effC L.n k)) : D.below (L.A, k) :=
  ⟨o (G.map d.1), by
    rw [ho]; exact ⟨L.I.boundary.isPlan.subset_of_mem (L.I.boundary.scope_mem_plan _),
      (congrArg Prod.snd (G.index d.1)).le.trans (d.2.2.trans (min_le_left _ _))⟩⟩

private theorem sideAt_grade {k : ℕ} {E : SemScheme L.n} {D : CellScheme L.A} (o : Cell L.I.boundary → Cell D)
    (ho : ∀ d, D.cell (o d) = L.I.boundary.cell d) {V : Finset ι} {e : Fin L.n ↪ ι} {he : Finset.univ.image e = V}
    (G : ExactSemanticFace (PointImageSemantics.rows E.scheme e he E.rows) L.I.rows)
    (d : E.scheme.below (effC L.n k)) : D.grade (L.sideAt o ho G d).1 = E.scheme.grade d.1 :=
  (congrArg Prod.snd (ho (G.map d.1))).trans (congrArg Prod.snd (G.index d.1))

def stepOrig {k : ℕ} (P : PaddedLadder.Layer L.pctx k) (hnext : k + 1 ≤ L.A.card) (d : Cell L.I.boundary) :
    Cell (P.stepCarrier hnext) :=
  P.stepOld hnext (P.baseMap (RelativeLadderLayer.old L.I.boundary (by have := L.hA; omega) d))

theorem stepOrig_idx {k : ℕ} (P : PaddedLadder.Layer L.pctx k) (hnext : k + 1 ≤ L.A.card) (d : Cell L.I.boundary) :
    (P.stepCarrier hnext).cell (L.stepOrig P hnext d) = L.I.boundary.cell d := by
  rw [stepOrig, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index, P.base_index, RelativeLadderLayer.old_index]

theorem stepSrc_orig {k : ℕ} (P : PaddedLadder.Layer L.pctx k) (hk : 2 ≤ k) (hnext : k + 1 ≤ L.A.card)
    (a : L.F.Anchor (k + 1)) (d : Cell L.I.boundary) :
    P.stepSource hk hnext a (L.stepOrig P hnext d) = L.F.fields (k + 1) a (field L.I d) :=
  (P.stepSource_old hk hnext a _).trans ((P.original_readback (Nat.le_succ k)
    (aState L.F a) (aState_adm L.F a) (aState_prop L.F a)
    (fun _ hz => (sourceGrid_visible hz).mono (Nat.le_succ k))
    ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ k))
    (fun f => by change (aState L.F a).profile f ≤ _; rw [aState_prof]; exact L.F.anchor_bound a f) d).trans
    (congrFun (aState_prof L.F a) (field L.I d)))

private theorem side_lift2 {E : SemScheme L.n} {V : Finset ι} {e : Fin L.n ↪ ι} {he : Finset.univ.image e = V}
    (G : ExactSemanticFace (PointImageSemantics.rows E.scheme e he E.rows) L.I.rows)
    (prevAt : E.scheme.below (effC L.n 1) → L.pctx.base.below (L.A, 1))
    (hid : ∀ d : E.scheme.below (effC L.n 1),
      lowerIncl (Nat.le_succ 1) (PaddedLifts.lowerEquiv_two L.pctx (prevAt d)) =
        L.sideAt L.pctx.original L.pctx.original_index G
          (CellScheme.below.mono (show GradedLe (effC L.n 1) (effC L.n 2) from ⟨Finset.Subset.refl _, min_le_min_right L.n (Nat.le_succ 1)⟩) d))
    (hprev : ∀ (p : E.scheme.below (effC L.n 1) → ExtOrd) (q : L.pctx.base.below (L.A, 1) → ExtOrd) (γ : ExtOrd),
      RespectsSemanticsBelow E.rows (effC L.n 1) p → RespectsSemanticsBelow L.pctx.baseRows (L.A, 1) q →
      SelfVis 1 γ → (∀ d, min (q (prevAt d)) γ = min (p d) γ) →
      ∃ r, RespectsSemanticsBelow L.pctx.baseRows (L.A, 1) r ∧
        (∀ d, r (prevAt d) = p d) ∧ ∀ d, min (r d) γ = min (q d) γ)
    (sideVal : State L.I.left L.I.right → E.scheme.below (effC L.n 2) → ExtOrd)
    (sideField : Cell E.scheme → Field L.I.left L.I.right)
    (hsideLawful : ∀ {St}, L.F.Admissible 2 St → RespectsSemanticsBelow E.rows (effC L.n 2) (sideVal St))
    (hsideRead : ∀ {St}, L.F.Admissible 2 St → ∀ d : E.scheme.below (effC L.n 2), St.profile (field L.I (G.map d.1)) = sideVal St d)
    (hsideEq : ∀ {St}, L.F.Admissible 2 St → ∀ d : E.scheme.below (effC L.n 2), St.profile (sideField d.1) = sideVal St d)
    (hbot : ∀ {p : E.scheme.below (effC L.n 2) → ExtOrd}, RespectsSemanticsBelow E.rows (effC L.n 2) p →
      ∃ St, L.F.Admissible 2 St ∧ sideVal St = p)
    (hprot : ∀ {St : State L.I.left L.I.right}, L.F.Admissible 2 St →
      St.profile ∈ CanonicalPairedProfiles.inventory (Field L.I.left L.I.right) 2 →
      ∀ (b : ℕ) (v : E.scheme.below (effC L.n 2) → ExtOrd), RespectsSemanticsBelow E.rows (effC L.n 2) v →
        (∀ d, min (v d) (CanonicalPairedInverse.grid 2 b) = min (sideVal St d) (CanonicalPairedInverse.grid 2 b)) →
        ∃ St', L.F.Admissible 2 St' ∧ sideVal St' = v ∧ Nonempty (L.F.ProtectedRepair St.profile St' 2 b))
    {p : E.scheme.below (effC L.n 2) → ExtOrd} {q : L.pctx.carrier.below (L.A, 2) → ExtOrd}
    (hp : RespectsSemanticsBelow E.rows (effC L.n 2) p)
    (hq : RespectsSemanticsBelow L.pctx.rows (L.A, 2) q) {γ : ExtOrd} (hγ : SelfVis 2 γ)
    (hag : ∀ d, min (q (L.sideAt L.pctx.original L.pctx.original_index G d)) γ = min (p d) γ) :
    ∃ r, RespectsSemanticsBelow L.pctx.rows (L.A, 2) r ∧
      (∀ d, r (L.sideAt L.pctx.original L.pctx.original_index G d) = p d) ∧ ∀ d, min (r d) γ = min (q d) γ := by
  let atE := L.sideAt (k := 2) L.pctx.original L.pctx.original_index G
  have hgr := L.sideAt_grade (k := 2) L.pctx.original L.pctx.original_index G
  have hrest {u : L.pctx.carrier.below (L.A, 2) → ExtOrd} {M : ExtOrd}
      (hu : RespectsSemanticsBelow L.pctx.rows (L.A, 2) u) (hM : SelfVis 2 M)
      (hread : ∀ d, u (atE d) = min (p d) M) (hbound : ∀ d, u d ≤ M) (hmax : ∀ d, E.scheme.grade d.1 = 2 → p d ≤ M) :=
    PaddedLifts.restore_of_splice (show GradedLe (effC L.n 1) (effC L.n 2) from ⟨Finset.Subset.refl _, min_le_min_right L.n (Nat.le_succ 1)⟩)
      (min_le_left 2 L.n) atE prevAt hgr (PaddedLifts.lowerEquiv_two L.pctx) (PaddedLifts.lower_respects_iff_two L.pctx)
      hid (fun d hd => ⟨⟨d.1, Finset.subset_univ _, le_min hd (gradeC_le d.1)⟩, rfl,
        Subtype.ext (congrArg Subtype.val (hid ⟨d.1, Finset.subset_univ _, le_min hd (gradeC_le d.1)⟩)).symm⟩)
      hprev hp hu hM hread hbound hmax
  refine PaddedLifts.all_cap_lift_of atE hq hγ hag
    (fun _ => by
      obtain ⟨St, hSt, hr⟩ := hbot hp
      obtain ⟨Q, hQ, hcanon, δ, hδ, hread, hreflect⟩ := L.F.exists_supported_decoder (by decide : 1 ≤ 2) hSt
      let a : L.F.Anchor 2 := ⟨Q.profile, hcanon, Q, hQ, rfl⟩
      exact ⟨_, PaddedLifts.decoded_lawful_two L.pctx a hδ hreflect
        (by simpa only [a, hread, Family.fields] using boundary_lawful_at L.I L.F L.hroot 2 St hSt),
        fun d => ((congrArg δ (L.pctx.original_readback a _)).trans (hread _)).trans ((hsideRead hSt d).trans (congrFun hr d))⟩)
    (fun hpos ha => PaddedLifts.active_lift_of_restore atE hp hq hγ hpos ha hag
      (PaddedLifts.exists_max_effC (by decide) hp)
      (fun c hc hg hpc => PaddedLifts.owner_capped_of_protected (Fld := Field L.I.left L.I.right)
        atE hgr (L.F.fields 2) L.pctx.source L.pctx.source_lawful L.pctx.source_short L.pctx.source_supported
        (fun a' a {_} hh hg' => L.pctx.source_prefix a' a hh hg') L.chart_two (fun a => by
          obtain ⟨St, hSt, he⟩ := a.property.2
          have hcanon : St.profile ∈ CanonicalPairedProfiles.inventory (Field L.I.left L.I.right) 2 := he.symm ▸ a.property.1
          have ha' : a = ⟨St.profile, hcanon, St, hSt, rfl⟩ := Subtype.ext he.symm; subst ha'
          refine ⟨sideVal St, hsideLawful hSt, fun d => (L.pctx.original_readback _ _).trans (hsideRead hSt d),
            fun d => hsideEq hSt d ▸ CanonicalPairedProfiles.inventory_coded _ _ hcanon (sideField d.1),
            fun d => hsideEq hSt d ▸ CanonicalPairedProfiles.inventory_short _ _ hcanon (sideField d.1),
            fun b _ v hv hpre => ?_⟩
          obtain ⟨St', hSt', he', ⟨r⟩⟩ := hprot hSt hcanon b v hv hpre
          exact ⟨r.anchor, r.decoder, r.witness, r.reaches, r.grid_fixed, r.boundary_fixed, r.prefix_eq,
            fun d => ((congrArg r.decoder (L.pctx.original_readback r.anchor _)).trans (r.readback _)).trans
              ((hsideRead hSt' d).trans (congrFun he' d))⟩)
        c hc hg hp hq hγ hpos hpc hag)
      (fun hu hM hread hbound hmax => hrest hu hM hread hbound hmax))
    (fun hi hu hread hbound => hrest hu hγ hread hbound hi)

private theorem through_two (hcover : ∀ S ∈ L.R, S ≠ L.A → S ⊆ L.B ∨ S ⊆ L.C) : Through L.pctx.rows 2 := by
  let Gd := PaddedLifts.initialFace L.pctx L.I.leftFace L.hB.not_ge
  let Gp := PaddedLifts.initialFace L.pctx L.I.rightFace L.hC.not_ge
  have hlow_d : CappedLift L.pctx.rows (show GradedLe (L.B, 1) (L.A, 1) from ⟨L.hB.subset, le_rfl⟩) :=
    PaddedLifts.lift_of_base_equiv L.hB.subset (PaddedLifts.fullEquiv L.I.left L.I.placeLeft L.I.imageLeft Gd rfl (effC_iff 1))
      (PaddedLifts.lowerEquiv_two L.pctx) (L.F.sideAt L.I.boundary (by have := L.hA; omega) (donorIncl L.I)) (fun _ => rfl)
      (PaddedLifts.full_respects_iff L.I.left L.I.placeLeft L.I.imageLeft Gd rfl (effC_iff 1))
      (PaddedLifts.lower_respects_iff_two L.pctx) (fun h1 h2 h3 h4 => LowOnlyOrderedLadder.donor_lift L.I L.F L.hroot (by have := L.hA; omega) L.hB L.hC h1 h2 h3 h4)
  have hlow_p : CappedLift L.pctx.rows (show GradedLe (L.C, 1) (L.A, 1) from ⟨L.hC.subset, le_rfl⟩) :=
    PaddedLifts.lift_of_base_equiv L.hC.subset (PaddedLifts.fullEquiv L.I.right L.I.placeRight L.I.imageRight Gp rfl (effC_iff 1))
      (PaddedLifts.lowerEquiv_two L.pctx) (L.F.sideAt L.I.boundary (by have := L.hA; omega) (privateIncl L.I)) (fun _ => rfl)
      (PaddedLifts.full_respects_iff L.I.right L.I.placeRight L.I.imageRight Gp rfl (effC_iff 1))
      (PaddedLifts.lower_respects_iff_two L.pctx) (fun h1 h2 h3 h4 => LowOnlyOrderedLadder.private_lift L.I L.F L.hroot (by have := L.hA; omega) L.hB L.hC h1 h2 h3 h4)
  have htwo_d : CappedLift L.pctx.rows (show GradedLe (L.B, 2) (L.A, 2) from ⟨L.hB.subset, le_rfl⟩) :=
    PaddedLifts.lift_of_equiv_at L.hB.subset (PaddedLifts.fullEquiv L.I.left L.I.placeLeft L.I.imageLeft Gd rfl (effC_iff 2))
      _ (fun _ => rfl) (PaddedLifts.full_respects_iff L.I.left L.I.placeLeft L.I.imageLeft Gd rfl (effC_iff 2))
      (fun _ _ _ hp hq hγ hag => L.side_lift2 L.I.leftFace (L.F.sideAt L.I.boundary (by have := L.hA; omega) (donorIncl L.I)) (fun _ => rfl)
        (fun _ _ _ h1 h2 h3 h4 => LowOnlyOrderedLadder.donor_lift L.I L.F L.hroot (by have := L.hA; omega) L.hB L.hC h1 h2 h3 h4)
        (fun St => St.lowerP 2) .inl (fun hSt => hSt.lawfulP) (fun {St} _ d => field_donor L.I St d.1) (fun _ _ => rfl)
        (fun hp => L.F.donor_bottom_supply hp)
        (fun hSt hcanon _ _ hv hpre => L.F.donor_protected_repair (by decide) hSt hcanon hv hpre)
        hp hq hγ hag)
  have htwo_p : CappedLift L.pctx.rows (show GradedLe (L.C, 2) (L.A, 2) from ⟨L.hC.subset, le_rfl⟩) :=
    PaddedLifts.lift_of_equiv_at L.hC.subset (PaddedLifts.fullEquiv L.I.right L.I.placeRight L.I.imageRight Gp rfl (effC_iff 2))
      _ (fun _ => rfl) (PaddedLifts.full_respects_iff L.I.right L.I.placeRight L.I.imageRight Gp rfl (effC_iff 2))
      (fun _ _ _ hp hq hγ hag => L.side_lift2 L.I.rightFace (L.F.sideAt L.I.boundary (by have := L.hA; omega) (privateIncl L.I)) (fun _ => rfl)
        (fun _ _ _ h1 h2 h3 h4 => LowOnlyOrderedLadder.private_lift L.I L.F L.hroot (by have := L.hA; omega) L.hB L.hC h1 h2 h3 h4)
        (fun St => St.lowerC 2) (fun d => .inr (.inl d)) (fun hSt => hSt.lawfulC)
        (fun hSt d => field_private L.I L.F L.hroot hSt.shared d.1) (fun _ _ => rfl)
        (fun hp => L.F.private_bottom_supply hp)
        (fun hSt hcanon _ _ hv hpre => L.F.private_protected_repair (by decide) hSt hcanon hv hpre)
        hp hq hγ hag)
  intro ⟨U, i⟩ ⟨T, j⟩ hU hV h hgrade
  have hTi : (T, i) ∈ Plan.gradedPlan L.R := Plan.mem_gradedPlan.mpr
    ⟨(Plan.mem_gradedPlan.mp hV).1, (Plan.mem_gradedPlan.mp hU).2.1, h.2.trans (Plan.mem_gradedPlan.mp hV).2.2⟩
  refine (?_ : CappedLift L.pctx.rows (show GradedLe (U, i) (T, i) from ⟨h.1, le_rfl⟩)).raise_target (h := h.1) h.2
  by_cases ht : T = L.A
  · subst T; by_cases hs : U = L.A
    · subst U; exact lift_refl
    have hjpos := (Plan.mem_gradedPlan.mp hU).2.1
    have hcases : i = 1 ∨ i = 2 := by have := h.2.trans hgrade; omega
    rcases hcover U (Plan.mem_gradedPlan.mp hU).1 hs with hb | hc
    · have hBi : (L.B, i) ∈ Plan.gradedPlan L.R := Plan.mem_gradedPlan.mpr
        ⟨L.I.leftPlan_le L.I.leftScheme.isPlan.domain_mem, hjpos, (Plan.mem_gradedPlan.mp hU).2.2.trans (Finset.card_le_card hb)⟩
      exact (PaddedLifts.inherited_lift_of L.I Gd Gp hU hBi (show GradedLe (U, i) (L.B, i) from ⟨hb, le_rfl⟩) (Or.inl (Finset.Subset.refl _))).comp
        (show CappedLift L.pctx.rows (show GradedLe (L.B, i) (L.A, i) from ⟨L.hB.subset, le_rfl⟩) from by rcases hcases with rfl | rfl; exacts [hlow_d, htwo_d])
    · have hCi : (L.C, i) ∈ Plan.gradedPlan L.R := Plan.mem_gradedPlan.mpr
        ⟨L.I.rightPlan_le L.I.rightScheme.isPlan.domain_mem, hjpos, (Plan.mem_gradedPlan.mp hU).2.2.trans (Finset.card_le_card hc)⟩
      exact (PaddedLifts.inherited_lift_of L.I Gd Gp hU hCi (show GradedLe (U, i) (L.C, i) from ⟨hc, le_rfl⟩) (Or.inr (Finset.Subset.refl _))).comp
        (show CappedLift L.pctx.rows (show GradedLe (L.C, i) (L.A, i) from ⟨L.hC.subset, le_rfl⟩) from by rcases hcases with rfl | rfl; exacts [hlow_p, htwo_p])
  · exact PaddedLifts.inherited_lift_of L.I Gd Gp hU hTi (show GradedLe (U, i) (T, i) from ⟨h.1, le_rfl⟩) (hcover T (Plan.mem_gradedPlan.mp hTi).1 ht)

private theorem side_step {k : ℕ} (P : PaddedLadder.Layer L.pctx k) (hk : 2 ≤ k) (hnext : k + 1 ≤ L.A.card)
    (hlow : Through (P.stepRows hk hnext) k) (hAmem : (L.A, k) ∈ Plan.gradedPlan (P.stepCarrier hnext).plan)
    {E : SemScheme L.n} {V : Finset ι} {e : Fin L.n ↪ ι} {he : Finset.univ.image e = V}
    (hV : V ⊂ L.A) (G : ExactSemanticFace (PointImageSemantics.rows E.scheme e he E.rows) L.I.rows)
    (hVmem : (V, k) ∈ Plan.gradedPlan (P.stepCarrier hnext).plan)
    (sideVal : State L.I.left L.I.right → E.scheme.below (effC L.n (k + 1)) → ExtOrd)
    (sideField : Cell E.scheme → Field L.I.left L.I.right)
    (hsideLawful : ∀ {St}, L.F.Admissible (k + 1) St → RespectsSemanticsBelow E.rows (effC L.n (k + 1)) (sideVal St))
    (hsideRead : ∀ {St}, L.F.Admissible (k + 1) St → ∀ d : E.scheme.below (effC L.n (k + 1)), St.profile (field L.I (G.map d.1)) = sideVal St d)
    (hsideEq : ∀ {St}, L.F.Admissible (k + 1) St → ∀ d : E.scheme.below (effC L.n (k + 1)), St.profile (sideField d.1) = sideVal St d)
    (hbot : ∀ {p : E.scheme.below (effC L.n (k + 1)) → ExtOrd}, RespectsSemanticsBelow E.rows (effC L.n (k + 1)) p →
      ∃ St, L.F.Admissible (k + 1) St ∧ sideVal St = p)
    (hprot : ∀ {St : State L.I.left L.I.right}, L.F.Admissible (k + 1) St →
      St.profile ∈ CanonicalPairedProfiles.inventory (Field L.I.left L.I.right) (k + 1) →
      ∀ (b : ℕ) (v : E.scheme.below (effC L.n (k + 1)) → ExtOrd), RespectsSemanticsBelow E.rows (effC L.n (k + 1)) v →
        (∀ d, min (v d) (CanonicalPairedInverse.grid (k + 1) b) = min (sideVal St d) (CanonicalPairedInverse.grid (k + 1) b)) →
        ∃ St', L.F.Admissible (k + 1) St' ∧ sideVal St' = v ∧ Nonempty (L.F.ProtectedRepair St.profile St' (k + 1) b)) :
    CappedLift (P.stepRows hk hnext) (show GradedLe (V, k + 1) (L.A, k + 1) from ⟨hV.subset, le_rfl⟩) := by
  let Gstep := PaddedLifts.stepFace L.pctx P hk hnext (PaddedLifts.layerFace L.pctx P G hV.not_ge) hV.not_ge
  let eqV := PaddedLifts.fullEquiv E e he Gstep rfl (effC_iff (k + 1))
  let atE := L.sideAt (k := k + 1) (L.stepOrig P hnext) (L.stepOrig_idx P hnext) G
  have hgr := L.sideAt_grade (k := k + 1) (L.stepOrig P hnext) (L.stepOrig_idx P hnext) G
  refine PaddedLifts.lift_of_equiv_at hV.subset eqV atE (fun _ => rfl)
    (PaddedLifts.full_respects_iff E e he Gstep rfl (effC_iff (k + 1))) fun p q γ hp hq hγ hag => ?_
  by_cases ha : ∃ d, E.scheme.grade d.1 = k + 1 ∧ γ < p d
  · by_cases hz : γ = ⊥
    · obtain ⟨St, hSt, hr⟩ := hbot hp
      obtain ⟨Q, hQ, hcanon, δ, hδ, hread, hreflect⟩ := L.F.exists_supported_decoder (Nat.succ_pos k) hSt
      let a : L.F.Anchor (k + 1) := ⟨Q.profile, hcanon, Q, hQ, rfl⟩
      exact ⟨_, PaddedLifts.decoded_lawful_step P hk hnext a hδ hreflect
        (by simpa only [a, hread, Family.fields] using boundary_lawful_at L.I L.F L.hroot (k + 1) St hSt),
        fun d => ((congrArg δ (L.stepSrc_orig P hk hnext a _)).trans (hread _)).trans ((hsideRead hSt d).trans (congrFun hr d)),
        fun _ => by simp only [hz, min_bot_right]⟩
    · exact PaddedLifts.target_active_lift_of atE eqV hV.subset hVmem hAmem hlow (fun _ => rfl)
        (PaddedLifts.full_respects_iff E e he Gstep rfl (effC_iff (k + 1)))
        (fun x => congrArg Prod.snd (Gstep.index x.1)) hp hq hγ (bot_lt_iff_ne_bot.mpr hz) ha hag
        (fun c hc hg hpc => PaddedLifts.owner_capped_of_protected (Fld := Field L.I.left L.I.right)
          atE hgr (L.F.fields (k + 1)) (P.stepSource hk hnext) (P.stepSource_lawful hk hnext)
          (P.stepSource_short hk hnext) (P.stepSource_supported hk hnext)
          (fun a' a {_} hh hg' => P.stepSource_agreement hk hnext a' a hh hg')
          (L.chart_step P hk hnext) (fun a => by
            obtain ⟨St, hSt, he'⟩ := a.property.2
            have hcanon : St.profile ∈ CanonicalPairedProfiles.inventory (Field L.I.left L.I.right) (k + 1) := he'.symm ▸ a.property.1
            have ha' : a = ⟨St.profile, hcanon, St, hSt, rfl⟩ := Subtype.ext he'.symm; subst ha'
            refine ⟨sideVal St, hsideLawful hSt, fun d => (L.stepSrc_orig P hk hnext _ _).trans (hsideRead hSt d),
              fun d => hsideEq hSt d ▸ CanonicalPairedProfiles.inventory_coded _ _ hcanon (sideField d.1),
              fun d => hsideEq hSt d ▸ CanonicalPairedProfiles.inventory_short _ _ hcanon (sideField d.1),
              fun b _ v hv hpre => ?_⟩
            obtain ⟨St', hSt', hv', ⟨r⟩⟩ := hprot hSt hcanon b v hv hpre
            exact ⟨r.anchor, r.decoder, r.witness, r.reaches, r.grid_fixed, r.boundary_fixed, r.prefix_eq,
              fun d => ((congrArg r.decoder (L.stepSrc_orig P hk hnext r.anchor _)).trans (r.readback _)).trans
                ((hsideRead hSt' d).trans (congrFun hv' d))⟩)
          c hc hg hp hq hγ (bot_lt_iff_ne_bot.mpr hz) hpc hag)
  · exact PaddedLifts.target_inactive_of atE eqV hV.subset hVmem hAmem hlow (fun _ => rfl)
      (PaddedLifts.full_respects_iff E e he Gstep rfl (effC_iff (k + 1)))
      (fun x => congrArg Prod.snd (Gstep.index x.1)) hp hq hγ (fun d hd => le_of_not_gt fun h => ha ⟨d, hd, h⟩) hag

private theorem through_succ {k : ℕ} (P : PaddedLadder.Layer L.pctx k) (hk : 2 ≤ k) (hnext : k + 1 ≤ L.A.card)
    (hplan : P.carrier.plan = L.R) (hprev : Through P.rows k)
    (hcover : ∀ S ∈ L.R, S ≠ L.A → S ⊆ L.B ∨ S ⊆ L.C) : Through (P.stepRows hk hnext) (k + 1) := by
  let Gd := PaddedLifts.stepFace L.pctx P hk hnext (PaddedLifts.layerFace L.pctx P L.I.leftFace L.hB.not_ge) L.hB.not_ge
  let Gp := PaddedLifts.stepFace L.pctx P hk hnext (PaddedLifts.layerFace L.pctx P L.I.rightFace L.hC.not_ge) L.hC.not_ge
  have hlow : Through (P.stepRows hk hnext) k :=
    through_separated P.rows (L.F.Anchor (k + 1)) (k + 1) (Nat.succ_pos k) hnext
      (P.separated (by omega)) (P.stepRows hk hnext) (P.stepInherited_row hk hnext) (Nat.lt_succ_self k) hprev
  have hAmem : (L.A, k) ∈ Plan.gradedPlan (P.stepCarrier hnext).plan :=
    Plan.mem_gradedPlan.mpr ⟨(P.stepCarrier hnext).isPlan.domain_mem, by omega, by change k ≤ L.A.card; omega⟩
  apply TargetGradeLifting.successor (P.stepRows hk hnext) hlow
  intro U T hU hT hUT
  have hU' : (U, k + 1) ∈ Plan.gradedPlan L.R := by change (U, k + 1) ∈ Plan.gradedPlan P.carrier.plan at hU; rwa [hplan] at hU
  have hT' : (T, k + 1) ∈ Plan.gradedPlan L.R := by change (T, k + 1) ∈ Plan.gradedPlan P.carrier.plan at hT; rwa [hplan] at hT
  by_cases ht : T = L.A
  · subst T; by_cases hs : U = L.A
    · subst U; exact lift_refl
    have hjpos := (Plan.mem_gradedPlan.mp hU').2.1
    rcases hcover U (Plan.mem_gradedPlan.mp hU').1 hs with hb | hc
    · have hBj : (L.B, k + 1) ∈ Plan.gradedPlan L.R := Plan.mem_gradedPlan.mpr
        ⟨L.I.leftPlan_le L.I.leftScheme.isPlan.domain_mem, hjpos, (Plan.mem_gradedPlan.mp hU').2.2.trans (Finset.card_le_card hb)⟩
      have hBmem : (L.B, k) ∈ Plan.gradedPlan (P.stepCarrier hnext).plan := by
        change (L.B, k) ∈ Plan.gradedPlan P.carrier.plan; rw [hplan]
        exact Plan.mem_gradedPlan.mpr ⟨L.I.leftPlan_le L.I.leftScheme.isPlan.domain_mem, by omega, Nat.le_of_succ_le (Plan.mem_gradedPlan.mp hBj).2.2⟩
      exact (PaddedLifts.inherited_lift_of L.I Gd Gp hU' hBj (show GradedLe (U, k + 1) (L.B, k + 1) from ⟨hb, le_rfl⟩) (Or.inl (Finset.Subset.refl _))).comp
        (L.side_step P hk hnext hlow hAmem L.hB L.I.leftFace hBmem (fun St => St.lowerP (k + 1)) .inl
          (fun hSt => hSt.lawfulP) (fun {St} _ d => field_donor L.I St d.1) (fun _ _ => rfl)
          (fun hp => L.F.donor_bottom_supply hp)
          (fun hSt hcanon _ _ hv hpre => L.F.donor_protected_repair (Nat.succ_pos k) hSt hcanon hv hpre))
    · have hCj : (L.C, k + 1) ∈ Plan.gradedPlan L.R := Plan.mem_gradedPlan.mpr
        ⟨L.I.rightPlan_le L.I.rightScheme.isPlan.domain_mem, hjpos, (Plan.mem_gradedPlan.mp hU').2.2.trans (Finset.card_le_card hc)⟩
      have hCmem : (L.C, k) ∈ Plan.gradedPlan (P.stepCarrier hnext).plan := by
        change (L.C, k) ∈ Plan.gradedPlan P.carrier.plan; rw [hplan]
        exact Plan.mem_gradedPlan.mpr ⟨L.I.rightPlan_le L.I.rightScheme.isPlan.domain_mem, by omega, Nat.le_of_succ_le (Plan.mem_gradedPlan.mp hCj).2.2⟩
      exact (PaddedLifts.inherited_lift_of L.I Gd Gp hU' hCj (show GradedLe (U, k + 1) (L.C, k + 1) from ⟨hc, le_rfl⟩) (Or.inr (Finset.Subset.refl _))).comp
        (L.side_step P hk hnext hlow hAmem L.hC L.I.rightFace hCmem (fun St => St.lowerC (k + 1)) (fun d => .inr (.inl d))
          (fun hSt => hSt.lawfulC)
          (fun hSt d => field_private L.I L.F L.hroot hSt.shared d.1) (fun _ _ => rfl)
          (fun hp => L.F.private_bottom_supply hp)
          (fun hSt hcanon _ _ hv hpre => L.F.private_protected_repair (Nat.succ_pos k) hSt hcanon hv hpre))
  · exact PaddedLifts.inherited_lift_of L.I Gd Gp hU' hT' (show GradedLe (U, k + 1) (T, k + 1) from ⟨hUT, le_rfl⟩)
      (hcover T (Plan.mem_gradedPlan.mp hT').1 ht)

theorem build_lifting (hcover : ∀ S ∈ L.R, S ≠ L.A → S ⊆ L.B ∨ S ⊆ L.C) (t : ℕ) (ht : t + 2 ≤ L.A.card) :
    Through (L.build t ht).rows (t + 2) := by
  induction t with
  | zero => exact L.through_two hcover
  | succ t ih => exact L.through_succ (L.build t (by omega)) (by omega) ht (L.pctx.build_plan t (by omega)) (ih (by omega)) hcover

theorem full_bountiful (hcover : ∀ S ∈ L.R, S ≠ L.A → S ⊆ L.B ∨ S ⊆ L.C) :
    (L.build (L.A.card - 2) (by have := L.hA; omega)).rows.IsBountiful := fun U V hU hV h _ =>
  L.build_lifting hcover (L.A.card - 2) (by have := L.hA; omega) hU hV h (by
    have hV' := Plan.mem_gradedPlan.mp hV
    have hb := hV'.2.2.trans (Finset.card_le_card ((L.build (L.A.card - 2) (by have := L.hA; omega)).carrier.isPlan.subset_of_mem hV'.1))
    have := L.hA; omega)

theorem full_complete (hcover : ∀ S ∈ L.R, S ≠ L.A → S ⊆ L.B ∨ S ⊆ L.C) :
    (L.build (L.A.card - 2) (by have := L.hA; omega)).carrier.IsComplete := by
  intro ⟨T, j⟩ hJ; have hJ' := Plan.mem_gradedPlan.mp hJ; have hA := L.hA
  have hb := hJ'.2.2.trans (Finset.card_le_card ((L.build (L.A.card - 2) (by omega)).carrier.isPlan.subset_of_mem hJ'.1))
  rw [L.pctx.build_plan] at hJ
  by_cases he : T = L.A
  · subst T
    obtain ⟨a, _⟩ := L.F.exists_rank_anchor (by omega : 1 ≤ L.A.card - 2 + 2) (L.F.zero_admissible (L.A.card - 2 + 2))
    obtain ⟨c, hc, _⟩ := (L.build (L.A.card - 2) (by omega)).ceiling_at le_rfl (aState L.F a) (aState_adm L.F a) (aState_prop L.F a)
      (G := sourceGrid (L.A.card - 2 + 2) (Fintype.card (Field L.I.left L.I.right)))
      (H := CanonicalFieldLayer.ceiling (L.A.card - 2 + 2) (Field L.I.left L.I.right))
      (fun _ hz => sourceGrid_visible hz) (sourceGrid_visible (sourceGrid_endpoint le_rfl))
      (fun f => by change (aState L.F a).profile f ≤ _; rw [aState_prof]; exact L.F.anchor_bound a f)
      j hJ'.2.1 (by omega)
    exact ⟨c, hc⟩
  · obtain ⟨d, hd⟩ := (L.I.occupied_iff hJ).mpr (hcover T (Plan.mem_gradedPlan.mp hJ).1 he)
    exact ⟨L.orig (L.A.card - 2) (by omega) d, (L.orig_idx _ _ d).trans hd⟩

/-! ### Restriction, native sources, charts, and paired/rank readback -/

def belowEquiv (t : ℕ) (ht : t + 2 ≤ L.A.card) (J : Finset ι × ℕ) (hJ : J.2 ≤ t + 2) :
    (r : ℕ) → (hr : t + r + 2 ≤ L.A.card) →
      (L.build t ht).carrier.below J ≃ (L.build (t + r) hr).carrier.below J
  | 0, _ => Equiv.refl _
  | r + 1, hr => (belowEquiv t ht J hJ r (by omega)).trans
      (HighLayerBountiful.equiv (L.build (t + r) (by omega)).carrier
        (L.F.Anchor (t + r + 2 + 1)) (t + r + 2 + 1) (by omega) (by omega) J (fun h => by have := h.2; omega))

theorem pullback (t : ℕ) (ht : t + 2 ≤ L.A.card) (J : Finset ι × ℕ) (hJ : J.2 ≤ t + 2)
    (r : ℕ) (hr : t + r + 2 ≤ L.A.card) {q : (L.build (t + r) hr).carrier.below J → ExtOrd}
    (hq : RespectsSemanticsBelow (L.build (t + r) hr).rows J q) :
    RespectsSemanticsBelow (L.build t ht).rows J (q ∘ L.belowEquiv t ht J hJ r hr) := by
  induction r with
  | zero => exact hq
  | succ r ih =>
    let P := L.build (t + r) (by omega)
    have hnot : ¬ GradedLe (L.A, t + r + 2 + 1) J := fun h => by have := h.2; omega
    let e := HighLayerBountiful.equiv P.carrier (L.F.Anchor (t + r + 2 + 1)) (t + r + 2 + 1) (by omega) (by omega) J hnot
    have hp : RespectsSemanticsBelow P.rows J (q ∘ e) :=
      (SeparatedLayerFace.respects_iff P.carrier (L.F.Anchor (t + r + 2 + 1))
        (t + r + 2 + 1) (by omega) (by omega) (P.separated (by omega)) P.rows
        (P.stepRows (by omega) (by omega)) (P.stepInherited_row (by omega) (by omega)) J hnot _).mpr
        (by change RespectsSemanticsBelow (P.stepRows (by omega) (by omega)) J (fun x => q (e (e.symm x))); simp only [Equiv.apply_symm_apply]; exact hq)
    exact ih (by omega) hp

theorem belowEquiv_orig (t : ℕ) (ht : t + 2 ≤ L.A.card) (J : Finset ι × ℕ) (hJ : J.2 ≤ t + 2)
    (r : ℕ) (hr : t + r + 2 ≤ L.A.card) (d : L.I.boundary.below J) :
    (L.belowEquiv t ht J hJ r hr ⟨L.orig t ht d.1, by rw [L.orig_idx]; exact d.2⟩).1 = L.orig (t + r) hr d.1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change PaddedLadder.Layer.stepOld (L.build (t + r) (by omega)) (by omega)
      (L.belowEquiv t ht J hJ r (by omega) ⟨L.orig t ht d.1, by rw [L.orig_idx]; exact d.2⟩).1 = _
    exact congrArg (PaddedLadder.Layer.stepOld (L.build (t + r) (by omega)) (by omega)) (ih (by omega))

def natSrc : (t : ℕ) → (ht : t + 2 ≤ L.A.card) → L.F.Anchor (t + 2) → Cell (L.build t ht).carrier → ExtOrd
  | 0, _, a => L.pctx.source a
  | t + 1, ht, a => PaddedLadder.Layer.stepSource (L.build t (by omega)) (by omega) ht a

theorem natSrc_orig (t : ℕ) (ht : t + 2 ≤ L.A.card) (a : L.F.Anchor (t + 2)) (d : Cell L.I.boundary) :
    L.natSrc t ht a (L.orig t ht d) = a.val (field L.I d) := by
  cases t with
  | zero => exact L.pctx.original_readback a d
  | succ t => exact L.stepSrc_orig (L.build t (by omega)) (by omega) ht a d

def leafAt : (t : ℕ) → (ht : t + 2 ≤ L.A.card) → L.F.Anchor (t + 2) → (L.build t ht).carrier.below (L.A, t + 2)
  | 0, _, a => ⟨L.pctx.leaf a, (L.pctx.leaf_index a).symm ▸ GradedLe.refl _⟩
  | t + 1, ht, a => let P := L.build t (by omega); ⟨(P.stepController ht a).1, (P.stepController ht a).2.symm ▸ GradedLe.refl _⟩

theorem src_leaf (t : ℕ) (ht : t + 2 ≤ L.A.card) (a b : L.F.Anchor (t + 2)) :
    L.natSrc t ht a (L.leafAt t ht b).1 = cut (grid (X := Field L.I.left L.I.right) (t + 2)) a.val b.val := by
  cases t with
  | zero => exact L.pctx.source_leaf a b
  | succ t => exact PaddedLadder.Layer.stepSource_new (L.build t (by omega)) (by omega) ht a b

theorem later_chart (t : ℕ) (ht : t + 2 ≤ L.A.card) (r : ℕ) (hr : t + r + 2 ≤ L.A.card)
    {j : ℕ} (hj : t + r + 2 ≤ j) (St : State L.I.left L.I.right) (hSt : L.F.Admissible j St)
    (hp : ∀ f, St.profile f ≠ ⊤) {G : Finset ExtOrd} {H : ExtOrd}
    (hG : ∀ z ∈ G, SelfVis (t + r + 2) z) (hH : SelfVis (t + r + 2) H) (hb : ∀ f, St.profile f ≤ H) :
    ∃ a : L.F.Anchor (t + 2), ∃ σ : ExtOrd → ExtOrd,
      BoundedMap (t + 2) σ ∧ (∀ f, σ (a.val f) = St.profile f) ∧
      σ (CanonicalFieldLayer.ceiling (t + 2) (Field L.I.left L.I.right)) = H ∧
      ∀ d : (L.build t ht).carrier.below (L.A, t + 2),
        (L.build (t + r) hr).render hj St hSt hp G H (L.belowEquiv t ht (L.A, t + 2) le_rfl r hr d).1 =
          σ (L.natSrc t ht a d.1) := by
  induction r generalizing j St G H with
  | zero =>
    let a := L.F.normalizedAnchor (by omega) hj hSt hp
    let σ := PairedSlotDecoder.decode (t + 2) (PairedSlotEncoding.values St.profile) G H
    refine ⟨a, σ, boundedMap_of_witness (PairedSlotDecoder.decode_witness hG hH), fun f => ?_,
      decode_reserved_ceiling hH hb, fun d => by cases t <;> rfl⟩
    change σ (L.F.fields (t + 2) a f) = _
    rw [L.F.normalizedAnchor_fields (by omega) hj hSt hp]
    exact PairedSlotDecoder.decode_normalize hG hH hp f
  | succ r ih =>
    let P := L.build (t + r) (by omega)
    let a₁ := L.F.normalizedAnchor (Nat.succ_pos _) hj hSt hp
    let T := aState L.F a₁
    obtain ⟨a, τ, hτ, hf, hc, hd⟩ := ih (by omega) (Nat.le_succ _) T (aState_adm L.F a₁) (aState_prop L.F a₁)
      (fun _ hz => (sourceGrid_visible hz).mono (Nat.le_succ _))
      ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ _))
      (fun f => by rw [aState_prof]; exact L.F.anchor_bound a₁ f)
    let δ := PairedSlotDecoder.decode (t + r + 2 + 1) (PairedSlotEncoding.values St.profile) G H
    have hδb : BoundedMap (t + r + 2 + 1) δ := boundedMap_of_witness (PairedSlotDecoder.decode_witness hG hH)
    have hfields (f : Field L.I.left L.I.right) : δ (T.profile f) = St.profile f := by
      change δ ((aState L.F a₁).profile f) = _
      rw [aState_prof, L.F.normalizedAnchor_fields (Nat.succ_pos _)]
      exact PairedSlotDecoder.decode_normalize hG hH hp f
    exact ⟨a, δ ∘ τ, ⟨by simp only [Function.comp_apply, hτ.bot, hδb.bot], hδb.mono.comp hτ.mono,
      fun x k i hk hi => by simp only [Function.comp_apply]; rw [hτ.comm x k i hk hi, hδb.comm _ k i (by omega) hi]⟩,
      fun f => (congrArg δ (hf f)).trans (hfields f), (congrArg δ hc).trans (decode_reserved_ceiling hH hb),
      fun d => (congrArg δ (P.stepSource_old (by omega) (by omega) a₁
        (L.belowEquiv t ht (L.A, t + 2) le_rfl r (by omega) d).1)).trans (congrArg δ (hd d))⟩

theorem nat_dec_lawful (u : ℕ) (hu : u + 2 ≤ L.A.card) (b : L.F.Anchor (u + 2)) {δ : ExtOrd → ExtOrd}
    (hδ : Witness (gTop (u + 2)) δ) (hreflect : ∀ f, δ (b.val f) = ⊥ → b.val f = ⊥)
    (horig : RespectsSemanticsBelow L.I.rows (L.A, u + 2) (fun d => δ (b.val (field L.I d.1)))) :
    RespectsSemanticsBelow (L.build u hu).rows (L.A, u + 2) (fun d => δ (L.natSrc u hu b d.1)) := by
  cases u with
  | zero => exact PaddedLifts.decoded_lawful_two L.pctx b hδ hreflect horig
  | succ u => exact PaddedLifts.decoded_lawful_step (L.build u (by omega)) (by omega) hu b hδ hreflect horig

theorem exists_whole_chart (t : ℕ) (ht : t + 2 ≤ L.A.card) (r : ℕ) (hr : t + r + 2 ≤ L.A.card)
    (hfull : t + r + 2 = L.A.card) {St : State L.I.left L.I.right} (hSt : L.F.Admissible (t + r + 2) St)
    (htop : ∃ f, St.profile f = ⊤) :
    ∃ w : Cell (L.build (t + r) hr).carrier → ExtOrd,
      RespectsSemantics (L.build (t + r) hr).rows w ∧
      (∀ d, w (L.orig (t + r) hr d) = St.profile (field L.I d)) ∧
      ∃ a : L.F.Anchor (t + 2), ∃ σ : ExtOrd → ExtOrd,
        BoundedMap (t + 2) σ ∧ (∀ f, σ (a.val f) = St.profile f) ∧
        σ (CanonicalFieldLayer.ceiling (t + 2) (Field L.I.left L.I.right)) = ⊤ ∧
        ∀ d : (L.build t ht).carrier.below (L.A, t + 2),
          w (L.belowEquiv t ht (L.A, t + 2) le_rfl r hr d).1 = σ (L.natSrc t ht a d.1) := by
  obtain ⟨Q, hQ, hcanon, δ, hδ, hread, hreflect⟩ := L.F.exists_supported_decoder (by omega) hSt
  let b : L.F.Anchor (t + r + 2) := ⟨Q.profile, hcanon, Q, hQ, rfl⟩
  have horig : RespectsSemanticsBelow L.I.rows (L.A, t + r + 2) (fun d => δ (b.val (field L.I d.1))) := by
    simpa only [b, hread] using boundary_lawful_at L.I L.F L.hroot (t + r + 2) St hSt
  have hw := L.nat_dec_lawful (t + r) hr b hδ hreflect horig
  have hall (d : Cell (L.build (t + r) hr).carrier) : GradedLe ((L.build (t + r) hr).carrier.cell d) (L.A, t + r + 2) :=
    let D := (L.build (t + r) hr).carrier; have hs := D.isPlan.subset_of_mem (D.scope_mem_plan d)
    ⟨hs, ((D.grade_le_card_scope d).trans (Finset.card_le_card hs)).trans_eq hfull.symm⟩
  have hsrc : ∃ a : L.F.Anchor (t + 2), ∃ τ : ExtOrd → ExtOrd,
      BoundedMap (t + 2) τ ∧ (∀ f, τ (a.val f) = b.val f) ∧
      τ (CanonicalFieldLayer.ceiling (t + 2) (Field L.I.left L.I.right)) = CanonicalFieldLayer.ceiling (t + r + 2) (Field L.I.left L.I.right) ∧
      ∀ d : (L.build t ht).carrier.below (L.A, t + 2),
        L.natSrc (t + r) hr b (L.belowEquiv t ht (L.A, t + 2) le_rfl r hr d).1 = τ (L.natSrc t ht a d.1) := by
    cases r with
    | zero => exact ⟨b, id, ⟨rfl, monotone_id, fun _ _ _ _ _ => rfl⟩, fun _ => rfl, rfl, fun _ => rfl⟩
    | succ r =>
      let P := L.build (t + r) (by omega)
      obtain ⟨a, τ, hτ, hf, hc, hd⟩ := L.later_chart t ht r (by omega) (Nat.le_succ _)
        (aState L.F b) (aState_adm L.F b) (aState_prop L.F b)
        (fun _ hz => (sourceGrid_visible hz).mono (Nat.le_succ _))
        ((sourceGrid_visible (sourceGrid_endpoint le_rfl)).mono (Nat.le_succ _))
        (fun f => by rw [aState_prof]; exact L.F.anchor_bound b f)
      exact ⟨a, τ, hτ, fun f => (hf f).trans (congrFun (aState_prof L.F b) f), hc,
        fun d => (P.stepSource_old (by omega) (by omega) b
          (L.belowEquiv t ht (L.A, t + 2) le_rfl r (by omega) d).1).trans (hd d)⟩
  obtain ⟨a, τ, hτ, hf, hc, hd⟩ := hsrc
  have hceil : δ (CanonicalFieldLayer.ceiling (t + r + 2) (Field L.I.left L.I.right)) = ⊤ :=
    let ⟨f, hf'⟩ := htop; top_le_iff.mp ((hf'.symm.trans (hread f).symm).le.trans (hδ.mono (L.F.anchor_bound b f)))
  exact ⟨fun d => δ (L.natSrc (t + r) hr b d), hw.toRespects hall,
    fun d => (congrArg δ (L.natSrc_orig (t + r) hr b d)).trans (hread _),
    a, δ ∘ τ, ⟨by simp only [Function.comp_apply, hτ.bot, hδ.bot], hδ.mono.comp hτ.mono,
      fun x k i hk hi => by simp only [Function.comp_apply]; rw [hτ.comm x k i hk hi, (boundedMap_of_witness hδ).comm _ k i (by omega) hi]⟩,
    fun f => (congrArg δ (hf f)).trans (hread f), (congrArg δ hc).trans hceil, fun d => congrArg δ (hd d)⟩

/-! ### Finite exact-readback certificate (both K = 1 and K ≥ 2) -/

theorem paired_cert {t : ℕ} (L : LCtx ι (t + 2)) (ht : t + 2 ≤ L.A.card) (r : ℕ) (hr : t + r + 2 ≤ L.A.card)
    (hfull : t + r + 2 = L.A.card) {St : State L.I.left L.I.right} (hSt : L.F.Admissible (t + r + 2) St)
    (hdonor : St.u = L.F.p) (htop : St.v L.F.gap.c = ⊤)
    (hactive : cutoffCut (t + 2) (donorField L.F) St.profile < St.b) :
    ∃ w : Cell (L.build (t + r) hr).carrier → ExtOrd,
      RespectsSemantics (L.build (t + r) hr).rows w ∧
      (∀ d, w (L.orig (t + r) hr d) = St.profile (field L.I d)) ∧
      ∀ q : Cell (L.build (t + r) hr).carrier → ExtOrd,
        RespectsSemantics (L.build (t + r) hr).rows q →
        q (L.orig (t + r) hr (L.I.rightFace.map L.F.gap.c)) = ⊤ →
        q (L.orig (t + r) hr (L.I.rightFace.map L.F.gap.r.1)) = ⊤ →
        ∀ δ, cutoffCut (t + 2) (donorField L.F) St.profile < δ →
          (∀ d, min (q d) δ = min (w d) δ) →
          ∀ d, q (L.orig (t + r) hr (L.I.leftFace.map d)) = L.F.p d := by
  obtain ⟨w, hw, ho, a, σ, hσ, hf, hc, hd⟩ := L.exists_whole_chart t ht r hr hfull hSt ⟨.inr (.inl L.F.gap.c), htop⟩
  have hf' (f) : σ ((aState L.F a).profile f) = St.profile f := by rw [aState_prof]; exact hf f
  have hcut : σ (cutoffCut (t + 2) (donorField L.F) (aState L.F a).profile) = cutoffCut (t + 2) (donorField L.F) St.profile := by
    unfold cutoffCut; rw [hσ.comm _ (t + 2) (t + 2) le_rfl le_rfl, map_donorMax (donorField L.F) hσ hf']
  have hlt : cutoffCut (t + 2) (donorField L.F) (aState L.F a).profile < (aState L.F a).b :=
    lt_of_not_ge fun h => (not_le_of_gt hactive) (((hf' cutoffField).symm.trans_le (hσ.mono h)).trans_eq hcut)
  let pa : L.F.Anchor (t + 2) := ⟨(partnerState L.F (aState L.F a)).profile,
    partnerState_mem L.F (by rw [aState_prof]; exact a.property.1),
    partnerState L.F (aState L.F a), partnerState_admissible L.F (aState_adm L.F a) hlt (by omega), rfl⟩
  have hpos : w (L.belowEquiv t ht (L.A, t + 2) le_rfl r hr (L.leafAt t ht a)).1 = ⊤ :=
    (hd (L.leafAt t ht a)).trans ((congrArg σ ((L.src_leaf t ht a a).trans
      (cut_refl (sourceGrid_endpoint le_rfl) (fun _ hz => CanonicalFieldLayer.grid_bound (t + 2) _ hz) a.val))).trans hc)
  have hneg : w (L.belowEquiv t ht (L.A, t + 2) le_rfl r hr (L.leafAt t ht pa)).1 =
      cutoffCut (t + 2) (donorField L.F) St.profile := by
    refine (hd (L.leafAt t ht pa)).trans ?_; rw [L.src_leaf]
    change σ (cut (grid (t + 2)) a.val (partnerState L.F (aState L.F a)).profile) = _
    rw [← show (aState L.F a).profile = a.val from aState_prof L.F a, partnerState_profile,
      cut_partner (t + 2) (donorField L.F) cutoffField (by rw [aState_prof]; exact a.property.1) hlt]
    exact hcut
  refine ⟨w, hw, ho, fun q hq hc' hr' δ hδ hcap => exact_of_cap_top (fun d => L.orig (t + r) hr (L.I.leftFace.map d))
    (fun d => (ho (L.I.leftFace.map d)).trans ((field_donor L.I St d).trans (congrFun hdonor d))) hcap
    (fun d hd' => by
      have hm := le_donorMax (donorField L.F) St.profile (d := .inl d) hd'
      change St.u d ≤ _ at hm; rw [hdonor] at hm
      exact (hm.trans (donorMax_le_cutoffCut (t + 2) (donorField L.F) St.profile)).trans_lt hδ)
    fun d hd' => ?_⟩
  have hsep := sep_of_cap hneg hpos hδ hcap
  let q₀ := q ∘ Subtype.val ∘ L.belowEquiv t ht (L.A, t + 2) le_rfl r hr
  have hq₀ : RespectsSemanticsBelow (L.build t ht).rows (L.A, t + 2) q₀ := L.pullback t ht (L.A, t + 2) le_rfl r hr (hq.toBelow _)
  let origAt (e : L.I.boundary.below (L.A, t + 2)) : (L.build t ht).carrier.below (L.A, t + 2) :=
    ⟨L.orig t ht e.1, by rw [L.orig_idx]; exact e.2⟩
  have hm (e : L.I.boundary.below (L.A, t + 2)) : q₀ (origAt e) = q (L.orig (t + r) hr e.1) :=
    congrArg q (L.belowEquiv_orig t ht (L.A, t + 2) le_rfl r hr e)
  let pIncl (e : L.I.right.scheme.below (effC L.n (t + 2))) : L.I.boundary.below (L.A, t + 2) :=
    ⟨L.I.rightFace.map e.1, L.I.boundary.isPlan.subset_of_mem (L.I.boundary.scope_mem_plan _),
      (congrArg Prod.snd (L.I.rightFace.index e.1)).le.trans (e.2.2.trans (min_le_left _ _))⟩
  let d' : L.I.left.scheme.below (effC L.n (t + 2)) := ⟨d, Finset.subset_univ _, le_min (L.F.top_grade d hd') (gradeC_le d)⟩
  let dIncl : L.I.boundary.below (L.A, t + 2) :=
    ⟨L.I.leftFace.map d, L.I.boundary.isPlan.subset_of_mem (L.I.boundary.scope_mem_plan _),
      (congrArg Prod.snd (L.I.leftFace.index d)).le.trans (d'.2.2.trans (min_le_left _ _))⟩
  let cB : L.I.right.scheme.below (effC L.n (t + 2)) := ⟨L.F.gap.c, Finset.subset_univ _, le_min L.F.gap.c_grade.le (gradeC_le _)⟩
  have htop_q₀ : ∃ x, (L.build t ht).carrier.grade x.1 = t + 2 ∧ q₀ x = ⊤ :=
    ⟨origAt (pIncl cB), (congrArg Prod.snd ((L.orig_idx t ht _).trans (L.I.rightFace.index _))).trans L.F.gap.c_grade,
      (hm _).trans hc'⟩
  have htop_ch : ∃ b : L.F.Anchor (t + 2), ∃ τ : ExtOrd → ExtOrd, Witness (gTop (t + 2)) τ ∧ ∀ x, τ (L.natSrc t ht b x.1) = q₀ x := by
    rcases t with _ | t'
    · obtain ⟨b, τ, M, hτ, hM, hread⟩ := L.chart_two hq₀
      obtain ⟨x, hx, hxt⟩ := htop_q₀
      have hMt : M = ⊤ := top_le_iff.mp (hxt ▸ hM x hx)
      exact ⟨b, τ, hτ, fun y => (hread y).trans (by rw [hMt, min_top_right])⟩
    · obtain ⟨b, τ, M, hτ, hM, hread⟩ := L.chart_step (L.build t' (by omega)) (by omega) ht hq₀
      obtain ⟨x, hx, hxt⟩ := htop_q₀
      have hMt : M = ⊤ := top_le_iff.mp (hxt ▸ hM x hx)
      exact ⟨b, τ, hτ, fun y => (hread y).trans (by rw [hMt, min_top_right])⟩
  obtain ⟨b, τ, hτ, hread⟩ := htop_ch
  have hv (e : L.I.right.scheme.below (effC L.n (t + 2))) : τ ((aState L.F b).v e.1) = q₀ (origAt (pIncl e)) :=
    (congrArg τ ((L.natSrc_orig t ht b (L.I.rightFace.map e.1)).trans
      ((congrFun (aState_prof L.F b).symm _).trans (field_private L.I L.F L.hroot (aState_adm L.F b).shared e.1)))).symm.trans (hread (origAt (pIncl e)))
  have hs := hread (L.leafAt t ht a); have hp' := hread (L.leafAt t ht pa)
  rw [L.src_leaf] at hs hp'
  have hcmp : τ (cut (grid (X := Field L.I.left L.I.right) (t + 2)) (aState L.F b).profile (partnerState L.F (aState L.F a)).profile) <
      τ (cut (grid (X := Field L.I.left L.I.right) (t + 2)) (aState L.F b).profile (aState L.F a).profile) := by
    simpa only [aState_prof, Family.fields, pa] using hp'.trans_lt (hsep.trans_eq hs.symm)
  have ht_top := serving_readback L.F (aState_adm L.F b) (by rw [aState_prof]; exact a.property.1) hlt hτ hcmp
    ((hv cB).trans ((hm _).trans hc'))
    ((hv (CellScheme.below.mono (L.F.gap.domLe le_rfl) L.F.gap.r)).trans ((hm _).trans hr')) d hd'
  exact (hm dIncl).symm.trans ((hread (origAt dIncl)).symm.trans ((congrArg τ ((L.natSrc_orig t ht b (L.I.leftFace.map d)).trans
    ((congrFun (aState_prof L.F b).symm _).trans (field_donor L.I (aState L.F b) d)))).trans ht_top))

theorem rank_cert (L : LCtx ι 1) (t : ℕ) (ht : t + 2 ≤ L.A.card) (hfull : t + 2 = L.A.card)
    {St : State L.I.left L.I.right} (hSt : L.F.Admissible (t + 2) St)
    (hdonor : St.u = L.F.p) (htop : St.v L.F.gap.c = ⊤)
    (hactive : donorMax (donorField L.F) St.profile < St.b) :
    ∃ w : Cell (L.build t ht).carrier → ExtOrd,
      RespectsSemantics (L.build t ht).rows w ∧
      (∀ d, w (L.orig t ht d) = St.profile (field L.I d)) ∧
      ∀ q : Cell (L.build t ht).carrier → ExtOrd,
        RespectsSemantics (L.build t ht).rows q →
        q (L.orig t ht (L.I.rightFace.map L.F.gap.c)) = ⊤ →
        q (L.orig t ht (L.I.rightFace.map L.F.gap.r.1)) = ⊤ →
        ∀ δ, donorMax (donorField L.F) St.profile < δ →
          (∀ d, min (q d) δ = min (w d) δ) →
          ∀ d, q (L.orig t ht (L.I.leftFace.map d)) = L.F.p d := by
  have hA0 : 0 < L.A.card := by have := L.hA; omega
  obtain ⟨w, hw, ho, a, σ, hσ, hf, hc, hd⟩ := L.exists_whole_chart t ht 0 ht hfull hSt ⟨.inr (.inl L.F.gap.c), htop⟩
  let T := aState L.F a
  have hT : L.F.Admissible 1 T := L.F.admissible_down (by omega) (by omega) (aState_adm L.F a)
  have hf' (f) : σ (T.profile f) = St.profile f := by change σ ((aState L.F a).profile f) = _; rw [aState_prof]; exact hf f
  have hmax := map_donorMax (donorField L.F) hσ hf'
  have hlt : donorMax (donorField L.F) T.profile < T.b :=
    lt_of_not_ge fun h => (not_le_of_gt hactive) (((hf' cutoffField).symm.trans_le (hσ.mono h)).trans_eq hmax)
  have hbase_src : ∃ qs : L.F.Anchor 1, RelativeLadderLayer.ranks (L.F.fields 1) qs = fieldRank a.val ∧
      ∀ d : Cell L.pctx.base, L.natSrc t ht a ((L.build t ht).baseMap d) =
        RelativeLadderLayer.renderWith L.I.boundary hA0 (field L.I) (L.F.fields 1) qs a.val
          (CanonicalFieldLayer.ceiling (t + 2) (Field L.I.left L.I.right)) d := by
    cases t with
    | zero =>
      refine ⟨L.F.normalizedAnchor (by decide) (by decide) (aState_adm L.F a) (aState_prop L.F a),
        funext fun d => by
          change fieldRank (L.F.fields 1 _) d = _
          rw [L.F.normalizedAnchor_fields, aState_prof]
          exact ReceivingCatalogueRanks.fieldRank_normalize 1 a.val a.property.1.2 d,
        fun d => L.pctx.input.source_old a d⟩
    | succ t' =>
      let P := L.build t' (by omega)
      exact ⟨PaddedLifts.stepSourceBirth P a, funext (PaddedLifts.stepSourceBirth_ranks P a), PaddedLifts.stepSource_base P (by omega) ht a⟩
  obtain ⟨qs, hqs, hbase⟩ := hbase_src
  have hqs' : RelativeLadderLayer.ranks (L.F.fields 1) qs = fieldRank T.profile :=
    hqs.trans (congrArg fieldRank (aState_prof L.F a).symm)
  let pSt : State L.I.left L.I.right := ⟨T.u, T.v, L.F.maximum T⟩
  have hpSt_prof : pSt.profile = LowSeparatorRank.rankPartner (donorField L.F) cutoffField T.profile := by
    classical funext d; rcases d with _ | _ | d
    · exact (Function.update_of_ne (by simp) _ _).symm
    · exact (Function.update_of_ne (by simp) _ _).symm
    · cases d; exact (maximum_eq_donorMax L.F T).trans (LowSeparatorRank.rankPartner_apply_self _ _ _).symm
  have hpSt_adm : L.F.Admissible 1 pSt :=
    { hT with
      cutoff := by
        change SelfVis 1 (L.F.maximum T); rw [maximum_eq_donorMax]
        rcases donorMax_cases (donorField L.F) T.profile with hz | ⟨d, _, hd'⟩
        · rw [hz]; exact selfVis_bot 1
        · rw [← hd']; exact L.F.profile_visible_one le_rfl hT d
      low := fun _ hm _ _ => (lt_irrefl _ hm).elim }
  obtain ⟨qt, hqt⟩ := L.F.exists_rank_anchor le_rfl hpSt_adm
  have hqt' : RelativeLadderLayer.ranks (L.F.fields 1) qt =
      fieldRank (LowSeparatorRank.rankPartner (donorField L.F) cutoffField T.profile) :=
    (funext hqt).trans (congrArg fieldRank hpSt_prof)
  have hread (b : L.F.Anchor 1) :
      w ((L.build t ht).baseMap (RelativeLadderLayer.leafOccurrence L.I.boundary hA0 b).1) =
        σ (render (RelativeLadderLayer.ranks (L.F.fields 1)) qs T.profile
          (CanonicalFieldLayer.ceiling (t + 2) (Field L.I.left L.I.right))
          (SupportLadderRows.leaf (Nat.succ_pos (Fintype.card (Field L.I.left L.I.right))) b)) := by
    let d : Cell L.pctx.base := (RelativeLadderLayer.leafOccurrence L.I.boundary hA0 b).1
    have hdb : L.pctx.base.cell d = (L.A, 1) := RelativeLadderLayer.added_index L.I.boundary hA0 _
    have hd' : GradedLe ((L.build t ht).carrier.cell ((L.build t ht).baseMap d)) (L.A, t + 2) := by
      rw [(L.build t ht).base_index, hdb]; exact ⟨Finset.Subset.refl _, by omega⟩
    refine (hd ⟨_, hd'⟩).trans ((congrArg σ (hbase d)).trans (congrArg σ ?_))
    change level (values a.val) _ (RelativeLadderLayer.rankIndex L.I.boundary hA0 (field L.I) (L.F.fields 1) qs
      (RelativeLadderLayer.added L.I.boundary hA0 (SupportLadderRows.leaf (Nat.succ_pos _) b))) = _
    rw [RelativeLadderLayer.rankIndex_added]
    exact congrArg (fun s => render (RelativeLadderLayer.ranks (L.F.fields 1)) qs s _ _) (aState_prof L.F a).symm
  have hpos : w ((L.build t ht).baseMap (RelativeLadderLayer.leafOccurrence L.I.boundary hA0 qs).1) = ⊤ :=
    (hread qs).trans ((congrArg σ (LowSeparatorRank.render_tip_self _ (Nat.succ_pos _) T.profile (Nat.lt_succ_self _) qs _)).trans hc)
  have hneg : w ((L.build t ht).baseMap (RelativeLadderLayer.leafOccurrence L.I.boundary hA0 qt).1) = donorMax (donorField L.F) St.profile :=
    (hread qt).trans ((congrArg σ (LowSeparatorRank.render_tip_partner (donorField L.F) cutoffField _ (Nat.succ_pos _) hlt (Nat.le_succ _) hqs' hqt' _)).trans hmax)
  refine ⟨w, hw, ho, fun q hq hc' hr' δ hδ hcap => exact_of_cap_top (fun d => L.orig t ht (L.I.leftFace.map d))
    (fun d => (ho (L.I.leftFace.map d)).trans ((field_donor L.I St d).trans (congrFun hdonor d))) hcap
    (fun d hd' => by
      have hm := le_donorMax (donorField L.F) St.profile (d := .inl d) hd'
      change St.u d ≤ _ at hm; rw [hdonor] at hm; exact hm.trans_lt hδ)
    fun d hd' => ?_⟩
  have hsep := sep_of_cap hneg hpos hδ hcap
  have hbase_q : RespectsSemanticsBelow L.pctx.baseRows (L.A, 1) (fun x => q ((L.build t ht).baseMap x.1)) := by
    obtain ⟨a₀, _⟩ := L.F.exists_rank_anchor le_rfl (L.F.zero_admissible 1)
    let c₀ : Cell L.pctx.base := RelativeLadderLayer.added L.I.boundary hA0 (SupportLadderRows.leaf (Nat.succ_pos _) a₀)
    exact GradeCutLayerRows.cast_respects L.pctx.base L.pctx.baseRows (RelativeLadderLayer.added_index L.I.boundary hA0 _)
      (((L.build t ht).base_respects c₀ q).mp (hq.toBelow _))
  obtain ⟨a', τ, hτ, _, hread_b⟩ := RelativeLadderLayer.exists_leaf_chart L.I.boundary L.I.rows hA0
    (field L.I) (L.F.fields 1) (proper L.I L.hB L.hC) qs hbase_q
  let H := RelativeLadderLayer.rungs (X := Field L.I.left L.I.right)
  let g : ℕ → ExtOrd := τ ∘ SupportLadderRows.source H
  have hg : Monotone g := hτ.mono.comp (SupportLadderRows.source_mono H)
  have he (x : L.pctx.base.below (L.A, 1)) :
      q ((L.build t ht).baseMap x.1) = g (RelativeLadderLayer.rankIndex L.I.boundary hA0 (field L.I) (L.F.fields 1) a' x.1) := by
    have hx := hread_b x
    change τ (SupportLadderRows.source (SupportLadderRows.ceiling _ (SupportLadderRows.leaf (Nat.succ_pos _) a')) _) = _ at hx
    rw [SupportLadderRows.ceiling_leaf] at hx; exact hx.symm
  have htip (b : L.F.Anchor 1) : q ((L.build t ht).baseMap (RelativeLadderLayer.leafOccurrence L.I.boundary hA0 b).1) =
      g (FiniteProfileControllers.cut H (RelativeLadderLayer.ranks (L.F.fields 1) a') (RelativeLadderLayer.ranks (L.F.fields 1) b)) :=
    (he _).trans (congrArg g ((RelativeLadderLayer.rankIndex_added _ _ _ _ a' _).trans (SupportLadderRows.index_leaf (Nat.succ_pos _) a' b)))
  have hcut_lt : FiniteProfileControllers.cut H (RelativeLadderLayer.ranks (L.F.fields 1) a') (RelativeLadderLayer.ranks (L.F.fields 1) qt) <
      FiniteProfileControllers.cut H (RelativeLadderLayer.ranks (L.F.fields 1) a') (RelativeLadderLayer.ranks (L.F.fields 1) qs) :=
    lt_of_not_ge fun hh => (not_lt.mpr (hg hh)) ((htip qt).symm.trans_lt (hsep.trans_eq (htip qs)))
  rw [hqs', hqt'] at hcut_lt
  obtain ⟨hlo, hb⟩ := LowSeparatorRank.activation_of_cut_lt (donorField L.F) cutoffField hlt (Nat.le_succ _) hcut_lt
  have hm_a' : L.F.maximum (aState L.F a') < (aState L.F a').b := by
    rw [maximum_eq_donorMax]
    change donorMax (donorField L.F) (aState L.F a').profile < (aState L.F a').profile cutoffField
    simpa only [aState_prof, Family.fields] using LowSeparatorRank.activation_of_source (donorField L.F) cutoffField a'.val hlo hb
  have hv_e (e : L.I.right.scheme.below (effC L.n 1)) :
      q (L.orig t ht (L.I.rightFace.map e.1)) = g (fieldRank (aState L.F a').profile (.inr (.inl e.1))) :=
    (he ⟨RelativeLadderLayer.old L.I.boundary hA0 (privateIncl L.I e).1, by rw [RelativeLadderLayer.old_index]; exact (privateIncl L.I e).2⟩).trans
      (congrArg g ((RelativeLadderLayer.rankIndex_old _ _ _ _ a' _).trans (by
        change fieldRank (L.F.fields 1 a') (field L.I (L.I.rightFace.map e.1)) = _; rw [← aState_prof]
        exact congrArg (rank (values (aState L.F a').profile)) (field_private L.I L.F L.hroot (aState_adm L.F a').shared e.1))))
  let d' : L.I.left.scheme.below (effC L.n 1) := ⟨d, Finset.subset_univ _, le_min (L.F.top_grade d hd') (gradeC_le d)⟩
  have hu_d : q (L.orig t ht (L.I.leftFace.map d)) = g (fieldRank (aState L.F a').profile (.inl d)) :=
    (he ⟨RelativeLadderLayer.old L.I.boundary hA0 (donorIncl L.I d').1, by rw [RelativeLadderLayer.old_index]; exact (donorIncl L.I d').2⟩).trans
      (congrArg g ((RelativeLadderLayer.rankIndex_old _ _ _ _ a' _).trans (by
        change fieldRank (L.F.fields 1 a') (field L.I (L.I.leftFace.map d)) = _; rw [← aState_prof]
        exact congrArg (rank (values (aState L.F a').profile)) (field_donor L.I (aState L.F a') d))))
  have hce := hv_e ⟨L.F.gap.c, Finset.subset_univ _, le_min L.F.gap.c_grade.le (gradeC_le _)⟩; change q (L.orig t ht (L.I.rightFace.map L.F.gap.c)) = _ at hce
  have hre := hv_e (CellScheme.below.mono (L.F.gap.domLe le_rfl) L.F.gap.r); change q (L.orig t ht (L.I.rightFace.map L.F.gap.r.1)) = _ at hre
  rw [hce] at hc'; rw [hre] at hr'; rw [hu_d]
  rcases min_le_iff.mp (LowSeparatorRank.low_min_le L.F (aState_adm L.F a') hm_a' d hd') with hh | hh
  · exact top_le_iff.mp (hc' ▸ hg (rank_mono (values (aState L.F a').profile) hh))
  · exact top_le_iff.mp (hr' ▸ hg (rank_mono (values (aState L.F a').profile) hh))

theorem certificate {St : State L.I.left L.I.right} (hSt : L.F.Admissible L.A.card St)
    (hdonor : St.u = L.F.p) (htop : St.v L.F.gap.c = ⊤)
    (hactive : cutoffCut K (donorField L.F) St.profile < St.b) :
    ∃ w : Cell (L.build (L.A.card - 2) (by have := L.hA; omega)).carrier → ExtOrd,
      RespectsSemantics (L.build (L.A.card - 2) (by have := L.hA; omega)).rows w ∧
      (∀ d, w (L.orig (L.A.card - 2) (by have := L.hA; omega) d) = St.profile (field L.I d)) ∧
      ∀ q : Cell (L.build (L.A.card - 2) (by have := L.hA; omega)).carrier → ExtOrd,
        RespectsSemantics (L.build (L.A.card - 2) (by have := L.hA; omega)).rows q →
        q (L.orig (L.A.card - 2) (by have := L.hA; omega) (L.I.rightFace.map L.F.gap.c)) = ⊤ →
        q (L.orig (L.A.card - 2) (by have := L.hA; omega) (L.I.rightFace.map L.F.gap.r.1)) = ⊤ →
        ∀ δ, cutoffCut K (donorField L.F) St.profile < δ →
          (∀ d, min (q d) δ = min (w d) δ) →
          ∀ d, q (L.orig (L.A.card - 2) (by have := L.hA; omega) (L.I.leftFace.map d)) = L.F.p d := by
  have hA := L.hA; have he : L.A.card - 2 + 2 = L.A.card := by omega
  by_cases hK : K = 1
  · subst K
    obtain ⟨w, hw, ho, hr⟩ := L.rank_cert (L.A.card - 2) (by omega) he (he.symm ▸ hSt) hdonor htop
      ((donorMax_le_cutoffCut 1 (donorField L.F) St.profile).trans_lt hactive)
    exact ⟨w, hw, ho, fun q hq hc' hr' δ hδ hcap => hr q hq hc' hr' δ ((donorMax_le_cutoffCut 1 _ _).trans_lt hδ) hcap⟩
  · have hpos := L.F.gap.K_pos
    obtain ⟨t, rfl⟩ : ∃ t, K = t + 2 := ⟨K - 2, by omega⟩
    have hcard : L.C.card = L.n := by
      rw [← L.I.imageRight, Finset.card_image_of_injective _ L.I.placeRight.injective, Finset.card_univ, Fintype.card_fin]
    have hheight : t + 2 ≤ L.A.card := L.F.gap.K_le.trans (hcard ▸ Finset.card_le_card L.hC.subset)
    have hr : t + (L.A.card - (t + 2)) = L.A.card - 2 := by omega
    have hh : t + (L.A.card - (t + 2)) + 2 = L.A.card := by omega
    have hres := L.paired_cert hheight (L.A.card - (t + 2)) (by omega) hh (hh.symm ▸ hSt) hdonor htop hactive
    generalize_proofs hheight' at hres
    generalize hu : t + (L.A.card - (t + 2)) = u at hheight' hres
    have hueq : u = L.A.card - 2 := hu.symm.trans hr; clear hu; subst u; exact hres

end LCtx
end LowOnlyPaddedInternal

/-! ## Public interface consumed by `LowOnlyCofaceAttachmentCore` -/

namespace LowOnlyPaddedTower

theorem cover_two_cofaces {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)}
    (s : AmalgamatedBoundaryPlan.Step A) (hR : R = s.plan) (hleft : B = A.erase s.a)
    (hright : C = A.erase s.b) : ∀ S ∈ R, S ≠ A → S ⊆ B ∨ S ⊆ C := by
  intro S hS hs; rw [hR] at hS
  rcases Finset.mem_union.mp hS with hS | hS
  · rcases Finset.mem_union.mp hS with hl | hr
    · exact Or.inl (hleft ▸ s.left_plan.subset_of_mem hl)
    · exact Or.inr (hright ▸ s.right_plan.subset_of_mem hr)
  · exact (hs (Finset.mem_singleton.mp hS)).elim

end LowOnlyPaddedTower

namespace LowOnlyPaddedModelReceiving

open TypeTower StageType KnightRealization CellScheme.restrictFace LowOnlyPaddedInternal

universe w

theorem receive_of_shared_of_receiving {l m n K : ℕ} {B C : Finset (Fin l)} {R : Finset (Finset (Fin l))}
    (I : WholeDonorBoundary.Input Finset.univ B C R m n n) (F : LowOnly.Family I.left I.right K)
    (hroot : ∀ i : Cell I.common.scheme,
      ∃ a : I.left.scheme.below (F.root.A, F.root.A.card),
        a.1 = I.shared.f i ∧ (F.root.face a).1 = I.shared.g i)
    (hA : 2 ≤ (Finset.univ : Finset (Fin l)).card) (hB : B ⊂ Finset.univ) (hC : C ⊂ Finset.univ)
    (hcover : ∀ S ∈ R, S ≠ Finset.univ → S ⊆ B ∨ S ⊆ C)
    {M : Type w} {α : LimitStage} {W : KnightRealization α M}
    (hcons : W.IsExactParentConsistent) (hFC : FiniteCutReceiving W) (u : Fin n ↪ M) (pC : StageType α.1 n)
    (hu : W.eval u = some pC) (hCs : pC.scheme = I.right)
    (hshared : F.root.Shared F.p (fun d => pC.label (SemScheme.castCell hCs.symm d)))
    (hc : pC.label (SemScheme.castCell hCs.symm F.gap.c) = ⊤)
    (hr : pC.label (SemScheme.castCell hCs.symm F.gap.r.1) = ⊤)
    (hpbound : ∀ d, F.p d ≠ ⊤ → F.p d < ofOrd α.1) :
    ∃ (v : Fin l ↪ M) (pD : StageType α.1 n),
      I.placeRight.trans v = u ∧ W.eval (I.placeLeft.trans v) = some pD ∧
      I.commonLeft.trans (I.placeLeft.trans v) = I.commonRight.trans u ∧
      ∃ h : pD.scheme = I.left, ∀ d, pD.label d = F.p (SemScheme.castCell h d) := by
  let L : LCtx (Fin l) K := ⟨Finset.univ, B, C, R, m, n, I, F, hroot, hA, hB, hC⟩
  have hLA : 2 ≤ L.A.card := hA
  let vC : Cell I.right.scheme → ExtOrd := fun d => pC.label (SemScheme.castCell hCs.symm d)
  obtain ⟨b, hb, hadm, hactive⟩ := LowOnlyActualState.exists_active F vC (respects_castCell hCs pC.respects)
    hshared hpbound
  let St : State I.left I.right := ⟨F.p, vC, b⟩
  let E : SemScheme l :=
    { scheme := (L.build (L.A.card - 2) (by omega)).carrier
      rows := (L.build (L.A.card - 2) (by omega)).rows
      rows_coded := PaddedLifts.build_coded L.pctx I.coded (fun _ a => PaddedLifts.inventory_coded_label a.property.1) _ _
      consistent := (L.build (L.A.card - 2) (by omega)).consistent
      bountiful := L.full_bountiful hcover
      complete := L.full_complete hcover }
  have hplan : E.scheme.plan = R := L.pctx.build_plan _ _
  have hplanD : Plan.restrictPlan E.scheme.plan B = I.left.scheme.plan.image (Finset.image I.placeLeft) := hplan.symm ▸ I.planLeft
  have hplanC : Plan.restrictPlan E.scheme.plan C = I.right.scheme.plan.image (Finset.image I.placeRight) := hplan.symm ▸ I.planRight
  let donor := L.donorFace (L.A.card - 2) (by omega)
  let priv := L.privFace (L.A.card - 2) (by omega)
  have hordD : StrictMono donor.map := PaddedLifts.buildFace_strictMono L.pctx I.leftFace hB.not_ge I.left_order _ _
  have hordC : StrictMono priv.map := PaddedLifts.buildFace_strictMono L.pctx I.rightFace hC.not_ge I.right_order _ _
  have hvD := OrderedFaceRestriction.visible I.left E.scheme I.placeLeft I.imageLeft hplanD
  have hvC := OrderedFaceRestriction.visible I.right E.scheme I.placeRight I.imageRight hplanC
  have hsD : E.restrictFace I.placeLeft hvD = I.left := OrderedFaceRestriction.restrict_eq_of_face I.left E I.placeLeft I.imageLeft donor hordD hplanD
  have hsC : E.restrictFace I.placeRight hvC = I.right := OrderedFaceRestriction.restrict_eq_of_face I.right E I.placeRight I.imageRight priv hordC hplanC
  have hdmap (d : Cell I.left.scheme) : donor.map d = L.orig (L.A.card - 2) (by omega) (I.leftFace.map d) :=
    PaddedLifts.buildFace_map L.pctx I.leftFace hB.not_ge _ _ d
  have hcmap (d : Cell I.right.scheme) : priv.map d = L.orig (L.A.card - 2) (by omega) (I.rightFace.map d) :=
    PaddedLifts.buildFace_map L.pctx I.rightFace hC.not_ge _ _ d
  obtain ⟨w, hw, ho, hread⟩ := L.certificate (hadm _) rfl hc hactive
  have hwp (d : Cell I.right.scheme) : w (priv.map d) = vC d :=
    (congrArg w (hcmap d)).trans ((ho (I.rightFace.map d)).trans (field_private I F hroot hshared d))
  have hoccC (d : Cell I.right.scheme) : toCell E.scheme I.placeRight hvC (SemScheme.castCell hsC.symm d) = priv.map d :=
    OrderedFaceRestriction.toCell_eq I.right E.scheme E.rows I.placeRight I.imageRight priv hordC hplanC d
  let Q : StageType α.1 l := ofRespects α.2 E w hw
  have hp : typeMap I.placeRight Q = some pC := by
    refine (typeMap_eq_some_iff_labels I.placeRight Q pC hvC (hsC.trans hCs.symm)).mpr fun i => ?_
    have hi := hoccC (SemScheme.castCell hsC i)
    rw [SemScheme.castCell_castCell_symm hsC.symm i] at hi
    change truncExt α.1 (w (toCell E.scheme I.placeRight hvC i)) = _
    rw [(congrArg w hi).trans (hwp _)]
    exact truncExt_id_of_bound (pC.label_bound _)
  obtain ⟨v, Q', hv, hev, hq, hcap⟩ := FiniteCoverReceiving.finiteCoverReceiving_of_receiving hcons hFC Q I.placeRight u pC hp hu b
    (lt_of_le_of_lt bot_le hactive) hb
  let q : Cell E.scheme → ExtOrd := fun d => Q'.label (SemScheme.castCell hq.symm d)
  have hqLaw : RespectsSemantics E.rows q := respects_castCell hq Q'.respects
  let T : StageType α.1 l := ⟨E, q, fun _ => Q'.label_bound _, hqLaw⟩
  have hQT : Q' = T := StageType.eq_of_label hq (fun _ => rfl)
  rw [hQT] at hev
  have hpriv : typeMap I.placeRight T = some pC := by have h := hcons v T I.placeRight hev; rw [hv, hu] at h; exact h.symm
  have hretain (d : Cell I.right.scheme) : q (priv.map d) = vC d := by
    have h := (typeMap_eq_some_iff_labels I.placeRight T pC hvC (hsC.trans hCs.symm)).mp hpriv (SemScheme.castCell hsC.symm d)
    rwa [hoccC d] at h
  have hdon (d : Cell I.left.scheme) : q (donor.map d) = F.p d :=
    (congrArg q (hdmap d)).trans (hread q hqLaw (((congrArg q (hcmap F.gap.c)).symm.trans (hretain F.gap.c)).trans hc)
      (((congrArg q (hcmap F.gap.r.1)).symm.trans (hretain F.gap.r.1)).trans hr) b hactive
      (fun x => (hcap (SemScheme.castCell hq.symm x)).trans (FiniteCoverReceiving.min_truncExt_of_lt hb (w x))) d)
  refine ⟨v, T.restrictFace I.placeLeft hvD, hv, by rw [hcons v T I.placeLeft hev]; exact typeMap_eq_some I.placeLeft T hvD,
    by rw [← Function.Embedding.trans_assoc, I.commute, Function.Embedding.trans_assoc, hv], hsD, fun d => ?_⟩
  have hocc := OrderedFaceRestriction.toCell_eq I.left E.scheme E.rows I.placeLeft I.imageLeft donor hordD hplanD (SemScheme.castCell hsD d)
  change q (toCell E.scheme I.placeLeft hvD d) = _
  have hd' := hdon (SemScheme.castCell hsD d); rwa [← hocc] at hd'

end LowOnlyPaddedModelReceiving

end
end VaughtConjecture.Knight
