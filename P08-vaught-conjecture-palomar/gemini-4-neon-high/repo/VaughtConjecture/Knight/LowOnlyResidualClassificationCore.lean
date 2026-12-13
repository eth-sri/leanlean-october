/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyPaddedReceivingCore
public import VaughtConjecture.Knight.CoatomBoundaryPresentation
public import VaughtConjecture.Knight.TopSupportRigidCoreCap
public import VaughtConjecture.Knight.TopGradeStableCore
public import VaughtConjecture.Knight.ExpansionUniqueness
public import VaughtConjecture.Knight.CanonicalCoatomFiniteSupply
public import VaughtConjecture.Knight.CoatomFaceLift
public import VaughtConjecture.Knight.CappedDonorFace
public import VaughtConjecture.Knight.CharacteristicGradeBounds
public import VaughtConjecture.Knight.ModelEmpty
public import VaughtConjecture.Knight.RootedKarp
public import VaughtConjecture.Knight.FiniteHull

/-! # Cap-native rooted classification of the finite-characteristic residual -/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnlyResidualClassification
open TypeTower StageType KnightRealization Value ExtOrd TopSupport CellScheme.restrictFace
open AmalgamationPlan CappedDonor LowOnly
noncomputable section

universe w

/-! ## Helper transport & coface common root -/

private theorem rows_castCell {n : ℕ} {X Y : SemScheme n} (h : X = Y) (Sig : Cell X.scheme)
    (d : X.scheme.below (X.scheme.cell Sig))
    (hd : GradedLe (Y.scheme.cell (SemScheme.castCell h d.1))
      (Y.scheme.cell (SemScheme.castCell h Sig))) :
    Y.rows.E (SemScheme.castCell h Sig) ⟨SemScheme.castCell h d.1, hd⟩ = X.rows.E Sig d := by
  subst h; rfl

private theorem gradedLe_castCell {n : ℕ} {X Y : SemScheme n} (h : X = Y) {c c' : Cell X.scheme}
    (hc : GradedLe (X.scheme.cell c) (X.scheme.cell c')) :
    GradedLe (Y.scheme.cell (SemScheme.castCell h c))
      (Y.scheme.cell (SemScheme.castCell h c')) := by
  subst h; exact hc

private theorem scope_toCell_castCell {m n : ℕ} {X : SemScheme n} {f : Fin m ↪ Fin n}
    {hv : Finset.univ.image f ∈ X.scheme.plan} {Z : SemScheme m}
    (h : X.restrictFace f hv = Z) (c : Cell Z.scheme) :
    X.scheme.scope (toCell X.scheme f hv (SemScheme.castCell h.symm c)) =
      (Z.scheme.scope c).image f := by
  subst h; exact (image_scope_restrictFace X.scheme f hv c).symm

private theorem E_congr {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
    (sem : Semantics D) {Sig Sig' : Cell D} (h : Sig = Sig') (d : D.below (D.cell Sig))
    (d' : D.below (D.cell Sig')) (hd : d.1 = d'.1) : sem.E Sig d = sem.E Sig' d' := by
  subst h; congr 1; exact Subtype.ext hd

private theorem faceMap_eq {m n : ℕ} (D : SemScheme n) (Q : SemScheme m)
    (f : Fin m ↪ Fin n) (hv : Finset.univ.image f ∈ D.scheme.plan)
    (h : D.restrictFace f hv = Q) (d : Cell Q.scheme) :
    WholeDonorBoundary.faceMap D Q f hv h d = toCell D.scheme f hv (SemScheme.castCell h.symm d) := by
  subst Q; rfl

section Cofaces
variable {α : Ordinal.{0}} {k : ℕ} {pR : S α k} {P C : S α (k + 1)} (hP : IsCoface pR P) (hC : IsCoface pR C)

abbrev rootFace (k : ℕ) : Finset (Fin (k + 1)) := Finset.univ.image Fin.castSuccEmb

def faceOf : P.scheme.scheme.below (rootFace k, (rootFace k).card) ≃
    C.scheme.scheme.below (rootFace k, (rootFace k).card) :=
  commonFace Fin.castSuccEmb hP.extendsDomain.visible hP.extendsDomain.restrict
    Fin.castSuccEmb hC.extendsDomain.visible hC.extendsDomain.restrict (rootFace k).card

def rootCell (a : P.scheme.scheme.below (rootFace k, (rootFace k).card)) : Cell pR.scheme.scheme :=
  SemScheme.castCell hP.extendsDomain.restrict
    ((bP Fin.castSuccEmb hP.extendsDomain.visible (rootFace k).card).symm a).1

theorem toCell_rootCell (a : P.scheme.scheme.below (rootFace k, (rootFace k).card)) :
    toCell P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible
      (SemScheme.castCell hP.extendsDomain.restrict.symm (rootCell hP a)) = a.1 :=
  toCell_belowEquiv_symm_val P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible
    (BJ' := (Finset.univ, (rootFace k).card)) (BJ := (rootFace k, (rootFace k).card)) rfl a

theorem faceOf_val (a : P.scheme.scheme.below (rootFace k, (rootFace k).card)) :
    (faceOf hP hC a).1 = toCell C.scheme.scheme Fin.castSuccEmb hC.extendsDomain.visible
      (SemScheme.castCell hC.extendsDomain.restrict.symm (rootCell hP a)) :=
  commonFace_val Fin.castSuccEmb hP.extendsDomain.visible hP.extendsDomain.restrict
    Fin.castSuccEmb hC.extendsDomain.visible hC.extendsDomain.restrict (rootFace k).card a

def commonRoot_of_cofaces : LowOnly.CommonRoot P.scheme C.scheme where
  A := rootFace k
  B := rootFace k
  A_mem := hP.extendsDomain.visible
  B_mem := hC.extendsDomain.visible
  card := rfl
  face := faceOf hP hC
  grade a := (commonFace_grade Fin.castSuccEmb hP.extendsDomain.visible
    hP.extendsDomain.restrict Fin.castSuccEmb hC.extendsDomain.visible
    hC.extendsDomain.restrict (rootFace k).card a).symm
  scope a b := by
    have hsp (x : P.scheme.scheme.below (rootFace k, (rootFace k).card)) :
        P.scheme.scheme.scope x.1 = (pR.scheme.scheme.scope (rootCell hP x)).image Fin.castSuccEmb := by
      rw [← toCell_rootCell hP x]; exact scope_toCell_castCell hP.extendsDomain.restrict _
    have hsc (x : P.scheme.scheme.below (rootFace k, (rootFace k).card)) :
        C.scheme.scheme.scope (faceOf hP hC x).1 =
          (pR.scheme.scheme.scope (rootCell hP x)).image Fin.castSuccEmb := by
      rw [faceOf_val hP hC x]; exact scope_toCell_castCell hC.extendsDomain.restrict _
    rw [hsp a, hsp b, hsc a, hsc b]
  row a d hd := by
    obtain ⟨d'', hd''⟩ := exists_toCell_eq (D := P.scheme.scheme) (f := Fin.castSuccEmb)
      (hr := hP.extendsDomain.visible) (d.2.1.trans a.2.1)
    have hle : GradedLe (P.scheme.scheme.cell (toCell P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible d''))
        (P.scheme.scheme.cell (toCell P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible
          (SemScheme.castCell hP.extendsDomain.restrict.symm (rootCell hP a)))) := by
      rw [hd'', toCell_rootCell hP a]; exact d.2
    have hle' := (gradedLe_restrictFace_iff P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible).mpr hle
    let dR : pR.scheme.scheme.below (pR.scheme.scheme.cell (rootCell hP a)) :=
      ⟨SemScheme.castCell hP.extendsDomain.restrict d'', gradedLe_castCell hP.extendsDomain.restrict hle'⟩
    have hL : P.scheme.rows.E a.1 d = pR.scheme.rows.E (rootCell hP a) dR :=
      (E_congr P.scheme.rows (toCell_rootCell hP a).symm d _ hd''.symm).trans
        (rows_castCell hP.extendsDomain.restrict _ ⟨d'', hle'⟩ (gradedLe_castCell hP.extendsDomain.restrict hle')).symm
    have hrc : rootCell hP ⟨d.1, d.2.trans a.2⟩ = SemScheme.castCell hP.extendsDomain.restrict d'' := by
      unfold rootCell; congr 1
      apply toCell_injective P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible
      rw [hd'']
      exact toCell_belowEquiv_symm_val P.scheme.scheme Fin.castSuccEmb hP.extendsDomain.visible
        (BJ' := (Finset.univ, (rootFace k).card)) (BJ := (rootFace k, (rootFace k).card)) rfl _
    have hleC := gradedLe_castCell hC.extendsDomain.restrict.symm dR.2
    have hR : C.scheme.rows.E (faceOf hP hC a).1 ⟨(faceOf hP hC ⟨d.1, d.2.trans a.2⟩).1, hd⟩ =
        pR.scheme.rows.E (rootCell hP a) dR :=
      (E_congr C.scheme.rows (faceOf_val hP hC a) _
        ⟨toCell C.scheme.scheme Fin.castSuccEmb hC.extendsDomain.visible (SemScheme.castCell hC.extendsDomain.restrict.symm dR.1),
          gradedLe_of_restrictFace C.scheme.scheme Fin.castSuccEmb hC.extendsDomain.visible hleC⟩
        (by rw [faceOf_val hP hC ⟨d.1, d.2.trans a.2⟩, hrc])).trans
        (rows_castCell hC.extendsDomain.restrict.symm (rootCell hP a) dR hleC)
    exact hL.trans hR.symm

theorem shared_of_cofaces : (commonRoot_of_cofaces hP hC).Shared P.label C.label := fun a => by
  change P.label a.1 = C.label (faceOf hP hC a).1
  rw [← toCell_rootCell hP a, faceOf_val hP hC a]
  exact ((typeMap_eq_some_iff_labels Fin.castSuccEmb P pR hP.extendsDomain.visible
    hP.extendsDomain.restrict).mp hP (SemScheme.castCell hP.extendsDomain.restrict.symm (rootCell hP a))).trans
    ((typeMap_eq_some_iff_labels Fin.castSuccEmb C pR hC.extendsDomain.visible
      hC.extendsDomain.restrict).mp hC (SemScheme.castCell hC.extendsDomain.restrict.symm (rootCell hP a))).symm

end Cofaces

/-! ## First-loss acquisition and residual receiving -/

section Residual
variable {α : LimitStage} {M : Type w} {W : KnightRealization α M}
  (hcons : W.IsExactParentConsistent) (hFC : FiniteCutReceiving W) {K : ℕ}
  (hcoin : KnightRealization.IsCoinitial {x : W.LabelledExt | x.type.topGrade = K})
  (hKpos : 0 < K)
  (hres : ∀ {k : ℕ} (B : Fin k ↪ M), ¬ TopSupportRigidCore.RigidCore W B)

private theorem exists_enlarged_donor {n k : ℕ} (pR : S α.1 k) (e : Fin n ↪ Fin k) (p : S α.1 n)
    (hep : typeMap e pR = some p) (hR : ∀ d, pR.label d = ⊤ → pR.scheme.scheme.grade d ≤ K)
    (q : S α.1 (n + 1)) (hq : IsCoface p q)
    (hqK : ∀ d, q.label d = ⊤ → q.scheme.scheme.grade d ≤ K) :
    ∃ Q : S α.1 (k + 1), IsCoface pR Q ∧ typeMap (FixedHeight.extendFace e) Q = some q ∧
      ∀ d, Q.label d = ⊤ → Q.scheme.scheme.grade d ≤ K := by
  have hnk : n ≤ k := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e
  obtain ⟨Q₀, hQ₀cof, hQ₀e⟩ := FixedHeight.pinnedCofaceLift (CanonicalCoatomSupply.supply α.2)
    (k - n) (by omega) pR e p hep q hq
  let HK : Set (Cell Q₀.scheme.scheme) := {d | d ∈ topSet Q₀.label ∧ Q₀.scheme.scheme.grade d ≤ K}
  have hH0 : Admissible Q₀.scheme.rows Q₀.label (topSet Q₀.label) :=
    admissible_of_respects Q₀.respects fun _ _ => rfl
  have hHK : Admissible Q₀.scheme.rows Q₀.label HK :=
    ⟨fun _ hd => hH0.subset hd.1,
     fun d hd Xi₀ hsc hgr => by
       obtain ⟨Xi, hcell, hXi⟩ := hH0.available d hd.1 Xi₀ hsc hgr
       exact ⟨Xi, hcell, hXi, (congrArg Prod.snd hcell).trans_le (hgr.symm.trans_le hd.2)⟩,
     fun c hc a ha d hdtop hdH => hH0.separated c hc.1 a ha.1 d hdtop fun h => hdH ⟨h, d.2.2.trans hc.2⟩⟩
  obtain ⟨b, hb, _, hβ, hβgt⟩ := Q₀.exists_lawful_cutoff α.2.pos (k + 1)
  have hroot : rootTops hQ₀cof ⊆ HK := by
    rintro c ⟨d, rfl, hd⟩
    refine ⟨hd, ?_⟩
    have h1 : (Q₀.scheme.restrictFace Fin.castSuccEmb hQ₀cof.extendsDomain.visible).scheme.grade
        (SemScheme.castCell hQ₀cof.extendsDomain.restrict.symm d) ≤ K := by
      rw [CappedDonor.castCell_grade]; exact hR d (by rw [← hQ₀cof.label_cellOf d]; exact hd)
    exact h1
  refine ⟨lowerType Q₀ HK hb hβ hβgt hHK, isCoface_lowerType hQ₀cof hb hβ hβgt hHK hroot, ?_, fun d hd => ?_⟩
  · have hv' : Finset.univ.image (FixedHeight.extendFace e) ∈ Q₀.scheme.scheme.plan :=
      (typeMap_isSome_iff _ Q₀).mp (by rw [hQ₀e]; rfl)
    have hs' : Q₀.scheme.restrictFace (FixedHeight.extendFace e) hv' = q.scheme :=
      congrArg StageType.scheme (Option.some.inj ((typeMap_eq_some _ Q₀ hv').symm.trans hQ₀e))
    have hlab := (typeMap_eq_some_iff_labels _ Q₀ q hv' hs').mp hQ₀e
    refine (typeMap_eq_some_iff_labels (FixedHeight.extendFace e)
      (lowerType Q₀ HK hb hβ hβgt hHK) q hv' hs').mpr fun i => ?_
    change lower Q₀.label HK _ (toCell Q₀.scheme.scheme (FixedHeight.extendFace e) hv' i) = _
    by_cases htop : Q₀.label (toCell Q₀.scheme.scheme (FixedHeight.extendFace e) hv' i) = ⊤
    · have hmem : toCell Q₀.scheme.scheme (FixedHeight.extendFace e) hv' i ∈ HK := ⟨htop, by
        change (Q₀.scheme.restrictFace (FixedHeight.extendFace e) hv').scheme.grade i ≤ K
        rw [← CappedDonor.castCell_grade hs' i]; exact hqK _ (by rw [← hlab i]; exact htop)⟩
      rw [lower_of_mem htop hmem]; exact ((hlab i).symm.trans htop).symm
    · rw [lower_of_ne_top htop]; exact hlab i
  · have hmem : d ∈ topSet (lower Q₀.label HK (ofOrd b)) := hd
    rw [topSet_lower hHK.subset (ofOrd_ne_top _)] at hmem; exact hmem.2

private def cofaceData {α : LimitStage} {k : ℕ} {p : S α.1 k} {P C : S α.1 (k + 1)}
    (hP : IsCoface p P) (hC : IsCoface p C) :
    CoatomBoundaryPresentation.Data (CoatomPair.step (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))) where
  left := P.scheme; right := C.scheme; common := p.scheme
  visibleLeft := hP.extendsDomain.visible; visibleRight := hC.extendsDomain.visible
  faceLeft := hP.extendsDomain.restrict; faceRight := hC.extendsDomain.restrict

private def cofaceInput {α : LimitStage} {k : ℕ} {p : S α.1 k} {P C : S α.1 (k + 1)}
    (hP : IsCoface p P) (hC : IsCoface p C) :
    WholeDonorBoundary.Input Finset.univ
      (Finset.univ.erase (CoatomBoundaryPresentation.Data.step (cofaceData hP hC)).a)
      (Finset.univ.erase (CoatomBoundaryPresentation.Data.step (cofaceData hP hC)).b)
      (CoatomBoundaryPresentation.Data.step (cofaceData hP hC)).plan k (k + 1) (k + 1) where
  isPlan := AmalgamatedBoundaryPlan.isPlan _
  left := P.scheme; right := C.scheme; common := p.scheme
  placeLeft := (CoatomPair.step (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))).f₁
  placeRight := (CoatomPair.step (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))).f₂
  imageLeft := (cofaceData hP hC).input.imageLeft; imageRight := (cofaceData hP hC).input.imageRight
  commonLeft := Fin.castSuccEmb; commonRight := Fin.castSuccEmb
  visibleLeft := hP.extendsDomain.visible; visibleRight := hC.extendsDomain.visible
  faceLeft := hP.extendsDomain.restrict; faceRight := hC.extendsDomain.restrict
  commute := (CoatomPair.step (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))).comm
  intersection := (cofaceData hP hC).input.intersection
  planLeft := (cofaceData hP hC).input.planLeft; planRight := (cofaceData hP hC).input.planRight

private theorem receive_of_cofaces {α : LimitStage} {M : Type w} {W : KnightRealization α M}
    (hcons : W.IsExactParentConsistent) (hFC : FiniteCutReceiving W)
    {k K : ℕ} {pR : S α.1 k} {Q' CT : S α.1 (k + 1)}
    (hcofQ' : IsCoface pR Q') (hcofCT : IsCoface pR CT)
    (u : Fin (k + 1) ↪ M) (hu : W.eval u = some CT)
    (F : LowOnly.Family Q'.scheme CT.scheme K)
    (hF : F.root = commonRoot_of_cofaces hcofQ' hcofCT) (hp : F.p = Q'.label)
    (hoCt : CT.label F.gap.c = ⊤) (hxCt : CT.label F.gap.r.1 = ⊤) :
    ∃ t : Fin (k + 1) ↪ M, W.eval t = some Q' ∧ Fin.castSuccEmb.trans t = Fin.castSuccEmb.trans u := by
  let I := cofaceInput hcofQ' hcofCT
  have hroot_rec : ∀ i : Cell I.common.scheme,
      ∃ a : I.left.scheme.below (F.root.A, F.root.A.card),
        a.1 = I.shared.f i ∧ (F.root.face a).1 = I.shared.g i := fun i => by
    have hrc : (rootFace k).card = k := by
      simp only [rootFace, Finset.card_image_of_injective _ Fin.castSuccEmb.injective,
        Finset.card_univ, Fintype.card_fin]
    have hleft := faceMap_eq Q'.scheme pR.scheme Fin.castSuccEmb
      hcofQ'.extendsDomain.visible hcofQ'.extendsDomain.restrict i
    have hright := faceMap_eq CT.scheme pR.scheme Fin.castSuccEmb
      hcofCT.extendsDomain.visible hcofCT.extendsDomain.restrict i
    let a : Q'.scheme.scheme.below (rootFace k, (rootFace k).card) :=
      ⟨I.shared.f i, by
        have hi := WholeDonorBoundary.faceMap_index Q'.scheme pR.scheme Fin.castSuccEmb
          hcofQ'.extendsDomain.visible hcofQ'.extendsDomain.restrict i
        exact hi.symm ▸ ⟨Finset.image_subset_image (Finset.subset_univ _),
          (FiniteCoverReceiving.grade_le_points pR.scheme i).trans_eq hrc.symm⟩⟩
    have hi : rootCell hcofQ' a = i := congrArg (SemScheme.castCell hcofQ'.extendsDomain.restrict)
      ((toCell Q'.scheme.scheme Fin.castSuccEmb hcofQ'.extendsDomain.visible).injective
        ((toCell_rootCell hcofQ' a).trans hleft))
    rw [hF]; refine ⟨a, rfl, ?_⟩
    change (faceOf hcofQ' hcofCT a).1 = I.shared.g i; rw [faceOf_val, hi]; exact hright.symm
  have hs : F.root.Shared F.p CT.label := by rw [hF, hp]; exact shared_of_cofaces hcofQ' hcofCT
  obtain ⟨v, pD, -, heval, htuple, heq, hlabel⟩ :=
    LowOnlyPaddedModelReceiving.receive_of_shared_of_receiving I F hroot_rec (by simp)
      (Finset.erase_ssubset (Finset.mem_univ _)) (Finset.erase_ssubset (Finset.mem_univ _))
      (LowOnlyPaddedTower.cover_two_cofaces _ rfl rfl rfl) hcons hFC u CT hu rfl
      hs hoCt hxCt (fun d hd => by rw [hp] at hd ⊢; exact (Q'.label_bound d).resolve_right hd)
  have htype : pD = Q' := StageType.eq_of_label heq fun d =>
    ((hlabel (SemScheme.castCell heq.symm d)).trans (congrFun hp _)).trans
      (congrArg Q'.label (SemScheme.castCell_castCell_symm heq d))
  exact ⟨I.placeLeft.trans v, htype ▸ heval, htuple⟩

include hcons hFC hcoin hKpos hres in
private theorem receive_of_tail {n : ℕ} (t : Fin n ↪ M) (p : S α.1 n) (hp : W.eval t = some p)
    (q : S α.1 (n + 1)) (hq : IsCoface p q)
    (hqK : ∀ d, q.label d = ⊤ → q.scheme.scheme.grade d ≤ K) :
    ∃ (y : M) (hy : y ∉ Set.range t), W.eval (snoc t y hy) = some q := by
  classical
  -- Step 1: First-loss acquisition
  obtain ⟨y₀, ⟨f₀, hf₀, -⟩, hy₀⟩ := hcoin ⟨n, t, p, hp⟩
  have hyK : y₀.type.topGrade = K := hy₀ (le_refl y₀)
  obtain ⟨m, Cov, Q, hQ, e₀, he₀, H, hH, htops, hne⟩ :=
    TopSupportRigidCore.exists_flexible_cover_of_not_rigidCore (hres y₀.tuple)
  have htyp : typeMap e₀ Q = some y₀.type := by
    have h := hcons Cov Q e₀ hQ; rw [he₀, y₀.eval_eq] at h; exact h.symm
  have hyz : y₀ ≤ (⟨m, Cov, Q, hQ⟩ : LabelledExt W) := ⟨e₀, he₀, htyp⟩
  have hQK : Q.topGrade = K := hy₀ hyz
  have hve : Finset.univ.image e₀ ∈ Q.scheme.scheme.plan := (typeMap_isSome_iff e₀ Q).mp (by rw [htyp]; rfl)
  have hse : Q.scheme.restrictFace e₀ hve = y₀.type.scheme :=
    congrArg StageType.scheme (Option.some.inj ((typeMap_eq_some e₀ Q hve).symm.trans htyp))
  let Full (r : ℕ) (f : Fin r ↪ Fin m) : Prop :=
    ∀ x : Cell Q.scheme.scheme, Q.scheme.scheme.scope x ⊆ Finset.univ.image f → Q.label x = ⊤ → x ∈ H
  let faces : Finset (Finset (Fin m)) := Finset.univ.filter fun B =>
    B ∈ Q.scheme.scheme.plan ∧ ∃ (k : ℕ) (g : Fin k ↪ Fin m) (e : Fin y₀.arity ↪ Fin k),
      e.trans g = e₀ ∧ Finset.univ.image g = B ∧ Full k g
  have hinit : Finset.univ.image e₀ ∈ faces := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hve, y₀.arity, e₀, Function.Embedding.refl _, Function.Embedding.refl_trans _, rfl, htops⟩
  obtain ⟨B, hB, hmax⟩ := faces.exists_max_image Finset.card ⟨_, hinit⟩
  obtain ⟨hvg, k, g, e', he', hBim, hfull⟩ := (Finset.mem_filter.mp hB).2; subst B
  have hneB : Finset.univ.image g ≠ Finset.univ := fun h => hne <| Set.Subset.antisymm hH.subset
    fun d hd => hfull d (by rw [h]; exact Finset.subset_univ _) hd
  obtain ⟨C₀, hC₀, hsubC, hcardC⟩ := Q.scheme.scheme.isPlan.exists_visible_card_succ_superface hvg hneB
  obtain ⟨c, hcC, hcB⟩ := Finset.exists_of_ssubset hsubC
  have hc : c ∉ Set.range g := fun ⟨i, hi⟩ => hcB (hi ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
  have himage : Finset.univ.image (snoc g c hc) = C₀ := by
    rw [image_snoc_univ]
    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hcC hsubC.subset)
      (by rw [Finset.card_insert_of_notMem hcB, hcardC])
  have hvg' : Finset.univ.image (snoc g c hc) ∈ Q.scheme.scheme.plan := himage ▸ hC₀
  have hnot : ¬ Full (k + 1) (snoc g c hc) := fun hfullC => by
    have hle := hmax C₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀, k + 1, snoc g c hc,
      e'.trans Fin.castSuccEmb, by rw [Function.Embedding.trans_assoc, castSuccEmb_trans_snoc, he'],
      himage, hfullC⟩)
    omega
  obtain ⟨x, hxs, hxtop, hxH⟩ : ∃ x : Cell Q.scheme.scheme,
      Q.scheme.scheme.scope x ⊆ Finset.univ.image (snoc g c hc) ∧ Q.label x = ⊤ ∧ x ∉ H := by
    by_contra hall; exact hnot fun x hx hxt => by_contra fun hxH => hall ⟨x, hx, hxt, hxH⟩
  obtain ⟨Θ, -, hΘg, hΘt⟩ := exists_topCell_of_topGrade_pos y₀.type (hyK.symm ▸ hKpos)
  set a₀ : Cell Q.scheme.scheme := toCell Q.scheme.scheme e₀ hve (SemScheme.castCell hse.symm Θ)
  have ha₀t : Q.label a₀ = ⊤ := ((typeMap_eq_some_iff_labels e₀ Q y₀.type hve hse).mp htyp _).trans hΘt
  have ha₀g : Q.scheme.scheme.grade a₀ = K := by
    change (Q.scheme.restrictFace e₀ hve).scheme.grade (SemScheme.castCell hse.symm Θ) = K
    rw [CappedDonor.castCell_grade hse.symm Θ, hΘg, hyK]
  have heg : Finset.univ.image e₀ ⊆ Finset.univ.image g := by
    rw [← he']; rintro _ h; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hgg' : Finset.univ.image g ⊆ Finset.univ.image (snoc g c hc) := by
    rintro _ h; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    rw [← snoc_apply_castSucc g c hc i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ha₀s : Q.scheme.scheme.scope a₀ ⊆ Finset.univ.image g :=
    (scope_toCell_subset (D := Q.scheme.scheme) e₀ hve _).trans heg
  have hKcard : K ≤ (Finset.univ.image (snoc g c hc)).card :=
    ha₀g ▸ (CellScheme.grade_le_card_scope _ a₀).trans (Finset.card_le_card (ha₀s.trans hgg'))
  obtain ⟨Xi₀, hXi₀⟩ := Q.scheme.complete (Finset.univ.image (snoc g c hc), K)
    (Plan.mem_gradedPlan.mpr ⟨hvg', hKpos, hKcard⟩)
  have hXi₀s : Q.scheme.scheme.scope Xi₀ = Finset.univ.image (snoc g c hc) := congrArg Prod.fst hXi₀
  have hXi₀g : Q.scheme.scheme.grade Xi₀ = K := congrArg Prod.snd hXi₀
  obtain ⟨o, hocell, hoH⟩ := hH.available a₀ (hfull a₀ ha₀s ha₀t) Xi₀
    (by rw [hXi₀s]; exact ha₀s.trans hgg') (by rw [ha₀g, hXi₀g])
  have hocell' : Q.scheme.scheme.cell o = (Finset.univ.image (snoc g c hc), K) := hocell.trans hXi₀
  have hxo : GradedLe (Q.scheme.scheme.cell x) (Q.scheme.scheme.cell o) := by
    rw [hocell']; exact ⟨hxs, (grade_le_topGrade_of_top hxtop).trans_eq hQK⟩
  have hgap : ∀ a : Q.scheme.scheme.below (Q.scheme.scheme.cell o), a.1 ∈ H →
      extVisibilityReplace (Q.scheme.rows.E o ⟨x, hxo⟩) K K < Q.scheme.rows.E o a := fun a ha => by
    have hsep := hH.separated o hoH a ha ⟨x, hxo⟩ hxtop hxH
    rwa [show Q.scheme.scheme.grade o = K from congrArg Prod.snd hocell'] at hsep
  -- Step 2: Enlarged donor + LOW family
  let e : Fin n ↪ Fin k := f₀.trans e'
  have het : (e.trans g).trans Cov = t := by
    rw [Function.Embedding.trans_assoc, Function.Embedding.trans_assoc,
      ← Function.Embedding.trans_assoc e' g Cov, he', he₀]; exact hf₀
  set g₁ : Fin (k + 1) ↪ Fin m := snoc g c hc
  have hg : Fin.castSuccEmb.trans g₁ = g := castSuccEmb_trans_snoc g c hc
  set pR : S α.1 k := Q.restrictFace g hvg
  set CT : S α.1 (k + 1) := Q.restrictFace g₁ hvg'
  have hpR : typeMap g Q = some pR := typeMap_eq_some g Q hvg
  have hCT : typeMap g₁ Q = some CT := typeMap_eq_some g₁ Q hvg'
  have hcofCT : IsCoface pR CT := by
    change typeMap Fin.castSuccEmb CT = some pR; rw [typeMap_trans Fin.castSuccEmb g₁ Q CT hCT, hg]; exact hpR
  have hep : typeMap e pR = some p := by
    rw [typeMap_trans e g Q pR hpR]; have h := hcons Cov Q (e.trans g) hQ; rw [het, hp] at h; exact h.symm
  have hRtops : ∀ d, pR.label d = ⊤ → pR.scheme.scheme.grade d ≤ K := fun d hd => by
    have hl := (typeMap_eq_some_iff_labels g Q pR hvg rfl).mp hpR d
    exact (grade_le_topGrade_of_top (hl.trans hd)).trans_eq hQK
  obtain ⟨Q', hcofQ', hQ'e, hQ'K⟩ := exists_enlarged_donor pR e p hep hRtops q hq hqK
  have hos : Q.scheme.scheme.scope o = Finset.univ.image g₁ := congrArg Prod.fst hocell'
  have hog : Q.scheme.scheme.grade o = K := congrArg Prod.snd hocell'
  obtain ⟨oC, hoC⟩ := exists_toCell_eq (D := Q.scheme.scheme) (f := g₁) (hr := hvg') (Finset.subset_of_eq hos)
  obtain ⟨xC, hxC⟩ := exists_toCell_eq (D := Q.scheme.scheme) (f := g₁) (hr := hvg') hxs
  have hxoC : GradedLe (CT.scheme.scheme.cell xC) (CT.scheme.scheme.cell oC) :=
    (gradedLe_restrictFace_iff Q.scheme.scheme g₁ hvg').mpr (by rw [hoC, hxC]; exact hxo)
  have hoCg : CT.scheme.scheme.grade oC = K := by
    change Q.scheme.scheme.grade (toCell Q.scheme.scheme g₁ hvg' oC) = K; rw [hoC]; exact hog
  have hb1 := gradedLe_of_restrictFace Q.scheme.scheme g₁ hvg' hxoC
  have hb2 := gradedLe_of_restrictFace Q.scheme.scheme g₁ hvg' (GradedLe.refl (CT.scheme.scheme.cell oC))
  let gap : LowOnly.SourceGap CT.scheme K :=
    ⟨oC, hoCg, ⟨xC, hxoC⟩, by
      calc extVisibilityReplace (Q.scheme.rows.E (toCell Q.scheme.scheme g₁ hvg' oC)
              ⟨toCell Q.scheme.scheme g₁ hvg' xC, hb1⟩) K K
          = extVisibilityReplace (Q.scheme.rows.E o ⟨x, hxo⟩) K K :=
            congrArg (fun z => extVisibilityReplace z K K) (E_congr Q.scheme.rows hoC _ _ hxC)
        _ < Q.scheme.rows.E o ⟨o, GradedLe.refl _⟩ := hgap ⟨o, GradedLe.refl _⟩ hoH
        _ = Q.scheme.rows.E (toCell Q.scheme.scheme g₁ hvg' oC)
              ⟨toCell Q.scheme.scheme g₁ hvg' oC, hb2⟩ := (E_congr Q.scheme.rows hoC _ _ hoC).symm⟩
  let root := commonRoot_of_cofaces hcofQ' hcofCT
  have hshared : root.Shared Q'.label CT.label := shared_of_cofaces hcofQ' hcofCT
  have hroot_sub : root.B ⊆ CT.scheme.scheme.scope gap.c := fun y _ => by
    change y ∈ Finset.univ.filter (fun j => g₁ j ∈ Q.scheme.scheme.scope (toCell Q.scheme.scheme g₁ hvg' oC))
    rw [Finset.mem_filter, hoC, hos]; exact ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let F : LowOnly.Family Q'.scheme CT.scheme K :=
    ⟨root, gap, Q'.label, Q'.respects, hQ'K, hroot_sub, fun a ht => by
      have hsc : Q.scheme.scheme.scope (toCell Q.scheme.scheme g₁ hvg' (root.face a).1) ⊆
          Finset.univ.image g := by
        rw [← image_scope_restrictFace Q.scheme.scheme g₁ hvg' (root.face a).1]
        intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ((root.face a).2.1 hz)
        rw [← hg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hlab : Q.label (toCell Q.scheme.scheme g₁ hvg' (root.face a).1) = ⊤ :=
        (hshared a).symm.trans ht
      have hbelow : GradedLe (Q.scheme.scheme.cell (toCell Q.scheme.scheme g₁ hvg' (root.face a).1))
          (Q.scheme.scheme.cell o) := by
        rw [hocell']; exact ⟨hsc.trans hgg', (grade_le_topGrade_of_top hlab).trans_eq hQK⟩
      have hb3 : GradedLe (CT.scheme.scheme.cell (root.face a).1) (CT.scheme.scheme.cell oC) :=
        ⟨(root.face a).2.1.trans hroot_sub,
          (root.grade a).symm.trans_le ((hQ'K a.1 ht).trans_eq hoCg.symm)⟩
      calc extVisibilityReplace (Q.scheme.rows.E (toCell Q.scheme.scheme g₁ hvg' oC)
              ⟨toCell Q.scheme.scheme g₁ hvg' xC, hb1⟩) K K
          = extVisibilityReplace (Q.scheme.rows.E o ⟨x, hxo⟩) K K :=
            congrArg (fun z => extVisibilityReplace z K K) (E_congr Q.scheme.rows hoC _ _ hxC)
        _ < Q.scheme.rows.E o ⟨_, hbelow⟩ := hgap ⟨_, hbelow⟩ (hfull _ hsc hlab)
        _ = Q.scheme.rows.E (toCell Q.scheme.scheme g₁ hvg' oC)
              ⟨toCell Q.scheme.scheme g₁ hvg' (root.face a).1,
                gradedLe_of_restrictFace Q.scheme.scheme g₁ hvg' hb3⟩ :=
            (E_congr Q.scheme.rows hoC _ _ rfl).symm⟩
  obtain ⟨v, hv, hroot⟩ := receive_of_cofaces hcons hFC hcofQ' hcofCT (g₁.trans Cov)
    ((hcons Cov Q g₁ hQ).trans hCT) F rfl rfl
    (by change Q.label (toCell Q.scheme.scheme g₁ hvg' oC) = ⊤; rw [hoC]; exact mem_topSet.mp (hH.subset hoH))
    (by change Q.label (toCell Q.scheme.scheme g₁ hvg' xC) = ⊤; rw [hxC]; exact hxtop)
  let v₀ : Fin (n + 1) ↪ M := (FixedHeight.extendFace e).trans v
  have hval : W.eval v₀ = some q := (hcons v Q' (FixedHeight.extendFace e) hv).trans hQ'e
  have hprefix : Fin.castSuccEmb.trans v₀ = t := by
    change Fin.castSuccEmb.trans ((FixedHeight.extendFace e).trans v) = t
    rw [← Function.Embedding.trans_assoc, FixedHeight.castSuccEmb_trans_extendFace,
      Function.Embedding.trans_assoc, hroot, ← Function.Embedding.trans_assoc,
      Function.Embedding.trans_assoc e, ← Function.Embedding.trans_assoc Fin.castSuccEmb, hg,
      ← Function.Embedding.trans_assoc]
    exact het
  have hy : v₀ (Fin.last n) ∉ Set.range t := fun ⟨i, hi⟩ =>
    (Fin.castSucc_lt_last i).ne (v₀.injective ((congrArg (fun f : Fin n ↪ M => f i) hprefix).trans hi))
  have heq' : snoc t (v₀ (Fin.last n)) hy = v₀ := Function.Embedding.ext fun i => by
    induction i using Fin.lastCases with
    | last => exact snoc_apply_last _ _ _
    | cast j => exact (snoc_apply_castSucc _ _ _ j).trans (congrArg (fun f : Fin n ↪ M => f j) hprefix).symm
  exact ⟨v₀ (Fin.last n), hy, heq'.symm ▸ hval⟩

include hcons hFC hcoin hKpos hres in
private theorem receive_cover_steps (r : ℕ) :
    ∀ {n m : ℕ} (Q : S α.1 m), (∀ d, Q.label d = ⊤ → Q.scheme.scheme.grade d ≤ K) →
      ∀ (f : Fin n ↪ Fin m), n + r = m → ∀ (t : Fin n ↪ M) (p : S α.1 n),
        typeMap f Q = some p → W.eval t = some p →
        ∃ u : Fin m ↪ M, f.trans u = t ∧ W.eval u = some Q := by
  induction r with
  | zero => intro n m Q _ f hcard t p hp ht; exact FiniteCoverReceiving.receive_cover_zero hcons Q f (by omega) t p hp ht
  | succ r ih =>
    intro n m Q hQK f hcard t p hp ht
    obtain ⟨c, hcf, hvg, hp', hcof⟩ := FiniteCoverReceiving.exists_visible_superface_coface Q f (by omega) hp
    let g : Fin (n + 1) ↪ Fin m := snoc f c hcf
    obtain ⟨y, hy, hq⟩ := receive_of_tail hcons hFC hcoin hKpos hres t p ht (Q.restrictFace g hvg) hcof fun d hd =>
      (congrArg Prod.snd (CellScheme.restrictFace.pushGraded_cell Q.scheme.scheme g hvg d)).trans_le (hQK _ hd)
    obtain ⟨u, hgu, hu⟩ := ih Q hQK g (by omega) (snoc t y hy) _ hp' hq
    exact ⟨u, by rw [show f = Fin.castSuccEmb.trans g from (castSuccEmb_trans_snoc f c hcf).symm,
      Function.Embedding.trans_assoc, hgu, castSuccEmb_trans_snoc], hu⟩

end Residual

variable {α : LimitStage} {M₁ M₂ : Type w} {W₁ : KnightRealization α M₁} {W₂ : KnightRealization α M₂}

private theorem step_left (hcons₁ : W₁.IsExactParentConsistent) (hcov₁ : W₁.IsInitialSegmentCovering)
    (hcons₂ : W₂.IsExactParentConsistent) (hFC₂ : FiniteCutReceiving W₂) {K : ℕ}
    (hbound₁ : ∀ x : W₁.LabelledExt, x.type.topGrade ≤ K)
    (hcoin₂ : KnightRealization.IsCoinitial {x : W₂.LabelledExt | x.type.topGrade = K}) (hKpos : 0 < K)
    (hres₂ : ∀ {k : ℕ} (B : Fin k ↪ M₂), ¬ TopSupportRigidCore.RigidCore W₂ B)
    (nd : CommonChartNode (A₁ := W₁) (A₂ := W₂)) (x : M₁) :
    ∃ (next : CommonChartNode (A₁ := W₁) (A₂ := W₂)) (emb : Fin nd.arity ↪ Fin next.arity),
      emb.trans next.tuple₁ = nd.tuple₁ ∧ emb.trans next.tuple₂ = nd.tuple₂ ∧ ∃ i, next.tuple₁ i = x := by
  classical
  by_cases hx : x ∈ Set.range nd.tuple₁
  · obtain ⟨i, hi⟩ := hx
    exact ⟨nd, Function.Embedding.refl _, Function.Embedding.refl_trans _, Function.Embedding.refl_trans _, i, hi⟩
  obtain ⟨c, g, hg, _⟩ := FiniteHull.exists_hull_chart hcons₁ hcov₁ (snoc nd.tuple₁ x hx)
  let f : Fin nd.arity ↪ Fin c.arity := Fin.castSuccEmb.trans g
  have hfs : f.trans c.tuple = nd.tuple₁ := by
    change (Fin.castSuccEmb.trans g).trans c.tuple = _
    rw [Function.Embedding.trans_assoc, hg, castSuccEmb_trans_snoc]
  have hfp : typeMap f c.type = some nd.type := by
    have h := hcons₁ c.tuple c.type f c.eval_eq; rw [hfs, nd.eval₁] at h; exact h.symm
  have hnm : nd.arity ≤ c.arity := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding f
  obtain ⟨u, hfu, hu⟩ := receive_cover_steps hcons₂ hFC₂ hcoin₂ hKpos hres₂ (c.arity - nd.arity) c.type
    (fun _ hd => (le_csSup c.type.topGrades_bddAbove (grade_mem_topGrades hd)).trans (hbound₁ c))
    f (by omega) nd.tuple₂ nd.type hfp nd.eval₂
  refine ⟨⟨c.arity, c.tuple, u, c.type, c.eval_eq, hu⟩, f, hfs, hfu, g (Fin.last nd.arity), ?_⟩
  simpa only [Function.Embedding.trans_apply, snoc_apply_last] using
    congrArg (fun t : Fin (nd.arity + 1) ↪ M₁ => t (Fin.last nd.arity)) hg

/-- At any limit stage, at most one countable residual class has each positive finite characteristic. -/
theorem nonempty_iso_of_receiving [Countable M₁] [Countable M₂] [Nonempty M₁] [Nonempty M₂]
    (hcons₁ : W₁.IsExactParentConsistent) (hcov₁ : W₁.IsInitialSegmentCovering)
    (hFC₁ : FiniteCutReceiving W₁) (hcons₂ : W₂.IsExactParentConsistent)
    (hcov₂ : W₂.IsInitialSegmentCovering) (hFC₂ : FiniteCutReceiving W₂) {K : ℕ}
    (hcoin₁ : KnightRealization.IsCoinitial {x : W₁.LabelledExt | x.type.topGrade = K})
    (hcoin₂ : KnightRealization.IsCoinitial {x : W₂.LabelledExt | x.type.topGrade = K})
    (hKpos : 0 < K)
    (hres₁ : ∀ {k : ℕ} (B : Fin k ↪ M₁), ¬ TopSupportRigidCore.RigidCore W₁ B)
    (hres₂ : ∀ {k : ℕ} (B : Fin k ↪ M₂), ¬ TopSupportRigidCore.RigidCore W₂ B) :
    Nonempty (W₁.Iso W₂) := by
  obtain ⟨p₁, hp₁⟩ := exists_eval_empty_of_structural hcons₁ hcov₁
  obtain ⟨p₂, hp₂⟩ := exists_eval_empty_of_structural hcons₂ hcov₂
  obtain rfl : p₁ = p₂ := Subsingleton.elim _ _
  have hsup : CommonChartStepSupply (A₁ := W₁) (A₂ := W₂) := fun nd z => by
    rcases z with x | y
    · obtain ⟨next, emb, h₁, h₂, hx⟩ := step_left hcons₁ hcov₁ hcons₂ hFC₂
        (topGrade_le_of_isCoinitial hcoin₁) hcoin₂ hKpos hres₂ nd x
      exact ⟨⟨next, emb, h₁, h₂, fun _ hx' => (Sum.inl.inj hx') ▸ hx, fun _ hy => absurd hy Sum.inl_ne_inr⟩⟩
    · obtain ⟨next, emb, h₂, h₁, hy⟩ := step_left hcons₂ hcov₂ hcons₁ hFC₁
        (topGrade_le_of_isCoinitial hcoin₂) hcoin₁ hKpos hres₁ (TopSupportRigidCore.swapNode nd) y
      exact ⟨⟨TopSupportRigidCore.swapNode next, emb, h₁, h₂,
        fun _ hx => absurd hx Sum.inr_ne_inl, fun _ hy' => (Sum.inr.inj hy') ▸ hy⟩⟩
  obtain ⟨e, -⟩ := exists_iso_of_commonChartStepSupply hcons₁ hcons₂
    ⟨0, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, p₁, hp₁, hp₂⟩ hsup
  exact ⟨e⟩

end
end VaughtConjecture.Knight.LowOnlyResidualClassification
