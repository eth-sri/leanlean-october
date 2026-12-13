/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.AnchorStable
public import VaughtConjecture.Knight.ReferenceContextMargin
public import VaughtConjecture.Knight.ReceivingContext
public import VaughtConjecture.Knight.CappedDonorContext
public import VaughtConjecture.Knight.GrowthScalarLedger
public import VaughtConjecture.Knight.CanonicalCoatomFiniteSupply
public import VaughtConjecture.Knight.CoatomFaceLift
public import VaughtConjecture.Knight.ActualOccurrence
public import VaughtConjecture.Knight.TopSupportReceiving
public import VaughtConjecture.Knight.GrowthCarrierEvaluation
public import VaughtConjecture.Knight.OnePointRootedExtension
public import VaughtConjecture.Knight.SelectedCommonCharts
public import VaughtConjecture.Knight.ModelEmpty
public import VaughtConjecture.Knight.BlockStages
public import VaughtConjecture.Knight.Rank
public import VaughtConjecture.Knight.NoTop
public import VaughtConjecture.Knight.LimitOfChain

@[expose] public section

namespace VaughtConjecture.Knight.HollowGrowth

open TypeTower StageType KnightRealization Value ExtOrd AmalgamationPlan CappedDonor
open CellScheme.restrictFace Cardinal

noncomputable section

universe w

private theorem belowMap_val_of_heq {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    {A : Finset ιA} {B : Finset ιB} {DA : CellScheme A} {DB : CellScheme B}
    {I J : Finset ιA × ℕ} {U V : Finset ιB × ℕ} (hIJ : I = J) (hUV : U = V)
    {f : DA.below I → DB.below U} {g : DA.below J → DB.below V}
    (hfg : HEq f g) (a : DA.below I) : (f a).1 = (g ⟨a.1, hIJ ▸ a.2⟩).1 := by
  subst J; subst V; exact congrArg Subtype.val (congrFun (eq_of_heq hfg) a)

private theorem inClass_of_heq {ι : Type*} [DecidableEq ι] {A : Finset ι} {DA : CellScheme A}
    {B C : Finset ι × ℕ} (hBC : B = C) {ZA : Set (DA.below B)} {ZC : Set (DA.below C)}
    (hZ : HEq ZA ZC) {u : Cell DA → ExtOrd} (hu : InClass ZC u) : InClass ZA u := by
  subst C; rwa [eq_of_heq hZ]

private theorem exists_hollow_marker_context {M : Type w} {α : LimitStage} {W : KnightRealization α M}
    (hM : W.IsModel) (hg : W.HasTopGradeGrowth) (hh : W.IsHollow) {n : ℕ} (t : Fin n ↪ M) (p : S α.1 n)
    (hp : W.eval t = some p) (K L : ℕ) :
    ∃ (y : W.LabelledExt) (f : Fin n ↪ Fin y.arity) (_hf : f.trans y.tuple = t)
      (hpy : typeMap f y.type = some p) (c : Cell y.type.scheme.scheme)
      (r : y.type.scheme.scheme.below (y.type.scheme.scheme.cell c)),
      max K L < y.type.topGrade ∧ y.type.scheme.scheme.scope c = Finset.univ ∧
      y.type.scheme.scheme.grade c = y.type.topGrade ∧ y.type.label c = ⊤ ∧ y.type.label r.1 = ⊤ ∧
      ∀ d, p.label d = ⊤ → ∃ hd : GradedLe (y.type.scheme.scheme.cell (mapCell hpy d)) (y.type.scheme.scheme.cell c),
        extVisibilityReplace (y.type.scheme.rows.E c r) y.type.topGrade L ≤ y.type.scheme.rows.E c ⟨mapCell hpy d, hd⟩ := by
  classical
  obtain ⟨x, hxK, e, he, hpx⟩ := hg (max K L) ⟨n, t, p, hp⟩
  obtain ⟨y, f, hf, hxy, hsync⟩ := exists_syncCover' hM.consistent hM.covering x.eval_eq L
  have hpy : typeMap (e.trans f) y.type = some p := by rw [← typeMap_trans e f y.type x.type hxy]; exact hpx
  have hN : max K L < y.type.topGrade := hxK.trans_le (topGrade_le_of_typeMap_eq_some hxy)
  obtain ⟨c, hsc, hgr, hc⟩ := exists_topCell_of_topGrade_pos y.type (lt_of_le_of_lt (Nat.zero_le _) hN)
  let : Fintype (y.type.scheme.scheme.below (y.type.scheme.scheme.cell c)) := Fintype.ofFinite _
  obtain ⟨r, hr, hmin⟩ := (Finset.univ.filter fun d : y.type.scheme.scheme.below (y.type.scheme.scheme.cell c) =>
    y.type.label d.1 = ⊤).exists_min_image (y.type.scheme.rows.E c) ⟨⟨c, GradedLe.refl _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  refine ⟨y, e.trans f, by rw [Function.Embedding.trans_assoc, hf, he], hpy, c, r, hN, hsc, hgr, hc, (Finset.mem_filter.mp hr).2, fun d hd => ?_⟩
  have hdtop : y.type.label (mapCell hpy d) = ⊤ := by rw [label_mapCell hpy, hd]
  have hbel : GradedLe (y.type.scheme.scheme.cell (mapCell hpy d)) (y.type.scheme.scheme.cell c) :=
    ⟨by change _ ⊆ y.type.scheme.scheme.scope c; rw [hsc]; exact Finset.subset_univ _,
     by change _ ≤ y.type.scheme.scheme.grade c; rw [hgr]; exact le_csSup y.type.topGrades_bddAbove (grade_mem_topGrades hdtop)⟩
  let d' : y.type.scheme.scheme.below (y.type.scheme.scheme.cell c) := ⟨mapCell hpy d, hbel⟩
  have hL : L ≤ y.type.topGrade := (le_max_right K L).trans hN.le
  refine ⟨hbel, ?_⟩
  by_cases hcap : y.type.ProvisionalCap d'.1
  · obtain ⟨s, hs, hsd⟩ := hcap.transport d'.2 hsc hgr
    have hevr : extVisibilityReplace (y.type.scheme.rows.E c s) y.type.topGrade L ≤
        extVisibilityReplace (y.type.scheme.rows.E c s) y.type.topGrade y.type.topGrade := by
      rcases ExtOrd.cases (y.type.scheme.rows.E c s) with h0 | h0 | ⟨a, h0⟩ <;> rw [h0]
      · simp
      · simp
      · by_cases ha : finitePart a < y.type.topGrade
        · rw [extVisibilityReplace_of_finitePart_lt ha, extVisibilityReplace_of_finitePart_lt ha, ofOrd_le_ofOrd]
          exact add_le_add_right (Nat.cast_le.mpr hL) _
        · rw [extVisibilityReplace_of_le_finitePart (not_lt.mp ha), extVisibilityReplace_of_le_finitePart (not_lt.mp ha)]
    exact ((evr_mono (hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)) hL).trans hevr).trans hsd
  · have hnotself : extVisibilityReplace (y.type.scheme.rows.E c d') y.type.topGrade y.type.topGrade ≠ y.type.scheme.rows.E c d' :=
      fun h => hcap ⟨c, d'.2, d', hsc, hgr, hc, hdtop, h.le⟩
    obtain ⟨a, ha, hfp⟩ : ∃ a : Ordinal.{0}, y.type.scheme.rows.E c d' = ofOrd a ∧ finitePart a < y.type.topGrade := by
      rcases ExtOrd.cases (y.type.scheme.rows.E c d') with h0 | h0 | ⟨a, ha⟩
      · simp [h0] at hnotself
      · simp [h0] at hnotself
      · exact ⟨a, ha, by_contra fun hn => hnotself (by rw [ha, extVisibilityReplace_of_le_finitePart (not_lt.mp hn)])⟩
    have hband : y.type.ProvisionalBand d'.1 (finitePart a) :=
      ⟨c, d'.2, hsc, hgr, hc, by change y.type.scheme.rows.E c d' = _; rw [ha, extVisibilityReplace_of_finitePart_lt hfp, limitPart_add_finitePart]⟩
    have hval : y.type.someProvisionalValue d'.1 = ofOrd (α.1 + finitePart a) :=
      (isProvisionalValue_iff.mp (Or.inr (Or.inr ⟨hdtop, hcap, finitePart a, hband, rfl⟩))).symm
    have hprov : ofOrd (α.1 + L) < y.type.someProvisionalValue d'.1 := by
      change ofOrd (α.1 + L) < y.type.someProvisionalValue (mapCell hpy d)
      rw [mapCell_trans hxy hpx hpy d]
      exact (hsync (mapCell hpx d)).2 (by rw [label_mapCell hpx, hd])
        ((stableValue_mapCell' hM.consistent x.eval_eq he hpx d).trans ((stableValue_eq_label_of_hollow hM hh hp d).trans hd))
    have hLf : L ≤ finitePart a := Nat.cast_le.mp (le_of_add_le_add_left (ofOrd_le_ofOrd.mp (hval ▸ hprov.le)))
    refine (evr_mono (hmin d' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdtop⟩)) hL).trans ?_
    rw [ha, extVisibilityReplace_of_finitePart_lt hfp, ofOrd_le_ofOrd]
    exact (add_le_add_right (Nat.cast_le.mpr hLf) _).trans_eq (limitPart_add_finitePart a)

private theorem receives_pos {M : Type w} {α : LimitStage} {W : KnightRealization α M}
    (hM : W.IsModel) (hg : W.HasTopGradeGrowth) (hh : W.IsHollow)
    {n : ℕ} (hn : 0 < n) (t : Fin n ↪ M) (p : S α.1 n) (hp : W.eval t = some p)
    (q : S α.1 (n + 1)) (hq : IsCoface p q) :
    ∃ (y : M) (hy : y ∉ Set.range t), W.eval (snoc t y hy) = some q := by
  classical
  obtain ⟨RC, hCN, -, -⟩ := exists_referenceContext_margin hM p hp (donorRequests q) (donorRequests_ok q) (n + 1)
  have hpc : typeMap RC.proj RC.p₀ = some p := by
    have h := hM.consistent RC.ctx RC.p₀ RC.proj RC.eval_ctx; rw [RC.proj_ctx, hp, knightTower_pull] at h; exact h.symm
  obtain ⟨y₀, f, hf, hcy, c, mk, hN, hsc, hgr, hc, hmk, hroot0⟩ :=
    exists_hollow_marker_context hM hg hh RC.ctx RC.p₀ RC.eval_ctx (max RC.m RC.N) (n + 1)
  have hNm : RC.m < y₀.type.topGrade := (le_max_left RC.m RC.N).trans_lt ((le_max_left _ _).trans_lt hN)
  have hNC : RC.N < y₀.type.topGrade := (le_max_right RC.m RC.N).trans_lt ((le_max_left _ _).trans_lt hN)
  have hlarge : n + 1 < y₀.type.topGrade := hCN.trans hNC
  let C := y₀.type; let face := RC.proj.trans f
  have hface_t : face.trans y₀.tuple = t := by rw [Function.Embedding.trans_assoc, hf, RC.proj_ctx]
  have hpy : typeMap face C = some p := by rw [← typeMap_trans RC.proj f C RC.p₀ hcy]; exact hpc
  have below (d : Cell RC.p₀.scheme.scheme) : GradedLe (C.scheme.scheme.cell (mapCell hcy d)) (C.scheme.scheme.cell c) :=
    ⟨by change C.scheme.scheme.scope _ ⊆ C.scheme.scheme.scope c; rw [hsc]; exact Finset.subset_univ _,
      by change C.scheme.scheme.grade _ ≤ C.scheme.scheme.grade c; rw [hgr, grade_mapCell hcy]
         exact (RC.p₀.scheme.scheme.grade_le_card_scope d).trans
           ((Finset.card_le_univ (RC.p₀.scheme.scheme.scope d)).trans_eq (Fintype.card_fin _) |>.trans hNm.le)⟩
  let ref (μ : Ordinal.{0}) : C.scheme.scheme.below (C.scheme.scheme.cell c) := ⟨mapCell hcy (RC.repBase μ), below _⟩
  let req : Requests C.scheme.scheme q.scheme.scheme :=
    { C := c, N := C.topGrade, R := n + 1, R_lt_N := hlarge
      Z := {d | q.label d = ⊥}, F := {d | q.label d ≠ ⊥ ∧ q.label d ≠ ⊤}, T := {d | q.label d = ⊤}
      ρ := fun d => ref (limitPart (ordOf (q.label d))), off := fun d => finitePart (ordOf (q.label d)), a := mk }
  have hvP := hq.extendsDomain.visible; have hP' := restrictFace_eq_of_typeMap_eq_some hq
  have hP : q.scheme.restrictFace Fin.castSuccEmb hvP = p.scheme := congrArg scheme hP'
  have hvC := visible_of_typeMap_eq_some hpy; have hC' := restrictFace_eq_of_typeMap_eq_some hpy
  have hC : C.scheme.restrictFace face hvC = p.scheme := congrArg scheme hC'
  let root : Finset (Fin (n + 1)) × ℕ := (Finset.univ.image Fin.castSuccEmb, n)
  let top : Finset (Fin (n + 1)) × ℕ := (Finset.univ, n + 1)
  have hcb : GradedLe (Finset.univ.image face, n) (C.scheme.scheme.cell c) :=
    ⟨by change _ ⊆ C.scheme.scheme.scope c; rw [hsc]; exact Finset.subset_univ _,
      by change n ≤ C.scheme.scheme.grade c; rw [hgr]; exact (Nat.le_succ n).trans hlarge.le⟩
  let κ := Growth.literalKappa p.scheme Fin.castSuccEmb hvP hP face hvC hC c hcb
  obtain ⟨X, hreq, hrr, hrt, hk, hz, _⟩ :=
    exists_relativeData_of_context_with_root (root := root) (top := top) req hgr (C.scheme.consistent c) C.respects hc hmk
      (by rcases C.scheme.rows_coded c mk with h | ⟨_, _, _, h⟩; exacts [h ▸ bot_ne_top, h ▸ ofOrd_ne_top _])
      (blocks q) (fun μ hμ => let ⟨r, hr, hr'⟩ := mem_blocks.mp hμ; hr' ▸ limitPart_eq_self_of_isNonSuccessor (donorRequests_ok q r hr).1)
      ref (fun μ hμ => let ⟨r, hr, hr'⟩ := mem_blocks.mp hμ
        ⟨RC.repOff r.block, (RC.rep_off_lt r hr).trans hNC, hr' ▸ (label_mapCell hcy _).trans (RC.rep_label r hr)⟩)
      q.respects
      (Plan.mem_gradedPlan.mpr ⟨hvP, hn, by simp only [root, Finset.card_image_of_injective _ Fin.castSuccEmb.injective, Finset.card_univ, Fintype.card_fin, le_refl]⟩)
      (Plan.mem_gradedPlan.mpr ⟨q.scheme.scheme.isPlan.domain_mem, Nat.succ_pos n, by simp only [top, Finset.card_univ, Fintype.card_fin, le_refl]⟩)
      ⟨Finset.subset_univ _, Nat.le_succ n⟩ (fun h => Nat.ne_add_one n (congrArg Prod.snd h))
      (fun d => ⟨Finset.subset_univ _, (q.scheme.scheme.grade_le_card_scope d).trans
        (by simpa only [top, Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (q.scheme.scheme.scope d))⟩)
      le_rfl κ (fun _ hs => Growth.literalKappa_lawful _ _ _ _ _ _ _ _ _ hs) q.scheme.bountiful
      (fun d => by by_cases hb : q.label d = ⊥; exact Or.inl hb; by_cases ht' : q.label d = ⊤; exact Or.inr (Or.inr (Or.inl ht')); exact Or.inr (Or.inl ⟨hb, ht'⟩))
      (fun a => by
        change q.label a.1 = C.label (commonFace Fin.castSuccEmb hvP hP face hvC hC n a).1
        rw [commonFace_val]
        exact ((StageType.label_castCell hC'.symm _).trans ((StageType.label_castCell hP' _).trans
          (congrArg q.label (toCell_belowEquiv_symm_val _ _ _ _ a)))).symm)
      (fun d β hd => let hr := mem_donorRequests.mpr ⟨d, β, hd, rfl⟩
        ⟨mem_blocks.mpr ⟨_, hr, rfl⟩, (RC.offset_lt _ hr).trans hNC⟩)
      (fun _ h => h) (fun _ h => h)
      (fun d hd => by
        rcases ExtOrd.cases (q.label d) with hb | ht' | ⟨β, hβ⟩
        · exact (hd.1 hb).elim
        · exact (hd.2 ht').elim
        · exact ⟨β, hβ, by dsimp [req]; rw [hβ, ordOf_ofOrd], by dsimp [req]; rw [hβ, ordOf_ofOrd]⟩)
      (fun a ha => by
        let d : Cell p.scheme.scheme := SemScheme.castCell hP ((bP Fin.castSuccEmb hvP n).symm a).1
        have he : (κ a).1 = mapCell hpy d := by change (commonFace Fin.castSuccEmb hvP hP face hvC hC n a).1 = _; rw [commonFace_val]; rfl
        obtain ⟨hbel, hle⟩ := hroot0 (mapCell hpc d) (by rw [label_mapCell hpc, ← label_mapCell hpy, ← he, ha])
        have he' : κ a = ⟨mapCell hcy (mapCell hpc d), hbel⟩ := Subtype.ext (he.trans (mapCell_trans hcy hpc hpy d))
        rw [he']; exact hle)
  obtain ⟨y, _, hyRoot, s, heval, he, hcorr⟩ :=
    GrowthCarrierEvaluation.exists_correct_donor C q.scheme p.scheme face hvC hvP hC hP X
      ⟨hrr, fun a => belowMap_val_of_heq hrr (congrArg (fun r => C.scheme.scheme.cell r.C) hreq) hk a⟩
      (by rw [hreq]; exact hlarge) W.actualLabelling hM y₀.eval_eq
      (inClass_of_heq (congrArg (fun r => C.scheme.scheme.cell r.C) hreq) hz (fun _ => Iff.rfl))
  rw [hreq] at hcorr
  have hsq : s = q := StageType.eq_of_label he fun d => by
    by_cases hb : q.label d = ⊥
    · have h1 := hcorr.1 d hb; change min _ (C.label c) = ⊥ at h1; rw [hc, min_top_right] at h1; exact h1.trans hb.symm
    by_cases ht' : q.label d = ⊤
    · have h1 := hcorr.2.2 d ht'
      change min (extVisibilityReplace (C.label mk.1) C.topGrade (n + 1)) (C.label c) ≤ min _ (C.label c) at h1
      rw [hmk, hc, extVisibilityReplace_top, min_self, min_top_right] at h1
      exact (top_le_iff.mp h1).trans ht'.symm
    · rcases ExtOrd.cases (q.label d) with h | h | ⟨β, hβ⟩
      · exact (hb h).elim
      · exact (ht' h).elim
      have h1 := hcorr.2.1 d ⟨hb, ht'⟩
      have hr := mem_donorRequests.mpr ⟨d, β, hβ, rfl⟩
      have hμ := limitPart_idem β
      change min _ (C.label c) = min (extVisibilityReplace (C.label (ref (limitPart (ordOf (q.label d)))).1)
        C.topGrade (finitePart (ordOf (q.label d)))) (C.label c) at h1
      rw [hc, min_top_right, min_top_right, hβ, ordOf_ofOrd, (label_mapCell hcy _).trans (RC.rep_label _ hr),
        extVisibilityReplace_of_finitePart_lt (by rw [finitePart_add_nat_of_limit hμ]; exact (RC.rep_off_lt _ hr).trans hNC),
        limitPart_add_nat_of_limit hμ, limitPart_add_finitePart] at h1
      exact h1.trans hβ.symm
  have hr : ∃ hyRoot : y ∉ Set.range (face.trans y₀.tuple), W.eval (snoc (face.trans y₀.tuple) y hyRoot) = some q :=
    ⟨hyRoot, hsq ▸ heval⟩
  exact ⟨y, by simpa only [hface_t] using hr⟩

private theorem receives_exactly {M : Type w} {α : LimitStage} {W : KnightRealization α M}
    (hM : W.IsModel) (hg : W.HasTopGradeGrowth) (hh : W.IsHollow)
    {n : ℕ} (t : Fin n ↪ M) (p : S α.1 n) (hp : W.eval t = some p)
    (q : S α.1 (n + 1)) (hq : IsCoface p q) :
    ∃ (y : M) (hy : y ∉ Set.range t), W.eval (snoc t y hy) = some q := by
  obtain ⟨z, hz, pR, _, hco, heval⟩ := hM.highGradeDominance t p hp 0 stage_pos
  obtain ⟨Q, hQ, hkeep⟩ := FixedHeight.pinnedCofaceLift (CanonicalCoatomSupply.supply α.2) 1 (by omega) pR Fin.castSuccEmb p hco q hq
  obtain ⟨y, hy, hevQ⟩ := receives_pos hM hg hh (Nat.succ_pos n) (snoc t z hz) pR heval Q hQ
  have he := exactParent_typeMap hM.consistent (snoc (snoc t z hz) y hy) Q (FixedHeight.extendFace Fin.castSuccEmb) hevQ
  have hdt : (FixedHeight.extendFace Fin.castSuccEmb).trans (snoc (snoc t z hz) y hy) =
      snoc t y (fun ⟨i, hi⟩ => hy ⟨Fin.castSucc i, (snoc_apply_castSucc t z hz i).trans hi⟩) :=
    Function.Embedding.ext fun i => Fin.lastCases (by simp) (fun k => by simp) i
  rw [hdt] at he; exact ⟨y, _, he.trans hkeep⟩

private theorem exists_common_cover {M₁ M₂ : Type w} {α : LimitStage}
    {V : KnightRealization α M₁} {W : KnightRealization α M₂}
    (hV : V.IsModel) (hW : W.IsModel) (hgW : W.HasTopGradeGrowth) (hhW : W.IsHollow)
    {n : ℕ} {t₁ : Fin n ↪ M₁} {t₂ : Fin n ↪ M₂} {p : S α.1 n}
    (h₁ : V.eval t₁ = some p) (h₂ : W.eval t₂ = some p) (x : M₁) :
    ∃ (N : ℕ) (f : Fin n ↪ Fin N) (s : Fin N ↪ M₁) (u : Fin N ↪ M₂) (P : S α.1 N),
      f.trans s = t₁ ∧ f.trans u = t₂ ∧ V.eval s = some P ∧ W.eval u = some P ∧ ∃ i, s i = x := by
  classical
  by_cases hx : x ∈ Set.range t₁
  · obtain ⟨i, hi⟩ := hx
    exact ⟨n, Function.Embedding.refl _, t₁, t₂, p, Function.Embedding.refl_trans _, Function.Embedding.refl_trans _, h₁, h₂, i, hi⟩
  · obtain ⟨k, s, hst, hsome⟩ := hV.covering (snoc t₁ x hx)
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hsome
    have hft := trans_snoc_cover hst
    have htm : typeMap (Fin.castSuccEmb.trans (Fin.castAddEmb k)) P = some p := by
      rw [← exactParent_typeMap hV.consistent s P _ hP, hft]; exact h₁
    have hre : RootedExtensionOver W t₂ (AdmTop α) :=
      rootedExtensionOver_of_onePoint hW.consistent fun t' p' _ hp' q' hq' _ =>
        let ⟨y, hy, he⟩ := receives_exactly hW hgW hhW t' p' hp' q' hq'; ⟨snoc t' y hy, castSuccEmb_trans_snoc t' y hy, he⟩
    obtain ⟨u, hut, huP⟩ := hre t₂ p ⟨Function.Embedding.refl _, Function.Embedding.refl_trans _⟩ h₂ _ P htm trivial
    exact ⟨_, _, s, u, P, hft, hut, hP, huP, cover_mem_range hst⟩

theorem nonempty_iso {M₁ M₂ : Type w} [Countable M₁] [Countable M₂] {α : LimitStage}
    {V : KnightRealization α M₁} {W : KnightRealization α M₂}
    (hV : V.IsModel) (hW : W.IsModel)
    (hgV : V.HasTopGradeGrowth) (hgW : W.HasTopGradeGrowth)
    (hhV : V.IsHollow) (hhW : W.IsHollow) : Nonempty (V.Iso W) := by
  obtain ⟨sV, hsV⟩ := exists_eval_empty_at hV
  obtain ⟨sW, hsW⟩ := exists_eval_empty_at hW
  have hs : sW = sV := Subsingleton.elim _ _; subst sW
  obtain ⟨e, -⟩ := exists_iso_of_selectedCommonCharts hV.consistent hW.consistent (fun _ => True)
    ⟨0, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, sV, hsV, hsW⟩ trivial
    (restrictedCommonChartStepSupply_true fun nd xy => by
      rcases xy with x | y
      · obtain ⟨N, f, s, u, P, hs, hu, hsP, huP, i, hi⟩ := exists_common_cover hV hW hgW hhW nd.eval₁ nd.eval₂ x
        exact ⟨⟨⟨N, s, u, P, hsP, huP⟩, f, hs, hu, fun _ hx' => ⟨i, hi.trans (Sum.inl.inj hx')⟩, fun _ hy => absurd hy Sum.inl_ne_inr⟩⟩
      · obtain ⟨N, f, s, u, P, hs, hu, hsP, huP, i, hi⟩ := exists_common_cover hW hV hgV hhV nd.eval₂ nd.eval₁ y
        exact ⟨⟨⟨N, u, s, P, huP, hsP⟩, f, hu, hs, fun _ hx => absurd hx.symm Sum.inl_ne_inr, fun _ hy' => ⟨i, hi.trans (Sum.inr.inj hy')⟩⟩⟩)
  exact ⟨e⟩

end
end VaughtConjecture.Knight.HollowGrowth
