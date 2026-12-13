/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthCarrierEvaluation
public import VaughtConjecture.Knight.StableActualLabelling
public import VaughtConjecture.Knight.StableLiftCore
public import VaughtConjecture.Knight.AnchorStable
public import VaughtConjecture.Knight.TopGradeStableCore
public import VaughtConjecture.Knight.RawReferenceContext
public import VaughtConjecture.Knight.CappedDonorContext
public import VaughtConjecture.Knight.ReceivingTemplate
public import VaughtConjecture.Knight.ReceivingContext

@[expose] public section

namespace VaughtConjecture.Knight.NonHollowGrowthReceiving

open TypeTower StageType KnightRealization Value ExtOrd AmalgamationPlan CappedDonor
open CellScheme.restrictFace SharpWitnessComposition

noncomputable section

universe w

private theorem block_le {α : LimitStage} {β : Ordinal.{0}} (hβ : β < α.nextBlock.1) : limitPart β ≤ α.1 := by
  rcases lt_or_ge β α.1 with h | h
  · exact (limitPart_le β).trans h.le
  · obtain ⟨k, rfl⟩ := exists_nat_of_lt_add_omega h hβ
    rw [limitPart_add_nat_of_limit (limitPart_eq_self_of_isNonSuccessor (Or.inr α.2))]

private theorem exists_template {ιA ιQ : Type*} [DecidableEq ιA] [DecidableEq ιQ]
    {A : Finset ιA} {Q : Finset ιQ} {DA : CellScheme A} {DQ : CellScheme Q}
    {semA : Semantics DA} {semQ : Semantics DQ} (req : Requests DA DQ)
    (e : DA.below (DA.cell req.C) → ExtOrd) (he : RespectsSemanticsBelow semA (DA.cell req.C) e)
    (heproper : ∀ d, e d ≠ ⊤) (w : Cell DA → ExtOrd) (hebot : ∀ d, e d = ⊥ ↔ w d.1 = ⊥)
    {τ : ExtOrd → ExtOrd} (hτ : BoundedMap req.N τ) (hchart : ∀ d, τ (e d) = min (w d.1) (w req.C))
    {α : Ordinal.{0}} (hα : limitPart α = α) {i : ℕ} (hi : i < req.N)
    (ha : w req.a.1 = ofOrd (α + i)) (hai : ofOrd (α + i) < w req.C) (hcut : ofOrd (α + req.R) < w req.C)
    (S : Finset Ordinal.{0}) (hS : ∀ μ ∈ S, limitPart μ = μ) (hle : ∀ μ ∈ S, μ ≤ α)
    (ref : Ordinal.{0} → DA.below (DA.cell req.C)) (off : Ordinal.{0} → ℕ)
    (hoff : ∀ μ ∈ S, off μ < req.N) (href : ∀ μ ∈ S, τ (e (ref μ)) = ofOrd (μ + off μ))
    {P : Cell DQ → ExtOrd} (hP : RespectsSemantics semQ P)
    (hblocks : ∀ d p, P d = ofOrd p → limitPart p ∈ S ∧ finitePart p < req.R)
    (hproper : ∀ d, P d ≠ ⊤ → P d < ofOrd (α + req.R))
    {root top : Finset ιQ × ℕ} (root_mem : root ∈ Plan.gradedPlan DQ.plan)
    (top_mem : top ∈ Plan.gradedPlan DQ.plan) (root_le : GradedLe root top) (root_ne : root ≠ top)
    (below_top : ∀ d, GradedLe (DQ.cell d) top) (top_lt_R : top.2 < req.R)
    (κ : DQ.below root → DA.below (DA.cell req.C))
    (hroot : ∀ s : DA.below (DA.cell req.C) → ExtOrd,
      RespectsSemanticsBelow semA (DA.cell req.C) s → RespectsSemanticsBelow semQ root (fun d => s (κ d)))
    (bountiful : semQ.IsBountiful) (hlit : ∀ d, P d.1 = w (κ d).1)
    (hZ : ∀ z ∈ req.Z, P z = ⊥) (hT : ∀ y ∈ req.T, P y = ⊤)
    (hF : ∀ f ∈ req.F, ∃ p, P f = ofOrd p ∧ req.ρ f = ref (limitPart p) ∧ req.off f = finitePart p) :
    ∃ V : Cell DQ → ExtOrd, RespectsSemantics semQ V ∧ (∀ d, V d.1 = e (κ d)) ∧
      req.Correct e V ∧ (req.T.Nonempty → ∀ f ∈ req.F, req.tOf e f ≤ req.dOf e) := by
  classical
  have hma : τ (e req.a) = ofOrd (α + i) := by rw [hchart, ha, min_eq_left hai.le]
  have hanb : e req.a ≠ ⊥ := fun hb => by rw [hb, hτ.bot] at hma; exact ofOrd_ne_bot _ hma.symm
  let sa := ordOf (e req.a)
  have hsa : e req.a = ofOrd sa := (ofOrd_ordOf hanb (heproper _)).symm
  have hmar : τ (ofOrd sa) = ofOrd (α + i) := hsa ▸ hma
  let src := fun μ => ordOf (e (ref μ))
  have hsrc (μ) (hμ : μ ∈ S) : e (ref μ) = ofOrd (src μ) :=
    (ofOrd_ordOf (fun hb => by have hr := href μ hμ; rw [hb, hτ.bot] at hr; exact ofOrd_ne_bot _ hr.symm) (heproper _)).symm
  have hread (μ) (hμ : μ ∈ S) : τ (ofOrd (src μ)) = ofOrd (μ + off μ) := by rw [← hsrc μ hμ, href μ hμ]
  have hfa : finitePart (α + i) < req.N := by rw [finitePart_add_nat_of_limit hα]; exact hi
  have hfs : finitePart sa < req.N := (read_finitePart hτ hmar hfa).1
  have hstrip_le (μ) (hμ : μ ∈ S) : limitPart (src μ) ≤ limitPart sa := by
    have hf : finitePart (μ + off μ) < req.N := by rw [finitePart_add_nat_of_limit (hS μ hμ)]; exact hoff μ hμ
    rcases (hle μ hμ).lt_or_eq with hm | hm
    · exact (strip_lt_of_read hτ (hread μ hμ) hmar hf hfa
        (by rw [limitPart_add_nat_of_limit (hS μ hμ), limitPart_add_nat_of_limit hα]; exact hm)).le
    · exact (strip_unique_of_read hτ (hread μ hμ) hmar hf hfa
        (by rw [limitPart_add_nat_of_limit (hS μ hμ), limitPart_add_nat_of_limit hα, hm])).le
  let B := BlockCode.ofFinset req.R top.2 top_lt_R S (fun μ => limitPart (src μ)) (limitPart sa + req.R)
    (fun μ _ => limitPart_idem (src μ))
    (fun μ hμ => add_le_add_left (hstrip_le μ hμ) _)
    (fun μ hμ ν hν hμν => strip_lt_of_read hτ (hread μ hμ) (hread ν hν)
      (by rw [finitePart_add_nat_of_limit (hS μ hμ)]; exact hoff μ hμ)
      (by rw [finitePart_add_nat_of_limit (hS ν hν)]; exact hoff ν hν)
      (by rw [limitPart_add_nat_of_limit (hS μ hμ), limitPart_add_nat_of_limit (hS ν hν)]; exact hμν))
    (by rw [finitePart_limitPart_add_nat]; exact top_lt_R.le)
  let height := ofOrd (limitPart sa + req.R)
  have hcode {p : Ordinal.{0}} (hp : limitPart p ∈ S) (hfp : finitePart p ≤ req.R) :
      B.code (ofOrd p) = ofOrd (limitPart (src (limitPart p)) + finitePart p) :=
    BlockCode.code_listed _ hp (BlockCode.ofFinset_Λ_listed _ _ _ _ _ _ _ _ _ _ hp) hfp
  have hheight : extVisibilityReplace (e req.a) req.N req.R = height := by
    rw [hsa, extVisibilityReplace_of_finitePart_lt hfs]
  have hheight_read : τ height = ofOrd (α + req.R) := by
    have := hτ.comm (ofOrd sa) req.N req.R le_rfl req.R_lt_N.le
    rwa [extVisibilityReplace_of_finitePart_lt hfs, hmar, extVisibilityReplace_of_finitePart_lt hfa,
      limitPart_add_nat_of_limit hα] at this
  have hbotP (d) : B.code (P d) = ⊥ → P d = ⊥ := fun hb => by
    rcases ExtOrd.cases (P d) with h | ht | ⟨p, hp⟩
    · exact h
    · exact (ofOrd_ne_bot _ (ht ▸ hb)).elim
    · obtain ⟨hs, ho⟩ := hblocks d p hp
      rw [hp, hcode hs ho.le] at hb; exact (ofOrd_ne_bot _ hb).elim
  have hrootcap (d : DQ.below root) : min (B.code (P d.1)) height = min (e (κ d)) height := by
    rcases ExtOrd.cases (P d.1) with hb | ht | ⟨p, hp⟩
    · rw [hb, B.code_bot, (hebot _).mpr ((hlit d).symm.trans hb)]
    · rw [ht, show B.code ⊤ = height from rfl, min_self]
      have hr := hchart (κ d); rw [← hlit, ht, min_top_left] at hr
      have hh : height ≤ e (κ d) := by_contra fun hn => by
        have hm := hτ.mono (not_le.mp hn).le; rw [hr, hheight_read] at hm; exact not_le_of_gt hcut hm
      exact (min_eq_right hh).symm
    · obtain ⟨hs, ho⟩ := hblocks d.1 p hp
      have hb : e (κ d) ≠ ⊥ := fun hz => ofOrd_ne_bot p ((hp.symm.trans (hlit d)).trans ((hebot _).mp hz))
      have heq : e (κ d) = ofOrd (ordOf (e (κ d))) := (ofOrd_ordOf hb (heproper _)).symm
      have hr : τ (ofOrd (ordOf (e (κ d)))) = ofOrd p := by
        rw [← heq, hchart, ← hlit, min_eq_left ((hproper d.1 (hp ▸ ofOrd_ne_top p)).trans hcut).le, hp]
      have hsame := strip_unique_of_read hτ hr (hread _ hs) (ho.trans req.R_lt_N)
        (by rw [finitePart_limitPart_add_nat]; exact hoff _ hs) (by rw [limitPart_add_nat_of_limit (limitPart_idem p)])
      have hf := (read_finitePart hτ hr (ho.trans req.R_lt_N)).2
      rw [hp, hcode hs ho.le, ← hsame, ← hf, limitPart_add_finitePart, ← heq]
  have hFenc (d) (hd : d ∈ req.F) : B.code (P d) = extVisibilityReplace (e (req.ρ d)) req.N (req.off d) := by
    obtain ⟨p, hp, hρ, ho⟩ := hF d hd; obtain ⟨hs, hfp⟩ := hblocks d p hp
    have hfr := (read_finitePart hτ (hread _ hs) (by rw [finitePart_limitPart_add_nat]; exact hoff _ hs)).1
    rw [hp, hcode hs hfp.le, hρ, ho, hsrc _ hs, extVisibilityReplace_of_finitePart_lt hfr]
  have hFlt (d) (hd : d ∈ req.F) : extVisibilityReplace (e (req.ρ d)) req.N (req.off d) < height := by
    obtain ⟨p, hp, _, _⟩ := hF d hd; obtain ⟨hs, hfp⟩ := hblocks d p hp
    rw [← hFenc d hd, hp, hcode hs hfp.le]
    exact ofOrd_lt_ofOrd.mpr (((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hfp)).trans_le (add_le_add_left (hstrip_le _ hs) _))
  have hvis : SelfVis top.2 (extVisibilityReplace (e req.a) req.N req.R) :=
    hheight ▸ extVisibilityReplace_of_le_finitePart (by rw [finitePart_limitPart_add_nat]; exact top_lt_R.le) _
  obtain ⟨V, hV, hVr, hVc, hfr, -, -, -⟩ := template_of_encoding_at_grade req e he hanb hP root_mem top_mem root_le root_ne
    below_top κ hroot bountiful B.boundedMap_code hbotP hvis (by simpa only [hheight] using hrootcap) hZ hFenc
    (by simpa only [hheight] using hFlt) (fun y hy => (congrArg B.code (hT y hy)).trans hheight.symm)
  exact ⟨V, hV, hVr, hVc, hfr⟩

private theorem exists_calibration {M : Type w} {α : LimitStage} {W : KnightRealization α M}
    (hM : W.IsModel) (hg : W.HasTopGradeGrowth) {k : ℕ} {s : Fin k ↪ M} {p₀ : S α.1 k}
    (hs : W.eval s = some p₀) (a₀ : Cell p₀.scheme.scheme) (hatop : p₀.label a₀ = ⊤) {i : ℕ}
    (ha₀ : W.stableValue s p₀ a₀ = ofOrd (α.1 + i)) {n : ℕ} (t : Fin n ↪ M) (p : S α.1 n)
    (hp : W.eval t = some p) (S : Finset Ordinal.{0}) (hS : ∀ μ ∈ S, limitPart μ = μ)
    (hle : ∀ μ ∈ S, μ ≤ α.1) (L : ℕ) :
    ∃ (m : ℕ) (u : Fin m ↪ M) (Q : Knight.S α.1 m), W.eval u = some Q ∧
      ∃ (f : Fin n ↪ Fin m), f.trans u = t ∧ typeMap f Q = some p ∧
        ∃ (c : Cell Q.scheme.scheme), Q.scheme.scheme.scope c = Finset.univ ∧ Q.label c = ⊤ ∧
          L < Q.scheme.scheme.grade c ∧ i < Q.scheme.scheme.grade c ∧
          ∃ (a : Q.scheme.scheme.below (Q.scheme.scheme.cell c)),
            W.stableValue u Q a.1 = ofOrd (α.1 + i) ∧
            ofOrd (α.1 + L) < W.stableValue u Q c ∧ ofOrd (α.1 + i) < W.stableValue u Q c ∧
            ∃ (ref : Ordinal.{0} → Q.scheme.scheme.below (Q.scheme.scheme.cell c)) (off : Ordinal.{0} → ℕ),
              ∀ μ ∈ S, off μ < Q.scheme.scheme.grade c ∧
                W.stableValue u Q (ref μ).1 = ofOrd (μ + off μ) ∧
                ofOrd (μ + off μ) < W.stableValue u Q c := by
  classical
  let old := S.filter (· < α.1)
  obtain ⟨C⟩ := exists_rawReferenceContext hM p hp old fun μ hμ =>
    let hm := Finset.mem_filter.mp hμ; ⟨hS μ hm.1 ▸ isNonSuccessor_limitPart μ, hm.2⟩
  obtain ⟨y, hxy, g, hgu⟩ := exists_labelledExt_le hM.consistent hM.covering ⟨k, s, p₀, hs⟩ C.ctx
  obtain ⟨z, hhigh, hyz⟩ := hg (max (max L C.m) (max C.offsetBound i)) y
  obtain ⟨f₀, hf₀u, hf₀⟩ := hxy.trans hyz
  obtain ⟨e, heu, _⟩ := hyz
  let g' := g.trans e
  have hg'u : g'.trans z.tuple = C.ctx := by rw [Function.Embedding.trans_assoc, heu, hgu]
  obtain ⟨c, hsc, hgr, hc⟩ := exists_topCell_of_topGrade_pos z.type (by change _ < z.type.topGrade at hhigh; omega)
  let m := z.arity; let u := z.tuple; let Q := z.type; have hQ : W.eval u = some Q := z.eval_eq
  have hfloor : max (max L C.m) (max C.offsetBound i) < z.type.topGrade := hhigh
  have hL : L < Q.scheme.scheme.grade c := by change L < z.type.scheme.scheme.grade c; rw [hgr]; omega
  have hi' : i < Q.scheme.scheme.grade c := by change i < z.type.scheme.scheme.grade c; rw [hgr]; omega
  have hm : C.m < Q.scheme.scheme.grade c := by change C.m < z.type.scheme.scheme.grade c; rw [hgr]; omega
  have hoff : C.offsetBound < Q.scheme.scheme.grade c := by change C.offsetBound < z.type.scheme.scheme.grade c; rw [hgr]; omega
  have hbound : ofOrd (α.1 + Q.scheme.scheme.grade c) ≤ W.stableValue u Q c := by
    have hα := le_stableValue_of_top (R := W) hQ hc
    have hvis : SelfVis (Q.scheme.scheme.grade c) (W.stableValue u Q c) := ((stableLiftRespects hM hQ).orderly c).symm
    rcases ExtOrd.cases (W.stableValue u Q c) with hb | ht | ⟨γ, hγ⟩
    · exact absurd (hb ▸ hα) (not_ofOrd_le_bot _)
    · exact ht ▸ le_top
    · rw [hγ] at hα hvis ⊢; rw [selfVis_ofOrd_iff] at hvis
      have hlim := limitPart_mono (ofOrd_le_ofOrd.mp hα)
      rw [limitPart_eq_self_of_isNonSuccessor (Or.inr α.2)] at hlim
      exact ofOrd_le_ofOrd.mpr ((add_le_add_left hlim _).trans ((add_le_add_right (Nat.cast_le.mpr hvis) _).trans_eq (limitPart_add_finitePart γ)))
  have hcut : ofOrd (α.1 + L) < W.stableValue u Q c :=
    (ofOrd_lt_ofOrd.mpr (add_lt_add_right (Nat.cast_lt.mpr hL) _)).trans_le hbound
  have hai : ofOrd (α.1 + i) < W.stableValue u Q c :=
    (ofOrd_lt_ofOrd.mpr (add_lt_add_right (Nat.cast_lt.mpr hi') _)).trans_le hbound
  have hgQ : typeMap g' Q = some C.p₀ := by
    have h := hM.consistent u Q g' hQ; rw [hg'u, C.eval_ctx, knightTower_pull] at h; exact h.symm
  have hroot : (C.proj.trans g').trans u = t := by rw [Function.Embedding.trans_assoc, hg'u, C.proj_ctx]
  have hrootQ : typeMap (C.proj.trans g') Q = some p := by
    have h := hM.consistent u Q (C.proj.trans g') hQ; rw [hroot, hp, knightTower_pull] at h; exact h.symm
  have hab : GradedLe (Q.scheme.scheme.cell (mapCell hf₀ a₀)) (Q.scheme.scheme.cell c) :=
    ⟨by change _ ⊆ Q.scheme.scheme.scope c; rw [hsc]; exact Finset.subset_univ _,
     by change Q.scheme.scheme.grade (mapCell hf₀ a₀) ≤ Q.scheme.scheme.grade c; rw [grade_mapCell, hgr]
        exact (le_csSup p₀.topGrades_bddAbove (grade_mem_topGrades hatop)).trans (topGrade_le_of_typeMap_eq_some hf₀)⟩
  have hmarker : W.stableValue u Q (mapCell hf₀ a₀) = ofOrd (α.1 + i) := by
    rw [stableValue_mapCell' hM.consistent hQ hf₀u hf₀, ha₀]
  have hbelow (d : Cell C.p₀.scheme.scheme) : GradedLe (Q.scheme.scheme.cell (mapCell hgQ d)) (Q.scheme.scheme.cell c) :=
    ⟨by change _ ⊆ Q.scheme.scheme.scope c; rw [hsc]; exact Finset.subset_univ _,
     by change Q.scheme.scheme.grade (mapCell hgQ d) ≤ Q.scheme.scheme.grade c; rw [grade_mapCell]
        exact (C.p₀.scheme.scheme.grade_le_card_scope d).trans ((Finset.card_le_univ _).trans (by simpa using hm.le))⟩
  let ref : Ordinal.{0} → Q.scheme.scheme.below (Q.scheme.scheme.cell c) := fun μ =>
    if μ = α.1 then ⟨mapCell hf₀ a₀, hab⟩ else if hμ : μ ∈ old then ⟨mapCell hgQ (C.repBase ⟨μ, hμ⟩), hbelow _⟩ else ⟨c, GradedLe.refl _⟩
  let off : Ordinal.{0} → ℕ := fun μ => if μ = α.1 then i else if hμ : μ ∈ old then C.repOff ⟨μ, hμ⟩ else 0
  refine ⟨m, u, Q, hQ, C.proj.trans g', hroot, hrootQ, c, hsc, hc, hL, hi', ⟨mapCell hf₀ a₀, hab⟩, hmarker, hcut, hai, ref, off, fun μ hμ => ?_⟩
  by_cases heq : μ = α.1
  · subst μ; simpa [ref, off] using ⟨hi', hmarker, hai⟩
  · have hmem : μ ∈ old := Finset.mem_filter.mpr ⟨hμ, lt_of_le_of_ne (hle μ hμ) heq⟩
    let b : old := ⟨μ, hmem⟩
    have hlab := C.rep_label b; have hnt : C.p₀.label (C.repBase b) ≠ ⊤ := hlab ▸ ofOrd_ne_top _
    have hst : W.stableValue u Q (mapCell hgQ (C.repBase b)) = ofOrd (μ + C.repOff b) := by
      rw [stableValue_mapCell' hM.consistent hQ hg'u hgQ, stableValue_of_ne_top hM.consistent hM.covering C.eval_ctx hnt, hlab]
    have hlt : ofOrd (μ + C.repOff b) < W.stableValue u Q c :=
      (hlab ▸ (C.p₀.label_bound (C.repBase b)).resolve_right hnt).trans_le ((ofOrd_le_ofOrd.mpr le_self_add).trans hbound)
    simpa [ref, off, heq, hmem, b] using ⟨(C.rep_off_le b).trans_lt hoff, hst, hlt⟩

/-- Stable receiving over a positive root, with no supplied calibration,
template, admission or physical-correctness hypothesis. -/
theorem receives_positive {M : Type w} {α : LimitStage} {W : KnightRealization α M}
    (hM : W.IsModel) (hh : ¬ W.IsHollow) (hg : W.HasTopGradeGrowth) {n : ℕ} (hn : 0 < n)
    (t : Fin n ↪ M) (p : S α.1 n) (hp : W.eval t = some p)
    (q : S α.nextBlock.1 (n + 1)) (hq : IsCoface (stableLiftType hM t p hp) q)
    (γ : Ordinal.{0}) (hγ : γ < α.nextBlock.1) :
    ∃ (y : M) (hy : y ∉ Set.range t) (s : S α.1 (n + 1)),
      W.eval (snoc t y hy) = some s ∧ ∃ he : q.scheme = s.scheme,
        (∀ d, q.label d ≠ ⊤ →
          W.stableValue (snoc t y hy) s (SemScheme.castCell he d) = q.label d) ∧
        (∀ d, q.label d = ⊤ →
          ofOrd γ < W.stableValue (snoc t y hy) s (SemScheme.castCell he d)) := by
  classical
  obtain ⟨k, s₀, p₀, hs₀, a₀, i, hatop, ha₀⟩ := (hasInfinityAnchor_iff_exists_finite_stable hM).mp (Classical.not_not.mp hh)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, γ < α.1 + b := by
    rcases lt_or_ge γ α.1 with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨b, rfl⟩ := exists_nat_of_lt_add_omega h hγ
      exact ⟨b + 1, add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self b)) _⟩
  let L := max b (max (n + 1) (Finset.univ.sup fun d : Cell q.scheme.scheme => finitePart (ordOf (q.label d)))) + 1
  have hbL : b < L := by dsimp [L]; omega
  have hnL : n + 1 < L := by dsimp [L]; omega
  have hfp (d : Cell q.scheme.scheme) (β : Ordinal.{0}) (hd : q.label d = ofOrd β) : finitePart β < L := by
    have h := Finset.le_sup (f := fun d : Cell q.scheme.scheme => finitePart (ordOf (q.label d))) (Finset.mem_univ d)
    rw [hd, ordOf_ofOrd] at h; dsimp [L]; omega
  have hproper (d : Cell q.scheme.scheme) (hnt : q.label d ≠ ⊤) : q.label d < ofOrd (α.1 + L) := by
    rcases ExtOrd.cases (q.label d) with h0 | ht | ⟨β, hd⟩
    · exact h0 ▸ bot_lt_ofOrd _
    · exact (hnt ht).elim
    · rw [hd]; exact ofOrd_lt_ofOrd.mpr ((limitPart_add_finitePart β).symm.trans_lt
        ((add_lt_add_right (Nat.cast_lt.mpr (hfp d β hd)) _).trans_le
          (add_le_add_left (block_le (ofOrd_lt_ofOrd.mp (hd ▸ (q.label_bound d).resolve_right hnt))) _)))
  have hbl_lim (μ) (hμ : μ ∈ blocks q) : limitPart μ = μ :=
    let ⟨r, hr, h⟩ := mem_blocks.mp hμ; h ▸ limitPart_eq_self_of_isNonSuccessor (donorRequests_ok q r hr).1
  have hbl_le (μ) (hμ : μ ∈ blocks q) : μ ≤ α.1 := by
    obtain ⟨r, hr, rfl⟩ := mem_blocks.mp hμ; obtain ⟨d, β, hd, rfl⟩ := mem_donorRequests.mp hr
    exact block_le (ofOrd_lt_ofOrd.mp (hd ▸ (q.label_bound d).resolve_right (hd ▸ ofOrd_ne_top _)))
  obtain ⟨J, u, C, hC, f, hfu, hf, c, hsc, hc, hLN, hi, a, ha, hcut, hai, ref, off, href⟩ :=
    exists_calibration hM hg hs₀ a₀ hatop ha₀ t p hp (blocks q) hbl_lim hbl_le L
  have hvP := visible_of_typeMap_eq_some hq; have hvC := visible_of_typeMap_eq_some hf
  have hP : q.scheme.restrictFace Fin.castSuccEmb hvP = p.scheme := congrArg scheme (restrictFace_eq_of_typeMap_eq_some hq)
  have hF : C.scheme.restrictFace f hvC = p.scheme := congrArg scheme (restrictFace_eq_of_typeMap_eq_some hf)
  have hbelow : GradedLe (Finset.univ.image f, n) (C.scheme.scheme.cell c) :=
    ⟨by change _ ⊆ C.scheme.scheme.scope c; rw [hsc]; exact Finset.subset_univ _, (Nat.le_succ n).trans (hnL.le.trans hLN.le)⟩
  let root : Finset (Fin (n + 1)) × ℕ := (Finset.univ.image Fin.castSuccEmb, n)
  let top : Finset (Fin (n + 1)) × ℕ := (Finset.univ, n + 1)
  let κ := Growth.literalKappa p.scheme Fin.castSuccEmb hvP hP f hvC hF c hbelow
  have hlit (d : q.scheme.scheme.below root) : q.label d.1 = W.stableValue u C (κ d).1 := by
    have hsf : typeMap f (stableLiftType hM u C hC) = some (stableLiftType hM t p hp) := by
      have h := stableLift_consistent hM u (stableLiftType hM u C hC) f (stableLift_eval_some hM hC)
      rw [hfu, stableLift_eval_some hM hp] at h; exact h.symm
    change q.label d.1 = W.stableValue u C (commonFace Fin.castSuccEmb hvP hP f hvC hF n d).1
    rw [commonFace_val]
    exact ((StageType.label_castCell (restrictFace_eq_of_typeMap_eq_some hsf).symm _).trans
      ((StageType.label_castCell (restrictFace_eq_of_typeMap_eq_some hq) _).trans
        (congrArg q.label (toCell_belowEquiv_symm_val _ _ _ _ d)))).symm
  have hpriv_bot (d : Cell C.scheme.scheme) : W.stableValue u C d = ⊥ ↔ C.label d = ⊥ := by
    rw [← truncExt_stableValue hM.consistent hM.covering hC d]; exact truncExt_eq_bot_iff.symm
  have hl := stableLiftRespects hM hC
  have hvisC : SelfVis (C.scheme.scheme.grade c) (W.stableValue u C c) := (hl.orderly c).symm
  obtain ⟨τ₀, hτbot, hτmono, hτread, hτcomm, -⟩ := exists_exact_capped_shifter
    (D := C.scheme.scheme.below (C.scheme.scheme.cell c)) (grade := fun d => C.scheme.scheme.grade d.1)
    (p := fun d => W.stableValue u C d.1) (c := ⟨c, GradedLe.refl _⟩) (fun d => d.2.2) hvisC (hl.locality c)
  have hcb : W.stableValue u C c ≠ ⊥ := fun h => top_ne_bot (hc.symm.trans ((hpriv_bot c).mp h))
  have hbottom (d : C.scheme.scheme.below (C.scheme.scheme.cell c)) : τ₀ (C.scheme.rows.E c d) = ⊥ ↔ W.stableValue u C d.1 = ⊥ := by
    rw [hτread d]; exact ⟨fun h => (min_eq_bot.mp h).resolve_right hcb, fun h => by rw [h, min_eq_left bot_le]⟩
  let e : C.scheme.scheme.below (C.scheme.scheme.cell c) → ExtOrd := fun d => if C.label d.1 = ⊥ then ⊥ else C.scheme.rows.E c d
  have he : RespectsSemanticsBelow C.scheme.rows (C.scheme.scheme.cell c) e := by
    simpa only [hpriv_bot] using cleaned_respects_of_bottom_agreement (C.scheme.consistent c) (hl.toBelow _)
      (fun d => d.2.2) ⟨hτbot, hτmono, hτcomm⟩ hbottom
  have heq (d) (hd : C.label d.1 ≠ ⊥) : e d = C.scheme.rows.E c d := ite_eq_right hd
  have hebot (d) : e d = ⊥ ↔ C.label d.1 = ⊥ := by
    by_cases hd : C.label d.1 = ⊥
    · simp only [e, hd, ite_true]
    · rw [heq d hd]; exact ⟨fun h => (hd ((hpriv_bot d.1).mp ((hbottom d).mp (by rw [h, hτbot])))).elim, fun h => (hd h).elim⟩
  let τ : ExtOrd → ExtOrd := fun x => min (τ₀ x) (W.stableValue u C c)
  have hτ : BoundedMap (C.scheme.scheme.grade c) τ :=
    ⟨by simp [τ, hτbot], fun _ _ h => min_le_min_right _ (hτmono h),
     fun x k j hk hj => by simp only [τ]; rw [hτcomm x k j hk hj, evr_min_of_selfVis hvisC hk hj]⟩
  have hchart (d) : τ (e d) = min (W.stableValue u C d.1) (W.stableValue u C c) := by
    by_cases hd : C.label d.1 = ⊥
    · simp only [τ, (hebot d).mpr hd, hτbot, (hpriv_bot d.1).mpr hd]
    · simp only [τ, heq d hd, hτread d, min_assoc, min_self]
  have heproper (d) : e d ≠ ⊤ := by
    by_cases h0 : C.label d.1 = ⊥
    · rw [(hebot d).mpr h0]; exact bot_ne_top
    · rw [heq d h0]; rcases C.scheme.rows_coded c d with h | ⟨_, _, _, h⟩ <;> [exact h ▸ bot_ne_top; exact h ▸ ofOrd_ne_top _]
  let req : Requests C.scheme.scheme q.scheme.scheme :=
    { C := c, N := C.scheme.scheme.grade c, R := L, R_lt_N := hLN, Z := {d | q.label d = ⊥},
      F := {d | q.label d ≠ ⊥ ∧ q.label d ≠ ⊤}, T := {d | q.label d = ⊤},
      ρ := fun d => ref (limitPart (ordOf (q.label d))), off := fun d => finitePart (ordOf (q.label d)), a := a }
  have hblocks (d β) (hd : q.label d = ofOrd β) : limitPart β ∈ blocks q ∧ finitePart β < L :=
    ⟨mem_blocks.mpr ⟨_, mem_donorRequests.mpr ⟨d, β, hd, rfl⟩, rfl⟩, hfp d β hd⟩
  have hfields (d) (hd : d ∈ req.F) : ∃ β, q.label d = ofOrd β ∧ req.ρ d = ref (limitPart β) ∧ req.off d = finitePart β := by
    rcases ExtOrd.cases (q.label d) with h0 | ht | ⟨β, hβ⟩
    · exact (hd.1 h0).elim
    · exact (hd.2 ht).elim
    · exact ⟨β, hβ, by simp only [req, hβ, ordOf_ofOrd], by simp only [req, hβ, ordOf_ofOrd]⟩
  have hrmem : root ∈ Plan.gradedPlan q.scheme.scheme.plan := Plan.mem_gradedPlan.mpr
    ⟨hvP, hn, by change n ≤ (Finset.univ.image Fin.castSuccEmb).card; rw [Finset.card_image_of_injective _ Fin.castSuccEmb.injective]; simp⟩
  have htmem : top ∈ Plan.gradedPlan q.scheme.scheme.plan := Plan.mem_gradedPlan.mpr ⟨q.scheme.scheme.isPlan.domain_mem, Nat.succ_pos n, by simp [top]⟩
  have htop (d) : GradedLe (q.scheme.scheme.cell d) top :=
    ⟨Finset.subset_univ _, (q.scheme.scheme.grade_le_card_scope d).trans (by simpa using Finset.card_le_univ (q.scheme.scheme.scope d))⟩
  have hroot : ∀ s, RespectsSemanticsBelow C.scheme.rows (C.scheme.scheme.cell c) s → RespectsSemanticsBelow q.scheme.rows root (fun d => s (κ d)) :=
    fun _ hs => Growth.literalKappa_lawful _ _ _ _ _ _ _ _ _ hs
  obtain ⟨V, hV, hVr, hVc, hframe⟩ := exists_template req e he heproper (W.stableValue u C)
    (fun d => (hebot d).trans (hpriv_bot d.1).symm) hτ hchart (limitPart_eq_self_of_isNonSuccessor (Or.inr α.2))
    hi ha hai hcut (blocks q) hbl_lim hbl_le ref off (fun μ hμ => (href μ hμ).1)
    (fun μ hμ => by rw [hchart, (href μ hμ).2.1, min_eq_left (href μ hμ).2.2.le]) q.respects hblocks hproper
    hrmem htmem ⟨Finset.subset_univ _, Nat.le_succ _⟩ (fun h => Nat.succ_ne_self n (congrArg Prod.snd h).symm)
    htop hnL κ hroot q.scheme.bountiful hlit (fun _ h => h) (fun _ h => h) hfields
  let X : RelativeData C.scheme.scheme C.scheme.rows q.scheme.scheme q.scheme.rows :=
    { req := req, grade_C := rfl, ZA := {d | C.label d.1 = ⊥}, C_notin := by change C.label c ≠ ⊥; rw [hc]; exact top_ne_bot,
      a_notin := fun h0 => ofOrd_ne_bot _ (ha.symm.trans ((hpriv_bot a.1).mpr h0)),
      ρ_notin := fun d hd h0 => by
        obtain ⟨β, hβ, hρ, -⟩ := hfields d hd
        exact ofOrd_ne_bot _ ((href _ (hblocks d β hβ).1).2.1.symm.trans (hρ ▸ (hpriv_bot (req.ρ d).1).mpr h0)),
      off_lt := fun d hd => by obtain ⟨β, hβ, -, ho⟩ := hfields d hd; rw [ho]; exact (hfp d β hβ).le.trans hLN.le,
      e := e, e_bot := hebot, e_eq := heq, root := root, top := top, root_mem := hrmem, top_mem := htmem,
      root_le := ⟨Finset.subset_univ _, Nat.le_succ _⟩, root_ne := fun h => Nat.succ_ne_self n (congrArg Prod.snd h).symm,
      below_top := htop, top_le_N := hnL.le.trans hLN.le, κ := κ, hroot := hroot, bountiful := q.scheme.bountiful,
      cover := fun d => if h0 : q.label d = ⊥ then .inl h0 else if ht : q.label d = ⊤ then .inr (.inr (.inl ht)) else .inr (.inl ⟨h0, ht⟩),
      V := V, V_respects := hV, V_root := hVr, V_correct := hVc, frame := hframe }
  obtain ⟨y, _, hyRoot, s, hev, he', hcorr⟩ := GrowthCarrierEvaluation.exists_correct_donor C q.scheme p.scheme f
    hvC hvP hF hP X ⟨rfl, fun _ => rfl⟩ (hnL.trans hLN) (stableActualLabelling hM.consistent hM.covering) hM hC
    (fun d => hpriv_bot d.1)
  have hy : y ∉ Set.range t := by rwa [hfu] at hyRoot
  have htup : snoc (f.trans u) y hyRoot = snoc t y hy := by cases hfu; rfl
  rw [htup] at hev hcorr
  change req.Correct (req.sec (W.stableValue u C)) (fun d => W.stableValue (snoc t y hy) s (SemScheme.castCell he'.symm d)) at hcorr
  refine ⟨y, hy, s, hev, he'.symm, fun d hnt => ?_, fun d hd => ?_⟩
  · by_cases h0 : q.label d = ⊥
    · have h1 := hcorr.1 d h0; change min _ (W.stableValue u C c) = ⊥ at h1
      exact ((min_eq_bot.mp h1).resolve_right (ne_of_gt ((bot_lt_ofOrd _).trans hcut))).trans h0.symm
    · rcases ExtOrd.cases (q.label d) with h1 | ht | ⟨β, hβ⟩
      · exact (h0 h1).elim
      · exact (hnt ht).elim
      · have h1 := hcorr.2.1 d ⟨h0, hnt⟩
        obtain ⟨ho, hr, -⟩ := href _ (hblocks d β hβ).1
        have ht_eq : req.tOf (req.sec (W.stableValue u C)) d = min (q.label d) (W.stableValue u C c) := by
          change min (extVisibilityReplace (W.stableValue u C (ref (limitPart (ordOf (q.label d)))).1) (C.scheme.scheme.grade c) (finitePart (ordOf (q.label d)))) (W.stableValue u C c) = _
          rw [hβ, ordOf_ofOrd, hr, extVisibilityReplace_of_finitePart_lt (by rw [finitePart_limitPart_add_nat]; exact ho),
            limitPart_limitPart_add_nat, limitPart_add_finitePart]
        have hlt := (hproper d hnt).trans hcut
        rw [ht_eq, min_eq_left hlt.le] at h1; exact eq_of_min_eq_of_lt' h1 hlt
  · have h1 := hcorr.2.2 d hd
    have hd_eq : req.dOf (req.sec (W.stableValue u C)) = ofOrd (α.1 + L) := by
      change min (extVisibilityReplace (W.stableValue u C a.1) (C.scheme.scheme.grade c) L) (W.stableValue u C c) = _
      rw [ha, extVisibilityReplace_of_finitePart_lt (by rw [finitePart_add_nat_of_limit (limitPart_eq_self_of_isNonSuccessor (Or.inr α.2))]; exact hi),
        limitPart_add_nat_of_limit (limitPart_eq_self_of_isNonSuccessor (Or.inr α.2)), min_eq_left hcut.le]
    rw [hd_eq] at h1
    exact (ofOrd_lt_ofOrd.mpr (hb.trans (add_lt_add_right (Nat.cast_lt.mpr hbL) _))).trans_le (h1.trans (min_le_left _ _))

end
end VaughtConjecture.Knight.NonHollowGrowthReceiving
