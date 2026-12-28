/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ReceivingTemplate
public import VaughtConjecture.Knight.GrowthFilteredRoot
public import VaughtConjecture.Knight.BlockCode
public import VaughtConjecture.Knight.AmbientGradeCharts
public import VaughtConjecture.Knight.FreeSource

/-! # Relative data from a labelled context with a finite cap

A lawful labelling of a context containing a representative of every block of a donor, below a
full cell labelled above the donor's proper labels, supplies relative data for the donor. Every
correct answer reads the proper labels exactly and the top labels above the cut.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.GrowthRelativeInput
open Transform Value ExtOrd AmalgamationPlan SharpWitnessComposition CappedDonor
  SemSchemeBoundaryInput
noncomputable section

theorem exists_cleaned_chart {ι} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
    {sem} (hs : sem.IsConsistent) {w} (hw : RespectsSemantics sem w)
    (c) (hc : w c ≠ ⊥) :
    ∃ e : D.below _ → ExtOrd, RespectsSemanticsBelow sem _ e ∧
      (∀ d, e d = ⊥ ↔ w d.1 = ⊥) ∧ (∀ d, w d.1 ≠ ⊥ → e d = sem.E c d) ∧
      ∃ θ : ExtOrd → ExtOrd, BoundedMap (D.grade c) θ ∧ ∀ d, θ (e d) = min (w d.1) (w c) := by
  have hvis := (hw.orderly c).symm
  obtain ⟨τ, hbot, hmono, hread, hcomm, -⟩ := exists_exact_capped_shifter
    (D := D.below _) (grade := fun d => D.grade d.1)
    (c := ⟨c, GradedLe.refl _⟩) (fun d => d.2.2) hvis (hw.locality c)
  have hbottom (d ) : τ (sem.E c d) = ⊥ ↔ w d.1 = ⊥ := by
    grind
  let e := fun d => if w d.1 = ⊥ then ⊥ else sem.E c d
  have heq (d hd ) : e d = sem.E c d := ite_eq_right hd
  refine ⟨e, cleaned_respects_of_bottom_agreement (hs c)
    (hw.toBelow _) (fun d => d.2.2) ⟨hbot, hmono, hcomm⟩ hbottom, by grind, heq,
    fun x => min _ (w c), ⟨by grind, fun x y h => min_le_min_right _
      (hmono h), by grind [evr_min_of_selfVis]⟩,
    by grind⟩
  all_goals grind

/-- Rows compare rounded markers with cells whose labels exceed them below the owner's cap. -/
theorem marker_le {ι} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
    {sem w} (hw : RespectsSemantics sem w) {c a d L} (hL : L ≤ D.grade c)
    (h : min (extVisibilityReplace (w a.1) (D.grade c) L) (w c) < min (w d.1) (w c)) :
    extVisibilityReplace (sem.E c a) (D.grade c) L ≤ sem.E c d := by
  obtain ⟨τ, hτ, -, hr⟩ := exists_bounded_exact_capped_witness (c := ⟨c, GradedLe.refl _⟩)
    (p := fun d : D.below _ => w d.1) (fun d => d.2.2) (hw.orderly c).symm (hw.locality c)
  refine not_lt.mp fun hn => (hτ.mono hn.le).not_gt ?_
  refine (((boundedMap_of_witness hτ).comm _ _ L le_rfl hL).trans ?_).trans_lt
    (h.trans_eq (by grind))
  rw [hr]
  exact evr_min_of_selfVis (hw.orderly c).symm le_rfl hL _

variable {n J : ℕ} (C : SemScheme J) (P : SemScheme (n + 1)) (F : SemScheme n) (f : Fin n ↪ Fin J)
  (hvC : Finset.univ.image f ∈ C.scheme.plan)
  (hvP : Finset.univ.image Fin.castSuccEmb ∈ P.scheme.plan) (hC : C.restrictFace f hvC = F)
  (hP : P.restrictFace Fin.castSuccEmb hvP = F)

/-- The requests of a donor labelling against representatives below a cap and a marker. -/
def requests (v : Cell P.scheme → ExtOrd) (c) {L} (hL : L < C.scheme.grade c)
    (a : C.scheme.below (C.scheme.cell c))
    (ref : Ordinal.{0} → C.scheme.below (C.scheme.cell c)) : Requests C.scheme P.scheme where
  C := c
  N := C.scheme.grade c
  R := L
  R_lt_N := hL
  Z := {d | v d = ⊥}
  F := {d | v d ≠ ⊥ ∧ v d ≠ ⊤}
  T := {d | v d = ⊤}
  ρ d := ref (limitPart (ordOf (v d)))
  off d := finitePart (ordOf (v d))
  a

theorem exists_input (hn : 0 < n) {w : Cell C.scheme → ExtOrd} (hw : RespectsSemantics C.rows w)
    {v : Cell P.scheme → ExtOrd} (hv : RespectsSemantics P.rows v)
    (hroot : ∀ d, v (faceMap P F Fin.castSuccEmb hvP hP d) = w (faceMap C F f hvC hC d))
    (c : Cell C.scheme) (hsc : C.scheme.scope c = Finset.univ) (hcb : w c ≠ ⊥) {L : ℕ} (hnL : n + 1 < L)
    (hLN : L < C.scheme.grade c) (a : C.scheme.below (C.scheme.cell c)) (ha : w a.1 ≠ ⊥)
    (htop : ∀ d, v (faceMap P F Fin.castSuccEmb hvP hP d) = ⊤ → ∀ h,
      extVisibilityReplace (C.rows.E c a) (C.scheme.grade c) L ≤
        C.rows.E c ⟨faceMap C F f hvC hC d, h⟩)
    (hreq : ∀ d β, v d = ofOrd β → finitePart β < L ∧ ofOrd (limitPart β + L) ≤
      min (extVisibilityReplace (w a.1) (C.scheme.grade c) L) (w c) ∧
      ∃ e : C.scheme.below (C.scheme.cell c), ∃ j < C.scheme.grade c,
        w e.1 = ofOrd (limitPart β + j) ∧ ofOrd (limitPart β + j) ≤ w c) :
    ∃ X : RelativeData C.scheme C.rows P.scheme P.rows, n + 1 < X.req.N ∧
      Nonempty (Growth.RootAttachment F Fin.castSuccEmb hvP hP f hvC hC X) ∧ InClass X.ZA w ∧
      ∀ u, X.req.Correct (X.req.sec w) u → (∀ d, v d ≠ ⊤ → u d = v d) ∧
        ∀ d, v d = ⊤ → min (extVisibilityReplace (w a.1) (C.scheme.grade c) L) (w c) ≤ u d := by
  classical
  let S : Finset Ordinal.{0} := (Finset.univ.filter fun d => v d ≠ ⊥ ∧ v d ≠ ⊤).image
    fun d => limitPart (ordOf (v d))
  have hblocks (d β) (hd : v d = ofOrd β) : limitPart β ∈ S ∧ finitePart β < L :=
    ⟨Finset.mem_image.mpr ⟨d, by simp [hd], by grind [ordOf_ofOrd]⟩, by grind⟩
  have hS' (μ) (hμ : μ ∈ S) : ∃ d β, v d = ofOrd β ∧ limitPart β = μ := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hμ
    have hd := (Finset.mem_filter.mp hd).2
    rcases ExtOrd.cases (v d) with h | h | ⟨β, h⟩
    all_goals grind [ordOf_ofOrd]
  have hS (μ) (hμ : μ ∈ S) : limitPart μ = μ := by
    grind [limitPart_idem]
  have hrefs (μ) : ∃ (e : C.scheme.below (C.scheme.cell c)) (j : ℕ), μ ∈ S → j < C.scheme.grade c ∧
      w e.1 = ofOrd (μ + j) ∧ ofOrd (μ + j) ≤ w c ∧
      ofOrd (μ + L) ≤ min (extVisibilityReplace (w a.1) (C.scheme.grade c) L) (w c) := by
    by_cases hμ : μ ∈ S
    · obtain ⟨d, β, hd, rfl⟩ := hS' μ hμ
      obtain ⟨-, h, e, j, hj, he, h'⟩ := hreq d β hd
      exact ⟨e, j, by grind⟩
    grind
  choose ref off href using hrefs
  let root : Finset (Fin (n + 1)) × ℕ := (Finset.univ.image Fin.castSuccEmb, n)
  let top : Finset (Fin (n + 1)) × ℕ := (Finset.univ, n + 1)
  have hbelow : GradedLe (Finset.univ.image f, n) (C.scheme.cell c) :=
    ⟨(Finset.subset_univ _).trans hsc.ge, (Nat.le_succ n).trans (hnL.le.trans hLN.le)⟩
  let κ := Growth.literalKappa F Fin.castSuccEmb hvP hP f hvC hC c hbelow
  have hκ (d : P.scheme.below root) : ∃ i, faceMap P F Fin.castSuccEmb hvP hP i = d.1 ∧
      ∃ h, κ d = ⟨faceMap C F f hvC hC i, h⟩ := by
    obtain ⟨i, hi⟩ := faceMap_exhaustive P F Fin.castSuccEmb hvP hP d.1 d.2.1
    have he := commonFace_faceMap C F f hvC hC P Fin.castSuccEmb hvP hP i d hi.symm
    exact ⟨i, hi, he ▸ (κ d).2, Subtype.ext he⟩
  have hbt (d) : GradedLe (P.scheme.cell d) top :=
    ⟨Finset.subset_univ _, (P.scheme.grade_le_card_scope d).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
  have hlt {d β} (hd : v d = ofOrd β) : v d < ofOrd (limitPart β + L) := by
    rw [hd, ofOrd_lt_ofOrd]
    conv_lhs => rw [← limitPart_add_finitePart β]
    exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (hblocks d β hd).2)
  obtain ⟨e, he, hebot, heeq, τ, hτ, hchart⟩ := exists_cleaned_chart C.consistent hw c hcb
  have hord (d) (hd : w d.1 ≠ ⊥) : ∃ s, C.rows.E c d = ofOrd s ∧ e d = ofOrd s := by
    rcases C.rows_coded c d with h | ⟨i, j, _, h⟩
    · exact by grind [absurd]
    · exact ⟨_, h, (heeq d hd).trans h⟩
  obtain ⟨sa, hEa, hea⟩ := hord a ha
  obtain ⟨t, ht, hLt⟩ : ∃ t, extVisibilityReplace (ofOrd sa) (C.scheme.grade c) L = ofOrd t ∧
      L ≤ finitePart t := by
    by_cases h : finitePart sa < C.scheme.grade c
    · exact ⟨_, extVisibilityReplace_of_finitePart_lt h L, (finitePart_limitPart_add_nat sa L).ge⟩
    · exact ⟨_, extVisibilityReplace_of_le_finitePart (not_lt.mp h) L, by omega⟩
  have hτt : τ (ofOrd t) = min (extVisibilityReplace (w a.1) (C.scheme.grade c) L) (w c) := by
    rw [← ht, hτ.comm _ _ L le_rfl hLN.le, ← hea, hchart,
      evr_min_of_selfVis (hw.orderly c).symm le_rfl hLN.le]
  let src (μ : Ordinal.{0}) : Ordinal.{0} := ordOf (e (ref μ))
  have hsrc (μ) (hμ : μ ∈ S) : e (ref μ) = ofOrd (src μ) ∧ τ (ofOrd (src μ)) = ofOrd (μ + off μ) := by
    obtain ⟨-, h, hc, -⟩ := href μ hμ
    obtain ⟨s, -, hs⟩ := hord (ref μ) (h ▸ ofOrd_ne_bot _)
    have he : e (ref μ) = ofOrd (src μ) := by simp only [src, hs, ordOf_ofOrd]
    exact ⟨he, by rw [← he, hchart, h, min_eq_left hc]⟩
  have hoff (μ) (hμ : μ ∈ S) : finitePart (μ + off μ) < C.scheme.grade c := by
    rw [finitePart_add_nat_of_limit (hS μ hμ)]; exact (href μ hμ).1
  have hstrip (μ) (hμ : μ ∈ S) {i : ℕ} (hi : i ≤ C.scheme.grade c) :
      τ (ofOrd (limitPart (src μ) + i)) = ofOrd (μ + i) := by
    have h := hτ.comm (ofOrd (src μ)) _ i le_rfl hi
    rwa [(hsrc μ hμ).2, extVisibilityReplace_of_finitePart_lt (hoff μ hμ),
      extVisibilityReplace_of_finitePart_lt (read_finitePart hτ (hsrc μ hμ).2 (hoff μ hμ)).1,
      limitPart_add_nat_of_limit (hS μ hμ)] at h
  have hle (μ) (hμ : μ ∈ S) : limitPart (src μ) + L ≤ t := by
    refine not_lt.mp fun h => ?_
    have hl : t < limitPart (src μ) := not_le.mp fun h' => by
      have he : limitPart (src μ) = limitPart t := (limitPart_idem _ ▸ limitPart_mono h').eq_of_not_lt
        fun hl => h.not_ge ((add_nat_lt_of_lt_limit (limitPart_idem _) (limitPart_idem t) hl L).le.trans
          (limitPart_le t))
      rw [he] at h
      conv_lhs at h => rw [← limitPart_add_finitePart t]
      exact hLt.not_gt (Nat.cast_lt.mp ((add_lt_add_iff_left _).mp h))
    refine (hτ.mono (ofOrd_le_ofOrd.mpr hl.le)).not_gt ?_
    have h0 := hstrip μ hμ (Nat.zero_le _)
    rw [Nat.cast_zero, add_zero, add_zero] at h0
    rw [h0, hτt]
    exact (ofOrd_lt_ofOrd.mpr (lt_add_of_pos_right μ (by exact_mod_cast (show 0 < L by omega)))).trans_le
      (href μ hμ).2.2.2
  let B := BlockCode.ofFinset L (n + 1) hnL S (fun μ => limitPart (src μ)) t
    (fun μ _ => limitPart_idem _) hle (fun μ hμ ν hν h => strip_lt_of_read hτ (hsrc μ hμ).2
      (hsrc ν hν).2 (hoff μ hμ) (hoff ν hν) (by rwa [limitPart_add_nat_of_limit (hS μ hμ),
        limitPart_add_nat_of_limit (hS ν hν)])) (hnL.le.trans hLt)
  have hcode {d β} (hd : v d = ofOrd β) :
      B.code (v d) = ofOrd (limitPart (src (limitPart β)) + finitePart β) := by
    rw [hd]
    exact BlockCode.code_listed _ (hblocks d β hd).1
      (BlockCode.ofFinset_Λ_listed _ _ _ S _ _ _ _ _ _ (hblocks d β hd).1) (hblocks d β hd).2.le
  have hlow {d} (hd : v d ≠ ⊤) : B.code (v d) < ofOrd t := by
    rcases ExtOrd.cases (v d) with h | h | ⟨β, h⟩
    · rw [h]; simp
    · exact absurd h hd
    · rw [hcode h]
      exact ofOrd_lt_ofOrd.mpr (((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr
        (hblocks d β h).2)).trans_le (hle _ (hblocks d β h).1))
  have hbot (d) : B.code (v d) = ⊥ ↔ v d = ⊥ := by
    refine ⟨fun h => ?_, fun h => h ▸ B.code_bot⟩
    rcases ExtOrd.cases (v d) with h' | h' | ⟨β, h'⟩
    · exact h'
    · rw [h'] at h; exact absurd h (ofOrd_ne_bot t)
    · rw [hcode h'] at h; exact absurd h (ofOrd_ne_bot _)
  have hcap (d : P.scheme.below root) : min (B.code (v d.1)) (ofOrd t) = min (e (κ d)) (ofOrd t) := by
    obtain ⟨i, hi, hm, hκi⟩ := hκ d
    have hvw : v d.1 = w (κ d).1 := by rw [← hi, hroot, hκi]
    rcases ExtOrd.cases (v d.1) with h | h | ⟨β, h⟩
    · rw [(hbot _).mpr h, (hebot _).mpr (hvw.symm.trans h)]
    · have h' : ofOrd t ≤ e (κ d) := by
        rw [heeq _ (hvw ▸ h ▸ top_ne_bot), ← ht, ← hEa, hκi]
        exact htop i (hi ▸ h) hm
      rw [h, min_eq_right h']
      exact min_self (ofOrd t)
    · obtain ⟨s, -, hs⟩ := hord (κ d) (hvw ▸ h ▸ ofOrd_ne_bot _)
      obtain ⟨hμ, hfp⟩ := hblocks _ β h
      have hr : τ (ofOrd s) = ofOrd β := by
        rw [← hs, hchart, ← hvw, h, min_eq_left]
        exact h ▸ (hlt h).le.trans ((href _ hμ).2.2.2.trans (min_le_right _ _))
      have hl := strip_unique_of_read hτ hr (hsrc _ hμ).2 (hfp.trans hLN) (hoff _ hμ)
        (by rw [limitPart_limitPart_add_nat])
      rw [hs, hcode h, ← hl, ← (read_finitePart hτ hr (hfp.trans hLN)).2, limitPart_add_finitePart]
  have hF {d} (hd : v d ≠ ⊥ ∧ v d ≠ ⊤) : ∃ β, v d = ofOrd β ∧ limitPart β ∈ S ∧
      extVisibilityReplace (e ((requests C P v c hLN a ref).ρ d)) (C.scheme.grade c)
        ((requests C P v c hLN a ref).off d) = B.code (v d) := by
    rcases ExtOrd.cases (v d) with h | h | ⟨β, h⟩
    · exact absurd h hd.1
    · exact absurd h hd.2
    have hμ := (hblocks d β h).1
    refine ⟨β, h, hμ, ?_⟩
    simp only [requests, h, ordOf_ofOrd]
    rw [(hsrc _ hμ).1, extVisibilityReplace_of_finitePart_lt
      (read_finitePart hτ (hsrc _ hμ).2 (hoff _ hμ)).1, ← h, hcode h]
  have hrmem : root ∈ Plan.gradedPlan P.scheme.plan := Plan.mem_gradedPlan.mpr ⟨hvP, hn, by
    change n ≤ (Finset.univ.image Fin.castSuccEmb).card
    rw [Finset.card_image_of_injective _ Fin.castSuccEmb.injective]
    simp⟩
  have htmem : top ∈ Plan.gradedPlan P.scheme.plan :=
    Plan.mem_gradedPlan.mpr ⟨P.scheme.isPlan.domain_mem, n.succ_pos, by simp [top]⟩
  have hrt : GradedLe root top := ⟨Finset.subset_univ _, n.le_succ⟩
  have hrne : root ≠ top := fun h => Nat.succ_ne_self n (congrArg Prod.snd h).symm
  have hroot' (s) (hs : RespectsSemanticsBelow C.rows (C.scheme.cell c) s) :
      RespectsSemanticsBelow P.rows root fun d => s (κ d) :=
    Growth.literalKappa_lawful _ _ _ _ _ _ _ _ _ hs
  obtain ⟨q, hq, hqc, hqf⟩ := P.bountiful root top hrmem htmem hrt hrne (fun d => e (κ d))
    (fun d => B.code (v d.1)) (ofOrd t) (hroot' e he) (map_respects_of_same_bottom_pattern
      (hv.toBelow top) (hv.toBelow top) (fun d => d.2.2) B.boundedMap_code fun d => hbot d.1)
    (selfVis_ofOrd_iff.mpr (hnL.le.trans hLt)) hcap
  have hV {d} (hd : v d ≠ ⊤) : q ⟨d, hbt d⟩ = B.code (v d) :=
    AmbientGradeCharts.eq_of_cap_below (hqc _) (hlow hd)
  have hV' {d} (hd : v d = ⊤) : ofOrd t ≤ q ⟨d, hbt d⟩ := min_eq_right_iff.mp
    ((hqc _).trans ((congrArg (fun x => min (B.code x) _) hd).trans (min_self (ofOrd t))))
  have hat : extVisibilityReplace (e a) (C.scheme.grade c) L = ofOrd t := hea ▸ ht
  refine ⟨{
    req := requests C P v c hLN a ref
    grade_C := rfl
    ZA := {d | w d.1 = ⊥}
    C_notin := hcb
    a_notin := ha
    ρ_notin := fun d hd hb => by
      obtain ⟨β, hβ, hμ, -⟩ := hF hd
      simp only [requests, hβ, ordOf_ofOrd] at hb
      exact ofOrd_ne_bot _ ((href _ hμ).2.1.symm.trans hb)
    off_lt := fun d hd => by
      obtain ⟨β, hβ, -⟩ := hF hd
      simp only [requests, hβ, ordOf_ofOrd]
      exact (hblocks d β hβ).2.le.trans hLN.le
    e := e
    e_bot := hebot
    e_eq := heeq
    root := root
    top := top
    root_mem := hrmem
    top_mem := htmem
    root_le := hrt
    root_ne := hrne
    below_top := hbt
    top_le_N := hnL.le.trans hLN.le
    κ := κ
    hroot := hroot'
    bountiful := P.bountiful
    cover := fun d => by
      by_cases hb : v d = ⊥
      · exact .inl hb
      by_cases ht : v d = ⊤
      exacts [.inr (.inr (.inl ht)), .inr (.inl ⟨hb, ht⟩)]
    V := fun d => q ⟨d, hbt d⟩
    V_respects := RespectsSemantics.of_below_top hbt hq
    V_root := hqf
    V_correct := ⟨fun d (hd : v d = ⊥) => min_eq_bot.mpr (.inl ((hV (hd ▸ bot_ne_top)).trans
        ((hbot d).mpr hd))), fun d hd => by
        obtain ⟨β, -, -, h⟩ := hF hd
        exact congrArg (min · _) ((hV hd.2).trans h.symm),
      fun d hd => min_le_min_right _ (hat.trans_le (hV' hd))⟩
    frame := fun _ d hd => by
      obtain ⟨β, -, -, h⟩ := hF hd
      exact min_le_min_right _ ((h.trans_lt (hlow hd.2)).le.trans hat.ge) }, hnL.trans hLN,
    ⟨⟨rfl, fun _ => rfl⟩⟩, fun _ => .rfl, fun u hu => ⟨fun d hd => ?_, fun d hd =>
      (hu.2.2 d hd).trans (min_le_left _ _)⟩⟩
  by_cases hb : v d = ⊥
  · exact ((min_eq_bot.mp (hu.1 d hb)).resolve_right hcb).trans hb.symm
  obtain ⟨β, hβ, hμ, -⟩ := hF ⟨hb, hd⟩
  have h := hu.2.1 d ⟨hb, hd⟩
  have ho := hoff _ hμ
  simp only [Requests.tOf, Requests.sec, requests, Requests.capCell, hβ, ordOf_ofOrd,
    (href _ hμ).2.1] at h
  rw [extVisibilityReplace_of_finitePart_lt ho, limitPart_limitPart_add_nat,
    limitPart_add_finitePart] at h
  exact (AmbientGradeCharts.eq_of_cap_below h (hβ ▸ (hlt hβ).trans_le ((href _ hμ).2.2.2.trans
    (by simp)))).trans hβ.symm

end
end VaughtConjecture.Knight.GrowthRelativeInput
