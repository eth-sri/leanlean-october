module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepLabelJ

/-!
# The sweep (WP-D), part 5b: the right correspondence without `TopStrict` (F2)

With ties at the top of `C₂` the top chord at the split vertex may end on `C₂`, so the
correspondence of `SweepLabelJ.corr_right` loses its separating chord.  This file gives the
correspondence without it (`corr_right0 : Corr0 …`) and the gap facts of case G
(`corrGap_right : CorrGap …`), so that lemma (K3) (`SweepLabelGap.Corr0.label_gen3`) applies.

* `ccw_up_left`, `ccw_up_right`, `ccw_lower_left`, `ccw_lower_right`: horizontal directions in
  corners at a top vertex, next to a vertical slit.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot)
open Chazelle.Visibility (rayPt)
open WalkEmbed

namespace Sweep

/-! ## Horizontal directions next to a slit -/

set_option hygiene false

variable {a x σ₀ ta : ℝ} {A B u w : Point} {S₂ : Set (Set Point)} {L V₀ V' G V : Set Point}

local macro "unfold_sideCcw" : tactic => `(tactic| (
    unfold sideCcw sideCross sideDot at h
    simp only at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩))

local macro "set_C_3" : tactic => `(tactic| (
    set C := J.whole with hC
    set C₂ := J.right with hC₂
    set W := C.model.W with hW
    set W₂ := C₂.model.W with hW₂
    have hn : W.n = 2 * C.m + 7 := cm_n C
    have hn₂ : W₂.n = 2 * C₂.m + 7 := cm_n C₂))

local macro "refine_hM" : tactic => `(tactic| (
    refine ⟨hM, hM₂, hFs, hFf, hS₂, hS₂f, hg, hg', by grind,
      by grind, fun _ => rfl, by omega, hA, ?_,
      by grind, htrans, hnest⟩))

local macro "set_s_4" : tactic => `(tactic| (
    set s' := 2 * C₂.m - τ' with hs'_def
    have hT : ∀ e, e ≤ ℓ → C.tourV J.m₁ e = C₂.tourV 0 e := fun e he => tourV_right J he))

section
variable (ha : 0 < a)
include ha

/-- A horizontal direction in the corner from the upward slit to a direction `A` not above the
horizontal points west. -/
theorem ccw_up_left (hA : A.2 ≤ 0)
    (h : sideCcw ((0, a)) ((x, 0)) A) : x < 0 := by
  unfold_sideCcw
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- A horizontal direction in the corner from a direction `B` not above the horizontal to the
upward slit points east. -/
theorem ccw_up_right (hB : B.2 ≤ 0)
    (h : sideCcw B ((x, 0)) ((0, a))) : 0 < x := by
  unfold_sideCcw
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

end

/-- **A horizontal direction in a corner below the horizontal** forces the corner to turn
clockwise or to be a straight angle turned upwards: for `B`, `A` not above the horizontal,
`sideCcw B (σ₀, 0) A` gives `sideCross B A < 0` or `sideCross B A = 0 ∧ 0 < sideDot B A`. -/
theorem ccw_horiz_lower (hA : A.2 ≤ 0) (hB : B.2 ≤ 0)
    (h0 : sideCcw B ((σ₀, 0)) A) :
    sideCross B A < 0 ∨ (sideCross B A = 0 ∧ 0 < sideDot B A) := by
  obtain_b1
  simp only [sideCcw, sideCross, sideDot] at h0 ⊢
  rcases h0 with ⟨h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, -⟩
  · exfalso
    nlinarith [mul_nonneg (neg_nonneg.2 hB) (neg_nonneg.2 hA), sq_nonneg σ₀]
  · grind
  · exfalso
    have key : a2 * (b1 * a1 + b2 * a2) = b2 * (a1 ^ 2 + a2 ^ 2) := by
      grind
    have hl : 0 ≤ a2 * (b1 * a1 + b2 * a2) := mul_nonneg_of_nonpos_of_nonpos hA h2.le
    have hsq : 0 < a1 ^ 2 + a2 ^ 2 := by
      by_contra hc
      have ha2 : a2 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
      rw [show a1 = 0 by nlinarith [sq_nonneg a1, sq_nonneg a2], ha2] at h2
      linarith
    rw [show b2 = 0 by
        have : 0 ≤ b2 := by
          by_contra hc; nlinarith
        linarith] at h3
    linarith
  grind

section
variable (ha : 0 < a) (hA : A.2 ≤ 0) (hB : B.2 ≤ 0) (h0 : sideCcw B ((σ₀, 0)) A)
include ha hA hB h0

/-- **The corner of a top vertex contains the corner before the slit**: if the corner from `B`
to `A` (both not above the horizontal) contains a horizontal direction, it contains every
horizontal direction of the corner from the upward slit to `A`. -/
theorem ccw_lower_left
    (h : sideCcw ((0, a)) ((x, 0)) A) :
    sideCcw B ((x, 0)) A := by
  have hx := ccw_up_left ha hA h
  have hAw : A.2 < 0 ∨ 0 < A.1 := by
    unfold_sideCcw
    · left; nlinarith
    · right; nlinarith
    · left; nlinarith
    · left; nlinarith
    grind
  have hc := ccw_horiz_lower hA hB h0
  obtain_b1
  simp only [sideCcw, sideCross, sideDot] at hc ⊢
  rcases hc with hc | ⟨hc, hd⟩
  · refine Or.inr (Or.inl ⟨hc, Or.inr ?_⟩)
    rcases lt_or_eq_of_le hA with ha2 | ha2
    · nlinarith
    · exfalso
      subst ha2
      rcases hAw with h' | h'
      · linarith
      · nlinarith
  · refine Or.inr (Or.inr (Or.inr ⟨hc, hd, ?_⟩))
    by_cases hb2 : b2 = 0
    · right
      subst hb2
      have hb1 : b1 ≠ 0 := by rintro rfl; grind
      have ha2 : a2 = 0 := by
        grind
      subst ha2
      rcases hAw with h' | h'
      · linarith
      · nlinarith
    grind

/-- **The corner of a top vertex contains the corner after the slit**: if the corner from `B`
to `A` (both not above the horizontal) contains a horizontal direction, it contains every
horizontal direction of the corner from `B` to the upward slit. -/
theorem ccw_lower_right
    (h : sideCcw B ((x, 0)) ((0, a))) :
    sideCcw B ((x, 0)) A := by
  have hx := ccw_up_right ha hB h
  have hBw : B.2 < 0 ∨ B.1 < 0 := by
    unfold_sideCcw
    · left; nlinarith
    · right; nlinarith
    · right; nlinarith
    · left; nlinarith
    · left; nlinarith
  have hc := ccw_horiz_lower hA hB h0
  obtain_b1
  simp only [sideCcw, sideCross, sideDot] at hc ⊢
  rcases hc with hc | ⟨hc, hd⟩
  · refine Or.inr (Or.inl ⟨hc, Or.inl ?_⟩)
    rcases lt_or_eq_of_le hB with hb2 | hb2
    · nlinarith
    · exfalso
      subst hb2
      rcases hBw with h' | h'
      · linarith
      · nlinarith
  · refine Or.inr (Or.inr (Or.inr ⟨hc, hd, ?_⟩))
    by_cases hb2 : b2 = 0
    · right
      subst hb2
      rcases hBw with h' | h'
      · linarith
      · nlinarith
    grind

end

/-! ## The correspondence without a separating chord -/

section CorrRight0

variable (J : Merge.Junction)

theorem corr_right0 (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) :
    Corr0 J.whole.model J.right.model (J.F₂plus S₂) S₂
      (6 + J.whole.tpos J.m₁) (6 + J.right.tpos 0) J.rL1 J.rL2 J.rδ := by
  unfold Merge.Junction.rL1 Merge.Junction.rL2 Merge.Junction.rδ
  set_C_3
  have hwm : C.m = J.m₁ + J.m₂ := rfl
  have hm2 : C₂.m = J.m₂ := rfl
  have h1 := J.one_le_m₁
  set τ := C.tpos J.m₁ with hτ_def
  set τ' := C₂.tpos 0 with hτ'_def
  have hτ : τ < 2 * C.m := tpos_lt C J.m₁
  have hτ' : τ' < 2 * C₂.m := tpos_lt C₂ 0
  set ℓ := 2 * J.m₂ with hℓ_def
  set s := 2 * C.m - τ with hs_def
  set_s_4
  have hM := walkAx_chainModel (C := C) hP
  have hM₂ := walkAx_chainModel (C := C₂) hP
  have hg : 6 + τ < W.n := by omega
  have hg' : 6 + τ' < W₂.n := by omega
  have hv0 : W₂.vtx (6 + τ') = J.shared := by
    have := auto walk_tour C₂ 0 0
    rw [add_zero, Nat.mod_eq_of_lt hg', tourV_right_zero] at this
    omega
  have hnoV : ∀ L : ℝ, (τ' = 0 → L ≤ 2 * C₂.m) → ∀ p < W₂.n, ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 < off W₂.n ((6 + τ' : ℕ)) (p + t) → off W₂.n ((6 + τ' : ℕ)) (p + t) < L →
      W₂.sidePt p t ≠ W₂.vtx (6 + τ') := by
    intro L hL p hp t ht ht1 hpos hlt heq
    rw [hv0, ← J.right_vertex_zero] at heq
    rcases auto off_vertex0 C₂ with h | ⟨h0⟩
    all_goals grind
  have htrans : ∀ c ∈ S₂, ∀ q ∈ c, q ∉ C₂.model.D → q ≠ W₂.vtx (6 + τ') →
      ∃ e ∈ J.F₂plus S₂, q ∈ e ∧ e ⊆ c := by
    rw [hv0]; exact trans_right J hP hS₂
  have hnest : ∀ e ∈ J.F₂plus S₂, ∀ e' ∈ J.F₂plus S₂, e ⊆ e' → e = e' :=
    fun e he e' he' h => augChords_nest (F₂plus_subset J hS₂ he) (F₂plus_subset J hS₂ he') h
  have hFs := F₂plus_subset J hS₂
  have hFf := F₂plus_finite J hS₂f
  have hℓ'R : (ℓ : ℝ) ≤ 2 * C₂.m := by grind
  by_cases hsl : s < ℓ
  · -- case Sh: the two boxes at the same offset
    have hss : s = s' := (right_box_eq J hsl).symm
    have_hA_3
    refine_hM
    intro_d
    simpa using hA (ℓ + 7) le_rfl
  push Not at hsl
  by_cases hsl' : ℓ ≤ s'
  · -- case N: no box inside the stretch
    have_hA
    refine_hM
    intro_d
    simpa using hA ℓ le_rfl
  -- case G: only the box of `C₂` inside the stretch
  push Not at hsl'
  rwd [ite_eq_right, ite_eq_right,
    ite_eq_right, ite_eq_right,
    ite_eq_right, ite_eq_right]
  refine ⟨hM, hM₂, hFs, hFf, hS₂, hS₂f, hg, hg', by grind,
    by grind, by omega, by grind, agree_G1 hT hsl hsl', ?_,
    by grind, htrans, hnest⟩
  intro d hd
  have := (agree_G2 hT (by omega) hsl hsl') d hd
  grind
end CorrRight0

/-! ## The gap facts in case G -/

section GapRight

variable (J : Merge.Junction)

/-- **The constants of case G** (a gap). -/
theorem caseG_consts (hδ : 0 < J.rδ) : J.rL1 = 2 * J.right.m - J.right.tpos 0 ∧ J.rδ = 7 ∧
    J.rL2 = 2 * J.m₂ - (2 * J.right.m - J.right.tpos 0) ∧
    2 * J.m₂ ≤ 2 * J.whole.m - J.whole.tpos J.m₁ ∧
    2 * J.right.m - J.right.tpos 0 < 2 * J.m₂ := by
  grind [Merge.Junction.rL1, Merge.Junction.rL2, Merge.Junction.rδ]

/-- **Points of the stretch are points of `C₂`** in case G. -/
theorem strPt_mem_right (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) (hδ : 0 < J.rδ) {x : Point}
    (hx : StrPt J.whole.model (6 + J.whole.tpos J.m₁) (J.rL1 + J.rL2) x) :
    x ∈ J.right.set := by
  obtain ⟨d, hd, t, ht0, ht1, -, rfl⟩ := hx
  rw [(auto corr_right0 J).sidePt_eq hd t]
  have hτ' := tpos_lt J.right 0
  have_hm2_2
  obtain ⟨h1, h2, h3, -⟩ := caseG_consts J hδ
  obtain ⟨i, hi, hq⟩ : ∃ i, i < 2 * J.right.m ∧
      (6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n = i + 6 := by
    unfold dq
    rw [cm_n J.right, h1, h2]
    split_ifs with hdl
    · exact ⟨J.right.tpos 0 + d, by omega, by rw [auto Nat.mod_eq_of_lt]; ring⟩
    · refine ⟨d - (2 * J.right.m - J.right.tpos 0), by omega, ?_⟩
      rwd [show 6 + J.right.tpos 0 + (d + 7) = (d - (2 * J.right.m - J.right.tpos 0) + 6) +
        (2 * J.right.m + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
  rw [hq]
  exact auto J.right.sideWalk_tour_pt_mem _ hi.le

section
variable (hδ : 0 < J.rδ)
include hδ

/-- **Points strictly inside the gap are not points of `C₂`**: the slit above the top and the
sides of the box. -/
theorem gap_not_mem {pa : ℕ} (hpa : pa < J.right.model.W.n)
    (hta0 : 0 ≤ ta) (hta1 : ta < 1)
    (h1 : J.rL1 < off J.right.model.W.n (6 + J.right.tpos 0 : ℕ) (pa + ta))
    (h2 : off J.right.model.W.n (6 + J.right.tpos 0 : ℕ) (pa + ta) < J.rL1 + J.rδ) :
    J.right.model.W.sidePt pa ta ∉ J.right.set := by
  obtain ⟨hL1, hδ7, -⟩ := caseG_consts J hδ
  set C₂ := J.right with hC₂
  have hn₂ := cm_n C₂
  have hτ' := tpos_lt C₂ 0
  have hg' : 6 + C₂.tpos 0 < C₂.model.W.n := by omega
  rw [auto off_key', hL1] at h1 h2
  rw [hδ7] at h2
  set e := dOf C₂.model.W.n (6 + C₂.tpos 0) pa with he
  have hpae : (6 + C₂.tpos 0 + e) % C₂.model.W.n = pa := add_dOf hg' hpa
  have hge : 2 * C₂.m - C₂.tpos 0 ≤ e := by
    by_contra hc; push Not at hc
    have : e + 1 ≤ ((2 * C₂.m - C₂.tpos 0 : ℕ) : ℝ) := by exact_mod_cast hc
    linarith
  have hle : e ≤ 2 * C₂.m - C₂.tpos 0 + 6 := by
    by_contra hc; push Not at hc
    have : ((2 * C₂.m - C₂.tpos 0 : ℕ) : ℝ) + 7 ≤ e := by exact_mod_cast hc
    grind
  have hR := C₂.top_snd_lt_radius
  have hRp := C₂.radius_pos
  have hout : ∀ z : Point, (C₂.top.2 < z.2 ∨ C₂.radius ≤ |z.1| ∨ C₂.radius ≤ |z.2|) →
      z ∉ C₂.set := by
    intro z hz hmem
    have hb := C₂.set_subset_box hmem
    have htop := C₂.snd_le_top_of_mem_set hmem
    rcases hz with hz | hz | hz
    · linarith
    · exact absurd hb.1 (not_lt.2 hz)
    · exact absurd hb.2 (not_lt.2 hz)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := C₂.sidePt_box C₂.sideBeta ta
  rw [cm_W] at hpa hpae ⊢
  rw [show (C₂.sideWalk C₂.sideBeta).n = 2 * C₂.m + 7 from hn₂] at hpae
  rw [← hpae]
  apply hout
  rcases Nat.eq_or_lt_of_le hge with heq | hlt
  · -- the slit above the top
    rwd [← heq, show 6 + C₂.tpos 0 + (2 * C₂.m - C₂.tpos 0) = 2 * C₂.m + 6 by omega,
      Nat.mod_eq_of_lt, b6]
    left
    have hta : 0 < ta := by
      grind
    nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, e = 2 * C₂.m - C₂.tpos 0 + 1 + j := ⟨e - (2 * C₂.m - C₂.tpos 0 + 1),
      by omega⟩
    rwd [show 6 + C₂.tpos 0 + e = j + (2 * C₂.m + 7) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt]
    have hj5 : j ≤ 5 := by omega
    interval_cases j
    · grind
    · rw [b1]; right; left; rw [abs_neg, abs_of_pos hRp]
    · rw [b2]; right; right; rw [abs_neg, abs_of_pos hRp]
    · rw [b3]; right; left; rw [abs_of_pos hRp]
    · grind
    · rw [b5]; left; nlinarith

/-- **The split vertex of the walk of `C`** in case G: its point is the top of `C₂`, and its
left sector is the corner `tour(2m₂-1) → top → tour(1)` of the walk of `C₂`. -/
theorem split_facts :
    J.whole.model.W.sidePt
        ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 = J.right.top ∧
      ∀ x, sideLeft J.whole.model.W
          ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 x ↔
        sideLeftOf (J.right.sideTour J.right.sideBeta (2 * J.right.m - 1)) J.right.top
          (J.right.sideTour J.right.sideBeta 1) x := by
  obtain ⟨hL1, -, -, hsl0, hsl0'⟩ := caseG_consts J hδ
  rw [hL1]
  set_C_3
  have hm2 : C₂.m = J.m₂ := rfl
  have h2 := J.one_le_m₂
  set τ := C.tpos J.m₁ with hτ_def
  set τ' := C₂.tpos 0 with hτ'_def
  have hτ' : τ' < 2 * C₂.m := tpos_lt C₂ 0
  set ℓ := 2 * J.m₂ with hℓ_def
  set_s_4
  have hA1 := agree_G1 hT hsl0 hsl0'
  have hA2 := agree_G2 hT (by omega) hsl0 hsl0'
  set k₀ := (6 + τ + s') % W.n with hk₀
  have hpt : W.vtx k₀ = C₂.top := by
    rw [hA1 s' le_rfl]
    have := auto walk_box C₂ 0 0
    grind [boxPt]
  have hprev : W.sidePrev k₀ 0 = C₂.sideTour C₂.sideBeta (2 * C₂.m - 1) := by
    unfold Polygon.sidePrev
    rw [ite_eq_left rfl, hk₀, auto mod_pred_mod, auto hA1 (s' - 1),
      show 6 + τ' + (s' - 1) = (2 * C₂.m - 1) + 6 by omega,
      auto Nat.mod_eq_of_lt]
    exact auto C₂.sideWalk_vtx_tour
  have hnext : W.sideNext k₀ = C₂.sideTour C₂.sideBeta 1 := by
    unfold Polygon.sideNext
    rwd [hk₀, hA2, show (6 + τ' + s' + 7) % W₂.n = 6 by
        rwd [hn₂, show 6 + τ' + s' + 7 = 6 + (2 * C₂.m + 7) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt],
      Nat.mod_eq_of_lt (show 6 + 1 < W₂.n by omega)]
    exact auto C₂.sideWalk_vtx_tour
  grind [sideLeft, Polygon.sidePt]

/-- The walk of `C₂` around the copy of the top before the slit and after it (case G). -/
theorem gap_walk :
    (6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n = 2 * J.right.m + 6 ∧
    (6 + J.right.tpos 0 + (J.rL1 + J.rδ)) % J.right.model.W.n = 6 ∧
    J.right.model.W.vtx (2 * J.right.m + 6) = J.right.top ∧
    J.right.model.W.vtx 0 = J.right.slitTop ∧
    J.right.model.W.vtx (2 * J.right.m + 5) =
      J.right.sideTour J.right.sideBeta (2 * J.right.m - 1) ∧
    J.right.model.W.vtx 6 = J.right.top ∧
    J.right.model.W.vtx 5 = J.right.slitTop ∧
    J.right.model.W.vtx 7 = J.right.sideTour J.right.sideBeta 1 := by
  obtain ⟨hL1, hδ7, -⟩ := caseG_consts J hδ
  have hτ' := tpos_lt J.right 0
  have hm := J.right.one_le
  rw [hL1, hδ7, cm_n J.right]
  refine ⟨by rw [show 6 + J.right.tpos 0 + (2 * J.right.m - J.right.tpos 0) = 2 * J.right.m + 6
      by omega]; exact auto Nat.mod_eq_of_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 6 + J.right.tpos 0 + (2 * J.right.m - J.right.tpos 0 + 7) = 6 + (2 * J.right.m + 7)
      by omega, Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt
  · rw [cm_W, show 2 * J.right.m + 6 = 2 * J.right.m + 6 from rfl,
      J.right.sideWalk_vtx_tour _ le_rfl, J.right.sideTour_two_m]
  · exact J.right.sideWalk_vtx_zero _
  · rwd [cm_W, show 2 * J.right.m + 5 = (2 * J.right.m - 1) + 6 by omega,
      J.right.sideWalk_vtx_tour]
  · rwd [cm_W, show 6 = 0 + 6 from rfl, J.right.sideWalk_vtx_tour,
      J.right.sideTour_zero]
  · exact J.right.sideWalk_vtx_five _
  · rwd [cm_W, show 7 = 1 + 6 from rfl, J.right.sideWalk_vtx_tour]

end


/-- The slit of a chain leaves its top vertically. -/
theorem slitTop_sub_top (C : Chain) : C.slitTop - C.top = ((0, C.radius - C.top.2)) := by
  apply Geometry.point_ext <;> simp [Chain.slitTop]

theorem rayPt_sub_self (u : Point) (σ : ℝ) : rayPt u σ 1 - u = ((σ, 0)) := by
  apply Geometry.point_ext <;> simp [rayPt]

theorem sideTour_sub_top_snd (C : Chain) (β : Bool) (i : ℕ) : (C.sideTour β i - C.top).2 ≤ 0 := by
  have := C.vertex_snd_le_top (C.sideIdx_le β i)
  simp only [Prod.snd_sub, Chain.sideTour]
  linarith

/-- **At each copy of the top of `C₂` next to the slit at most one chord of `S₂` is attached**
(the sector between the vertical slit and the tour contains only one horizontal direction). -/
theorem oneAt_right (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hδ : 0 < J.rδ) :
    ∀ k, (k = J.rL1 ∨ k = J.rL1 + J.rδ) → ∀ c ∈ S₂, ∀ c' ∈ S₂,
      J.right.model.W.SideAttach c ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0 →
      J.right.model.W.SideAttach c' ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0 →
        c = c' := by
  intro k hk c hc c' hc' hA hA'
  by_contra hne
  have hM₂ := walkAx_chainModel (C := J.right) hP
  obtain ⟨g1, g2, v26, v0, v25, v6, v5, v7⟩ := gap_walk J hδ
  have hn₂ := cm_n J.right
  have hm := J.right.one_le
  have hRt := J.right.top_snd_lt_radius
  obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW⟩ : ∃ ce cw, ce ∈ S₂ ∧ cw ∈ S₂ ∧
      J.right.model.W.SideAttach ce ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0 ∧
      J.right.model.W.SideAttach cw ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0 ∧
      (∀ z ∈ ce, (J.right.model.W.sidePt
        ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0).1 ≤ z.1) ∧
      (∀ z ∈ cw, z.1 ≤ (J.right.model.W.sidePt
        ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0).1) := by
    rcases hM₂.tie_pair hS₂ hc hc' hne hA hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨c, c', hc, hc', hA, hA', h1, h2⟩
    · exact ⟨c', c, hc', hc, hA', hA, h2, h1⟩
  obtain ⟨-, s₁, s₂, hs₁, hs₂, hsE, hsW⟩ := auto hM₂.tie_setup (hS₂ hce) (hS₂ hcw)
  rcases hk with rfl | rfl
  · rw [g1] at hsE
    have e2 : ((2 * J.right.m + 6) + J.right.model.W.n - 1) % J.right.model.W.n =
        2 * J.right.m + 5 := by
      rw_hn₂
    rw [show J.right.model.wb (2 * J.right.m + 6) = J.right.model.W.vtx 0 by
        rw [WalkAx.wb_eq, hn₂, show 2 * J.right.m + 6 + 1 = 2 * J.right.m + 7 by ring, Nat.mod_self], e2, WalkAx.wa_eq, v0, v25, v26, slitTop_sub_top] at hsE
    have := ccw_up_left (by linarith) (sideTour_sub_top_snd _ _ _) hsE
    linarith
  · rw [g2] at hsW
    have_e2
    rw [show J.right.model.wb 6 = J.right.model.W.vtx 7 by
        rwd [WalkAx.wb_eq, hn₂, Nat.mod_eq_of_lt], e2, WalkAx.wa_eq, v7, v5, v6, slitTop_sub_top] at hsW
    have := ccw_up_right (by linarith) (sideTour_sub_top_snd _ _ _) hsW
    linarith

/-- **A horizontal segment from a point**, as a set of ray points. -/
theorem seg_ray (hwu : w ≠ u) (hwy : w.2 = u.2) :
    ∃ σ T, (σ = 1 ∨ σ = -1) ∧ 0 < T ∧
      (∀ s, 0 ≤ s → s ≤ T → rayPt u σ s ∈ Chazelle.segment u w) ∧
      ∀ z ∈ Chazelle.segment u w, ∃ s, 0 ≤ s ∧ s ≤ T ∧ z = rayPt u σ s := by
  rcases lt_or_gt_of_ne (show w.1 ≠ u.1 by grind) with hlt | hgt
  · refine ⟨-1, u.1 - w.1, Or.inr rfl, by linarith, fun s hs0 hs1 => ?_, fun z hz => ?_⟩
    · refine ⟨s / (u.1 - w.1), div_nonneg hs0 (by linarith), (div_le_one (by linarith)).2 hs1, ?_⟩
      grind
    · obtain ⟨t, ht0, ht1, rfl⟩ := hz
      refine ⟨t * (u.1 - w.1), mul_nonneg ht0 (by linarith), by nlinarith, ?_⟩
      grind
  · refine ⟨1, w.1 - u.1, Or.inl rfl, by linarith, fun s hs0 hs1 => ?_, fun z hz => ?_⟩
    · refine ⟨s / (w.1 - u.1), div_nonneg hs0 (by linarith), (div_le_one (by linarith)).2 hs1, ?_⟩
      apply Geometry.point_ext
      all_goals grind
    · obtain ⟨t, ht0, ht1, rfl⟩ := hz
      refine ⟨t * (w.1 - u.1), mul_nonneg ht0 (by linarith), by nlinarith, ?_⟩
      grind

section
variable (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords)
include hP hS₂

/-- **A chord of `F₂⁺` through the top of `C₂`, inside a chord of `S₂` attached at a copy of the
top next to the slit, is attached at the split vertex of the walk of `C`.** -/
theorem splitAttach_right
    (hδ : 0 < J.rδ) :
    ∀ k, (k = J.rL1 ∨ k = J.rL1 + J.rδ) → ∀ c ∈ S₂,
      J.right.model.W.SideAttach c ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0 →
      ∀ e ∈ J.F₂plus S₂, e ⊆ c → J.whole.model.W.sidePt
        ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 ∈ e →
        J.whole.model.W.SideAttach e
          ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 := by
  intro k hk c hc hAc e he hec hue
  obtain ⟨hpt, hsec⟩ := split_facts J hδ
  obtain ⟨g1, g2, v26, v0, v25, v6, v5, v7⟩ := gap_walk J hδ
  have hn₂ := cm_n J.right
  have hn := cm_n J.whole
  have hm := J.right.one_le
  have hRt := J.right.top_snd_lt_radius
  have hM := walkAx_chainModel (C := J.whole) hP
  set u := J.right.top with hu_def
  rw [hpt] at hue
  have huD : u ∉ J.whole.model.D := by
    rw [← hpt]; exact hM.trace _ (auto Nat.mod_lt) 0 le_rfl zero_le_one
  -- `e` is a horizontal segment from `u`
  obtain ⟨w, hwu, hwy, hew⟩ : ∃ w, w ≠ u ∧ w.2 = u.2 ∧ e = Chazelle.segment u w := by
    obtain ⟨a, b, hab, heq, hy, hopen, -⟩ := hM.ends e (F₂plus_subset J hS₂ he)
    have hue' := hue
    rw_heq
  obtain ⟨σ, T, hσ, hT, hray, hseg⟩ := seg_ray hwu hwy
  rw [hew] at hec
  -- the direction lies in the sector of `M₂` at the copy of the top
  set P := (6 + J.right.tpos 0 + k) % J.right.model.W.n with hP_def
  have hvP : J.right.model.W.vtx P = u := by
    rcases hk with rfl | rfl
    all_goals grind
  obtain ⟨-, -, -, -, r, hr, hl⟩ := hAc
  have hsl₂ : sideLeft J.right.model.W P 0 (rayPt u σ 1) := by
    set ε := min (r / 2) T with hε
    have hε0 : 0 < ε := lt_min (by linarith) hT
    have hz := hl (rayPt u σ ε) (hec (hray ε hε0.le (min_le_right _ _)))
      (by rw [Chazelle.Chain.sidePt_zero, hvP]; intro h
          have := congrArg Prod.fst h; simp only [rayPt] at this
          rcases hσ with rfl | rfl <;> linarith)
      (by rw [Chazelle.Chain.sidePt_zero, hvP, dist_rayPt _ hσ hε0.le]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [show u = J.right.model.W.sidePt P 0 by rw [Chazelle.Chain.sidePt_zero, hvP]] at hz ⊢
    exact (FuseMath.sideLeft_rayPt hε0).1 hz
  -- the direction lies in the sector of `M` at the split vertex
  obtain ⟨σ₀, -, hl₀⟩ := FuseMath.top_sector J.right hP
  have hB := sideTour_sub_top_snd J.right J.right.sideBeta 1
  have hA := sideTour_sub_top_snd J.right J.right.sideBeta (2 * J.right.m - 1)
  unfold sideLeftOf at hl₀
  rw [rayPt_sub_self] at hl₀
  have hsl : sideLeft J.whole.model.W
      ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 (rayPt u σ 1) := by
    rw [hsec]
    unfold sideLeftOf
    rw [rayPt_sub_self]
    rw [Chazelle.Chain.sideLeft_zero] at hsl₂
    unfold sideLeftOf at hsl₂
    rw [hvP, rayPt_sub_self] at hsl₂
    rcases hk with rfl | rfl
    · have e2 : (P + J.right.model.W.n - 1) % J.right.model.W.n =
          2 * J.right.m + 5 := by
        rw [hP_def, g1, hn₂, show 2 * J.right.m + 6 + (2 * J.right.m + 7) - 1 =
          (2 * J.right.m + 5) + (2 * J.right.m + 7) by omega, Nat.add_mod_right]
        exact auto Nat.mod_eq_of_lt
      rw [show (P + 1) % J.right.model.W.n = 0 by
          rw [hP_def, g1, hn₂, show 2 * J.right.m + 6 + 1 = 2 * J.right.m + 7 by ring, Nat.mod_self], e2, v0, v25, slitTop_sub_top] at hsl₂
      exact ccw_lower_left (by linarith) hA hB hl₀ hsl₂
    · have e2 : (P + J.right.model.W.n - 1) % J.right.model.W.n = 5 := by
        rw [hP_def, g2, hn₂, show 6 + (2 * J.right.m + 7) - 1 = 5 + (2 * J.right.m + 7) by omega,
          Nat.add_mod_right]
        exact auto Nat.mod_eq_of_lt
      rw [show (P + 1) % J.right.model.W.n = 7 by
          rw [hP_def, g2, hn₂]; exact auto Nat.mod_eq_of_lt, e2, v7, v5, slitTop_sub_top] at hsl₂
      exact ccw_lower_right (by linarith) hA hB hl₀ hsl₂
  -- the attachment
  refine ⟨auto Nat.mod_lt, le_rfl, zero_lt_one,
    by grind, 1, one_pos, fun z hz hzu _ => ?_⟩
  rw [hew] at hz
  obtain_s_5
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · omega
    · exfalso; apply hzu; apply Geometry.point_ext <;> grind
  rw [← hpt] at hsl ⊢
  exact (FuseMath.sideLeft_rayPt hs).2 hsl


/-- **The gap facts for the right side of a junction** (case G). -/
theorem corrGap_right
    (hS₂f : S₂.Finite) (hδ : 0 < J.rδ) :
    CorrGap J.whole.model J.right.model (J.F₂plus S₂) S₂
      (6 + J.whole.tpos J.m₁) (6 + J.right.tpos 0) J.rL1 J.rL2 J.rδ := by
  refine ⟨fun c hc pa ta hA h1 h2 x hx y hy hxS hyS => ?_, oneAt_right J hP hS₂ hδ,
    splitAttach_right J hP hS₂ hδ⟩
  have hM₂ := walkAx_chainModel (C := J.right) hP
  have hw := gap_not_mem J hδ hA.1 hA.2.1 hA.2.2.1 h1 h2
  have hxs := strPt_mem_right J hP hS₂ hS₂f hδ hxS
  have hys := strPt_mem_right J hP hS₂ hS₂f hδ hyS
  obtain ⟨a, b, -, -, hend⟩ := end_of_not_mem hM₂ (hS₂ hc)
  have notD : ∀ z ∈ J.right.set, z ∉ J.right.model.D :=
    fun z hz hD => J.right.not_mem_set_of_mem_dom hD hz
  have hwD := hM₂.trace _ hA.1 _ hA.2.1 hA.2.2.1.le
  rcases hend _ hx (notD _ hxs) with h1 | h1 <;> rcases hend _ hy (notD _ hys) with h2 | h2 <;>
    rcases hend _ hA.2.2.2.1 hwD with h3 | h3 <;>
    grind

end

/-- **The regions of `S₂` at the two sides of the slit of `C₂`** (case G): faced just after the
copy of the top before the slit, or just before the copy after it. -/
def _root_.Chazelle.Merge.Junction.GapLab (S₂ : Set (Set Point)) (V : Set Point) : Prop :=
  0 < J.rδ ∧ V ∈ J.right.model.regions S₂ ∧
    (AfterFaces J.right.model ((6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n) 0 V ∨
      BeforeFaces J.right.model
        ((6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n) 0 V)

/-- **The label triple**: `V` is the label `λ` or a region at a side of the slit of `C₂`. -/
def LabS (S₂ : Set (Set Point)) (L V : Set Point) : Prop := V = L ∨ J.GapLab S₂ V

/-- Combining a valid label with lemma (E). -/
theorem labS_trans (h1 : LabS J S₂ L V₀)
    (h2 : V₀ = V' ∨ (J.GapLab S₂ V₀ ∧ J.GapLab S₂ V')) : LabS J S₂ L V' := by
  grind [LabS]

/-- **Lemma (K3) for a junction**: two labels of a region of `F₂⁺` are equal, or both are regions
at the sides of the slit of `C₂`. -/
theorem label_right3 (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂) (hV' : V' ∈ J.right.model.regions S₂)
    (h : J.RLabel S₂ G V) (h' : J.RLabel S₂ G V') :
    V = V' ∨ (J.GapLab S₂ V ∧ J.GapLab S₂ V') := by
  obtain ⟨d, hd, t, ht, hc, hf, hfV⟩ := h
  obtain ⟨d', hd', t', ht', hc', hf', hfV'⟩ := h'
  rcases (auto corr_right0 J).label_gen3 (corrGap_right J hP hS₂ hS₂f) hd hd' ht ht' hc hc'
    hG hf hf' hV hV' hfV hfV' with h | ⟨hδ⟩ | ⟨hδ⟩
  all_goals grind [Merge.Junction.GapLab]
