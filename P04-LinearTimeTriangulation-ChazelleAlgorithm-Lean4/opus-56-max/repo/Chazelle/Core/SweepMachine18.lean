module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine17

/-!
# The sweep (WP-D), part 34: the abstract machine, events at the left split vertex

In the left case G the stretch of `C` corresponding to `C₁` passes the top of `C₁` once (walk corner
`tour(2m₁-1) → top₁ → tour(1)`, at offset `lL1` of the stretch: the *split vertex*), while the walk
of `C₁` passes it twice around its slit (the corners `slitTop → top₁ → tour(1)` at walk vertex `6`
and `tour(2m₁-1) → top₁ → slitTop` at walk vertex `2m₁+6`).  `attach_iff` excludes this position;
here:

* `top_corner_sub`: both slit corners of `C₁` are contained in the corner of `C` (`SideGood`);
* `sideLeft_top_first`, `sideLeft_top_last`, `sideLeft_split`: the three sectors;
* `attach_split_of_left`, `attach_split_of_arrival` (**soundness**): a detection hit arriving at
  either copy of the top of `C₁` gives a piece attached at the split vertex of `C`;
* `genuine_of_split` (**completeness**): a shot of `C` hitting the top of `C₁` is genuine in the
  model of `C₁` and arrives at the copy `2m₁+6` (shot to the east, `σ = 1`) or `6` (to the west).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideLeftOf sideCcw sideCross sideDot)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open WalkEmbed

namespace Sweep

variable {c : Set Point} {p p' k : ℕ} {a : Point} {σ τ : ℝ}

section
variable (C : Chain)

/-- **The slit corners are inside the corner without the slit**: the left sectors of the walk of a
chain at the two copies of its top vertex are contained in the left sector of the corner
`tour(2m-1) → top → tour(1)`. -/
theorem top_corner_sub (hP : C.P.Simple) (x : Point) :
    (sideLeftOf C.slitTop C.top (C.sideTour C.sideBeta 1) x →
      sideLeftOf (C.sideTour C.sideBeta (2 * C.m - 1)) C.top (C.sideTour C.sideBeta 1) x) ∧
    (sideLeftOf (C.sideTour C.sideBeta (2 * C.m - 1)) C.top C.slitTop x →
      sideLeftOf (C.sideTour C.sideBeta (2 * C.m - 1)) C.top (C.sideTour C.sideBeta 1) x) := by
  set β := C.sideBeta
  have hN0 : C.sideTour β 1 - C.top ≠ 0 := sub_ne_zero.2 (C.sideTour_one_ne_top hP β)
  unfold sideLeftOf
  by_cases hT : C.topIdx = 0 ∨ C.topIdx = C.m
  · rw [← C.sideTour_one_eq_last β hT]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine Or.inr (Or.inr (Or.inr ⟨Chazelle.Chain.sideCross_self _,
        Chazelle.Chain.sideDot_self_pos hN0, ?_⟩))
      by_contra hc
      push Not at hc
      exact Chazelle.Chain.sideCcw_not_ray_left hN0 hc.1 hc.2 h
    · refine Or.inr (Or.inr (Or.inr ⟨Chazelle.Chain.sideCross_self _,
        Chazelle.Chain.sideDot_self_pos hN0, ?_⟩))
      by_contra hc
      refine Chazelle.Chain.sideCcw_not_ray_right hN0 ?_ ?_ h
      all_goals grind [sideCross, sideDot]
  · have hmain : sideCcw (C.sideTour β 1 - C.top) (C.slitTop - C.top)
        (C.sideTour β (2 * C.m - 1) - C.top) := by
      rcases C.sideGood_sideBeta hP with h | h | h
      all_goals omega
    exact ⟨Chazelle.Chain.sideCcw_sub_left hN0 hmain,
      (Chazelle.Chain.sideCcw_sub_right hN0 (sub_ne_zero.2 C.sideSlitTop_ne_top) (sub_ne_zero.2 (C.sideTour_last_ne_top hP β)) hmain)⟩

/-- The left sector at the first copy of the top (walk vertex `6`). -/
theorem sideLeft_top_first (x : Point) :
    sideLeft C.model.W 6 0 x ↔ sideLeftOf C.slitTop C.top (C.sideTour C.sideBeta 1) x := by
  have hm := C.two_m_pos
  rw [Chazelle.Chain.sideLeft_zero, cm_W, C.sideWalk_n, show (6 + (2 * C.m + 7) - 1) % (2 * C.m + 7) = 5 by
      rwd [show 6 + (2 * C.m + 7) - 1 = 5 + (2 * C.m + 7) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt], auto Nat.mod_eq_of_lt, C.sideWalk_vtx_five, C.sideWalk_vtx_six, auto C.sideWalk_vtx_tour]

/-- The left sector at the last copy of the top (walk vertex `2m+6`). -/
theorem sideLeft_top_last (x : Point) :
    sideLeft C.model.W (2 * C.m + 6) 0 x ↔
      sideLeftOf (C.sideTour C.sideBeta (2 * C.m - 1)) C.top C.slitTop x := by
  have hm := C.two_m_pos
  rw [Chazelle.Chain.sideLeft_zero, cm_W, C.sideWalk_n, show (2 * C.m + 6 + (2 * C.m + 7) - 1) % (2 * C.m + 7) = (2 * C.m - 1) + 6 by
      rwd [show 2 * C.m + 6 + (2 * C.m + 7) - 1 = ((2 * C.m - 1) + 6) + (2 * C.m + 7) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt], show (2 * C.m + 6 + 1) % (2 * C.m + 7) = 0 by
      rw [show 2 * C.m + 6 + 1 = 2 * C.m + 7 by ring, Nat.mod_self], auto C.sideWalk_vtx_tour,
    auto C.sideWalk_vtx_tour, C.sideTour_two_m, C.sideWalk_vtx_zero]

/-- The two copies of the top in the walk of a chain are at the top. -/
theorem sidePt_top_copies :
    C.model.W.sidePt 6 0 = C.top ∧ C.model.W.sidePt (2 * C.m + 6) 0 = C.top := by
  rwd [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero, cm_W, C.sideWalk_vtx_six,
    C.sideWalk_vtx_tour, C.sideTour_two_m]
  grind

end

section Split

variable (J : Merge.Junction)

/-- The split vertex of `C` is the top of `C₁` (`sidePt_splitL` without `TopStrict`). -/
theorem sidePt_splitL0 (hP : J.P.Simple) {S₁ : Set (Set Point)}
    (hS₁ : S₁ ⊆ J.left.augChords) (hS₁f : S₁.Finite) (hlt : lL1 J < lL1 J + lL2 J) :
    J.whole.model.W.sidePt
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J) % J.whole.model.W.n) 0 = J.left.top := by
  rw [Chazelle.Chain.sidePt_zero]
  have := (auto corr_left0 J).A2 0 (Nat.zero_le _)
  rw [add_zero, add_zero] at this
  rw [this, show 6 + J.left.tpos J.m₁ + lL1 J + J.lδ = 6 + J.left.tpos J.m₁ + (lL1 J + J.lδ) by ring]
  exact left_split_top J (by grind [lL2, Merge.Junction.lδ])

/-- Case G of the left correspondence (a nonempty second piece). -/
theorem left_caseG (hlt : lL1 J < lL1 J + lL2 J) :
    lL1 J = 2 * J.left.m - J.left.tpos J.m₁ ∧ J.lδ = 7 ∧ 0 < J.left.tpos J.m₁ ∧
      J.left.tpos J.m₁ < 2 * J.left.m := by
  have := tpos_lt J.left J.m₁
  have_hm1_2
  unfold lL1 lL2 Merge.Junction.lδ at *
  grind

/-- **The left sector at the split vertex** is the corner `tour(2m₁-1) → top₁ → tour(1)` of `C₁`. -/
theorem sideLeft_split (hP : J.P.Simple) (hlt : lL1 J < lL1 J + lL2 J)
    (x : Point) :
    sideLeft J.whole.model.W
        ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J) % J.whole.model.W.n) 0 x ↔
      sideLeftOf (J.left.sideTour J.left.sideBeta (2 * J.left.m - 1)) J.left.top
        (J.left.sideTour J.left.sideBeta 1) x := by
  have_hC_5
  obtain ⟨hL1⟩ := left_caseG J hlt
  rw [Chazelle.Chain.sideLeft_zero, auto mod_pred_mod hC.n_pos,
    mod_succ_mod, auto hC.A1 (lL1 J - 1), hC.A1 (lL1 J) le_rfl, show J.whole.model.W.vtx
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + (lL1 J + 1)) % J.whole.model.W.n) =
      J.left.model.W.vtx ((6 + J.left.tpos J.m₁ + lL1 J + J.lδ + 1) %
        J.left.model.W.n) by
      have := auto hC.A2 1
      omega]
  rwd [show (6 + J.left.tpos J.m₁ + (lL1 J - 1)) % J.left.model.W.n =
      (2 * J.left.m - 1) + 6 by
      rw [cm_n J.left, auto Nat.mod_eq_of_lt]; omega, show (6 + J.left.tpos J.m₁ + lL1 J) % J.left.model.W.n = 2 * J.left.m + 6 by
      rw [cm_n J.left, auto Nat.mod_eq_of_lt]; omega, show (6 + J.left.tpos J.m₁ + lL1 J + J.lδ + 1) % J.left.model.W.n = 1 + 6 by
      rwd [cm_n J.left, show 6 + J.left.tpos J.m₁ + lL1 J + J.lδ + 1 = (1 + 6) + (2 * J.left.m + 7) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt], cm_W, J.left.sideWalk_vtx_tour,
    J.left.sideWalk_vtx_tour, J.left.sideTour_two_m,
    J.left.sideWalk_vtx_tour]

/-- An attachment is transported along an inclusion of left sectors at the same point. -/
theorem attach_of_sector {W W' : Polygon}
    (hA : W.SideAttach c p 0) (hp' : p' < W'.n) (hpt : W'.sidePt p' 0 = W.sidePt p 0)
    (hsec : ∀ x, sideLeft W p 0 x → sideLeft W' p' 0 x) : W'.SideAttach c p' 0 := by
  grind [Polygon.SideAttach]

section
variable (hP : J.P.Simple) (hlt : lL1 J < lL1 J + lL2 J)
include hP hlt

/-- **An attachment at either copy of the top of `C₁` gives an attachment at the split vertex.** -/
theorem attach_split_of_left
    (hk : k = 6 ∨ k = 2 * J.left.m + 6)
    (hA : J.left.model.W.SideAttach c k 0) :
    J.whole.model.W.SideAttach c
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J) % J.whole.model.W.n) 0 := by
  obtain ⟨h6⟩ := sidePt_top_copies J.left
  refine attach_of_sector hA (Nat.mod_lt _ (corr_left0 J hP (empty_subset _) finite_empty).n_pos) ?_ fun x hx => ?_
  · rw [sidePt_splitL0 J hP (empty_subset _) finite_empty hlt]; grind
  · rw [sideLeft_split J hP hlt]
    rcases hk with rfl | rfl
    · grind [top_corner_sub, Merge.Junction.left, sideLeft_top_first]
    · exact (top_corner_sub J.left (show J.left.P.Simple from hP) x).2
        ((sideLeft_top_last J.left x).1 hx)

/-- **Soundness at the split vertex**: a detection hit arriving at a copy of the top of `C₁` gives
the piece attached at the split vertex of `C`. -/
theorem attach_split_of_arrival
    (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ)
 (hk : k = 6 ∨ k = 2 * J.left.m + 6)
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ k 0) :
    J.whole.model.W.SideAttach (Chazelle.segment a (rayPt a σ τ))
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J) % J.whole.model.W.n) 0 :=
  attach_split_of_left J hP hlt hk (attach_left_of_arrival hσ hτ hA)

end

/-- **Completeness at the split vertex**: a shot of `C` (free, from a point not above the top of
`C₁`) whose first hit is the top of `C₁` is genuine in the model of `C₁`, arriving at the copy
`2m₁+6` of the top when shot to the east and at the copy `6` when shot to the west. -/
theorem genuine_of_split (hP : J.P.Simple)
    (ha₁ : a.2 ≤ J.left.top.2) (hσ : σ = 1 ∨ σ = -1) (hfree : J.whole.FreeAt a σ)
    (hend : rayPt a σ (J.whole.hitParam a σ) = J.left.top) :
    Genuine J.left a σ (J.whole.hitParam a σ) ∧
      (σ = 1 → Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ
        (2 * J.left.m + 6) 0) ∧
      (σ = -1 → Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ 6 0) := by
  set T := J.whole.hitParam a σ with hT
  obtain ⟨hT0, -, hdom⟩ := Merge.hit_of_freeAt J.whole (ha₁.trans J.left_top_le) hσ hfree
  obtain ⟨h6, h2m⟩ := sidePt_top_copies J.left
  have hn₁ := cm_n J.left
  have hm := J.left.two_m_pos
  have hNb : (J.left.sideTour J.left.sideBeta 1).2 ≤ J.left.top.2 :=
    J.left.vertex_snd_le_top (J.left.sideIdx_le _ _)
  have hPb : (J.left.sideTour J.left.sideBeta (2 * J.left.m - 1)).2 ≤ J.left.top.2 :=
    J.left.vertex_snd_le_top (J.left.sideIdx_le _ _)
  have hPne := J.left.sideTour_last_ne_top hP J.left.sideBeta
  have hNne := J.left.sideTour_one_ne_top hP J.left.sideBeta
  have hW1 : (J.left.sideWalk J.left.sideBeta).vtx (2 * J.left.m - 1 + 6) =
      J.left.sideTour J.left.sideBeta (2 * J.left.m - 1) := auto J.left.sideWalk_vtx_tour
  have hW7 : (J.left.sideWalk J.left.sideBeta).vtx ((0 + 6 + 1) %
      (J.left.sideWalk J.left.sideBeta).n) = J.left.sideTour J.left.sideBeta 1 := by
    rwd [J.left.sideWalk_n, show 0 + 6 + 1 = 1 + 6 by omega, Nat.mod_eq_of_lt,
      J.left.sideWalk_vtx_tour]
  have hya : a.2 = J.left.top.2 := by
    grind
  have hxa : a.1 + σ * T = J.left.top.1 := by
    grind
  -- the neighbours of the top do not lie on the ray before it (the ray is in the domain there)
  have hPw : σ = 1 → ¬ ((J.left.sideTour J.left.sideBeta (2 * J.left.m - 1)).2 = J.left.top.2 ∧
      (J.left.sideTour J.left.sideBeta (2 * J.left.m - 1)).1 ≤ J.left.top.1) := by
    rintro rfl ⟨h1⟩
    set P := J.left.sideTour J.left.sideBeta (2 * J.left.m - 1) with hPdef
    set d := J.left.top.1 - P.1 with hd
    have hd0 : 0 < d := by grind
    set ε := min T d / 2 with hε
    have_hε0_2
    have hεT : ε < T := by grind
    have hu0 : 0 ≤ 1 - ε / d := by rw [sub_nonneg, div_le_one hd0]; grind
    have hu1 : 1 - ε / d < 1 := by have := div_pos hε0 hd0; linarith
    have hm := auto J.left.sideWalk_tour_pt_mem J.left.sideBeta (i := 2 * J.left.m - 1)
    unfold Polygon.sidePt at hm
    rw [hW1, show (J.left.sideWalk J.left.sideBeta).vtx ((2 * J.left.m - 1 + 6 + 1) %
      (J.left.sideWalk J.left.sideBeta).n) = J.left.top by
        rwd [J.left.sideWalk_n, show 2 * J.left.m - 1 + 6 + 1 = 2 * J.left.m + 6 by omega,
          Nat.mod_eq_of_lt, J.left.sideWalk_vtx_tour _ le_rfl, J.left.sideTour_two_m]] at hm
    have heq : rayPt a 1 (T - ε) = Geometry.lerp P J.left.top (1 - ε / d) := by
      grind
    rw [← heq] at hm
    exact J.whole.not_mem_set_of_mem_dom (hdom (T - ε) (by linarith) (by linarith)) (J.left_set_subset hm)
  have hNe : σ = -1 → ¬ ((J.left.sideTour J.left.sideBeta 1).2 = J.left.top.2 ∧
      J.left.top.1 ≤ (J.left.sideTour J.left.sideBeta 1).1) := by
    rintro rfl ⟨h1⟩
    set N := J.left.sideTour J.left.sideBeta 1 with hNdef
    set d := N.1 - J.left.top.1 with hd
    set ε := min T d / 2 with hε
    have_hε0_2
    have hεT : ε < T := by grind
    have hu0 : 0 ≤ ε / d := (div_pos hε0 (by grind)).le
    have hm := auto J.left.sideWalk_tour_pt_mem J.left.sideBeta (i := 0) _
      _ hu0 (by rw [auto div_lt_one]; grind)
    unfold Polygon.sidePt at hm
    rw [show (J.left.sideWalk J.left.sideBeta).vtx (0 + 6) = J.left.top by
        exact J.left.sideWalk_vtx_six _, hW7, ← show rayPt a (-1) (T - ε) = Geometry.lerp J.left.top N (ε / d) by
        grind] at hm
    exact J.whole.not_mem_set_of_mem_dom (hdom (T - ε) (by linarith) (by linarith)) (J.left_set_subset hm)
  set N := J.left.sideTour J.left.sideBeta 1
  set P := J.left.sideTour J.left.sideBeta (2 * J.left.m - 1)
  set t := J.left.top with ht
  have hU2 : 0 < (J.left.slitTop - t).2 := by
    simp only [Chazelle.Chain.slitTop, Prod.snd_sub, t]; linarith [J.left.top_snd_lt_radius]
  have hsub : ∀ s : ℝ, rayPt t s 1 - t = ((s, 0) : Point) := by
    intro s; ext <;> simp [rayPt]
  refine ⟨⟨hT0, fun s h0 h1 => auto dom_left J (hdom s h0 h1), ?_⟩, ?_, ?_⟩
  · rw [hend, ← h6]
    exact (corr_left0 J hP (empty_subset _) finite_empty).hM₂.trace 6 (by omega) 0 le_rfl zero_le_one
  · rintro rfl
    refine ⟨by omega, le_rfl, zero_lt_one, by grind, ?_⟩
    rw [hend, sideLeft_top_last, ← ht]
    unfold sideLeftOf
    rw [hsub]
    refine Chazelle.Chain.sideCcw_west (by simp [Chazelle.Chain.slitTop, t]) hU2 rfl (by norm_num)
      (by simp only [Prod.snd_sub]; linarith) (by grind)
      ?_
    grind [sideCross, sideDot]
  · rintro rfl
    refine ⟨by omega, le_rfl, zero_lt_one, by grind, ?_⟩
    rw [hend, sideLeft_top_first, ← ht]
    unfold sideLeftOf
    rw [show -(-1 : ℝ) = 1 by norm_num, hsub]
    refine Chazelle.Chain.sideCcw_east (by simp [Chazelle.Chain.slitTop, t]) hU2 rfl one_pos
      (by simp only [Prod.snd_sub]; linarith) (by grind) ?_
    grind [sideCross, sideDot]
