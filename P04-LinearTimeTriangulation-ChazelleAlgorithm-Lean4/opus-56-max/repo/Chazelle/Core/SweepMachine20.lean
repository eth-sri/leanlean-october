module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine19

/-!
# The sweep (WP-D), part 36: the abstract machine when the shared vertex is the top of `C`

When the shared vertex `v` is the top of `C` (`¬ VNotTop J`), it is also the top of `C₁` and of
`C₂` (`TopStrict`), and the box block of the walk of `C` lies between the two stretches: after
the left stretch (`τ = 0`, then the start of the `C₁` part follows the right stretch as usual) or
before it (`τ + 2 m₂ = 2 m`, then the `C₁` part is the box block followed by the left stretch).
The box block of `C` agrees with the box block of `C₁` (same top, same radius), so detection shots
of the model of `C₁` arriving on its box block give attachments on the box block of `C`.

* `vtop_cases`, `shared_eq_top`, `left_top_eq`, `right_top_eq`: the three tops are `v`;
* `box_agree`: the box blocks of `C` and `C₁` agree;
* `lOff`, `lOff_eq`, `off_left_gen`, `cut_of_genuine_gen`: offsets of the left stretch in all
  cases (`lOff = L` unless the box block precedes the left stretch, then `L + 7`);
* `off_box_pos`, `attach_box_of_arrival`, `genuine_of_attach_box`, `cut_of_genuine_box`: detection
  on the box block of `C` (soundness and completeness), when `v` is the top of `C`.

(`off_right_pt` and its consequences `stretch_end`, `next_event_origin`, `sideLabel_piece`,
`afterOK_piece`, `afterOK_piece_tie` hold without `VNotTop`.)
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp point_ext)
open WalkEmbed

namespace Sweep

variable {d : ℕ} {t σ τ : ℝ} {a : Point}

/-- The box block is determined by the top and the radius. -/
theorem boxPt_congr {C C' : Chain} (ht : C.top = C'.top) (hR : C.radius = C'.radius) (e : ℕ) :
    boxPt C e = boxPt C' e := by
  unfold boxPt
  grind [Chain.slitTop]

section Machine

variable (J : Merge.Junction)

section
variable (hv : ¬ VNotTop J)
include hv

/-- The two cases of `¬ VNotTop`. -/
theorem vtop_cases :
    J.whole.tpos J.m₁ = 0 ∨ J.whole.tpos J.m₁ + 2 * J.m₂ = 2 * J.whole.m := by
  unfold VNotTop at hv; omega

/-- **The shared vertex is the top of `C`** (`¬ VNotTop`). -/
theorem shared_eq_top : J.shared = J.whole.top := by
  have_hn_6
  have_hm
  rcases vtop_cases J hv with hA | hB
  · have := auto walk_tour J.whole J.m₁ 0
    rwd [add_zero, hA, add_zero, Nat.mod_eq_of_lt, tourV_right J (Nat.zero_le _),
      tourV_right_zero, cm_W, J.whole.sideWalk_vtx_six] at this
    grind
  · have := auto walk_tour J.whole J.m₁ (2 * J.m₂)
    rwd [tourV_right J le_rfl, tourV_right_end,
      show 6 + J.whole.tpos J.m₁ + 2 * J.m₂ = 2 * J.whole.m + 6 by omega,
      Nat.mod_eq_of_lt, cm_W, J.whole.sideWalk_vtx_tour _ le_rfl,
      J.whole.sideTour_two_m] at this
    grind

/-- The top of `C₁` is the shared vertex (`¬ VNotTop`). -/
theorem left_top_eq : J.left.top = J.shared := by
  have h := shared_eq_top J hv
  have_hm
  have_hm1_2
  have hkm :=
    auto J.whole.topIdx_min (j := J.m₁) _ fun i hi => by
      rw [show J.whole.vertex J.m₁ = J.shared from rfl, h]; exact J.whole.vertex_snd_le_top hi
  show J.left.vertex J.left.topIdx = J.shared
  rw [le_antisymm (auto J.left.topIdx_min (j := J.whole.topIdx) _ fun i hi => by
        exact auto J.whole.vertex_snd_le_top) (by
      have hlt := J.left.topIdx_le
      refine J.whole.topIdx_min (by omega) fun i hi => ?_
      rw [J.whole_vertex J.left.topIdx]
      grind [Chain.top, Chain.topIdx, Merge.Junction.shared]), ← J.whole_vertex, h]; rfl

/-- **The box blocks of `C` and `C₁` agree** (`¬ VNotTop`): from the end of the tour of `C` and
of `C₁` (walk vertices `2m + 6` and `2m₁ + 6`), seven edges. -/
theorem box_agree :
    Agree J.whole.model.W J.left.model.W (2 * J.whole.m + 6) (2 * J.left.m + 6) 7 := by
  intro e he
  have h1 := walk_box J.whole 0 e he
  have h2 := walk_box J.left 0 e he
  have hτ := tpos_lt J.whole 0
  have hτ₁ := tpos_lt J.left 0
  rw [show 6 + J.whole.tpos 0 + (2 * J.whole.m - J.whole.tpos 0) + e = 2 * J.whole.m + 6 + e by
    omega] at h1
  grind [Merge.Junction.left, Merge.Junction.whole, boxPt_congr, shared_eq_top, left_top_eq, Chain.radius]

end

/-! ## Offsets of the left stretch in all cases -/

/-- The offset of the base of the left stretch. -/
noncomputable def lOff : ℕ :=
  dOf J.whole.model.W.n (6 + J.whole.tpos J.m₁) (6 + J.whole.tpos (J.m₁ + 2 * J.m₂))

/-- **The offset of the left base**: `2 m₂` when the second copy of `v` comes before the end of
the tour of `C`, else `2 m₂ + 7` (the box block of `C` is passed in between). -/
theorem lOff_eq : lOff J = if J.whole.tpos J.m₁ + 2 * J.m₂ < 2 * J.whole.m then 2 * J.m₂
    else 2 * J.m₂ + 7 := by
  have hτ := tpos_lt J.whole J.m₁
  have_hm
  have h1 := J.one_le_m₁
  unfold lOff dOf
  rw [tpos_second J, cm_n J.whole]
  split_ifs with h
  · rwd [Nat.mod_eq_of_lt h, show 6 + (J.whole.tpos J.m₁ + 2 * J.m₂) + (2 * J.whole.m + 7) -
      (6 + J.whole.tpos J.m₁) = 2 * J.m₂ + (2 * J.whole.m + 7) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt]
  · rwd [show (J.whole.tpos J.m₁ + 2 * J.m₂) % (2 * J.whole.m) =
        J.whole.tpos J.m₁ + 2 * J.m₂ - 2 * J.whole.m by
        rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt], show 6 + (J.whole.tpos J.m₁ + 2 * J.m₂ - 2 * J.whole.m) + (2 * J.whole.m + 7) -
        (6 + J.whole.tpos J.m₁) = 2 * J.m₂ + 7 by omega, Nat.mod_eq_of_lt]

/-- The left stretch fits after its base offset. -/
theorem lOff_add_llen : lOff J + llen J ≤ J.whole.model.W.n := by
  have hτ := tpos_lt J.whole J.m₁
  have_hm
  rw [lOff_eq, cm_n J.whole]
  unfold llen
  rw [tpos_second J]
  by_cases h : J.whole.tpos J.m₁ + 2 * J.m₂ < 2 * J.whole.m
  · grind
  · have e : (J.whole.tpos J.m₁ + 2 * J.m₂) % (2 * J.whole.m) =
        J.whole.tpos J.m₁ + 2 * J.m₂ - 2 * J.whole.m := by
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
    grind

/-- `lOff = L` when the shared vertex is not the top of `C`. -/
theorem lOff_of_vnt (hv : VNotTop J) : lOff J = rlen J := by
  have hτ := tpos_lt J.whole J.m₁
  grind [lOff_eq, VNotTop, rlen]

/-- **Offsets of the left stretch** (all cases): the position `d` of the left stretch has offset
`lOff + d`. -/
theorem off_left_gen (hd : d < llen J) (ht : 0 ≤ t) (ht1 : t < 1) :
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
      ((((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n : ℕ)) + t) =
      (lOff J) + d + t := by
  have_hn_6
  have_hτ
  have hsum := lOff_add_llen J
  rwd [show (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n =
      (6 + J.whole.tpos J.m₁ + (lOff J + d)) % J.whole.model.W.n by
      unfold lOff
      rw [← add_assoc]
      conv_rhs => rw [← Nat.mod_add_mod, auto add_dOf (show 6 + J.whole.tpos J.m₁ < J.whole.model.W.n by omega)], off_key]
  grind

/-- **A genuine hit on the left stretch is a cut at offset `lOff + d + t`** (all cases; see
`cut_of_genuine`). -/
theorem cut_of_genuine_gen (hP : J.P.Simple)
 (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ) (hhit : J.whole.hitParam a σ = τ)
 (hd : d < lL1 J + lL2 J) (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ
      ((6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n) t) :
    J.whole.model.W.SideAttach (J.whole.shoot a σ)
        ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n) t ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
        ((((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n : ℕ)) + t) =
        (lOff J) + d + t := by
  refine ⟨?_, ?_⟩
  · unfold Chain.shoot
    rw [hhit]
    exact auto attach_whole_of_arrival J
  · exact off_left_gen J (by grind [llen, lL2, lL1]) hA.2.1 hA.2.2.1

/-! ## Detection on the box block of `C` (`¬ VNotTop`) -/

/-- **Offsets of the box block of `C`**: the position `(2m + 6 + d, t)` has offset
`2m - τ + d + t`. -/
theorem off_box_pos (hd : d < 7) (ht : 0 ≤ t) (ht1 : t < 1) :
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
      ((((2 * J.whole.m + 6 + d) % J.whole.model.W.n : ℕ)) + t) =
      ((2 * J.whole.m - J.whole.tpos J.m₁ : ℕ)) + d + t := by
  have_hn_6
  have hg : 6 + J.whole.tpos J.m₁ < J.whole.model.W.n := by omega
  rwd [show 2 * J.whole.m + 6 + d = 6 + J.whole.tpos J.m₁ + (2 * J.whole.m - J.whole.tpos J.m₁ + d)
    by omega, off_key]
  grind

/-- **Soundness on the box block**: a detection hit arriving at a position of the box block of the
model of `C₁` (not its first vertex) gives the piece attached at the corresponding position of
the box block of `C`. -/
theorem attach_box_of_arrival (hv : ¬ VNotTop J)
    (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ) (hd : d < 7)
    (hsec : t = 0 → 1 ≤ d)
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ
      ((2 * J.left.m + 6 + d) % J.left.model.W.n) t) :
    J.whole.model.W.SideAttach (Chazelle.segment a (rayPt a σ τ))
      ((2 * J.whole.m + 6 + d) % J.whole.model.W.n) t := by
  exact ((box_agree J hv).sideAttach_iff (by rw [cm_n]; omega) (by rw [cm_n]; omega) hd hsec _).2 (auto attach_left_of_arrival)

/-- **Completeness on the box block**: a shot of `C` (free, from a point not above the top of
`C₁`) whose chord is attached at a position of the box block of `C` (not its first vertex) at its
first hit is genuine in the model of `C₁`, arriving at the corresponding position of its box
block. -/
theorem genuine_of_attach_box (hP : J.P.Simple) (hv : ¬ VNotTop J)
 (ha₁ : a.2 ≤ J.left.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hfree : J.whole.FreeAt a σ) (hd : d < 7) (hsec : t = 0 → 1 ≤ d)
    (hA : J.whole.model.W.SideAttach (J.whole.shoot a σ)
      ((2 * J.whole.m + 6 + d) % J.whole.model.W.n) t)
    (hend : J.whole.model.W.sidePt
      ((2 * J.whole.m + 6 + d) % J.whole.model.W.n) t =
        rayPt a σ (J.whole.hitParam a σ)) :
    Genuine J.left a σ (J.whole.hitParam a σ) ∧
      Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ
        ((2 * J.left.m + 6 + d) % J.left.model.W.n) t := by
  have hB := box_agree J hv
  set T := J.whole.hitParam a σ with hT
  obtain ⟨hT0, -, hdom⟩ := Merge.hit_of_freeAt J.whole (ha₁.trans J.left_top_le) hσ hfree
  have hA₁ := (hB.sideAttach_iff (by rw [cm_n]; omega) (by rw [cm_n]; omega) hd hsec _).1 hA
  have hpt : J.left.model.W.sidePt
      ((2 * J.left.m + 6 + d) % J.left.model.W.n) t = rayPt a σ T := by
    rw [← hB.sidePt_eq hd t]; omega
  refine ⟨⟨hT0, fun s h0 h1 => auto dom_left J (hdom s h0 h1), ?_⟩, ?_⟩
  · rw [← hpt]
    exact (corr_left0 J hP (empty_subset _) finite_empty).hM₂.trace _ hA₁.1 t hA₁.2.1 hA₁.2.2.1.le
  · refine ⟨hA₁.1, hA₁.2.1, hA₁.2.2.1, hpt, ?_⟩
    obtain ⟨r, hr, hnear⟩ := hA₁.2.2.2.2
    set_s_2
    have hne : rayPt (rayPt a σ T) (-σ) s ≠ rayPt a σ T := by
      intro h
      have := congrArg Prod.fst h
      grind
    have hdist : dist (rayPt (rayPt a σ T) (-σ) s) (rayPt a σ T) < r := by
      rw [auto dist_rayPt _ _ hs0.le]; omega
    have hl := hnear _ (show rayPt (rayPt a σ T) (-σ) s ∈ J.whole.shoot a σ by
        unfold_shoot
        exact Geometry.lerp_mem_segment _ _ (by apply div_nonneg <;> linarith)
          (by rw [div_le_one hT0]; linarith)) (by rwa [hpt]) (by rwa [hpt])
    have := (sideLeft_rayPt_iff _ _ t (-σ) hs0 one_pos).1 (show sideLeft J.left.model.W ((2 * J.left.m + 6 + d) % J.left.model.W.n) t
        (rayPt (J.left.model.W.sidePt
          ((2 * J.left.m + 6 + d) % J.left.model.W.n) t) (-σ) s) by
        grind)
    grind

/-- **A genuine hit on the box block is a cut** of `F` at the corresponding position of the box
block of `C`, at the offset `2m - τ + d + t`. -/
theorem cut_of_genuine_box (hv : ¬ VNotTop J)
 (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ) (hhit : J.whole.hitParam a σ = τ)
 (hd : d < 7) (hsec : t = 0 → 1 ≤ d)
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ
      ((2 * J.left.m + 6 + d) % J.left.model.W.n) t) :
    J.whole.model.W.SideAttach (J.whole.shoot a σ)
        ((2 * J.whole.m + 6 + d) % J.whole.model.W.n) t ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
        ((((2 * J.whole.m + 6 + d) % J.whole.model.W.n : ℕ)) + t) =
        ((2 * J.whole.m - J.whole.tpos J.m₁ : ℕ)) + d + t := by
  refine ⟨?_, off_box_pos J hd hA.2.1 hA.2.2.1⟩
  grind [attach_box_of_arrival, Chain.shoot]
