module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine3
public import Chazelle.Core.SweepWalkL
public import Chazelle.Core.SweepLabelJL0

/-!
# The sweep (WP-D), part 20: the abstract machine, detection shots in the model of `C`

A detection shot is made in the model of `C₁` from an endpoint `a` of a chord `c ∈ S₂`, along `c`.
This file connects a genuine hit of such a shot (`Genuine`, `SweepDetect2`) with the attachment of
the fused piece from `a` in the model of `C` (the event of the sweep):

* `rlen_add_llen`, `base_left`, `off_left`: the left stretch starts where the right stretch ends and
  fills the rest of the walk of `C`; offsets of its positions;
* `fused_of_genuine` (**soundness**): a genuine hit in the model of `C₁` before the far end of `c`
  is the first hit in `C`, so the piece from `a` to the hit is the fused chord of `F₂⁺` from `a`,
  inside `c`;
* `attach_left_of_arrival`, `attach_whole_of_arrival`: the piece is attached at the arrival
  position of the hit, in the model of `C₁` and (through the left correspondence) of `C`;
* `genuine_of_attach` (**completeness**): conversely, a fused chord from `a` attached at a position
  of the left stretch of `C` is a genuine hit in the model of `C₁`, arriving at the corresponding
  position.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open WalkEmbed

namespace Sweep

section Machine

variable {a : Point} {σ τ t : ℝ} {p d : ℕ}

variable (J : Merge.Junction)

/-- The tour position of the second copy of the shared vertex. -/
theorem tpos_second : J.whole.tpos (J.m₁ + 2 * J.m₂) =
    (J.whole.tpos J.m₁ + 2 * J.m₂) % (2 * J.whole.m) := by
  unfold Chain.tpos
  have hb := bS_le J.whole
  grind

/-- **The shared vertex is not the top of `C`** (arithmetic form): neither copy of the shared vertex
is at the ends of the tour.  (When it is, the box block of `C` lies between the two stretches.) -/
def VNotTop : Prop :=
  0 < J.whole.tpos J.m₁ ∧ J.whole.tpos J.m₁ + 2 * J.m₂ ≠ 2 * J.whole.m

set_option hygiene false

local macro "rw_m" : tactic => `(tactic| (
    rw [show J.whole.m = J.m₁ + J.m₂ from rfl] at h1 hv2 ⊢
    by_cases hc : J.whole.tpos J.m₁ + 2 * J.m₂ < 2 * (J.m₁ + J.m₂)))

section
variable (hv : VNotTop J)
include hv

/-- The two stretches fill the walk of `C` (the shared vertex is not the top of `C`). -/
theorem rlen_add_llen : rlen J + llen J = J.whole.model.W.n := by
  have h1 := tpos_lt J.whole J.m₁
  obtain ⟨hv1, hv2⟩ := hv
  rw [show J.whole.model.W.n = 2 * J.whole.m + 7 from J.whole.sideWalk_n J.whole.sideBeta]
  unfold rlen llen
  rw [tpos_second J]
  rw_m
  · rw [Nat.mod_eq_of_lt hc]
    grind
  · rwd [show J.whole.tpos J.m₁ + 2 * J.m₂ = (J.whole.tpos J.m₁ + 2 * J.m₂ - 2 * (J.m₁ + J.m₂)) +
      2 * (J.m₁ + J.m₂) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
    grind

/-- The left stretch starts where the right stretch ends (the shared vertex is not the top of
`C`). -/
theorem base_left :
    (6 + J.whole.tpos J.m₁ + rlen J) % J.whole.model.W.n =
      6 + J.whole.tpos (J.m₁ + 2 * J.m₂) := by
  have h1 := tpos_lt J.whole J.m₁
  obtain ⟨hv1, hv2⟩ := hv
  rw [show J.whole.model.W.n = 2 * J.whole.m + 7 from J.whole.sideWalk_n J.whole.sideBeta, tpos_second J]
  unfold rlen
  rw_m
  · rw [Nat.mod_eq_of_lt hc, auto ite_eq_right, auto Nat.mod_eq_of_lt]; ring
  · rwd [ite_eq_left, show J.whole.tpos J.m₁ + 2 * J.m₂ = (J.whole.tpos J.m₁ + 2 * J.m₂ -
      2 * (J.m₁ + J.m₂)) + 2 * (J.m₁ + J.m₂) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show J.whole.tpos J.m₁ + 2 * J.m₂ - 2 * (J.m₁ + J.m₂) < 2 * (J.m₁ + J.m₂)
        by omega)]
    rwd [show 6 + J.whole.tpos J.m₁ + (2 * J.m₂ + 7) = (6 + (J.whole.tpos J.m₁ + 2 * J.m₂ -
        2 * (J.m₁ + J.m₂))) + (2 * (J.m₁ + J.m₂) + 7) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt]

end

/-! ## Soundness: a genuine hit is a fused chord -/

/-- **The piece is attached at the arrival position** (model of `C₁`). -/
theorem attach_left_of_arrival {C : Chain} (hσ : σ = 1 ∨ σ = -1)
    (hτ : 0 < τ) (hA : Arrival C.model.W (rayPt a σ τ) σ p t) :
    C.model.W.SideAttach (Chazelle.segment a (rayPt a σ τ)) p t := by
  obtain ⟨hp, ht0, ht1, hpt, hsec⟩ := hA
  refine ⟨hp, ht0, ht1, by rw [hpt]; exact Geometry.right_mem_segment _ _, τ, hτ,
    fun x hx hxw _ => ?_⟩
  rw [hpt] at hxw
  obtain ⟨u, hu0, hu1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
  have hu1' : u < 1 := by
    grind
  rw [show lerp a (rayPt a σ τ) u = rayPt (rayPt a σ τ) (-σ) (τ * (1 - u)) by
      grind]
  have := (sideLeft_rayPt_iff _ p t (-σ) one_pos (show 0 < τ * (1 - u) by nlinarith)).1 (show sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) (-σ) 1) by
      grind)
  grind

/-- **The piece is attached at the corresponding position of `C`** (left correspondence, away from
its base and its split vertex). -/
theorem attach_whole_of_arrival (hP : J.P.Simple)
    (hσ : σ = 1 ∨ σ = -1) (hτ : 0 < τ) (hd : d < lL1 J + lL2 J)
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ
      ((6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n) t) :
    J.whole.model.W.SideAttach (Chazelle.segment a (rayPt a σ τ))
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n) t := ((corr_left0 J hP (empty_subset _) finite_empty).attach_iff hd hsec _).2 (attach_left_of_arrival hσ hτ hA)

/-! ## Completeness: a fused chord is a genuine hit -/

/-- **A fused chord attached on the left stretch is a genuine detection hit**: if the direction
`σ` is free for `C` at `a` (not above the top of `C₁`) and the chord `shoot J.whole a σ` is attached
at a position of the left stretch of `C` (away from its base and split vertex), then the shot from
`a` in the model of `C₁` is genuine at the first hit of `C`, and arrives at the corresponding
position. -/
theorem genuine_of_attach (hP : J.P.Simple)
    (ha₁ : a.2 ≤ J.left.top.2) (hσ : σ = 1 ∨ σ = -1) (hfree : J.whole.FreeAt a σ)
 (hd : d < lL1 J + lL2 J) (hsec : t = 0 → d ≠ 0 ∧ d ≠ lL1 J)
    (hA : J.whole.model.W.SideAttach (J.whole.shoot a σ)
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n) t)
    (hend : J.whole.model.W.sidePt
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n) t =
        rayPt a σ (J.whole.hitParam a σ)) :
    Genuine J.left a σ (J.whole.hitParam a σ) ∧
      Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ
        ((6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n) t := by
  have_hC_5
  set T := J.whole.hitParam a σ with hT
  obtain ⟨hT0, hwD, hdom⟩ := Merge.hit_of_freeAt J.whole (ha₁.trans J.left_top_le) hσ hfree
  have hA₁ := (hC.attach_iff hd hsec _).1 hA
  have hpt : J.left.model.W.sidePt
      ((6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n) t =
        rayPt a σ T := by
    rw [← hC.sidePt_eq hd t]; omega
  refine ⟨⟨hT0, fun s h0 h1 => auto dom_left J (hdom s h0 h1), ?_⟩, ?_⟩
  · rw [← hpt]
    exact hC.hM₂.trace _ hA₁.1 t hA₁.2.1 hA₁.2.2.1.le
  · refine ⟨hA₁.1, hA₁.2.1, hA₁.2.2.1, hpt, ?_⟩
    obtain ⟨r, hr, hnear⟩ := hA₁.2.2.2.2
    set_s_2
    have hmem : rayPt (rayPt a σ T) (-σ) s ∈ J.whole.shoot a σ := by
      unfold_shoot
      exact Geometry.lerp_mem_segment _ _ (by apply div_nonneg <;> linarith)
        (by rw [div_le_one hT0]; linarith)
    have hdist : dist (rayPt (rayPt a σ T) (-σ) s) (rayPt a σ T) < r := by
      rw [auto dist_rayPt _ _ hs0.le]; grind
    have := (sideLeft_rayPt_iff _ _ t (-σ) hs0 one_pos).1 (show sideLeft J.left.model.W
        ((6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n) t
        (rayPt (J.left.model.W.sidePt
          ((6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n) t) (-σ) s) by
        grind)
    grind
