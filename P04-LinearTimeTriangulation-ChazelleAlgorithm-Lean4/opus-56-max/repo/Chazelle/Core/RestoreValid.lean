module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreShoot
public import Chazelle.Core.RestoreSearch

/-!
# WP-E, Lemma 3.2 part 3: when does a candidate ray start in the region?

Local shooting (`local_exit`) needs the ray from a candidate point to *start* in the region `R`
being split.  The search checks this with a constant number of sign tests and a scan of the exit
chords of `R`; this file proves that the checks suffice.

* `valid_inside`: the key of the position is inside an arc of `R` and the direction points into
  its left sector (`Sweep.ray_mem_region_of_arc`).
* `valid_after`: the position is a walk vertex where an arc of `R` begins, the direction is in its
  left sector, strictly counterclockwise from the next walk edge, and no exit chord of `R` runs
  along the ray.
* `valid_before`: the mirror case, an arc of `R` ending at the vertex (`ray_mem_region_before'`,
  `Sweep.ray_mem_region_before` for any key).
* The "no exit along the ray" condition comes from the chord records: `exit_avoid` shows that an
  attached chord record whose endpoint position is not the candidate vertex (with the ray
  leaving that endpoint along the chord) does not contain the initial part of the ray;
  `touches_of_along_after`/`_before` show that a chord of the family running along the ray at
  such a vertex is an exit chord of `R`, so scanning the exits of `R` is enough.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot freeIn regionsIn TouchesIn sideLeft_zero sideCcw_smul sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (point_ext)
open Chazelle.Jordan (offset SectorSide)
open Sweep

section Valid

variable {Q : Polygon} {F : Set (Set Point)} {U c : Set Point} {p : ℕ} {a τ b l t : ℝ}

variable {M : Model}

set_option hygiene false

local macro "have_hbd" : tactic => `(tactic| (
    have hbd : 0 < min (r / 2) (s₀ * κ / K) := lt_min (half_pos hr) (by positivity)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hbd] with ε hε hε'
    have hε0 : 0 < ε := hε
    have hε1 : ε < r / 2 := hε'.2.trans_le (min_le_left _ _)
    have hε2 : ε * K < s₀ * κ := by
      have := hε'.2.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    apply hWU
    refine ⟨?_, ?_⟩))

local macro "obtain_s_8" : tactic => `(tactic| (
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
      ((hoff.and (before_eventually hp harc.1 harc.2.1 hak)).and (Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨δ, hδU, hδ⟩ := ((auto harc.2.2.2.2.2.2 _ (1 - s) (auto Nat.mod_lt)).and hs1).exists))

local macro "rw_U" : tactic => `(tactic| (
    rw [show U = M.D by
        have := Chazelle.Chain.regionsIn_empty hM.preconn hM.nonempty
        have hU' : U ∈ regionsIn M.D ∅ := hU
        grind]
    refine (hsf _ ?_ ((sideLeft_rayPt_iff _ p 0 τ one_pos hs).1 hsec)).1
    rw [mem_ball, dist_rayPt _ hτ hs.le]; grind))

local macro "obtain_s₀" : tactic => `(tactic| (
    obtain ⟨s₀, hs₀c, hs₀⟩ := (hfr.and_eventually (Ioo_mem_nhdsGT (half_pos hr))).exists
    have hs₀0 : 0 < s₀ := hs₀.1
    refine ⟨rayPt (M.W.sidePt p 0) τ s₀, ⟨hs₀c, ?_⟩, ?_⟩))

local macro "have_hsecv_2" : tactic => `(tactic| (
    have hsecv : ∀ x, sideLeft M.W p 0 x ↔ sideCcw (b' - v) (x - v) (a - v) :=
      fun x => sideLeft_zero _ _ _))

local macro "refine_hsf" : tactic => `(tactic| (
    refine (hsf _ ?_ ((sideLeft_rayPt_iff _ p 0 τ one_pos hs₀0).1 hsec)).1
    rw [mem_ball, dist_rayPt _ hτ hs₀0.le]; linarith))

local macro "obtain_r_3" : tactic => `(tactic| (
    obtain ⟨r, hr, hsf⟩ := sector_free hM hFam.2.1 hFam.1 hp le_rfl one_pos))

local macro "by_contra_hfr" : tactic => `(tactic| (
    by_contra hfr
    rw [Filter.not_eventually] at hfr
    simp only [not_not] at hfr))

/-- **The ray leaving a cut vertex on the side of the previous edge** starts in the region of the
arc ending at the vertex (`Sweep.ray_mem_region_before` for any key). -/
theorem ray_mem_region_before' (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
 (harc : M.IsArc F U a (p + 0)) (hc : c ∈ F)
    (hA : M.W.SideAttach c p 0) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hnot : ∀ c ∈ F, M.W.SideAttach c p 0 → ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c)
    (hcross : 0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p)) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ U := by
  obtain_r
  obtain_s_8
  have hsub := subset_region hU hHc (fun x hx => by
      grind) hδ.1 (by
      rw [one_mul, show M.W.vtx p = M.W.vtx (((p + M.W.n - 1) % M.W.n + 1) % M.W.n) by
          rw [prev_succ_mod hp]]; exact hδU)
  have_hwv_2
  filter_upwards_self_mem_nhdsWithin_4
  grind

theorem sideCross_pair (u : Point) (a b : ℝ) : sideCross u ((a, b)) = u.1 * b - u.2 * a :=
  rfl

theorem sideCross_pair_left (a b : ℝ) (u : Point) :
    sideCross ((a, b)) u = a * u.2 - b * u.1 := rfl

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite) (hU : U ∈ M.regions F)
  (hp : p < M.W.n)
include hM hF hfin hU hp

/-- **A chord running along the ray at the start of an arc is an exit chord.**  At a walk vertex
where an arc of `U` begins, if the direction `τ` is in the left sector strictly counterclockwise
from the next walk edge, a chord of the family containing ray points arbitrarily close to the
vertex touches `U`. -/
theorem touches_of_along_after
    (harc : M.IsArc F U (p + 0) b) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hcross : 0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((τ, 0)))
 (hc : c ∈ F) (hfr : ∃ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ c) :
    TouchesIn M.D c U := by
  obtain_r_2
  have hne := hM.nd p hp
  have_hwv_2
  set v := M.W.vtx p with hv
  set_a_2
  set b' := M.W.vtx ((p + 1) % M.W.n) with hb
  have hκ0 : 0 < -((b' - v).2 * τ) := by
    grind [sideCross]
  set A : Point := ((τ, 0) : Point) with hAdef
  have_hsecv_2
  set Wg := ball v r ∩ {x | sideLeftOf (v + A) v b' x} with hWg
  have hWsec : ∀ x ∈ Wg, sideCcw (b' - v) (x - v) A := fun x hx => by
    have : sideLeftOf (v + A) v b' x := hx.2
    rwa [sideLeftOf_iff, add_sub_cancel_left] at this
  obtain ⟨hS1, hHc, hoff⟩ := auto Chazelle.Chain.sideSector (by
      intro h
      have := congrArg Prod.fst h
      simp only [Prod.fst_add, hAdef, add_eq_left] at this
      grind) _ hr (show ∀ x ∈ ball v r, x ∈ (freeIn M.D F)ᶜ → ¬ sideLeftOf (v + A) v b' x by
      intro x hx hxS hxW
      obtain ⟨hxD, hxc⟩ := auto hsf x _ ((fun x hx =>
          (hsecv x).2 (Chazelle.Chain.sideCcw_sub_left (sub_ne_zero.2 (by grind)) (by
            have := (hsecv _).1 hsec
            rwa [hwv, rayPt_sub, one_smul] at this) (hWsec x hx))) x (by grind))
      apply hxS
      refine ⟨hxD, ?_⟩
      rintro ⟨c', hc', hxc'⟩
      rcases auto hWsec x with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [hAdef, sideCross_pair, Prod.snd_sub, (hM.sys F hF hfin).snd_eq hc' hxc' (show v ∈ c' by have := (hxc c' hc' hxc').2.2.2.1; grind), sub_self] at h; grind
      all_goals grind)
  obtain_hkb
  have hWU : Wg ⊆ U :=
    subset_region hU hHc (fun x hx => by grind) hδ.2 (by rwa [one_mul])
  -- a point of the chord on the ray, close to the vertex
  obtain_s₀
  · refine_hsf
  · rw [hwv]
    set κ := -((b' - v).2 * τ) with hκ
    set K := |(b' - v).1| + 1 with hK
    refine mem_closure_of_tendsto (show Tendsto (fun ε : ℝ => ((v.1 + τ * s₀, v.2 - τ * ε) : Point)) (𝓝[>] 0)
        (𝓝 (rayPt v τ s₀)) by
        have := (show Continuous (fun ε : ℝ => ((v.1 + τ * s₀, v.2 - τ * ε) : Point)) by fun_prop).tendsto 0
        rw [show ((v.1 + τ * s₀, v.2 - τ * 0) : Point) = rayPt v τ s₀ from (by grind)] at this
        exact this.mono_left nhdsWithin_le_nhds) ?_
    have_hbd
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      rcases hτ with rfl | rfl
      · constructor
        · rw [show v.1 + 1 * s₀ - v.1 = s₀ by ring, abs_of_pos hs₀0]; linarith
        · rw [show v.2 - 1 * ε - v.2 = -ε by ring, abs_neg, abs_of_pos hε0]; linarith
      · constructor
        · rw [show v.1 + -1 * s₀ - v.1 = -s₀ by ring, abs_neg, abs_of_pos hs₀0]; linarith
        · rw [show v.2 - -1 * ε - v.2 = ε by ring, abs_of_pos hε0]; linarith
    · show sideLeftOf (v + A) v b' _
      rw [sideLeftOf_iff, add_sub_cancel_left, show ((v.1 + τ * s₀, v.2 - τ * ε) : Point) - v = ((τ * s₀, -(τ * ε)) : Point) by
          ext <;> simp]
      left
      have q1 := mul_le_mul_of_nonneg_left (le_abs_self (b' - v).1) hε0.le
      have q2 := mul_le_mul_of_nonneg_left (neg_abs_le (b' - v).1) hε0.le
      refine ⟨hcross, ?_, ?_⟩
      · rw [sideCross_pair]
        rcases_hτ
      · rw [hAdef, sideCross_pair]
        rcases hτ with rfl | rfl <;> simp <;> linarith

/-- **A chord running along the ray at the end of an arc is an exit chord** (mirror of
`touches_of_along_after`: the direction is strictly clockwise from the previous walk edge). -/
theorem touches_of_along_before
    (harc : M.IsArc F U l (p + 0)) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hcross : 0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p))
 (hc : c ∈ F) (hfr : ∃ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ c) :
    TouchesIn M.D c U := by
  obtain_r_2
  have hne := hM.nd p hp
  have_hwv_2
  set v := M.W.vtx p with hv
  set_a_2
  set b' := M.W.vtx ((p + 1) % M.W.n) with hb
  have hav : a ≠ v := by
    have_hM_3
    rwa [prev_succ_mod hp] at this
  have hκ0 : 0 < τ * (a - v).2 := by
    grind [sideCross_pair_left]
  set A : Point := ((τ, 0) : Point) with hAdef
  have hAne : A ≠ 0 := by
    intro h
    have := congrArg Prod.fst h
    simp only [hAdef, Prod.fst_zero] at this
    grind
  have_hsecv_2
  set Wg := ball v r ∩ {x | sideLeftOf a v (v + A) x} with hWg
  have hWsec : ∀ x ∈ Wg, sideCcw A (x - v) (a - v) := fun x hx => by
    have : sideLeftOf a v (v + A) x := hx.2
    rwa [sideLeftOf_iff, add_sub_cancel_left] at this
  obtain ⟨hS1, hHc, hoff⟩ := auto Chazelle.Chain.sideSector hav _ hr (show ∀ x ∈ ball v r, x ∈ (freeIn M.D F)ᶜ → ¬ sideLeftOf a v (v + A) x by
      intro x hx hxS hxW
      obtain ⟨hxD, hxc⟩ := auto hsf x _ ((fun x hx =>
          (hsecv x).2 (Chazelle.Chain.sideCcw_sub_right (sub_ne_zero.2 (by grind)) hAne (sub_ne_zero.2 hav) (by
            have := (hsecv _).1 hsec
            rwa [hwv, rayPt_sub, one_smul] at this) (hWsec x hx))) x ⟨hx, hxW⟩)
      apply hxS
      refine ⟨hxD, ?_⟩
      rintro ⟨c', hc', hxc'⟩
      rcases hWsec x ⟨hx, hxW⟩ with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [hAdef, sideCross_pair_left, Prod.snd_sub, (hM.sys F hF hfin).snd_eq hc' hxc' (show v ∈ c' by have := (hxc c' hc' hxc').2.2.2.1; grind), sub_self] at h; grind
      all_goals grind)
  obtain ⟨-, -, hak⟩ := WalkAx.arc_cuts ⟨c, hc⟩ harc
  obtain_s_8
  have hWU : Wg ⊆ U :=
    subset_region hU hHc (fun x hx => by grind) hδ.1 (by
      rw [one_mul, show v = M.W.vtx (((p + M.W.n - 1) % M.W.n + 1) % M.W.n) by
          rw [prev_succ_mod hp]]; exact hδU)
  obtain_s₀
  · refine_hsf
  · rw [hwv]
    set κ := τ * (a - v).2 with hκ
    set K := |(a - v).1| + 1 with hK
    refine mem_closure_of_tendsto (show Tendsto (fun ε : ℝ => ((v.1 + τ * s₀, v.2 + τ * ε) : Point)) (𝓝[>] 0)
        (𝓝 (rayPt v τ s₀)) by
        have := (show Continuous (fun ε : ℝ => ((v.1 + τ * s₀, v.2 + τ * ε) : Point)) by fun_prop).tendsto 0
        rw [show ((v.1 + τ * s₀, v.2 + τ * 0) : Point) = rayPt v τ s₀ from (by grind)] at this
        exact this.mono_left nhdsWithin_le_nhds) ?_
    have_hbd
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      rcases hτ with rfl | rfl
      · constructor
        · rw [show v.1 + 1 * s₀ - v.1 = s₀ by ring, abs_of_pos hs₀0]; linarith
        · rw [show v.2 + 1 * ε - v.2 = ε by ring, abs_of_pos hε0]; linarith
      · constructor
        · rw [show v.1 + -1 * s₀ - v.1 = -s₀ by ring, abs_neg, abs_of_pos hs₀0]; linarith
        · rw [show v.2 + -1 * ε - v.2 = -ε by ring, abs_neg, abs_of_pos hε0]; linarith
    · show sideLeftOf a v (v + A) _
      rw [sideLeftOf_iff, add_sub_cancel_left, show ((v.1 + τ * s₀, v.2 + τ * ε) : Point) - v = ((τ * s₀, τ * ε) : Point) by
          ext <;> simp]
      left
      have q1 := mul_le_mul_of_nonneg_left (le_abs_self (a - v).1) hε0.le
      have q2 := mul_le_mul_of_nonneg_left (neg_abs_le (a - v).1) hε0.le
      refine ⟨hcross, ?_, ?_⟩
      · rw [hAdef, sideCross_pair_left]
        rcases hτ with rfl | rfl <;> simp <;> linarith
      · rw [sideCross_pair_left]
        rcases_hτ

end

/-- A chord of the family attached at a walk vertex is attached at the position of the vertex
when some chord is attached at its key. -/
theorem attach_of_cut (hk : M.IsCut F (p + 0)) :
    ∃ c ∈ F, M.W.SideAttach c p 0 := by
  obtain ⟨c, hc, p', t', hA', hkey⟩ := hk
  obtain ⟨hpp⟩ := sideKey_inj le_rfl one_pos hA'.2.1 hA'.2.2.1 hkey
  grind

section
variable (hGM : M.GoodModel) (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
include hGM hFam hU hp

/-- **Validity at the start of an arc.** -/
theorem valid_after
    (harc : M.IsArc F U (p + 0) b) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hcross : 0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((τ, 0)))
    (hex : ∀ c ∈ F, TouchesIn M.D c U →
      ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ U := by
  have hM := walkAx_of_goodModel hGM
  rcases F.eq_empty_or_nonempty with rfl | hne
  · -- the empty family: the region is the domain
    obtain_r_3
    filter_upwards_self_mem_nhdsWithin_4
    rw_U
  · obtain ⟨hk, -⟩ := WalkAx.arc_cuts hne harc
    obtain ⟨c, hc, hA⟩ := attach_of_cut hk
    refine ray_mem_region_after hGM hFam hU hp harc hc hA hτ hsec ?_ hcross
    intro c' hc' _
    by_contra_hfr
    obtain ⟨s⟩ := (hfr.and_eventually (hex c' hc' (auto touches_of_along_after hM hFam.2.1 hFam.1))).exists
    grind

/-- **Validity at the end of an arc.** -/
theorem valid_before
    (harc : M.IsArc F U l (p + 0)) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hcross : 0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p))
    (hex : ∀ c ∈ F, TouchesIn M.D c U →
      ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ U := by
  have hM := walkAx_of_goodModel hGM
  rcases F.eq_empty_or_nonempty with rfl | hne
  · obtain_r_3
    filter_upwards_self_mem_nhdsWithin_4
    rw_U
  · obtain ⟨-, hk, -⟩ := WalkAx.arc_cuts hne harc
    obtain ⟨c, hc, hA⟩ := attach_of_cut hk
    refine ray_mem_region_before' hGM hFam hU hp harc hc hA hτ hsec ?_ hcross
    intro c' hc' _
    by_contra_hfr
    obtain ⟨s⟩ := (hfr.and_eventually (hex c' hc' (auto touches_of_along_before hM hFam.2.1 hFam.1))).exists
    grind

/-- **Validity inside an arc.** -/
theorem valid_inside
    (ht : 0 ≤ t) (ht1 : t < 1) (harc : M.IsArc F U a b)
    (hin : sideInArc a b (p + t)) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) τ 1)) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ U :=
  ray_mem_region_of_arc hGM hFam hU hp ht ht1 harc hin hτ hsec

end

/-- **The exit scan.**  An attached chord record whose left end is not the walk vertex `(p, 0)`
(for `τ = 1`), or whose right end is not (for `τ = -1`), contains no ray points arbitrarily
close to the vertex, when the ray leaves the vertex into its left sector. -/
theorem exit_avoid (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) {cr : CRec} (hcF : cr.toSet M Q ∈ F) (hat : cr.Attached M Q)
 (hp : p < M.W.n) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hL : τ = 1 → ¬ (cr.lp = p ∧ M.param Q cr.lpos = 0))
    (hR : τ = -1 → ¬ (cr.rp = p ∧ M.param Q cr.rpos = 0)) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ cr.toSet M Q := by
  have hM := walkAx_of_goodModel hGM
  obtain_r_3
  by_contra_hfr
  obtain ⟨s, hsc, hs⟩ := (hfr.and_eventually (Ioo_mem_nhdsGT hr)).exists
  have hA := auto (hsf _ (by rw [mem_ball, dist_rayPt _ hτ hs.1.le]; grind) ((sideLeft_rayPt_iff _ p 0 τ one_pos hs.1).1 hsec)).2
  have hadm := hFam.2.1 hcF
  set v := M.W.sidePt p 0 with hv
  -- the vertex is an end of the chord: its left end if `τ = 1`, its right end if `τ = -1`
  have hvc : v ∈ cr.toSet M Q := hA.2.2.2.1
  have hvD : v ∉ M.D := hM.trace p hp 0 le_rfl zero_le_one
  obtain ⟨hL1, hL2⟩ := hat
  have hlmem := hL1.2.2.2.1
  have hrmem := hL2.2.2.2.1
  obtain ⟨y, xa, xb, hH, hcr⟩ := adm_hchord hGM hadm
  have hts : cr.toSet M Q =
      Visibility.hseg (Q.vtx cr.h).2 (M.pos Q cr.lpos).1 (M.pos Q cr.rpos).1 := rfl
  have hxy : ∀ z ∈ cr.toSet M Q, z.2 = y ∧ xa ≤ z.1 ∧ z.1 ≤ xb := fun z hz => by
    grind [Visibility.hseg]
  have hend : ∀ z ∈ cr.toSet M Q, z ∉ M.D → z = ((xa, y) : Point) ∨ z = ((xb, y) : Point) := by
    intro z hz hzD
    obtain ⟨hzy, hz1, hz2⟩ := hxy z hz
    rcases hz1.lt_or_eq with h1 | h1
    · rcases hz2.lt_or_eq with h2 | h2
      · exfalso; apply hzD
        have := hH.open_mem z.1 h1 h2
        grind
      grind
    grind
  have hmemA : ((xa, y) : Point) ∈ cr.toSet M Q := by
    grind [Visibility.hseg]
  have hmemB : ((xb, y) : Point) ∈ cr.toSet M Q := by
    grind [Visibility.hseg]
  have_epl
  have hsx := (hxy _ hsc).2
  simp only [rayPt_fst] at hsx
  rcases hτ with rfl | rfl
  · have hu := attach_unique hM hadm hA hL1 ((show v = ((xa, y) : Point) by
        grind).trans (show M.W.sidePt cr.lp (M.param Q cr.lpos) = ((xa, y) : Point) by
        grind [Visibility.hseg]).symm)
    grind
  · have hu := attach_unique hM hadm hA hL2 ((show v = ((xb, y) : Point) by
        grind).trans (show M.W.sidePt cr.rp (M.param Q cr.rpos) = ((xb, y) : Point) by
        grind [Visibility.hseg]).symm)
    grind
