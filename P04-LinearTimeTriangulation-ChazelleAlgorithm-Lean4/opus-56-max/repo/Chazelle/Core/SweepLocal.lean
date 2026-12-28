module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepHit
public import Chazelle.Core.WalkEmbed

/-!
# The sweep (WP-D), part 2: local shooting

**Local shooting** (p. 502): a point `z` whose horizontal ray starts inside a region `U` of a
submap sees a point of one of the arcs of `U`.  So the first hit of the ray on the boundary of the
domain is the earliest of the first hits on the arcs of `U`, each of which one call of the ray
shooter (`ShooterOK`) answers: this is how the sweep answers every query, in the model of `C₁`
and in the model of `C₂` (tests (i), (ii) and the local shooting of pp. 502–507).

## Generic part (any good model)

* `sector_free`: near a walk position, the points of its open left sector are in the domain, and
  the only chords of a finite admissible family through them are attached at that position.
* `hit_mem_arcSet`: if the points of a horizontal ray approaching a walk position from inside its
  left sector lie in the region `U`, then the point of the position lies on (the closure of) an
  arc of `U` (`Model.arcSet`).  Four cases: inside a walk edge or at a walk vertex, with or
  without a chord of the family attached at the position (then the key is the end of an arc).
* `ray_mem_region_of_arc`, `ray_mem_region_after`, `ray_mem_region_before` (with `sub_sector`):
  conversely, the ray *leaving* a walk position into its left sector starts in the region of the
  arc around the position's key (non-cut key), or, at a cut walk vertex whose chords avoid the
  ray, in the region of the arc beginning (the ray turns counterclockwise from the next walk edge)
  or ending (clockwise from the previous walk edge) there.  This is what double identification
  (`LocateSpec`) gives a query in its own chain.

## Chain models

* `ray_subset_region`: in the chain model, a ray whose initial part is in a region `U` stays in
  `U` up to its first hit (regions are closed under visibility).
* `local_shoot`: the first-hit point of such a ray lies on an arc of `U`
  (coverage of the hit point by a walk position: `Chain.sideSees_chordEnd`).
* `arcSet_subset_compl_dom`: arcs are outside the domain.
* `firstHit_arcs`: **the first hit on the union of the arcs of `U` is the first hit of the
  chain** — the correctness of local shooting through the ray shooter.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot freeIn regionsIn sideLeft_edge sideLeft_zero sideLeft_not_self sideKey_inj sideCcw_smul)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)
open Chazelle.Jordan (offset SectorSide)

namespace Sweep

/-! ## Rays and sectors -/

variable {s s' t a b l r τ σ T : ℝ} {F : Set (Set Point)} {p n : ℕ} {D U H c : Set Point}
  {x B A z : Point} {Q : Polygon}

/-- The displacement of a ray point is a positive multiple of the direction. -/
theorem rayPt_sub (w : Point) (τ s : ℝ) : rayPt w τ s - w = s • ((τ, 0) : Point) := by
  apply point_ext <;> simp [rayPt]; ring

/-- A left sector is a cone: if one point of a horizontal ray from the point of a position is in
it, every point of the ray is. -/
theorem sideLeft_rayPt_iff (W : Polygon) (p : ℕ) (t : ℝ) (τ : ℝ) (hs : 0 < s)
    (hs' : 0 < s') :
    sideLeft W p t (rayPt (W.sidePt p t) τ s) ↔ sideLeft W p t (rayPt (W.sidePt p t) τ s') := by
  unfold sideLeft sideLeftOf
  rw [rayPt_sub, rayPt_sub, sideCcw_smul hs, sideCcw_smul hs']

/-! ## The sector near a position -/

section Generic

variable {M : Model}

/-- **The sector near a position is free except for the chords attached there.**  Near the point
of a walk position, the points of its open left sector are in the domain, and a chord of a finite
admissible family through such a point is attached at that position. -/
theorem sector_free (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hp : p < M.W.n) (ht : 0 ≤ t) (ht1 : t < 1) :
    ∃ r > 0, ∀ x ∈ ball (M.W.sidePt p t) r, sideLeft M.W p t x →
      x ∈ M.D ∧ ∀ c ∈ F, x ∈ c → M.W.SideAttach c p t := by
  obtain ⟨r₀, hr₀, hcl⟩ := hM.clean p hp t ht ht1
  set_w
  have hwD : w ∉ M.D := hM.trace p hp t ht ht1.le
  have hc : ∀ c ∈ F, ∀ᶠ x in 𝓝 w, sideLeft M.W p t x → x ∈ c → M.W.SideAttach c p t := by
    intro c hcF
    obtain ⟨a, b, hab, hcab, hy⟩ := hM.ends c (hF hcF)
    by_cases hwc : w ∈ c
    · have hwab : w = a ∨ w = b := by
        rw [hcab] at hwc
        obtain ⟨s⟩ := Geometry.mem_segment_iff_lerp.1 hwc
        grind
      have hWE : WalkEnd M.W c w := by
        grind
      obtain ⟨⟨p', t', hA', hpt'⟩, hdisj⟩ := hWE
      by_cases hsame : p' = p ∧ t' = t
      · obtain ⟨rfl, rfl⟩ := hsame
        exact auto Eventually.of_forall
      · obtain ⟨r₁, hr₁, h₁⟩ := auto hdisj p' p t' t hA'.1 hA'.2.1 hA'.2.2.1 hp ht ht1 _ hpt' rfl
        obtain ⟨r₂, hr₂, h₂⟩ := hA'.2.2.2.2
        filter_upwards [ball_mem_nhds w (lt_min hr₁ hr₂)] with x hx hxl hxc
        exfalso
        have hxw : x ≠ M.W.sidePt p' t' := by
          rw [hpt']
          rintro rfl
          exact sideLeft_not_self (hM.nd p hp) ht1 hxl
        have hx2 : dist x (M.W.sidePt p' t') < r₂ := by
          rw [hpt']; exact lt_of_lt_of_le hx (min_le_right _ _)
        exact auto h₁ x (ball_subset_ball (min_le_left _ _) hx)
    · filter_upwards [(show IsClosed c by rw [hcab]; exact Geometry.isClosed_segment _ _).isOpen_compl.mem_nhds hwc] with x hx _ hxc
      grind
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1 (((hfin.eventually_all).2 hc).and (ball_mem_nhds w hr₀))
  refine ⟨r, hr, fun x hx hxl => ⟨?_, fun c hc hxc => auto (hsub hx).1 c⟩⟩
  by_contra hxD
  exact hcl x (hsub hx).2 hxD hxl

end Generic

/-- A preconnected free set meeting a region lies in it. -/
theorem subset_region
    (hU : U ∈ regionsIn D F) (hH : IsPreconnected H) (hHf : H ⊆ freeIn D F)
 (hxH : x ∈ H) (hxU : x ∈ U) : H ⊆ U := by
  rw [Chazelle.Chain.regionsIn_eq_component hU hxU]
  exact hH.subset_connectedComponentIn hxH hHf

/-- A walk position whose key is in the closed arc `[a, b]` has its point in `arcSet a b`. -/
theorem mem_arcSet_of_key {M : Model} (hp : p < M.W.n) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (h : sideInArc a b (p + t) ∨ p + t = a ∨ p + t = b) :
    M.W.sidePt p t ∈ M.arcSet a b :=
  ⟨p, t, hp, ht, ht1, h, rfl⟩

/-- Keys just after a key inside an open cyclic interval are inside it. -/
theorem sideInArc_eventually_add {x : ℝ} (h : sideInArc a b x) :
    ∀ᶠ s in 𝓝[>] 0, sideInArc a b (x + s) := by
  unfold_sideInArc
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < b - x by linarith [h.2])]
      with s hs hs'
    grind
  · rcases h with h | h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      grind
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < b - x by linarith)] with s hs
      grind

/-- The keys just before the end of an interval are inside it. -/
theorem sideInArc_before_end (_hlr : l ≠ r) :
    ∀ᶠ ε in 𝓝[>] 0, sideInArc l r (r - ε) := by
  unfold sideInArc
  split_ifs with h
  · filter_upwards_self_mem_nhdsWithin_3
  · filter_upwards_self_mem_nhdsWithin_2

section Generic2

variable {M : Model}

/-- **A chord attached at the point of a ray's approach goes the other way.**  If a chord of an
admissible family is attached at a walk position `w` and the points of the horizontal ray from
`w` in direction `τ` eventually avoid it, then the chord is the segment from `w` of some length
`d > 0` in direction `-τ`, and its open part is in the domain. -/
theorem attached_opposite (hM : WalkAx M) (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c p t) (hτ : τ = 1 ∨ τ = -1)
    (hav : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∉ c) :
    ∃ d > 0, (∀ x ∈ c, ∃ s, 0 ≤ s ∧ s ≤ d ∧ x = rayPt (M.W.sidePt p t) (-τ) s) ∧
      (∀ s, 0 < s → s < d → rayPt (M.W.sidePt p t) (-τ) s ∈ M.D) ∧
      (∀ s, 0 < s → s < d → rayPt (M.W.sidePt p t) (-τ) s ∈ c) := by
  set_w
  have hwD : w ∉ M.D := hM.trace p hA.1 t hA.2.1 hA.2.2.1.le
  obtain ⟨a₀, b₀, hab, hcab, hy, hopen, -⟩ := hM.ends c hc
  have hwc : w ∈ c := hA.2.2.2.1
  -- the chord is the segment from `w` to its other end `e`
  obtain ⟨e, hce, hey, hwe, hopen'⟩ : ∃ e : Point, c = Chazelle.segment w e ∧ e.2 = w.2 ∧
      w ≠ e ∧ ∀ s ∈ Ioo 0 1, lerp w e s ∈ M.D := by
    rw [hcab] at hwc
    obtain ⟨s, hs0, hs1, he⟩ := Geometry.mem_segment_iff_lerp.1 hwc
    rcases hs0.lt_or_eq with hs0 | hs0
    · rcases hs1.lt_or_eq with hs1 | hs1
      · grind
      · have hwb : w = b₀ := by grind
        refine ⟨a₀, by rw [hcab, hwb, Geometry.segment_comm], by grind, by
          grind, ?_⟩
        rw [hwb]; exact WalkAx.open_rev hopen
    grind
  have hδ : e.1 - w.1 ≠ 0 := by
    grind
  have hττ : τ * τ = 1 := by grind
  have hneg : τ * (e.1 - w.1) < 0 := by
    by_contra hpos
    push Not at hpos
    have hpos' : 0 < τ * (e.1 - w.1) := auto lt_of_le_of_ne
    obtain ⟨s, hs1, hs2⟩ := (hav.and (Ioo_mem_nhdsGT hpos')).exists
    apply hs1
    rw [hce]
    rw [show rayPt w τ s = lerp w e (s / (τ * (e.1 - w.1))) by
        grind]
    exact Geometry.lerp_mem_segment _ _ (div_nonneg hs2.1.le hpos'.le)
      ((div_le_one hpos').2 hs2.2.le)
  set d := -(τ * (e.1 - w.1)) with hd
  have hdpos : 0 < d := by linarith
  have hrel : ∀ u : ℝ, lerp w e u = rayPt w (-τ) (u * d) := by
    grind
  refine ⟨d, hdpos, ?_, ?_, ?_⟩
  · intro x hx
    rw [hce] at hx
    obtain ⟨u, hl0, hl1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
    exact ⟨u * d, by positivity, by nlinarith, hrel u⟩
  · intro s hs0 hs1
    have := hopen' (s / d) ⟨div_pos hs0 hdpos, (div_lt_one hdpos).2 hs1⟩
    grind
  · intro s hs0 hs1
    rw [hce]
    have := Geometry.lerp_mem_segment w e (div_pos hs0 hdpos).le ((div_le_one hdpos).2 hs1.le)
    grind

end Generic2

/-! ## Arcs through a position -/

section Arcs

variable {M : Model}

section
variable (hp : p < n)
include hp

/-- The walk vertex before `p`, followed by one step, is `p`. -/
theorem prev_succ_mod : ((p + n - 1) % n + 1) % n = p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rwd [show (0 + n - 1) % n = n - 1 by
        rw [Nat.zero_add]; exact auto Nat.mod_eq_of_lt, Nat.sub_add_cancel, Nat.mod_self]
  · rw [show (p + n - 1) % n = p - 1 by
        rw [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right]
        exact auto Nat.mod_eq_of_lt, Nat.sub_add_cancel hp0]
    exact Nat.mod_eq_of_lt hp

/-- For `1 ≤ p`, the walk vertex before `p` is `p - 1`. -/
theorem prev_mod (hp0 : 1 ≤ p) : (p + n - 1) % n = p - 1 := by
  rw [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right]
  exact auto Nat.mod_eq_of_lt

end

section
variable (hGM : M.GoodModel) (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
include hGM hFam hU hp

/-- **A non-cut position inside an edge facing `U`** has its point on an arc of `U`. -/
theorem arc_of_faces_edge
    (ht : t ∈ Ioo 0 1) (hcut : ¬ M.IsCut F (p + t)) (hf : M.Faces p t U) :
    ∃ a b, M.IsArc F U a b ∧ M.W.sidePt p t ∈ M.arcSet a b := by
  obtain_X_2
  grind [mem_arcSet_of_key]

/-- **A non-cut walk vertex whose next positions face `U`** is on an arc of `U`. -/
theorem arc_of_faces_after
    (hp0 : 0 < p) (hcut : ¬ M.IsCut F p) (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces p s U) :
    ∃ a b, M.IsArc F U a b ∧ M.W.sidePt p 0 ∈ M.arcSet a b := by
  obtain ⟨X, hX, l, r, harc, hin⟩ := WalkEmbed.exists_arc_around hGM hFam (by exact_mod_cast hp0) hcut
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
    ((hf.and (sideInArc_eventually_add hin)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hXU := WalkAx.faces_unique hX hU (harc.2.2.2.2.2.2 p s hp hs3.1 hs3.2 hs2) hs1
  grind [mem_arcSet_of_key]

end

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite) (hc : c ∈ F)
include hM hF hfin hc

/-- **A cut walk vertex whose next positions face `U`** starts an arc of `U`. -/
theorem arc_of_attach_after
    (hA : M.W.SideAttach c p 0)
 (hU : U ∈ M.regions F) (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces p s U) :
    ∃ a b, M.IsArc F U a b ∧ M.W.sidePt p 0 ∈ M.arcSet a b := by
  obtain_U
  subst hUU
  exact ⟨_, r, harcU, auto mem_arcSet_of_key hA.1⟩

/-- **A cut walk vertex whose previous positions face `U`** ends an arc of `U`. -/
theorem arc_of_attach_before
    (hp0 : 1 ≤ p)
    (hA : M.W.SideAttach c p 0) (hU : U ∈ M.regions F)
    (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces (p - 1) (1 - s) U) :
    ∃ a b, M.IsArc F U a b ∧ M.W.sidePt p 0 ∈ M.arcSet a b := by
  obtain_V
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
    ((hf.and (sideInArc_before_end hlk)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hcast : ((p - 1 : ℕ)) + (1 - s) = p + 0 - s := by
    rw [Nat.cast_sub hp0]; grind
  have hp1 : p - 1 < M.W.n := by have := hA.1; omega
  have hVV := WalkAx.faces_unique hV' hU (auto harcV.2.2.2.2.2.2 (p - 1) (1 - s)) hs1
  grind [Model.IsArc, mem_arcSet_of_key]

end

end Arcs

/-! ## The hit point lies on an arc of the region -/

set_option hygiene false

local macro "have_hbv_2" : tactic => `(tactic| (
    have hbv : b ≠ v := by grind
    have hav : a ≠ v := by
      have := hM.nd _ (Nat.mod_lt (p + M.W.n - 1) hn0)
      grind [prev_succ_mod]))

local macro "rintro_x_3" : tactic => `(tactic| (
    rintro x hx hxl ⟨c', hc', hxc'⟩
    have hA'' := (hsf x (by rwa [hwv]) hxl).2 c' hc' hxc'))

local macro "apply_hxF" : tactic => `(tactic| (
    apply hxF
    refine ⟨by grind, fun hxU => ?_⟩
    obtain ⟨s', hs'0, hxs'⟩ := auto hray x
    rw [hxs'] at hxs))

section Hit

variable {M : Model}

/-- The distance from `w` of a point of a horizontal ray from `w`. -/
theorem dist_rayPt (w : Point) (hτ : τ = 1 ∨ τ = -1) (hs : 0 ≤ s) :
    dist (rayPt w τ s) w = s := by
  rw_dist_eq
  grind


/-- Unfolding a corner sector. -/
theorem sideLeftOf_iff (a v b x : Point) :
    sideLeftOf a v b x ↔ sideCcw (b - v) (x - v) (a - v) := Iff.rfl

/-- The opposite horizontal direction reverses cross and dot products. -/
theorem sideCross_neg_dir (B : Point) (τ : ℝ) :
    sideCross B ((-τ, 0)) = -sideCross B ((τ, 0)) := by
  unfold sideCross; ring

/-- A horizontal direction strictly counterclockwise from `B` (less than a half turn) lies in the
sector from `B` to the opposite direction. -/
theorem ccw_half_left (h : 0 < sideCross B ((τ, 0))) :
    sideCcw B ((τ, 0)) ((-τ, 0)) := by
  grind [sideCcw, sideCross]

/-- A horizontal direction strictly clockwise from `A` (less than a half turn) lies in the sector
from the opposite direction to `A`. -/
theorem ccw_half_right (h : 0 < sideCross ((τ, 0)) A) :
    sideCcw ((-τ, 0)) ((τ, 0)) A := by
  grind [sideCcw, sideCross]

/-- The full-turn degenerate case of the dichotomy. -/
theorem cross_dir_aux (h1 : sideCross B A = 0) (h2 : 0 < sideDot B A)
    (h3 : sideCross B ((τ, 0)) < 0) : 0 < sideCross ((τ, 0)) A := by
  unfold sideCross sideDot at *
  simp only at *
  have e : τ * A.2 * (B.1 ^ 2 + B.2 ^ 2) = (τ * B.2) * (B.1 * A.1 + B.2 * A.2) := by
    grind
  have hb : 0 < τ * B.2 := by linarith
  nlinarith [mul_pos hb h2, show 0 < B.1 ^ 2 + B.2 ^ 2 by
      have : B.2 ≠ 0 := by rintro h; rw [h] at hb; grind
      positivity]

/-- **The first-hit point lies on an arc of the region** (generic good model).  Let the points
of the horizontal ray from the point `w` of a walk position `(p, t)` in direction `τ` lie in the
left sector of the position and, near `w`, in the region `U` of an admissible family.  Then `w`
lies on the closure of an arc of `U`.  (Proof: near `w` the sector is free except for the chords
attached at the position; such a chord goes in direction `-τ`, which forces `t = 0` and splits the
sector at the chord; the part containing the ray lies in `U` and contains the offsets of the
positions just after or just before the position, whose arcs then belong to `U`.) -/
theorem hit_mem_arcSet (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
 (ht : 0 ≤ t) (ht1 : t < 1) (hkey : 0 < p + t) (hτ : τ = 1 ∨ τ = -1)
    (hsec : ∀ s > 0, sideLeft M.W p t (rayPt (M.W.sidePt p t) τ s))
    (happ : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ U) :
    ∃ a b, M.IsArc F U a b ∧ M.W.sidePt p t ∈ M.arcSet a b := by
  have hM := walkAx_of_goodModel hGM
  have_hF
  obtain ⟨r, hr, hsf⟩ := auto sector_free
  have hUfree := Chazelle.Chain.regionsIn_subset hU
  have hne := hM.nd p hp
  have_hball
  by_cases hcut : M.IsCut F (p + t)
  · -- a chord is attached at the position
    obtain_c_10
    obtain ⟨hpp, htt⟩ := sideKey_inj ht ht1 hA'.2.1 hA'.2.2.1 hk
    rw [← hpp, ← htt] at hA'
    obtain ⟨d, hd, -, hcD⟩ := attached_opposite hM (hF hcF) hA' hτ (havoid c hcF)
    obtain ⟨r₃, hr₃, hcl⟩ := hA'.2.2.2.2
    -- a point of the chord near `w`
    set_s₂
    have hx₂ : sideLeft M.W p t (rayPt (M.W.sidePt p t) (-τ) s₂) := by
      grind [dist_rayPt]
    -- the position is a walk vertex
    have ht0 : t = 0 := by
      by_contra_ht0
      have_hw0
    subst ht0
    have hp1 : 1 ≤ p := by
      have : (0 : ℝ) < p := by grind
      exact_mod_cast this
    have_hn0
    have_hwv
    have_hbv_2
    have_hB0
    have_hsecv
    have_hττ
    have_hdm0
    have hdp : sideCcw (b - v) ((τ, 0) : Point) (a - v) := by
      have := (hsecv _).1 (hsec 1 one_pos)
      rwa [hwv, rayPt_sub, one_smul] at this
    have hdm : sideCcw (b - v) ((-τ, 0) : Point) (a - v) := by
      have := (hsecv _).1 hx₂
      rwa [hwv, rayPt_sub, sideCcw_smul hs₂0] at this
    -- the edge after the vertex does not go along the chord
    have hdich : 0 < sideCross (b - v) ((τ, 0) : Point) ∨ 0 < sideCross ((τ, 0) : Point) (a - v) := by
      grind [cross_dir_aux, sideCcw, sideCross_neg_dir, sideDot]
    -- chord points through the sector are on the chord's ray
    have hchord : ∀ x ∈ ball v r, sideLeft M.W p 0 x → x ∉ ⋃₀ F →
        x ∈ freeIn M.D F := by
      intro x hx hxl hxF
      exact ⟨by grind, hxF⟩
    have hray : ∀ x ∈ ball v r, sideLeft M.W p 0 x → x ∈ ⋃₀ F →
        ∃ s' : ℝ, 0 ≤ s' ∧ x - v = s' • ((-τ, 0) : Point) := by
      rintro_x_3
      obtain ⟨d', -, hpts, -⟩ := attached_opposite hM (hF hc') hA'' hτ (havoid c' hc')
      obtain ⟨s', hs'0, -, hxs'⟩ := hpts x hxc'
      grind [rayPt_sub]
    have_hs₁B
    rcases hdich with h | h
    · -- the ray is between the edge after the vertex and the chord
      obtain_hHc_2
      have_hHU
      exact auto arc_of_attach_after
    · -- the ray is between the chord and the edge before the vertex
      obtain_hHc
      have hHU := auto subset_region
      have hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), M.Faces (p - 1) (1 - s) U := by
        filter_upwards_hoff
        show_offset
        grind
      exact arc_of_attach_before hM hF hfin hcF hp1 hA' hU hf
  · -- no chord is attached at the position
    have hfreeS : ∀ x ∈ ball (M.W.sidePt p t) r, sideLeft M.W p t x → x ∈ freeIn M.D F := by
      intro_x
      exact hcut ⟨c, hcF, p, t, hxc c hcF hxc', rfl⟩
    rcases ht.lt_or_eq with ht0 | ht0
    · -- inside a walk edge
      have_ht
      have_hHU_2
      exact auto arc_of_faces_edge
    · -- at a walk vertex
      subst ht0
      have hp0 : 0 < p := by
        have : (0 : ℝ) < p := by grind
        exact_mod_cast this
      have_hn0
      have_hwv
      have_hbv_2
      obtain_hHc_3
      have_hHU
      exact auto arc_of_faces_after

end Hit


/-! ## The region of a ray leaving a walk position -/

section Leave

variable {M : Model}

/-- **The ray leaving a position inside an arc** starts in the region of the arc: if the key of
the walk position `(p, t)` is inside an arc of `U` and the direction `τ` points into the left
sector of the position, the initial part of the ray is in `U`.  (Used after double
identification, `LocateSpec`, for the local shooting of a query in its own chain.) -/
theorem ray_mem_region_of_arc (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
 (ht : 0 ≤ t) (ht1 : t < 1) (harc : M.IsArc F U a b)
    (hin : sideInArc a b (p + t)) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) τ 1)) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ U := by
  have hM := walkAx_of_goodModel hGM
  have hne := hM.nd p hp
  obtain ⟨r, hr, hsf⟩ := sector_free hM hFam.2.1 hFam.1 hp ht ht1
  have hfreeS : ∀ x ∈ ball (M.W.sidePt p t) r, sideLeft M.W p t x → x ∈ freeIn M.D F := by
    intro_x
    exact (harc.2.2.2.2.2.1 _ hin) ⟨c, hcF, p, t, hxc c hcF hxc', rfl⟩
  have hsec' : ∀ s > 0, sideLeft M.W p t (rayPt (M.W.sidePt p t) τ s) :=
    fun s hs => (sideLeft_rayPt_iff _ p t τ one_pos hs).1 hsec
  obtain ⟨H, hHc, hHfree, hHsec, hHU⟩ : ∃ H : Set Point, IsPreconnected H ∧ H ⊆ freeIn M.D F ∧
      (∀ x ∈ ball (M.W.sidePt p t) r, sideLeft M.W p t x → x ∈ H) ∧ (∃ x ∈ H, x ∈ U) := by
    rcases ht.lt_or_eq with ht0 | ht0
    · have ht' : t ∈ Ioo 0 1 := by grind
      refine ⟨ball (M.W.sidePt p t) r ∩
          {x : Point | 0 < 1 * det (M.W.vtx p) (M.W.vtx ((p + 1) % M.W.n)) x},
        ((convex_ball _ r).inter (Chazelle.Jordan.convex_det_pos _ _ 1)).isPreconnected,
        fun x hx => hfreeS x hx.1 ((sideLeft_edge hne ht' x).2 (by grind)),
        fun x hx hxl => ⟨hx, by simpa using (sideLeft_edge hne ht' x).1 hxl⟩, ?_⟩
      obtain ⟨δ, hδU, hδ⟩ := ((harc.2.2.2.2.2.2 p t hp ht0 ht1 hin).and (hM.eventually_offset_left hp ht' hr)).exists
      exact ⟨_, ⟨hδ.1, by simpa using (sideLeft_edge hne ht' _).1 hδ.2⟩, hδU⟩
    · subst ht0
      have_hwv_2
      obtain ⟨-, hHc, hoff⟩ := auto Chazelle.Chain.sideSector (show M.W.vtx ((p + M.W.n - 1) % M.W.n) ≠ M.W.vtx p by
          have_hM_3
          grind [prev_succ_mod]) (show M.W.vtx ((p + 1) % M.W.n) ≠ M.W.vtx p by grind) (S := ∅) hr
      refine ⟨_, hHc, fun x hx => auto hfreeS x _
        ((sideLeft_zero _ _ _).2 hx.2), fun x hx hxl => ⟨by grind,
        (sideLeft_zero _ _ _).1 hxl⟩, ?_⟩
      obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
        ((hoff.and (sideInArc_eventually_add hin)).and (Ioo_mem_nhdsGT one_pos)).exists
      obtain ⟨δ, hδU, hδ⟩ := ((auto harc.2.2.2.2.2.2 p s hp hs3.1 hs3.2).and hs1).exists
      refine ⟨_, hδ.2, ?_⟩
      rwa [one_mul]
  obtain ⟨x₀, hx₀H, hx₀U⟩ := hHU
  have hsub := auto subset_region
  filter_upwards [(show ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ ball (M.W.sidePt p t) r ∧
      0 < s by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with s hs hs'
      refine ⟨?_, hs⟩
      rw [mem_ball, dist_rayPt _ hτ (le_of_lt hs)]
      grind)] with s hs
  grind


/-- **The two sides of the chords at a walk vertex.**  At a walk vertex `(p, 0)` where the chords
of `F` attached there avoid the ray from its point in direction `τ` (which lies in the left
sector), and some chord of `F` is attached there, the part of the sector after the chords (the
side of the next walk edge, if `τ` turns counterclockwise from it) or before them (the side of the
previous walk edge) is a preconnected free set containing the ray. -/
theorem sub_sector (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hp : p < M.W.n) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hnot : ∀ c ∈ F, M.W.SideAttach c p 0 → ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c)
 (hc : c ∈ F) (hA : M.W.SideAttach c p 0) :
    ∃ r > 0,
      (0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((τ, 0)) →
        SectorSide (freeIn M.D F)ᶜ
          (ball (M.W.vtx p) r ∩ {x | sideLeftOf (M.W.vtx p + ((-τ, 0))) (M.W.vtx p)
            (M.W.vtx ((p + 1) % M.W.n)) x})
          (M.W.vtx p + ((-τ, 0))) (M.W.vtx p) (M.W.vtx ((p + 1) % M.W.n)) 1 ∧
        ∀ s > 0, s < r → rayPt (M.W.vtx p) τ s ∈ ball (M.W.vtx p) r ∩
          {x | sideLeftOf (M.W.vtx p + ((-τ, 0))) (M.W.vtx p)
            (M.W.vtx ((p + 1) % M.W.n)) x}) ∧
      (0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p) →
        SectorSide (freeIn M.D F)ᶜ
          (ball (M.W.vtx p) r ∩ {x | sideLeftOf (M.W.vtx ((p + M.W.n - 1) % M.W.n)) (M.W.vtx p)
            (M.W.vtx p + ((-τ, 0))) x})
          (M.W.vtx ((p + M.W.n - 1) % M.W.n)) (M.W.vtx p) (M.W.vtx p + ((-τ, 0))) 1 ∧
        ∀ s > 0, s < r → rayPt (M.W.vtx p) τ s ∈ ball (M.W.vtx p) r ∩
          {x | sideLeftOf (M.W.vtx ((p + M.W.n - 1) % M.W.n)) (M.W.vtx p)
            (M.W.vtx p + ((-τ, 0))) x}) := by
  obtain_r_2
  have hne := hM.nd p hp
  have_hwv
  have hav : a ≠ v := by
    have_hM_3
    grind [prev_succ_mod]
  have_hsecv
  have_hdm0
  -- the chord is along `-τ`, so `-τ` is in the sector
  obtain ⟨d, hd, -, -, hcmem⟩ := attached_opposite hM (hF hc) hA hτ (hnot c hc hA)
  obtain ⟨r₃, hr₃, hcl⟩ := hA.2.2.2.2
  set_s₂_2
  have hdm : sideCcw (b - v) ((-τ, 0) : Point) (a - v) := by
    have := (hsecv _).1 (by
        refine hcl _ (hcmem s₂ hs₂0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))) ?_ ?_
        all_goals grind [dist_rayPt])
    rwa [hwv, rayPt_sub, sideCcw_smul hs₂0] at this
  have hray : ∀ x ∈ ball v r, sideLeft M.W p 0 x → x ∈ ⋃₀ F →
      ∃ s' : ℝ, 0 ≤ s' ∧ x - v = s' • ((-τ, 0) : Point) := by
    rintro_x_3
    obtain ⟨d', -, hpts, -⟩ := attached_opposite hM (hF hc') hA'' hτ (hnot c' hc' hA'')
    grind [rayPt_sub]
  refine ⟨r, hr, ?_, ?_⟩
  · intro h
    obtain ⟨hS1, hHc, hoff⟩ := auto Chazelle.Chain.sideSector hvdm _ hr (show ∀ x ∈ ball v r, x ∈ (freeIn M.D F)ᶜ →
        ¬ sideLeftOf (v + ((-τ, 0) : Point)) v b x by
        intro x hx hxF hxs
        rw [sideLeftOf_iff, add_sub_cancel_left] at hxs
        have hxl := (hsecv x).2 (Chazelle.Chain.sideCcw_sub_left (sub_ne_zero.2 (by grind)) hdm hxs)
        apply_hxF
        refine Chazelle.Chain.sideCcw_not_ray_right hdm0 ?_ ?_ hxs
        · unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        · unfold sideDot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          nlinarith [mul_nonneg hs'0 (mul_self_nonneg τ)])
    refine ⟨⟨hS1, hHc, hoff⟩, fun s hs hsr => ⟨?_, ?_⟩⟩
    · rw [mem_ball, dist_rayPt _ hτ hs.le]; omega
    · show sideLeftOf (v + ((-τ, 0) : Point)) v b (rayPt v τ s)
      rw [sideLeftOf_iff, add_sub_cancel_left, rayPt_sub, sideCcw_smul hs]
      exact ccw_half_left h
  · intro h
    obtain ⟨hS1, hHc, hoff⟩ := Chazelle.Chain.sideSector hav hvdm hr (show ∀ x ∈ ball v r, x ∈ (freeIn M.D F)ᶜ →
        ¬ sideLeftOf a v (v + ((-τ, 0) : Point)) x by
        intro x hx hxF hxs
        rw [sideLeftOf_iff, add_sub_cancel_left] at hxs
        have hxl :=
          (hsecv x).2 (Chazelle.Chain.sideCcw_sub_right (sub_ne_zero.2 (by grind)) hdm0 (sub_ne_zero.2 hav) hdm hxs)
        apply_hxF
        refine Chazelle.Chain.sideCcw_not_ray_left hdm0 ?_ ?_ hxs
        · unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        · unfold sideDot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          nlinarith [mul_nonneg hs'0 (mul_self_nonneg τ)])
    refine ⟨⟨hS1, hHc, hoff⟩, fun s hs hsr => ⟨?_, ?_⟩⟩
    · rw [mem_ball, dist_rayPt _ hτ hs.le]; omega
    · show sideLeftOf a v (v + ((-τ, 0) : Point)) (rayPt v τ s)
      rw [sideLeftOf_iff, add_sub_cancel_left, rayPt_sub, sideCcw_smul hs]
      exact ccw_half_right h

section
variable (hGM : M.GoodModel) (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
include hGM hFam hU hp

/-- **The ray leaving a cut vertex on the side of the next edge** starts in the region of the arc
beginning at the vertex (the chords attached there avoid the ray). -/
theorem ray_mem_region_after
    (harc : M.IsArc F U (p + 0) b) (hc : c ∈ F)
    (hA : M.W.SideAttach c p 0) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hnot : ∀ c ∈ F, M.W.SideAttach c p 0 → ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c)
    (hcross : 0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((τ, 0))) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ U := by
  obtain ⟨r, hr, hafter, -⟩ := auto sub_sector (walkAx_of_goodModel hGM) hFam.2.1 hFam.1
  obtain ⟨⟨hS1, hHc, hoff⟩, hrayH⟩ := hafter hcross
  obtain_hkb
  have hsub := auto subset_region hU hHc _ hδ.2 (by rwa [one_mul])
  have_hwv_2
  filter_upwards_self_mem_nhdsWithin_4
  grind

/-- **The ray leaving a cut vertex on the side of the previous edge** starts in the region of the
arc ending at the vertex. -/
theorem ray_mem_region_before
    (hp1 : 1 ≤ p) (harc : M.IsArc F U a (p + 0)) (hc : c ∈ F)
    (hA : M.W.SideAttach c p 0) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hnot : ∀ c ∈ F, M.W.SideAttach c p 0 → ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c)
    (hcross : 0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p)) :
    ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ U := by
  obtain_r
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
    ((hoff.and (sideInArc_before_end hak)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hcast : ((p - 1 : ℕ)) + (1 - s) = p + 0 - s := by
    rw [Nat.cast_sub hp1]; grind
  obtain ⟨δ, hδU, hδ⟩ := ((auto harc.2.2.2.2.2.2 (p - 1) (1 - s)).and hs1).exists
  have hsub := subset_region hU hHc (fun x hx => by
      grind) hδ.1 (by
      rw [one_mul, prev_mod hp hp1]
      rwa [show M.W.vtx p = M.W.vtx ((p - 1 + 1) % M.W.n) by
          rw [Nat.sub_add_cancel hp1, Nat.mod_eq_of_lt hp]])
  have_hwv_2
  filter_upwards_self_mem_nhdsWithin_4
  grind

end

end Leave

/-! ## Chain models -/

section ChainModel

section
variable (C : Chain)

/-- **Regions are closed under visibility, along a ray.**  If the open stretch `(0, T)` of a
horizontal ray is in the domain of a chain and its initial part is in the region `U` of an
augmented family, the whole stretch is in `U`. -/
theorem ray_subset_region (hF : F ⊆ C.augChords)
 (hU : U ∈ regionsIn C.dom F) (hσ : σ = 1 ∨ σ = -1)
 (hT : 0 < T) (hdom : ∀ t, 0 < t → t < T → rayPt z σ t ∈ C.dom)
    (hini : ∀ᶠ t in 𝓝[>] 0, rayPt z σ t ∈ U) :
    ∀ t, 0 < t → t < T → rayPt z σ t ∈ U := by
  have_hIc
  have hsub := auto subset_region hU hIc (by
      rintro _ ⟨t₀, ht₀, rfl⟩
      refine ⟨hdom t₀ ht₀.1 ht₀.2, ?_⟩
      rintro ⟨c, hcF, hxc⟩
      obtain ⟨y, a, b, h, -, rfl, -⟩ := Merge.augChords_spec (hF hcF)
      obtain_hy
      exact auto ((Chazelle.Chain.regionsIn_subset hU) htU).2) _ ht₁U
  grind

/-- The walk of a chain model lies outside its domain, so every arc does. -/
theorem arcSet_subset_compl_dom (hP : C.P.Simple) (a b : ℝ) :
    C.model.arcSet a b ⊆ C.domᶜ := by
  rintro x ⟨p, t, hp, ht0, ht1, -, rfl⟩
  exact (FactsChain.walkAx C hP).trace p hp t ht0 ht1

/-- **Local shooting in a chain model.**  If the initial part of the horizontal ray from `z`
(at a height not above the top of the chain) lies in the region `U` of an admissible family, then
the first-hit point of the ray lies on an arc of `U`. -/
theorem local_shoot (hP : C.P.Simple)
    (hFam : C.model.ChordFamily Q F) (hU : U ∈ C.model.regions F)
 (hz : z.2 ≤ C.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hini : ∀ᶠ t in 𝓝[>] 0, rayPt z σ t ∈ U) :
    ∃ a b, C.model.IsArc F U a b ∧
      rayPt z σ (C.hitParam z σ) ∈ C.model.arcSet a b := by
  have hU' : U ∈ regionsIn C.dom F := hU
  obtain ⟨hT, hwD, hdom⟩ := Merge.hit_of_freeAt C hz hσ (hini.mono fun t ht => ((Chazelle.Chain.regionsIn_subset hU') ht).1)
  set T := C.hitParam z σ with hTdef
  set w := rayPt z σ T with hw
  have hray := ray_subset_region C hFam.2.1 hU' hσ hT hdom hini
  have_hnσ
  have hback : ∀ s, rayPt w (-σ) s = rayPt z σ (T - s) := by
    grind
  -- the height is inside the box
  have hzR : |z.2| < C.radius := by
    have_C
  -- the hit point is on the chain or on a vertical side of the box
  have hT2 : 0 < T / 2 := by linarith
  have hee : w ≠ rayPt w (-σ) (T / 2) := by
    grind
  obtain ⟨p, t, hp, ht, ht1, hpt, hl⟩ :=
    auto C.sideSees_chordEnd hP C.sideBeta hee _ (by
      intro_s_3
      exact hdom _ (by nlinarith [hs.2]) (by nlinarith [hs.1])) (by
      rcases_not_mem_dom_iff
      · right
        refine ⟨le_antisymm ?_ ?_, by grind⟩
        · by_contra hgt
          push Not at hgt
          set_ε
          have h2 : |w.1| ≤ |(rayPt z σ (T - ε)).1| + ε := by
            rw_1
            rcases hσ with rfl | rfl <;> grind
          grind
        · by_contra hlt
          push Not at hlt
          exact h ⟨hlt, by grind⟩
      grind)
  have hpt' : C.model.W.sidePt p t = w := hpt
  obtain ⟨a⟩ := hit_mem_arcSet (auto Or.inl) hFam hU hp ht ht1 (by
      by_contra hle
      push Not at hle
      have_hp0
      have ht0 : t = 0 := by
        grind
      subst hp0 ht0
      have := congrArg Prod.snd (hpt.symm.trans (show C.model.W.sidePt 0 0 = C.slitTop by
          rw [Chazelle.Chain.sidePt_zero]; rfl))
      simp only [hw, rayPt_snd, Chain.slitTop] at this
      rw [this] at hzR
      have hR := C.radius_pos
      grind) hnσ (by grind [sideLeft_rayPt_iff, Chain.model]) (by
      filter_upwards_Ioo_mem_nhdsGT
      grind)
  grind

/-- **The correctness of local shooting through the ray shooter.**  With `z` and `U` as in
`local_shoot`, the first hit of the ray on the union of the arcs of `U` is the first hit of the
chain (`C.hitParam z σ`).  The list `L` must contain every arc of `U`; it may contain any further
pairs (the arcs of other regions, for instance): arcs lie outside the domain, so they are never
hit before the first hit (**safety of extra candidates**). -/
theorem firstHit_arcs (hP : C.P.Simple)
    (hFam : C.model.ChordFamily Q F) (hU : U ∈ C.model.regions F)
 (hz : z.2 ≤ C.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hini : ∀ᶠ t in 𝓝[>] 0, rayPt z σ t ∈ U) (L : List (ℝ × ℝ))
    (hL' : ∀ a b, C.model.IsArc F U a b → (a, b) ∈ L) :
    FirstHit (⋃ ab ∈ L, C.model.arcSet ab.1 ab.2) z σ (C.hitParam z σ) := by
  obtain ⟨a⟩ := auto local_shoot C
  refine firstHit_of_compl_dom C hz hσ (hini.mono fun t ht => (Chazelle.Chain.regionsIn_subset hU ht).1) ?_ ?_
  · intro x hx
    simp only [mem_iUnion] at hx
    grind [arcSet_subset_compl_dom]
  · simp only [mem_iUnion]
    grind
