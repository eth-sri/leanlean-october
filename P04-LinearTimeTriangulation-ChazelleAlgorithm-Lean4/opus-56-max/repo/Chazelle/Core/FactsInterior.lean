module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsChain
public import Chazelle.Mountain.PiecesMain

/-!
# WP-B: the interior model satisfies the walk axioms

For a simple polygon `Q`, the interior model `interiorModel Q` (domain the interior
`Q.filled \ Q.boundary`, walk `interiorWalk Q` oriented with the interior on its left,
admissible chords the horizontal chords of the interior) satisfies the walk axioms `WalkAx`
(`walkAx_interiorModel`).

## Local structure of a simple polygon with the interior on the left

For a simple polygon `W` with `orient W = 1`:

* `edge_local`: near a point inside an edge, the open left half-plane is interior, the open
  right half-plane is exterior, and the line is the boundary (`strip` and the uniform interior
  side `eventually_offset_orient`);
* `vertex_local`: near a vertex, the open left sector of the corner is interior, the open right
  sector is exterior, and every point off the boundary is in one of the two (`sideSector`,
  coverage `sideCcw_or`, and simplicity: the corner is not a spike);
* `pos_unique`: a point of the boundary is at a single walk position.

## The chord system of the interior

`chordPoly`: for a horizontal chord from `e₁` (on edge `i`) to `e₂` (on edge `j ≠ i`), the closed
walk `vtx (i+1), …, vtx j, e₂, e₁` has its boundary in `∂W ∪ c` and its crossing parity flips
across the chord (`Jordan.parity_flip`), so every finite admissible family is a
`ChordSystem` of the interior (`interior_chordSystem`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft SideClean ChordSystem IsHChordIn sideLeftOf sideCcw sideCross sideDot sideNonSpike sideSector sideLeftOf_not_seg_prev sideLeftOf_not_seg_next sideCcw_or sideCross_out sideLeft_edge sideLeft_zero sidePt_zero)
open Chazelle.Jordan
open Chazelle.Mountain (orient orient_eq eventually_offset_orient)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext lerp_mem_segment lerp_zero lerp_one
  lerp_injective)
open Chazelle.Visibility (hseg)

namespace FactsInterior

variable {S D : Set Point} {x q e e' e₁ e₂ z : Point} {y t t' a b : ℝ} {p p' m k i j : ℕ}

variable {W : Polygon}

/-! ## Being filled is constant on preconnected sets off the boundary -/

section
variable (hW : W.Simple) (hS : IsPreconnected S) (hSb : S ⊆ W.boundaryᶜ) (hx : x ∈ S)
include hW hS hSb hx

theorem filled_iff_of_preconnected
    {y : Point} (hy : y ∈ S) :
    x ∈ W.filled ↔ y ∈ W.filled := by
  rw [mem_filled_iff hW (hSb hx), mem_filled_iff hW (hSb hy),
    auto parity_eq_of_isPreconnected W]

/-- A preconnected set off the boundary meeting the interior lies in the interior. -/
theorem subset_interior
    (hxi : x ∈ W.filled) :
    S ⊆ W.filled \ W.boundary := fun _y hy =>
  ⟨(filled_iff_of_preconnected hW hS hSb hx hy).1 hxi, hSb hy⟩

/-- A preconnected set off the boundary meeting the exterior lies in the exterior. -/
theorem subset_exterior
    (hxe : x ∉ W.filled) :
    S ⊆ W.filledᶜ := fun _y hy h =>
  hxe ((filled_iff_of_preconnected hW hS hSb hx hy).2 h)

end

/-! ## Near a point inside an edge -/

section
variable (hW : W.Simple)
include hW

/-- **Near a point inside an edge**: the open left half-plane is interior, the open right
half-plane exterior, and the line of the edge is the boundary. -/
theorem edge_local (hL : orient W = 1) (hp : p < W.n)
    (ht : t ∈ Ioo 0 1) :
    ∃ r > 0, ∀ x ∈ ball (W.sidePt p t) r,
      (0 < det (W.vtx p) (W.vtx ((p + 1) % W.n)) x → x ∈ W.filled \ W.boundary) ∧
      (det (W.vtx p) (W.vtx ((p + 1) % W.n)) x < 0 → x ∉ W.filled) ∧
      (det (W.vtx p) (W.vtx ((p + 1) % W.n)) x = 0 → x ∈ W.boundary) := by
  set u := W.vtx p with hu
  set v := W.vtx ((p + 1) % W.n) with hv
  have huv : u ≠ v := simple_vtx_succ_ne hW hp
  have hsq := sqLen_pos huv
  obtain ⟨r, hr, hstrip⟩ := auto strip
  have hq : W.sidePt p t = lerp u v t := rfl
  refine ⟨r, hr, fun x hx => ⟨fun hdet => ?_, fun hdet => ?_, fun hdet => ?_⟩⟩
  · -- the left half-ball
    set H := ball (W.sidePt p t) r ∩ {y | 0 < 1 * det u v y} with hH
    have hHb : H ⊆ W.boundaryᶜ := by grind
    obtain ⟨δ, hδ1, hδ2, hδ0⟩ := ((auto eventually_offset_orient).and
      ((eventually_offset_mem 1 isOpen_ball (mem_ball_self hr) (u := u) (v := v) (t := t)).and
        self_mem_nhdsWithin)).exists
    rw [hL, one_mul] at hδ1
    rw [one_mul] at hδ2
    exact subset_interior hW (((convex_ball _ _).inter (convex_det_pos _ _ 1)).isPreconnected) hHb ⟨hδ2, by
        show 0 < 1 * det u v (offset u v t δ)
        rw [one_mul, det_offset]; exact mul_pos hδ0 hsq⟩ hδ1.1.1 (by grind)
  · -- the right half-ball
    set H := ball (W.sidePt p t) r ∩ {y | 0 < (-1) * det u v y} with hH
    have hHb : H ⊆ W.boundaryᶜ := by grind
    obtain ⟨δ, hδ1, hδ2, hδ0⟩ := ((auto eventually_offset_orient).and
      ((eventually_offset_mem (-1) isOpen_ball (mem_ball_self hr) (u := u) (v := v)
        (t := t)).and self_mem_nhdsWithin)).exists
    rw [hL, one_mul] at hδ1
    have hδ : 0 < δ := hδ0
    rw [show -δ = (-1) * δ by ring] at hδ1
    exact subset_exterior hW (((convex_ball _ _).inter (convex_det_pos _ _ (-1))).isPreconnected) hHb ⟨hδ2, by
        show 0 < (-1) * det u v (offset u v t ((-1) * δ))
        rw [det_offset]; nlinarith [mul_pos hδ hsq]⟩ hδ1.2 (by grind)
  grind

/-! ## Near a vertex -/

/-- The two edges at a vertex of a simple polygon meet only at the vertex. -/
theorem corner_meet (hp : p < W.n) :
    Chazelle.segment (W.vtx (prevIdx W p)) (W.vtx p) ∩
      Chazelle.segment (W.vtx p) (W.vtx ((p + 1) % W.n)) ⊆ {W.vtx p} := by
  have hn := simple_three_le hW
  set j := prevIdx W p with hj
  have hjn : j < W.n := prevIdx_lt W hp
  have hsucc : (j + 1) % W.n = p := prevIdx_succ W hp
  have hab := simple_vtx_ne hW hjn (succIdx_lt W hp) (prevIdx_ne_succIdx W hn hp)
  intro x hx
  have : x ∈ W.edge j ∩ W.edge p := by
    grind [Polygon.edge]
  rw [simple_edge_inter hW hjn hp (prevIdx_ne W hn hp)] at this
  grind [Polygon.commonEndpoints]

/-- The corner at a vertex of a simple polygon is not a spike. -/
theorem corner_nonSpike (hp : p < W.n) :
    sideNonSpike (W.vtx ((p + 1) % W.n) - W.vtx p) (W.vtx (prevIdx W p) - W.vtx p) := by
  have hbv := simple_vtx_succ_ne hW hp
  rintro ⟨hcr, hdot⟩
  rw [sideCross_out] at hcr
  obtain ⟨s, hs_eq⟩ := Geometry.exists_lerp_of_det_eq_zero hbv hcr
  rw [hs_eq] at hdot
  have hsq := sqLen_pos hbv
  have hs : 0 < s := by
    unfold sideDot at hdot
    simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd] at hdot
    unfold sqLen at hsq
    nlinarith
  set μ := min s 1 / 2 with hμ
  have hμ0 : 0 < μ := by grind
  exact lerp_ne_left hbv hμ0 (corner_meet hW hp ⟨by
      rw [hs_eq, Geometry.segment_comm]
      refine ⟨μ / s, div_nonneg hμ0.le hs.le, auto (div_le_one hs).2, ?_⟩
      grind, lerp_mem_segment _ _ hμ0.le (show μ < 1 by grind).le⟩)

/-- **Near a vertex** of a simple polygon with the interior on the left: the open left sector
of the corner is interior, the open right sector is exterior, and every point off the boundary
lies in one of them. -/
theorem vertex_local (hL : orient W = 1) (hp : p < W.n) :
    ∃ r > 0, ∀ x ∈ ball (W.vtx p) r,
      (sideLeftOf (W.vtx (prevIdx W p)) (W.vtx p) (W.vtx ((p + 1) % W.n)) x →
        x ∈ W.filled \ W.boundary) ∧
      (sideLeftOf (W.vtx ((p + 1) % W.n)) (W.vtx p) (W.vtx (prevIdx W p)) x → x ∉ W.filled) ∧
      (x ∉ W.boundary →
        sideLeftOf (W.vtx (prevIdx W p)) (W.vtx p) (W.vtx ((p + 1) % W.n)) x ∨
          sideLeftOf (W.vtx ((p + 1) % W.n)) (W.vtx p) (W.vtx (prevIdx W p)) x) := by
  set j := prevIdx W p with hj
  set a := W.vtx j with ha
  set v := W.vtx p with hv
  set_b
  have hsucc : (j + 1) % W.n = p := prevIdx_succ W hp
  have hav : a ≠ v := simple_vtx_ne hW (prevIdx_lt W hp) hp (prevIdx_ne W (simple_three_le hW) hp)
  have hbv : b ≠ v := (simple_vtx_succ_ne hW hp).symm
  -- near `v` the boundary is the two edges at `v`
  obtain ⟨r₀, hr₀⟩ := exists_ball_disjoint_edges W _ (show ∀ k ∈ ((Finset.range W.n).erase p).erase j, v ∉ W.edge k by
      intro k hk hmem
      simp only [Finset.mem_erase, Finset.mem_range] at hk
      rcases (simple_vtx_mem_edge_iff hW hp hk.2.2).1 hmem with h | h
      all_goals omega)
  set r := min r₀ (min ‖b - v‖ ‖a - v‖) with hr
  have hbv0 : 0 < ‖b - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hbv)
  have hav0 : 0 < ‖a - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hav)
  have hr0 : 0 < r := by grind
  obtain ⟨hLb, hLc, hLoff⟩ := sideSector hav hbv hr0 (by
      intro x hx hxb
      rcases (fun x hx => (show ∀ x ∈ ball v r₀, x ∈ W.boundary →
      x ∈ Chazelle.segment a v ∨ x ∈ Chazelle.segment v b by
            rintro x hx ⟨k⟩
            grind [Polygon.edge]) x (ball_subset_ball (min_le_left _ _) hx)) x hx hxb with h | h
      · exact sideLeftOf_not_seg_prev hav h
      · exact sideLeftOf_not_seg_next hbv h)
  obtain ⟨hRb, hRc, hRoff⟩ := (sideSector hbv hav hr0 (by
      intro x hx hxb
      rcases (fun x hx => (show ∀ x ∈ ball v r₀, x ∈ W.boundary →
      x ∈ Chazelle.segment a v ∨ x ∈ Chazelle.segment v b by
            rintro x hx ⟨k⟩
            grind [Polygon.edge]) x (ball_subset_ball (min_le_left _ _) hx)) x hx hxb with h | h
      · rw [Geometry.segment_comm] at h; exact sideLeftOf_not_seg_next hav h
      · rw [Geometry.segment_comm] at h; exact sideLeftOf_not_seg_prev hbv h)).reverse
  -- a point of the left sector is interior, one of the right sector exterior
  obtain ⟨s, ⟨hsL, hsR⟩, hs⟩ := ((hLoff.and hRoff).and (show ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs; omega)).exists
  obtain ⟨δ, ⟨hδL, hδR⟩, hδo⟩ := ((hsL.and hsR).and (auto eventually_offset_orient)).exists
  rw [hL, one_mul] at hδo
  rw [one_mul] at hδL
  have hLin := subset_interior hW hLc hLb hδL.2 hδo.1.1
  have e : (-1) * δ = -δ := by ring
  rw [e] at hδR
  refine ⟨r, hr0, fun x hx => ⟨fun h => hLin ⟨hx, h⟩, fun h => (subset_exterior hW hRc hRb hδR.2 hδo.2) ⟨hx, h⟩, fun hxb => ?_⟩⟩
  -- coverage
  have hxv : x ≠ v := fun h => hxb (h ▸ Existence.vtx_mem_boundary W hp)
  have hray : ∀ w : Point, w ≠ v → ‖w - v‖ ≥ r → Chazelle.segment v w ⊆ W.boundary →
      ¬ (sideCross (w - v) (x - v) = 0 ∧ 0 ≤ sideDot (w - v) (x - v)) := by
    rintro w hwv hwr hseg ⟨hc, hd⟩
    rw [sideCross_out] at hc
    obtain ⟨μ, rfl⟩ := Geometry.exists_lerp_of_det_eq_zero (Ne.symm hwv) hc
    have hsq := sqLen_pos (Ne.symm hwv)
    have hμ0 : 0 ≤ μ := by
      unfold sideDot at hd
      simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd] at hd
      unfold sqLen at hsq
      nlinarith
    have hdist : ‖lerp v w μ - v‖ < r := by exact hx
    rw [show lerp v w μ - v = μ • (w - v) by
        apply point_ext <;> simp [lerp], norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0] at hdist
    exact hxb (hseg (lerp_mem_segment _ _ hμ0 (by
        by_contra h
        have : ‖w - v‖ < μ * ‖w - v‖ := by
          nlinarith
        linarith)))
  exact sideCcw_or (sub_ne_zero.2 hbv) (sub_ne_zero.2 hav) (corner_nonSpike hW hp)
    (hray b hbv (auto le_trans _ le_rfl) (Existence.edge_subset_boundary W hp)) (hray a hav (by grind) (by
      rw [Geometry.segment_comm, ← edge_prevIdx W hp]
      exact Existence.edge_subset_boundary W (prevIdx_lt W hp)))

/-! ## Walk positions of a simple polygon -/

/-- **A point of a simple polygon is at a single walk position.** -/
theorem pos_unique (hp : p < W.n) (hp' : p' < W.n)
    (ht : 0 ≤ t) (ht1 : t < 1) (ht' : 0 ≤ t') (ht1' : t' < 1)
    (h : W.sidePt p t = W.sidePt p' t') : p = p' ∧ t = t' := by
  have key : ∀ {p p' : ℕ} {t t' : ℝ}, p < W.n → p' < W.n → t ∈ Ioo 0 1 → 0 ≤ t' →
      t' < 1 → W.sidePt p t = W.sidePt p' t' → p = p' ∧ t = t' := by
    intro p p' t t' hp hp' ht ht' ht1' h
    rcases ht'.lt_or_eq with ht'0 | ht'0
    · by_cases hpp : p' = p
      · subst hpp
        exact ⟨rfl, lerp_injective (simple_vtx_succ_ne hW hp) h⟩
      · exact absurd (show W.sidePt p t ∈ W.edge p' by
            rw [h]; exact lerp_mem_segment _ _ ht'0.le ht1'.le) (simple_openEdge_not_mem_other hW hp ht hp' hpp)
    · subst ht'0
      rw [sidePt_zero] at h
      exact absurd h (simple_openEdge_ne_vtx hW hp ht hp')
  rcases ht.lt_or_eq with ht0 | ht0
  · grind
  · subst ht0
    rcases ht'.lt_or_eq with ht'0 | ht'0
    · grind
    · subst ht'0
      rw [sidePt_zero, sidePt_zero] at h
      exact ⟨auto simple_vtx_inj, rfl⟩

end

/-- A point of the boundary is the point of a walk position. -/
theorem exists_pos_of_mem_boundary (hq : q ∈ W.boundary) :
    ∃ p < W.n, ∃ t, 0 ≤ t ∧ t < 1 ∧ W.sidePt p t = q := by
  obtain ⟨i, hi, hqi⟩ := hq
  obtain ⟨τ, hτ0, hτ1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hqi
  rcases hτ1.lt_or_eq with h | h
  · exact ⟨i, hi, τ, hτ0, h, rfl⟩
  · refine ⟨(i + 1) % W.n, auto Nat.mod_lt, 0, le_rfl, one_pos, ?_⟩
    grind [Polygon.sidePt]

section
variable (hW : W.Simple) (hL : orient W = 1) (hp : p < W.n) (ht : 0 ≤ t) (ht1 : t < 1)
include hW hL hp ht ht1

/-- **Cleanness** of every position of a simple polygon with the interior on the left. -/
theorem clean : SideClean W (W.filled \ W.boundary) p t := by
  rcases ht.lt_or_eq with ht0 | ht0
  · obtain ⟨r, hr, hloc⟩ := edge_local hW hL hp ⟨ht0, ht1⟩
    refine ⟨r, hr, fun x hx hxD hxl => hxD ((hloc x hx).1 ?_)⟩
    rwa [sideLeft_edge (simple_vtx_succ_ne hW hp) (by grind)] at hxl
  · subst ht0
    obtain ⟨r, hr, hloc⟩ := auto vertex_local
    refine ⟨r, hr, fun x hx hxD hxl => hxD ((hloc x (by grind [Polygon.sidePt])).1 ?_)⟩
    rwa [sideLeft_zero] at hxl

/-- Near its point, the interior points are in the left sector of a position. -/
theorem interior_left :
    ∃ r > 0, ∀ x ∈ ball (W.sidePt p t) r, x ∈ W.filled \ W.boundary → sideLeft W p t x := by
  rcases ht.lt_or_eq with ht0 | ht0
  · obtain ⟨r, hr, hloc⟩ := edge_local hW hL hp ⟨ht0, ht1⟩
    refine_r_3
    rw [sideLeft_edge (simple_vtx_succ_ne hW hp) (by grind)]
    grind
  · subst ht0
    obtain ⟨r, hr, hloc⟩ := auto vertex_local
    refine_r_3
    rw [sidePt_zero] at hx
    rw [sideLeft_zero]
    grind [prevIdx]

end

/-- The endpoint condition for a segment `[e, e']` whose open part is interior, at the boundary
point `e`. -/
theorem walkEnd (hW : W.Simple) (hL : orient W = 1) (hee : e ≠ e')
    (he : e ∈ W.boundary)
    (hopen : ∀ s ∈ Ioo 0 1, lerp e e' s ∈ W.filled \ W.boundary) :
    WalkEnd W (Chazelle.segment e e') e := by
  refine ⟨?_, fun p p' t t' hp ht ht1 hp' ht' ht1' hne h1 h2 => ?_⟩
  · obtain ⟨p, hp, t, ht, ht1, hpt⟩ := exists_pos_of_mem_boundary he
    obtain ⟨r, hr, hleft⟩ := auto interior_left
    refine ⟨p, t, ⟨hp, ht, ht1, by rw [hpt]; exact Geometry.left_mem_segment _ _,
      min r (dist e e'), lt_min hr (dist_pos.2 hee), fun x hx hxe hxd => ?_⟩, hpt⟩
    rw [hpt] at hxe hxd
    obtain_s_3
    have hs0' : 0 < s := by
      grind
    have hs1' : s < 1 := by
      rcases hs1.lt_or_eq with h | h
      · omega
      · exfalso
        rw [h, lerp_one, dist_comm] at hxd
        grind
    refine hleft _ ?_ (by grind)
    rw [hpt, mem_ball]; grind
  grind [pos_unique]

/-! ## The chord system of the interior -/

/-- The closed walk `vtx (i+1), …, vtx (i+m), e₂, e₁` of a chord from `e₁` to `e₂`. -/
def chordPoly (W : Polygon) (i m : ℕ) (e₁ e₂ : Point) : Polygon :=
  ⟨(List.range m).map (fun k => W.vtx ((i + 1 + k) % W.n)) ++ [e₂, e₁]⟩

theorem chordPoly_n (W : Polygon) (i m : ℕ) (e₁ e₂ : Point) : (chordPoly W i m e₁ e₂).n = m + 2 := by
  simp [chordPoly, Polygon.n]

theorem chordPoly_vtx_lt (W : Polygon) (i : ℕ) (e₁ e₂ : Point) (hk : k < m) :
    (chordPoly W i m e₁ e₂).vtx k = W.vtx ((i + 1 + k) % W.n) := by
  grind [chordPoly, Polygon.vtx]

theorem chordPoly_vtx_m (W : Polygon) (i m : ℕ) (e₁ e₂ : Point) :
    (chordPoly W i m e₁ e₂).vtx m = e₂ := by
  grind [chordPoly, Polygon.vtx]

theorem chordPoly_vtx_m1 (W : Polygon) (i m : ℕ) (e₁ e₂ : Point) :
    (chordPoly W i m e₁ e₂).vtx (m + 1) = e₁ := by
  grind [chordPoly, Polygon.vtx]

theorem chordPoly_edge_lt (W : Polygon) (i : ℕ) (e₁ e₂ : Point) (hk : k + 1 < m) :
    (chordPoly W i m e₁ e₂).edge k = W.edge ((i + 1 + k) % W.n) := by
  unfold Polygon.edge
  rwd [chordPoly_n, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2), chordPoly_vtx_lt,
    chordPoly_vtx_lt W i e₁ e₂ hk, Existence.mod_add_one_mod]

theorem chordPoly_edge_pen (W : Polygon) (i : ℕ) (e₁ e₂ : Point) (hm : 0 < m) :
    (chordPoly W i m e₁ e₂).edge (m - 1) = Chazelle.segment (W.vtx ((i + m) % W.n)) e₂ := by
  unfold Polygon.edge
  rwd [chordPoly_n, show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega : m < m + 2),
    chordPoly_vtx_lt, chordPoly_vtx_m, show i + 1 + (m - 1) = i + m by omega]

theorem chordPoly_edge_m (W : Polygon) (i m : ℕ) (e₁ e₂ : Point) :
    (chordPoly W i m e₁ e₂).edge m = Chazelle.segment e₂ e₁ := by
  unfold Polygon.edge
  rw [chordPoly_n, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), chordPoly_vtx_m, chordPoly_vtx_m1]

theorem chordPoly_edge_last (W : Polygon) (i : ℕ) (e₁ e₂ : Point) (hm : 0 < m) :
    (chordPoly W i m e₁ e₂).edge (m + 1) = Chazelle.segment e₁ (W.vtx ((i + 1) % W.n)) := by
  unfold Polygon.edge
  rw [chordPoly_n, show m + 1 + 1 = m + 2 by ring, Nat.mod_self, chordPoly_vtx_m1,
    chordPoly_vtx_lt W i e₁ e₂ hm, add_zero]

/-- **The parity flip across an interior chord**: for a chord `[e₁, e₂]` of the interior with
`e₁` on edge `i`, `e₂` on edge `j`, the walk `chordPoly` has its boundary in `∂W ∪ [e₁, e₂]` and
its parity flips across every interior point of the chord. -/
theorem chord_parity_flip (hW : W.Simple) (h12 : e₁.1 ≠ e₂.1)
    (hopen : ∀ s ∈ Ioo (0 : ℝ) 1, lerp e₁ e₂ s ∈ W.filled \ W.boundary)
 (hi : i < W.n) (hj : j < W.n) (he₁ : e₁ ∈ W.edge i) (he₂ : e₂ ∈ W.edge j)
 (hz : z ∈ Chazelle.segment e₁ e₂) (hzD : z ∈ W.filled \ W.boundary) :
    ∃ Γ : Polygon, Γ.boundary ⊆ W.boundary ∪ Chazelle.segment e₁ e₂ ∧
      ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
        (z.1, z.2 + ε) ∉ Γ.boundary ∧ (z.1, z.2 - ε) ∉ Γ.boundary ∧
          parity Γ (z.1, z.2 + ε) ≠ parity Γ (z.1, z.2 - ε) := by
  have hn := simple_three_le hW
  set m := (j + W.n - i) % W.n with hm
  have hmv : (0 < m ∧ m < W.n) ∧ (i + m) % W.n = j := by
    rcases lt_or_gt_of_ne (show i ≠ j by
        rintro rfl
        apply (hopen (1 / 2) ⟨by norm_num, by norm_num⟩).2
        exact ⟨i, hi, Geometry.segment_subset_of_convex (Geometry.segment_convex _ _) he₁ he₂
          (auto lerp_mem_segment)⟩) with h | h
    · rw [hm, show (j + W.n - i) % W.n = j - i by
          rwd [show j + W.n - i = (j - i) + W.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]]
      refine ⟨by omega, ?_⟩
      rw [show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
    · rw [hm, auto Nat.mod_eq_of_lt]
      refine ⟨by omega, ?_⟩
      rw [show i + (j + W.n - i) = j + W.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  set Γ := chordPoly W i m e₁ e₂ with hΓ
  have hΓn : Γ.n = m + 2 := chordPoly_n W i m e₁ e₂
  -- all edges but `m` are in the boundary of `W`
  have hedge : ∀ k, k < m + 2 → k ≠ m → Γ.edge k ⊆ W.boundary := by
    intro k hk hkm
    rcases Nat.lt_or_ge (k + 1) m with h | h
    · rw [hΓ, chordPoly_edge_lt W i e₁ e₂ h]
      exact Existence.edge_subset_boundary W (auto Nat.mod_lt)
    · rcases (show k = m - 1 ∨ k = m + 1 by omega) with rfl | rfl
      · rw [hΓ, chordPoly_edge_pen W i e₁ e₂ hmv.1.1, hmv.2]
        exact (Geometry.segment_subset_of_convex (Geometry.segment_convex _ _)
          (Geometry.left_mem_segment _ _) he₂).trans (Existence.edge_subset_boundary W hj)
      · rw [hΓ, chordPoly_edge_last W i e₁ e₂ hmv.1.1]
        exact (Geometry.segment_subset_of_convex (Geometry.segment_convex _ _) he₁
          (Geometry.right_mem_segment _ _)).trans (Existence.edge_subset_boundary W hi)
  refine ⟨Γ, ?_, ?_⟩
  · rintro x ⟨k, hk, hxk⟩
    rw [hΓn] at hk
    by_cases hkm : k = m
    · subst hkm
      right
      rw [hΓ, chordPoly_edge_m, Geometry.segment_comm] at hxk
      omega
    grind
  · have hmn : m < Γ.n := by omega
    have hsucc : (m + 1) % Γ.n = m + 1 := by exact auto Nat.mod_eq_of_lt
    exact auto parity_flip Γ hmn (by rw [hΓ, chordPoly_edge_m, Geometry.segment_comm]; omega) (by grind [chordPoly_vtx_m1, chordPoly_vtx_m]) (by
        rw [hΓ, chordPoly_vtx_m]
        rintro rfl
        grind [Polygon.boundary]) (by grind [chordPoly_vtx_m1, Polygon.boundary])

/-- The endpoints of a horizontal chord of the interior are on the boundary. -/
theorem hchord_end_mem_boundary
    (h : IsHChordIn (W.filled \ W.boundary) y a b) :
    ((a, y)) ∈ W.boundary ∧ ((b, y)) ∈ W.boundary := by
  have key : ∀ x : ℝ, ((x, y) : Point) ∉ W.filled \ W.boundary →
      (∀ ε > 0, ∃ x', |x' - x| < ε ∧ ((x', y) : Point) ∈ W.filled \ W.boundary) →
      ((x, y) : Point) ∈ W.boundary := by
    intro x hx happ
    by_contra hb
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_filled W).isOpen_compl _ (show ((x, y) : Point) ∉ W.filled by grind)
    obtain ⟨x', hx'⟩ := happ r hr
    apply hball (show ((x', y) : Point) ∈ ball ((x, y) : Point) r by
      rw_mem_ball
      grind)
    grind
  have hlt := h.lt
  refine ⟨key a h.left_not fun ε hε => ?_, key b h.right_not fun ε hε => ?_⟩
  · refine ⟨a + min ε (b - a) / 2, ?_, h.open_mem _ ?_ ?_⟩
    all_goals grind
  · refine ⟨b - min ε (b - a) / 2, ?_, h.open_mem _ ?_ ?_⟩
    all_goals grind

/-- The open part of `[(a, y), (b, y)]` of a horizontal chord. -/
theorem hchord_open (h : IsHChordIn D y a b) :
    ∀ s ∈ Ioo 0 1, lerp ((a, y)) (b, y) s ∈ D := by
  intro_s_2

/-- **Every finite family of horizontal chords of the interior is a chord system.** -/
theorem chordSystem (hW : W.Simple) {F : Set (Set Point)} (hfin : F.Finite)
    (hF : ∀ c ∈ F, ∃ y a b : ℝ, IsHChordIn (W.filled \ W.boundary) y a b ∧ c = hseg y a b) :
    ChordSystem (W.filled \ W.boundary) F where
  isOpen := isOpen_filled_sdiff_boundary hW
  finite := hfin
  hchord := hF
  walk := by
    intro c hc z hz hzD
    obtain ⟨y, a, b, h, rfl⟩ := hF c hc
    rw [FactsChain.hseg_eq_segment h.lt.le] at hz ⊢
    obtain ⟨ha, hb⟩ := hchord_end_mem_boundary h
    obtain ⟨i, hi, hai⟩ := ha
    obtain ⟨j, hj, hbj⟩ := hb
    obtain ⟨Γ, hΓ, hflip⟩ := chord_parity_flip hW (by exact h.lt.ne) (hchord_open h)
      hi hj hai hbj hz hzD
    refine ⟨Γ, hΓ.trans ?_, hflip⟩
    grind

/-! ## Reach -/

/-- **Reach for a simple polygon with the interior on the left.** -/
theorem reach (hW : W.Simple) (hL : orient W = 1) (hz : z ∈ W.filled \ W.boundary)
    (hzv : ∀ i < W.n, z.2 ≠ (W.vtx i).2) :
    ∃ s > 0, (∀ s' ∈ Ico 0 s, ((z.1 + s', z.2)) ∈ W.filled \ W.boundary) ∧
      ∃ p < W.n, ∃ t ∈ Ioo 0 1, W.sidePt p t = ((z.1 + s, z.2)) ∧
        (W.vtx p).2 < (W.vtx ((p + 1) % W.n)).2 := by
  obtain ⟨s, hs, hseg, hq⟩ := exists_first_exit (isOpen_filled_sdiff_boundary hW) hz
    (R := W.coordBound + 1) fun x hx => by
      have := (abs_le.1 (filled_subset_square W hx.1).1).2; linarith
  refine ⟨s, hs, hseg, ?_⟩
  set q : Point := (z.1 + s, z.2) with hqdef
  -- the exit point is filled, hence on the boundary
  have hqf : q ∈ W.filled := by
    by_contra hnf
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_filled W).isOpen_compl _ hnf
    set ε := min r s / 2 with hε
    apply hball (show ((z.1 + (s - ε), z.2) : Point) ∈ ball q r by
      rw_mem_ball
      grind)
    grind
  have hqb : q ∈ W.boundary := by
    grind
  obtain ⟨p, hp, t, ht, hqe⟩ := auto exists_openEdge_of_mem_boundary W
  refine ⟨p, hp, t, ht, hqe.symm, ?_⟩
  set u := W.vtx p
  set v := W.vtx ((p + 1) % W.n)
  rcases lt_trichotomy u.2 v.2 with h | h | h
  · omega
  · grind
  · exfalso
    obtain ⟨r, hr⟩ := auto edge_local
    set ε := min r s / 2 with hε
    have_hε0_2
    have hx : ((z.1 + (s - ε), z.2) : Point) ∈ ball (W.sidePt p t) r := by
      rw [show W.sidePt p t = q from hqe.symm, mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      grind
    have hq0 : det u v q = 0 := by grind
    have hdet : det u v ((z.1 + (s - ε), z.2) : Point) < 0 := by
      have_e_4
      nlinarith
    grind

/-! ## The interior walk -/

/-- The reversed polygon. -/
theorem rev_n (Q : Polygon) : (⟨Q.vertices.reverse⟩ : Polygon).n = Q.n := by
  simp [Polygon.n]

theorem rev_vtx (Q : Polygon) : ∀ k < Q.n, (⟨Q.vertices.reverse⟩ : Polygon).vtx k =
    Q.vtx (Q.n - 1 - k) := by
  grind [Polygon.n, Polygon.vtx]

/-- **The interior walk** of a simple polygon is a simple polygon with the same boundary and
filled region, with the interior on its left. -/
theorem interiorWalk_spec {Q : Polygon} (hQ : Q.Simple) :
    Q.interiorWalk.Simple ∧ Q.interiorWalk.boundary = Q.boundary ∧
      Q.interiorWalk.filled = Q.filled ∧ orient Q.interiorWalk = 1 := by
  classical
  unfold Polygon.interiorWalk
  split_ifs with h
  · grind [orient]
  · set R : Polygon := ⟨Q.vertices.reverse⟩ with hR
    have hn := rev_n Q
    have hv := rev_vtx Q
    have hRs : R.Simple := auto Mountain.rev_simple
    refine ⟨hRs, Mountain.rev_boundary hn hv, Mountain.rev_filled hn hv, ?_⟩
    have hn3 := simple_three_le hQ
    obtain ⟨e1, e2⟩ := auto Mountain.rev_endpoints hn hv (k := 0)
    apply Mountain.orient_eq_of_eventually hRs (i := 0) (by grind)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩ (Or.inl rfl)
    set e := Mountain.revEdge Q.n 0 with he
    filter_upwards [eventually_offset_orient hQ (show e < Q.n by grind) (t := 1 / 2) ⟨by norm_num, by norm_num⟩]
      with δ hδ
    rw [Mountain.rev_filled hn hv, e1, e2, one_mul, offset_reverse, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    grind [orient]

/-- **Walk axioms from a simple polygon** with the interior on its left. -/
theorem walkAx_of_simple (hW : W.Simple) (hL : orient W = 1) (M : Model)
    (hMW : M.W = W) (hD : M.D = W.filled \ W.boundary)
    (hAdm : M.Adm = {c | ∃ y a b, IsHChordIn M.D y a b ∧ c = hseg y a b}) : WalkAx M := by
  obtain ⟨D, W', counted, Adm, Full⟩ := M
  simp only at hMW hD hAdm
  subst hMW hD hAdm
  exact {
    isOpen := isOpen_filled_sdiff_boundary hW
    preconn := filled_sdiff_boundary_connected hW
    nonempty := filled_sdiff_boundary_nonempty hW
    nd := fun p hp => simple_vtx_succ_ne hW hp
    trace := fun p hp t ht ht1 hD =>
      hD.2 (Existence.edge_subset_boundary _ hp (auto lerp_mem_segment))
    clean := fun p hp t ht ht1 => auto clean
    sys := fun F hF hfin => auto chordSystem
    ends := by
      intro c hc
      obtain ⟨y, a, b, h, rfl⟩ := hc
      obtain ⟨ha, hb⟩ := hchord_end_mem_boundary h
      have hopen := hchord_open h
      have_hab
      have hseg := FactsChain.hseg_eq_segment (y := y) h.lt.le
      refine ⟨(a, y), (b, y), hab, hseg, rfl, hopen, ?_, ?_⟩
      · grind [walkEnd]
      · rw [hseg, Geometry.segment_comm]
        exact walkEnd hW hL hab.symm hb (WalkAx.open_rev hopen)
    reach := fun z hz hzv => auto reach }

end FactsInterior

/-- **The interior model of a simple polygon satisfies the walk axioms.** -/
theorem walkAx_interiorModel {Q : Polygon} (hQ : Q.Simple) : WalkAx Q.interiorModel := by
  grind [FactsInterior.interiorWalk_spec, FactsInterior.walkAx_of_simple, Polygon.interiorModel]

/-- **The chain model of a chain of a simple polygon satisfies the walk axioms.** -/
theorem walkAx_chainModel {C : Chain} (hP : C.P.Simple) : WalkAx C.model :=
  FactsChain.walkAx C hP

/-- **Every good model satisfies the walk axioms.** -/
theorem walkAx_of_goodModel {M : Model} (h : M.GoodModel) : WalkAx M := by
  grind [Core.Model.GoodModel, walkAx_interiorModel, walkAx_chainModel]
