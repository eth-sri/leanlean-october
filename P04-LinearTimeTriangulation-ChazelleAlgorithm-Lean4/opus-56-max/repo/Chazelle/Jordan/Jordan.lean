module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Jordan.Local

/-!
# The polygonal Jordan curve theorem

For a simple polygon `P` the complement of the boundary has exactly two connected components:
the bounded one (the points of odd crossing parity) and the unbounded one (even parity).

Main statements (all for `hP : P.Simple`):

* `parity_true_iff_bounded`: off the boundary, `parity P z = true ↔` the component of `z` is
  bounded;
* `mem_filled_iff`: off the boundary, `z ∈ P.filled ↔ parity P z = true`;
* `filled_compl_connected`, `filled_compl_eq_component`: `P.filledᶜ` is the (preconnected)
  component of any of its points;
* `interior_filled`: `interior P.filled = P.filled \ P.boundary`, which is open, preconnected and
  nonempty;
* `edge_sides`: near every edge, exactly one of the two sides is filled;
* `boundary_subset_closure_interior`, `boundary_subset_closure_compl`.

The proof: the left sides of all edges lie in one component and the right sides in another
(`side_component_exists`, by the parallelogram argument along an edge and the sector lemma at
each vertex); every component of the complement reaches an edge (`component_touches_edge`, by a
frontier argument), so there are at most two components; the flip lemma shows the two sides of a
non-vertical edge have different parities, so there are exactly two.
-/

namespace Chazelle.Jordan

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Geometry (lerp lerp_fst lerp_snd det_lerp continuous_lerp lerp_zero lerp_one
  lerp_mem_segment point_ext point_ext_iff det_lerp_self isBoundedSet_of_subset)

/-! ### Convexity helpers -/

variable {a b s s' σ t₁ t₂ δ₀ t δ r : ℝ} {c u v z q x w : Point} {P : Polygon} {i : ℕ}

theorem combo_lt {c : ℝ} (ha : c < a) (hb : c < b) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : s + s' = 1) : c < s * a + s' * b := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · have : s' = 1 := by linarith
    subst this; grind
  · have e : c = s * c + s' * c := by grind
    nlinarith [mul_lt_mul_of_pos_left ha hs, mul_le_mul_of_nonneg_left hb.le hs']

theorem combo_gt {c : ℝ} (ha : a < c) (hb : b < c) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : s + s' = 1) : s * a + s' * b < c := by
  have := combo_lt (neg_lt_neg ha) (neg_lt_neg hb) hs hs' h
  linarith

theorem convex_fst_gt (c : ℝ) : Convex ℝ {x : Point | c < x.1} := by
  intro x hx y hy s s' hs hs' h
  show c < (s • x + s' • y).1
  simp only [Geometry.add_fst, Geometry.smul_fst]
  grind [combo_lt]

theorem convex_fst_lt (c : ℝ) : Convex ℝ {x : Point | x.1 < c} := by
  intro x hx y hy s s' hs hs' h
  show (s • x + s' • y).1 < c
  simp only [Geometry.add_fst, Geometry.smul_fst]
  grind [combo_gt]

theorem convex_snd_gt (c : ℝ) : Convex ℝ {x : Point | c < x.2} := by
  intro x hx y hy s s' hs hs' h
  show c < (s • x + s' • y).2
  simp only [Geometry.add_snd, Geometry.smul_snd]
  grind [combo_lt]

theorem convex_snd_lt (c : ℝ) : Convex ℝ {x : Point | x.2 < c} := by
  intro x hx y hy s s' hs hs' h
  show (s • x + s' • y).2 < c
  simp only [Geometry.add_snd, Geometry.smul_snd]
  grind [combo_gt]

/-! ### The parallelogram along an edge -/

/-- The open parallelogram of `σ`-side offset points of the segment `u v`, with parameters in
`(t₁, t₂)` and offsets in `(0, δ₀)`. -/
def par (u v : Point) (σ t₁ t₂ δ₀ : ℝ) : Set Point :=
  {x | ∃ t δ, t₁ < t ∧ t < t₂ ∧ 0 < δ ∧ δ < δ₀ ∧ x = offset u v t (σ * δ)}

theorem offset_mem_par (h1 : t₁ < t) (h2 : t < t₂)
    (h3 : 0 < δ) (h4 : δ < δ₀) : offset u v t (σ * δ) ∈ par u v σ t₁ t₂ δ₀ :=
  ⟨t, δ, h1, h2, h3, h4, rfl⟩

/-- Convex combinations of offset points. -/
theorem smul_offset_add_smul_offset (u v : Point) (t t' δ δ' s s' : ℝ) (h : s + s' = 1) :
    s • offset u v t δ + s' • offset u v t' δ' =
      offset u v (s * t + s' * t') (s * δ + s' * δ') := by
  have : s' = 1 - s := by linarith
  subst this
  apply point_ext <;> simp only [Geometry.add_fst, Geometry.add_snd, Geometry.smul_fst,
    Geometry.smul_snd, offset_fst, offset_snd] <;> ring

/-- The parallelogram is convex. -/
theorem convex_par (u v : Point) (σ t₁ t₂ δ₀ : ℝ) : Convex ℝ (par u v σ t₁ t₂ δ₀) := by
  rintro x ⟨t, δ, ht1, ht2, hδ1, hδ2, rfl⟩ y ⟨t', δ', ht1', ht2', hδ1', hδ2', rfl⟩ s s' hs hs' h
  refine ⟨s * t + s' * t', s * δ + s' * δ', auto combo_lt, auto combo_gt,
    auto combo_lt, auto combo_gt, ?_⟩
  rw [smul_offset_add_smul_offset u v _ _ _ _ s s' h]
  grind

section
variable (hP : P.Simple) (hi : i < P.n) (hσ : σ ≠ 0)
include hP hi hσ

/-- For a compact sub-segment of an open edge there is a thin parallelogram on either side
avoiding the boundary. -/
theorem exists_par_subset_compl
    (ht₁ : 0 < t₁) (ht₂ : t₂ < 1) :
    ∃ δ₀ > 0, par (P.vtx i) (P.vtx ((i + 1) % P.n)) σ t₁ t₂ δ₀ ⊆ P.boundaryᶜ := by
  set_u
  have huv : u ≠ v := simple_vtx_succ_ne hP hi
  set K := lerp u v '' Icc t₁ t₂ with hK
  have hKc : IsCompact K := isCompact_Icc.image (continuous_lerp u v)
  set O := (⋃ j ∈ (Finset.range P.n).erase i, P.edge j)ᶜ with hO
  have hOo : IsOpen O := (isClosed_biUnion_finset fun j _ => isClosed_edge P j).isOpen_compl
  obtain ⟨δ', hδ', hthick⟩ := hKc.exists_thickening_subset_open hOo (by
      rintro _ ⟨t, ht, rfl⟩
      simp only [hO, mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_range, not_exists]
      rintro j ⟨hji, hj⟩ hmem
      exact auto simple_openEdge_not_mem_other hP hi _ hj hji hmem)
  have hden : 0 < |σ| * ‖nrm u v‖ + 1 := by positivity
  refine ⟨δ' / (|σ| * ‖nrm u v‖ + 1), by positivity, ?_⟩
  rintro x ⟨t, δ, ht1, ht2, hδ1, hδ2, rfl⟩ hb
  obtain ⟨j, hj, hxj⟩ := hb
  by_cases hji : j = i
  · -- not on edge `i`: the determinant is nonzero
    subst hji
    have h0 := Geometry.det_eq_zero_of_mem_segment hxj
    rw [det_offset] at h0
    exact (mul_ne_zero hσ hδ1.ne') (by
      rcases mul_eq_zero.1 h0 with h | h
      · omega
      · exact absurd h (sqLen_pos huv).ne')
  · -- not on another edge: the point is in the thickening
    have := hthick (show offset u v t (σ * δ) ∈ thickening δ' K by
        rw [mem_thickening_iff]
        refine ⟨lerp u v t, by grind, ?_⟩
        unfold offset
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ1]
        calc |σ| * δ * ‖nrm u v‖ = δ * (|σ| * ‖nrm u v‖) := by ring
          _ ≤ δ * (|σ| * ‖nrm u v‖ + 1) := by nlinarith
          _ < δ' / (|σ| * ‖nrm u v‖ + 1) * (|σ| * ‖nrm u v‖ + 1) :=
            mul_lt_mul_of_pos_right hδ2 hden
          _ = δ' := div_mul_cancel₀ _ hden.ne')
    simp only [hO, mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_range,
      not_exists] at this
    grind

/-- **All offset points on one side of an edge lie in one component.** -/
theorem edge_side_component :
    ∃ c ∈ P.boundaryᶜ, ∀ t ∈ Ioo 0 1, ∀ᶠ δ in 𝓝[>] 0,
      offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (σ * δ) ∈ connectedComponentIn P.boundaryᶜ c := by
  set_u
  obtain ⟨δs, hδs, hpar⟩ := auto exists_par_subset_compl hP hi hσ (t₁ := 1 / 4) (t₂ := 3 / 4)
  have hc : offset u v (1 / 2) (σ * (δs / 2)) ∈ par u v σ (1 / 4) (3 / 4) δs :=
    auto offset_mem_par _ _ (by positivity) (by linarith)
  refine ⟨offset u v (1 / 2) (σ * (δs / 2)), hpar hc, ?_⟩
  intro t ht
  set t₁ := min t (1 / 2) / 2 with ht₁
  set t₂ := (max t (1 / 2) + 1) / 2 with ht₂
  obtain ⟨δ₀, hδ₀, hpar'⟩ := exists_par_subset_compl hP hi hσ (show 0 < t₁ by
      rw [ht₁]; have := ht.1; positivity) (show t₂ < 1 by
      rw [ht₂]; have := max_lt ht.2 (by norm_num : (1 / 2 : ℝ) < 1); linarith)
  set δ₁ := min δ₀ δs with hδ₁
  have hm2 : offset u v (1 / 2) (σ * (δ₁ / 2)) ∈ par u v σ (1 / 4) (3 / 4) δs :=
    auto offset_mem_par _ _ (by positivity)
  have hsub : par u v σ t₁ t₂ δ₀ ⊆
      connectedComponentIn P.boundaryᶜ (offset u v (1 / 2) (σ * (δs / 2))) := by
    rw [connectedComponentIn_eq ((convex_par u v σ _ _ _).isPreconnected.subset_connectedComponentIn hc hpar hm2)]
    exact (convex_par u v σ _ _ _).isPreconnected.subset_connectedComponentIn (auto offset_mem_par (by rw [ht₁]; have := min_le_right t (1 / 2); linarith) (by
          rw [ht₂]; have := le_max_right t (1 / 2); linarith) (by positivity)) hpar'
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  grind [offset_mem_par]

end

/-! ### Chaining around the boundary -/

/-- **All left sides (resp. all right sides) of all edges lie in one component.** -/
theorem side_component_exists (hP : P.Simple) (hσ : σ = 1 ∨ σ = -1) :
    ∃ c ∈ P.boundaryᶜ, ∀ i, i < P.n → ∀ t ∈ Ioo 0 1, ∀ᶠ δ in 𝓝[>] 0,
      offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (σ * δ) ∈ connectedComponentIn P.boundaryᶜ c := by
  have hn := simple_three_le hP
  have hex : ∀ i, ∃ c : Point, i < P.n → c ∈ P.boundaryᶜ ∧ ∀ t ∈ Ioo 0 1,
      ∀ᶠ δ in 𝓝[>] 0,
        offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (σ * δ) ∈ connectedComponentIn P.boundaryᶜ c := by
    intro i
    by_cases hi : i < P.n
    · obtain ⟨c⟩ := edge_side_component hP hi (show σ ≠ 0 by grind)
      grind
    · exact ⟨(0, 0), by omega⟩
  choose c hc using hex
  -- consecutive edges share the component
  have hstep : ∀ i, i + 1 < P.n →
      connectedComponentIn P.boundaryᶜ (c (i + 1)) = connectedComponentIn P.boundaryᶜ (c i) := by
    intro i hi1
    obtain ⟨U, hU1, hU2, hU3⟩ := auto vertex_sector
    rw [show prevIdx P (i + 1) = i by
        rw [prevIdx_eq P hi1]; simp] at hU3
    have hci := (auto hc i).2
    have hci1 := (hc (i + 1) hi1).2
    rw [Nat.mod_eq_of_lt hi1] at hci
    obtain ⟨s, hs, hs01⟩ := (hU3.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨δ, ⟨⟨hx, hy⟩, hxc⟩, hyc⟩ :=
      ((hs.and (auto hci (1 - s))).and (hci1 s hs01)).exists
    rw [connectedComponentIn_eq hyc, connectedComponentIn_eq ((show U ⊆ connectedComponentIn P.boundaryᶜ (c i) by
        rw [connectedComponentIn_eq hxc]
        exact hU2.subset_connectedComponentIn hx hU1) hy)]
  have hall : ∀ i, i < P.n →
      connectedComponentIn P.boundaryᶜ (c i) = connectedComponentIn P.boundaryᶜ (c 0) := by
    intro i
    induction i with
    | zero => grind
    | succ k ih => grind
  refine ⟨c 0, by grind, fun i hi t ht => ?_⟩
  filter_upwards [(hc i hi).2 t ht] with δ hδ
  grind

/-! ### Every component reaches an edge -/

/-- The punctured ball is preconnected. -/
theorem isPreconnected_punctured_ball (q : Point) (hr : 0 < r) :
    IsPreconnected (ball q r \ {q}) := by
  have hr2 : |r / 2| < r := by rw [abs_of_pos (by positivity)]; linarith
  have hp12 : ((q.1 + r / 2, q.2 + r / 2) : Point) ∈ ball q r := by
    rw [mem_ball_iff_abs]; grind
  have hp23 : ((q.1 + r / 2, q.2 - r / 2) : Point) ∈ ball q r := by
    rw [mem_ball_iff_abs]; grind
  have hp34 : ((q.1 - r / 2, q.2 - r / 2) : Point) ∈ ball q r := by
    rw [mem_ball_iff_abs]; grind
  have h1234 : IsPreconnected ((((ball q r ∩ {x : Point | q.2 < x.2}) ∪
      (ball q r ∩ {x : Point | q.1 < x.1})) ∪ (ball q r ∩ {x : Point | x.2 < q.2})) ∪
      (ball q r ∩ {x : Point | x.1 < q.1})) :=
    IsPreconnected.union ((q.1 - r / 2, q.2 - r / 2) : Point)
      (by grind)
      (by grind) (IsPreconnected.union ((q.1 + r / 2, q.2 - r / 2) : Point)
        (by grind)
        (by grind) (IsPreconnected.union ((q.1 + r / 2, q.2 + r / 2) : Point)
          (by grind) (by grind) (((convex_ball q r).inter (convex_snd_gt q.2)).isPreconnected) (((convex_ball q r).inter (convex_fst_gt q.1)).isPreconnected)) (((convex_ball q r).inter (convex_snd_lt q.2)).isPreconnected)) (((convex_ball q r).inter (convex_fst_lt q.1)).isPreconnected)
  convert h1234 using 1
  ext x
  simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
  constructor
  all_goals grind

/-- The frontier of a component of the complement of the boundary lies in the boundary. -/
theorem frontier_component_subset_boundary (P : Polygon) (z : Point) :
    frontier (connectedComponentIn P.boundaryᶜ z) ⊆ P.boundary := by
  intro q hq
  by_contra hqb
  rw [(isOpen_connectedComponentIn_boundary_compl P z).frontier_eq] at hq
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hq.1 _ (connectedComponentIn_mem_nhds ((isOpen_boundary_compl P).mem_nhds hqb))
  have : connectedComponentIn P.boundaryᶜ z = connectedComponentIn P.boundaryᶜ q := by
    rw [connectedComponentIn_eq hy2, connectedComponentIn_eq hy1]
  exact hq.2 (this ▸ mem_connectedComponentIn hqb)

/-- Every component of the complement of the boundary has a frontier point on an open edge. -/
theorem exists_frontier_point (hP : P.Simple) (hz : z ∉ P.boundary) :
    ∃ q, q ∈ frontier (connectedComponentIn P.boundaryᶜ z) ∧ q ∈ P.boundary ∧
      ∀ j, j < P.n → q ≠ P.vtx j := by
  have hn := simple_three_le hP
  set U := connectedComponentIn P.boundaryᶜ z with hUdef
  have hU : IsOpen U := isOpen_connectedComponentIn_boundary_compl P z
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hUb : U ⊆ P.boundaryᶜ := connectedComponentIn_subset _ _
  have hfr : frontier U ⊆ P.boundary := frontier_component_subset_boundary P z
  have hne : (frontier U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at h
    rcases isClopen_iff.1 h with h | h
    · grind
    · exact auto hUb _ ⟨0, by omega, Geometry.left_mem_segment _ _⟩
  by_contra hcon
  obtain ⟨q, hq⟩ := hne
  obtain ⟨j, hj, rfl⟩ := (show ∀ q ∈ frontier U, ∃ j, j < P.n ∧ q = P.vtx j by
      grind) q hq
  -- a ball around the vertex containing no other vertex
  set V := ((((Finset.range P.n).image P.vtx).erase (P.vtx j) : Finset Point) : Set Point)
    with hV
  have hVc : IsClosed V := (Finset.finite_toSet _).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVc.isOpen_compl _ (show P.vtx j ∉ V by grind)
  set D := ball (P.vtx j) r \ {P.vtx j} with hD
  have hDfr : ∀ x ∈ D, x ∉ frontier U := by
    grind
  obtain ⟨ε, hεb, hε01⟩ := ((tendsto_lerp_zero (P.vtx j) (P.vtx ((j + 1) % P.n))).eventually
    (isOpen_ball.mem_nhds (mem_ball_self hr))).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) |>.exists
  exact hUb (((isPreconnected_punctured_ball _ hr).subset_left_of_subset_union hU
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (by
        intro x hx
        by_cases hxU : x ∈ U
        · grind
        · right
          intro hxc
          exact hDfr x hx (by rw [hU.frontier_eq]; grind)) (by
        obtain ⟨y, hyb, hyU⟩ := mem_closure_iff.1 (frontier_subset_closure hq) _ isOpen_ball
          (mem_ball_self hr)
        refine ⟨y, ⟨hyb, ?_⟩, hyU⟩
        rw [hU.frontier_eq] at hq
        rintro rfl
        exact hq.2 hyU)) ⟨hεb, fun h => lerp_ne_left (simple_vtx_succ_ne hP hj) hε01.1 (mem_singleton_iff.1 h)⟩) ⟨j, hj, lerp_mem_segment _ _ hε01.1.le hε01.2.le⟩

/-- A side of the strip around an open edge avoids the boundary. -/
theorem side_subset_compl (P : Polygon)
    (hstrip : ∀ x ∈ ball q r, (x ∈ P.boundary ↔ det u v x = 0)) (σ : ℝ) :
    ball q r ∩ {x | 0 < σ * det u v x} ⊆ P.boundaryᶜ := by
  rintro x ⟨hxb, hx⟩ hxB
  have hx' : 0 < σ * det u v x := hx
  rw [(hstrip x hxb).1 hxB, mul_zero] at hx'
  grind

/-- A side of the strip around an open edge lies in the component of any of its points. -/
theorem side_subset_component (P : Polygon)
    (hstrip : ∀ x ∈ ball q r, (x ∈ P.boundary ↔ det u v x = 0))
 (hx : x ∈ ball q r ∩ {x | 0 < σ * det u v x})
    (hxc : x ∈ connectedComponentIn P.boundaryᶜ c) :
    ball q r ∩ {x | 0 < σ * det u v x} ⊆ connectedComponentIn P.boundaryᶜ c := by
  rw [connectedComponentIn_eq hxc]
  exact ((convex_ball q r).inter (convex_det_pos u v σ)).isPreconnected.subset_connectedComponentIn
    hx (side_subset_compl P hstrip σ)

/-- **Every component reaches an edge**: the component of any point off the boundary contains,
for some edge `i`, some parameter `t` and some side `σ`, all the offset points
`offset t (σ * δ)` for small `δ`. -/
theorem component_touches_edge (hP : P.Simple) (hz : z ∉ P.boundary) :
    ∃ i, i < P.n ∧ ∃ t ∈ Ioo 0 1, ∃ σ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ δ in 𝓝[>] 0,
        offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (σ * δ) ∈ connectedComponentIn P.boundaryᶜ z := by
  obtain ⟨q, hqf, hqb, hqv⟩ := exists_frontier_point hP hz
  obtain ⟨i, hi, t₀, ht₀, rfl⟩ := exists_openEdge_of_mem_boundary P hqb hqv
  set_u
  obtain ⟨r, hr, hstrip⟩ := auto strip
  obtain ⟨y, hyb, hyU⟩ := mem_closure_iff.1 (frontier_subset_closure hqf) _ isOpen_ball
    (mem_ball_self hr)
  have hyB : y ∉ P.boundary := connectedComponentIn_subset _ _ hyU
  refine ⟨i, hi, t₀, ht₀, ?_⟩
  rcases lt_or_gt_of_ne (show det u v y ≠ 0 by grind) with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [eventually_offset_mem (-1) isOpen_ball (mem_ball_self hr),
      self_mem_nhdsWithin] with δ hδ hδ0
    refine (auto side_subset_component P hstrip (σ := -1)
        _ hyU) ⟨hδ, ?_⟩
    show 0 < (-1) * det u v (offset u v t₀ ((-1) * δ))
    rw [det_offset]; nlinarith [mul_pos hδ0 (sqLen_pos (simple_vtx_succ_ne hP hi))]
  · refine_inl
    filter_upwards [eventually_offset_mem 1 isOpen_ball (mem_ball_self hr),
      self_mem_nhdsWithin] with δ hδ hδ0
    refine (auto side_subset_component P hstrip (σ := 1)
        _ hyU) ⟨hδ, ?_⟩
    show 0 < 1 * det u v (offset u v t₀ (1 * δ))
    rw [det_offset]; nlinarith [mul_pos hδ0 (sqLen_pos (simple_vtx_succ_ne hP hi))]

/-! ### A non-vertical edge, and the two sides have different parities -/

/-- A simple polygon has a non-vertical edge. -/
theorem exists_nonvertical_edge (hP : P.Simple) :
    ∃ i, i < P.n ∧ (P.vtx i).1 ≠ (P.vtx ((i + 1) % P.n)).1 := by
  have hn := simple_three_le hP
  by_contra hcon
  have hall : ∀ i, i < P.n → (P.vtx i).1 = (P.vtx 0).1 := by
    intro i
    induction i with
    | zero => grind
    | succ k ih =>
      intro hk
      have := auto (show ∀ i, i < P.n → (P.vtx i).1 = (P.vtx ((i + 1) % P.n)).1 by
          grind) k
      rw [Nat.mod_eq_of_lt hk] at this
      grind
  obtain ⟨k, hk, hmax⟩ := auto Finset.exists_max_image (Finset.range P.n) fun i => (P.vtx i).2
  rw [Finset.mem_range] at hk
  set j := prevIdx P k with hj
  have hjn : j < P.n := prevIdx_lt P hk
  have hji : j ≠ k := prevIdx_ne P hn hk
  have hks := succIdx_lt P hk
  set a := P.vtx j with ha
  set v := P.vtx k with hv
  set b := P.vtx ((k + 1) % P.n) with hb
  have hav : a ≠ v := simple_vtx_ne hP hjn hk hji
  have hvb : v ≠ b := simple_vtx_succ_ne hP hk
  have hb1 : b.1 = v.1 := by grind
  have ha2 : a.2 < v.2 := by
    grind
  have hb2 : b.2 < v.2 := by
    grind
  set ε := min (v.2 - a.2) (v.2 - b.2) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεa : ε < v.2 - a.2 := by rw [hε]; have := min_le_left (v.2 - a.2) (v.2 - b.2); linarith
  have hεb : ε < v.2 - b.2 := by rw [hε]; have := min_le_right (v.2 - a.2) (v.2 - b.2); linarith
  set p : Point := (v.1, v.2 - ε) with hp
  have hp1 : p ∈ Chazelle.segment a v :=
    auto mem_segment_of_vertical
  have hp2 : p ∈ Chazelle.segment v b := by
    rw [Geometry.segment_comm]
    exact auto mem_segment_of_vertical
  have hmem : p ∈ P.edge j ∩ P.edge k := by
    rw [edge_prevIdx P hk]; grind [Polygon.edge]
  rw [auto simple_edge_inter] at hmem
  obtain ⟨h1⟩ := hmem
  grind

/-- The vertical displacements of a point of the line through `u v`. -/
theorem det_vertical_shift (u v m : Point) (ε : ℝ) (hm : det u v m = 0) :
    det u v (m.1, m.2 + ε) = ε * (v.1 - u.1) ∧ det u v (m.1, m.2 - ε) = -(ε * (v.1 - u.1)) := by
  grind

/-- **The two components.**  For a simple polygon there are two points `cL`, `cR` off the
boundary with different parities such that every component of the complement of the boundary is
the component of `cL` or of `cR`, and for every edge the left offset points lie in the component
of `cL`, the right offset points in that of `cR`. -/
theorem two_components (hP : P.Simple) :
    ∃ cL cR, cL ∉ P.boundary ∧ cR ∉ P.boundary ∧ parity P cL ≠ parity P cR ∧
      (∀ z, z ∉ P.boundary → connectedComponentIn P.boundaryᶜ z = connectedComponentIn P.boundaryᶜ cL ∨
        connectedComponentIn P.boundaryᶜ z = connectedComponentIn P.boundaryᶜ cR) ∧
      ∀ i, i < P.n → ∀ t ∈ Ioo 0 1, ∀ᶠ δ in 𝓝[>] 0,
        offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t δ ∈ connectedComponentIn P.boundaryᶜ cL ∧
        offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (-δ) ∈ connectedComponentIn P.boundaryᶜ cR := by
  obtain ⟨cL, hcL, hL⟩ := side_component_exists hP (Or.inl rfl)
  obtain ⟨cR, hcR, hR⟩ := side_component_exists hP (Or.inr rfl)
  simp only [one_mul] at hL
  simp only [neg_one_mul] at hR
  refine ⟨cL, cR, hcL, hcR, ?_, ?_, fun i hi t ht => auto (hL i hi t ht).and⟩
  · -- different parities, via the flip lemma at a non-vertical edge
    obtain ⟨i, hi, hne⟩ := exists_nonvertical_edge hP
    set_u
    have huv : u ≠ v := simple_vtx_succ_ne hP hi
    have hmid : (1 / 2) ∈ Ioo (0 : ℝ) 1 := by norm_num
    set m := lerp u v (1 / 2) with hm
    obtain ⟨ε₀, hε₀, hflip⟩ := parity_flip P hi (lerp_mem_segment u v hmid.1.le hmid.2.le) hne
      (lerp_ne_left huv hmid.1) (lerp_ne_right huv hmid.2)
      fun j hj hji => simple_openEdge_not_mem_other hP hi hmid hj hji
    obtain ⟨r, hr, hstrip⟩ := auto strip
    set ε := min ε₀ r / 2 with hε
    have_hε0_2
    have hεr : ε < r := by grind
    obtain ⟨hpB, hmB, hpar⟩ := auto hflip ε
    have hpb : ((m.1, m.2 + ε) : Point) ∈ ball m r := by
      rw [mem_ball_iff_abs]; simp only [sub_self, abs_zero, add_sub_cancel_left]
      exact ⟨hr, by rw [abs_of_pos hε0]; omega⟩
    have hmb : ((m.1, m.2 - ε) : Point) ∈ ball m r := by
      rw [mem_ball_iff_abs]; simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg]
      exact ⟨hr, by rw [abs_of_pos hε0]; omega⟩
    obtain ⟨hd1, hd2⟩ := det_vertical_shift u v m ε (det_lerp_self u v _)
    -- the two sides lie in the two components
    have hLsub : ball m r ∩ {x | 0 < 1 * det u v x} ⊆ connectedComponentIn P.boundaryᶜ cL := by
      obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ := ((eventually_offset_mem 1 isOpen_ball (mem_ball_self hr)).and
        (auto hL i)).and self_mem_nhdsWithin |>.exists
      refine side_subset_component P hstrip
        ⟨hδ1, ?_⟩ (by grind)
      show 0 < 1 * det u v (offset u v (1 / 2) (1 * δ))
      rw [det_offset]; nlinarith [mul_pos hδ0 (sqLen_pos huv)]
    have hRsub : ball m r ∩ {x | 0 < (-1) * det u v x} ⊆
        connectedComponentIn P.boundaryᶜ cR := by
      obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ := ((eventually_offset_mem (-1) isOpen_ball (mem_ball_self hr)).and
        (auto hR i)).and self_mem_nhdsWithin |>.exists
      refine side_subset_component P hstrip ⟨hδ1, ?_⟩ (by grind)
      show 0 < (-1) * det u v (offset u v (1 / 2) ((-1) * δ))
      rw [det_offset]; nlinarith [mul_pos hδ0 (sqLen_pos huv)]
    intro hpar'
    apply hpar
    rcases lt_or_gt_of_ne hne with h | h
    · -- `u.1 < v.1`: the upper point is on the left
      rw [parity_eq_of_mem_connectedComponentIn P (hLsub ⟨hpb, by show 0 < 1 * det u v (m.1, m.2 + ε); nlinarith⟩), parity_eq_of_mem_connectedComponentIn P (hRsub ⟨hmb, by show 0 < (-1) * det u v (m.1, m.2 - ε); nlinarith⟩),
        hpar']
    · rw [parity_eq_of_mem_connectedComponentIn P (hRsub ⟨hpb, by show 0 < (-1) * det u v (m.1, m.2 + ε); nlinarith⟩), parity_eq_of_mem_connectedComponentIn P (hLsub ⟨hmb, by show 0 < 1 * det u v (m.1, m.2 - ε); nlinarith⟩),
        hpar']
  · -- every component is one of the two
    intro z hz
    obtain ⟨i, hi, t, ht, σ, hσ, hev⟩ := component_touches_edge hP hz
    rcases hσ with rfl | rfl
    · left
      obtain ⟨δ, h1, h2⟩ := (hev.and (hL i hi t ht)).exists
      rw [one_mul] at h1
      rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
    · right
      obtain ⟨δ, h1, h2⟩ := (hev.and (hR i hi t ht)).exists
      rw [neg_one_mul] at h1
      rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

/-! ### Consequences -/

/-- Points with the same component have the same parity. -/
theorem parity_eq_of_connectedComponentIn_eq (P : Polygon) (hz : z ∉ P.boundary)
    (h : connectedComponentIn P.boundaryᶜ z = connectedComponentIn P.boundaryᶜ w) :
    parity P z = parity P w := by
  exact parity_eq_of_mem_connectedComponentIn P (h ▸ mem_connectedComponentIn hz)

/-- **Two points off the boundary with the same parity lie in the same component.** -/
theorem connectedComponentIn_eq_of_parity_eq (hP : P.Simple)
    (hz : z ∉ P.boundary) (hw : w ∉ P.boundary) (h : parity P z = parity P w) :
    connectedComponentIn P.boundaryᶜ z = connectedComponentIn P.boundaryᶜ w := by
  grind [two_components, parity_eq_of_connectedComponentIn_eq]

/-- The far point `(0, -coordBound P - 1)`: off the boundary, even, unbounded component. -/
theorem far_point_spec (P : Polygon) :
    ((0, -P.coordBound - 1)) ∉ P.boundary ∧
      parity P (0, -P.coordBound - 1) = false ∧
      ¬ IsBoundedSet (connectedComponentIn P.boundaryᶜ (0, -P.coordBound - 1)) := by
  exact ⟨not_mem_boundary_of_far P (by grind), auto parity_eq_false_of_far_any P,
    not_isBoundedSet_connectedComponentIn_of_far P (by grind)⟩

section
variable (hP : P.Simple)
include hP

/-- **Parity characterises boundedness**: off the boundary, the component of `z` is bounded iff
`z` has odd parity. -/
theorem parity_true_iff_bounded (hz : z ∉ P.boundary) :
    parity P z = true ↔ IsBoundedSet (connectedComponentIn P.boundaryᶜ z) := by
  constructor
  · exact odd_component_bounded P
  grind [connectedComponentIn_eq_of_parity_eq, far_point_spec]

/-- **Membership in the filled region off the boundary is odd parity.** -/
theorem mem_filled_iff (hz : z ∉ P.boundary) :
    z ∈ P.filled ↔ parity P z = true :=
  (mem_filled_iff_bounded P hz).trans (parity_true_iff_bounded hP hz).symm

/-- The complement of the filled region: the points off the boundary of even parity. -/
theorem filled_compl_eq :
    P.filledᶜ = {z | z ∉ P.boundary ∧ parity P z = false} := by
  grind [parity_true_iff_bounded, Polygon.filled]

/-- The filled region minus the boundary: the points off the boundary of odd parity. -/
theorem filled_sdiff_boundary_eq :
    P.filled \ P.boundary = {z | z ∉ P.boundary ∧ parity P z = true} := by
  grind [mem_filled_iff]

/-- The complement of the filled region is the component of any of its points. -/
theorem filled_compl_eq_component (hw : w ∈ P.filledᶜ) :
    P.filledᶜ = connectedComponentIn P.boundaryᶜ w := by
  rw [filled_compl_eq hP] at hw ⊢
  obtain ⟨hwb, hwp⟩ := hw
  ext z
  constructor
  · rintro ⟨hz, hp⟩
    rw [← auto connectedComponentIn_eq_of_parity_eq]
    exact mem_connectedComponentIn hz
  · intro hz
    exact ⟨(connectedComponentIn_subset _ _ hz), by rw [parity_eq_of_mem_connectedComponentIn P hz, hwp]⟩

/-- The filled region minus the boundary is the component of any of its points. -/
theorem filled_sdiff_boundary_eq_component
    (hw : w ∈ P.filled \ P.boundary) :
    P.filled \ P.boundary = connectedComponentIn P.boundaryᶜ w := by
  rw [filled_sdiff_boundary_eq hP] at hw ⊢
  obtain ⟨hwb, hwp⟩ := hw
  ext z
  constructor
  · rintro ⟨hz, hp⟩
    rw [← auto connectedComponentIn_eq_of_parity_eq]
    exact mem_connectedComponentIn hz
  · intro hz
    exact ⟨(connectedComponentIn_subset _ _ hz), by rw [parity_eq_of_mem_connectedComponentIn P hz, hwp]⟩

end

/-- The complement of the filled region is nonempty. -/
theorem filled_compl_nonempty (P : Polygon) : P.filledᶜ.Nonempty :=
  ⟨_, fun h => (far_point_spec P).2.2 ((mem_filled_iff_bounded P (far_point_spec P).1).1 h)⟩

section
variable (hP : P.Simple)
include hP

/-- **The exterior is connected.** -/
theorem filled_compl_connected : IsPreconnected P.filledᶜ := by
  obtain ⟨w, hw⟩ := filled_compl_nonempty P
  rw [filled_compl_eq_component hP hw]
  exact isPreconnected_connectedComponentIn

/-- There is a point of odd parity off the boundary. -/
theorem exists_odd_point :
    ∃ z, z ∉ P.boundary ∧ parity P z = true := by
  grind [two_components]

/-- **The interior region is nonempty.** -/
theorem filled_sdiff_boundary_nonempty :
    (P.filled \ P.boundary).Nonempty := by
  obtain ⟨z, hz, hp⟩ := exists_odd_point hP
  exact ⟨z, odd_mem_filled P hp, hz⟩

/-- **The interior region is connected.** -/
theorem filled_sdiff_boundary_connected :
    IsPreconnected (P.filled \ P.boundary) := by
  obtain ⟨w, hw⟩ := filled_sdiff_boundary_nonempty hP
  rw [filled_sdiff_boundary_eq_component hP hw]
  exact isPreconnected_connectedComponentIn

/-- The filled region minus the boundary is open. -/
theorem isOpen_filled_sdiff_boundary :
    IsOpen (P.filled \ P.boundary) := by
  obtain ⟨w, hw⟩ := filled_sdiff_boundary_nonempty hP
  rw [filled_sdiff_boundary_eq_component hP hw]
  exact isOpen_connectedComponentIn_boundary_compl P w

end

/-- Points of an open edge are limits of `σ`-side offset points, hence in the closure of the
component containing those. -/
theorem openEdge_mem_closure_component (P : Polygon)
    (hc : ∀ᶠ δ in 𝓝[>] 0,
      offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (σ * δ) ∈ connectedComponentIn P.boundaryᶜ c) :
    lerp (P.vtx i) (P.vtx ((i + 1) % P.n)) t ∈ closure (connectedComponentIn P.boundaryᶜ c) := by
  have hcont : Continuous fun δ : ℝ => offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (σ * δ) :=
    (continuous_offset _ _ t).comp (continuous_const.mul continuous_id)
  exact mem_closure_of_tendsto (by
      have := hcont.tendsto 0
      simp only [mul_zero, offset_zero] at this
      exact this.mono_left nhdsWithin_le_nhds) hc

/-- Every boundary point is in the closure of the component containing the `σ`-sides of all
edges. -/
theorem boundary_subset_closure_component (hP : P.Simple)
    (hc : ∀ i, i < P.n → ∀ t ∈ Ioo 0 1, ∀ᶠ δ in 𝓝[>] 0,
      offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (σ * δ) ∈ connectedComponentIn P.boundaryᶜ c) :
    P.boundary ⊆ closure (connectedComponentIn P.boundaryᶜ c) := by
  intro q hq
  by_cases hv : ∃ j, j < P.n ∧ q = P.vtx j
  · obtain ⟨j, hj, rfl⟩ := hv
    rw [← closure_closure]
    refine mem_closure_of_tendsto (tendsto_lerp_zero (P.vtx j) (P.vtx ((j + 1) % P.n))) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    exact openEdge_mem_closure_component P (hc j hj s hs)
  · push Not at hv
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_openEdge_of_mem_boundary P hq hv
    exact openEdge_mem_closure_component P (hc i hi t ht)

set_option hygiene false

local macro "exact_boundary_subset_closure_comp" : tactic => `(tactic| (
    exact boundary_subset_closure_component hP (show ∀ i, i < P.n → ∀ t ∈ Ioo 0 1, ∀ᶠ δ in 𝓝[>] 0,
      offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t ((-1) * δ) ∈
        connectedComponentIn P.boundaryᶜ cR by
        intro i hi t ht
        filter_upwards [hsides i hi t ht] with δ hδ
        grind)))

local macro "exact_boundary_subset_closure_comp_2" : tactic => `(tactic| (
    exact boundary_subset_closure_component hP (show ∀ i, i < P.n → ∀ t ∈ Ioo 0 1, ∀ᶠ δ in 𝓝[>] 0,
      offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (1 * δ) ∈ connectedComponentIn P.boundaryᶜ cL by
        intro i hi t ht
        filter_upwards [hsides i hi t ht] with δ hδ
        grind)))

section
variable (hP : P.Simple)
include hP

/-- **The boundary is in the closure of the exterior.** -/
theorem boundary_subset_closure_compl :
    P.boundary ⊆ closure P.filledᶜ := by
  obtain_cL
  cases hpL : parity P cL
  · rw [filled_compl_eq_component hP (show cL ∈ P.filledᶜ by grind [filled_compl_eq])]
    exact_boundary_subset_closure_comp_2
  · rw [filled_compl_eq_component hP (show cR ∈ P.filledᶜ by grind [filled_compl_eq])]
    exact_boundary_subset_closure_comp

/-- **The boundary is in the closure of the interior region.** -/
theorem boundary_subset_closure_interior :
    P.boundary ⊆ closure (P.filled \ P.boundary) := by
  obtain_cL
  cases hpL : parity P cL
  · rw [filled_sdiff_boundary_eq_component hP (show cR ∈ P.filled \ P.boundary by
        grind [filled_sdiff_boundary_eq])]
    exact_boundary_subset_closure_comp
  · rw [filled_sdiff_boundary_eq_component hP (show cL ∈ P.filled \ P.boundary by
        grind [filled_sdiff_boundary_eq])]
    exact_boundary_subset_closure_comp_2

/-- **The interior of the filled region is the filled region minus the boundary.** -/
theorem interior_filled :
    interior P.filled = P.filled \ P.boundary := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨interior_subset hx, fun hxb => ?_⟩
    have h1 := boundary_subset_closure_compl hP hxb
    rw [closure_compl] at h1
    grind
  · exact interior_maximal sdiff_subset (isOpen_filled_sdiff_boundary hP)

/-! ### The two sides of an edge -/

/-- The point of edge `i` at parameter `t` pushed by `δ` to the left. -/
def leftPoint (P : Polygon) (i : ℕ) (t δ : ℝ) : Point :=
  offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t δ

/-- The point of edge `i` at parameter `t` pushed by `δ` to the right. -/
def rightPoint (P : Polygon) (i : ℕ) (t δ : ℝ) : Point :=
  offset (P.vtx i) (P.vtx ((i + 1) % P.n)) t (-δ)

/-- **Exactly one side of every edge is filled**: for `t ∈ (0,1)` and all small `δ > 0`, the
left point is in the filled region iff the right point is not. -/
theorem edge_sides (hi : i < P.n)
    (ht : t ∈ Ioo 0 1) :
    ∀ᶠ δ in 𝓝[>] 0, (leftPoint P i t δ ∈ P.filled ↔ rightPoint P i t δ ∉ P.filled) := by
  obtain_cL
  filter_upwards [hsides i hi t ht] with δ hδ
  obtain ⟨h1, h2⟩ := hδ
  unfold leftPoint rightPoint
  rw [mem_filled_iff hP (connectedComponentIn_subset _ _ h1), mem_filled_iff hP (connectedComponentIn_subset _ _ h2),
    parity_eq_of_mem_connectedComponentIn P h1, parity_eq_of_mem_connectedComponentIn P h2]
  grind
