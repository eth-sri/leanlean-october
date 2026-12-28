module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Existence.Convex
public import Chazelle.Existence.Arc

/-!
# Existence of an interior diagonal

Every simple polygon with at least four vertices has a diagonal (`IsDiagonal`, from
`Chazelle.Existence.Arc`) whose chord lies in the filled region (`exists_diagonal`).

The argument (after rotating so that vertex `0` is lexicographically smallest, see
`Chazelle.Existence.Convex`): let `u = vtx (n-1)`, `v = vtx 0`, `w = vtx 1` and
`Δ = convexHull {u, v, w}`; the corner at `v` is strictly convex and the open sector at `v` is
interior.  Write `β = bary₂ u v w` for the barycentric weight at `v`.

* **No crossing** (`bary₂_le_of_mem_edge`): if every vertex of `P` in `Δ` other than `v` has
  `β ≤ c`, then every point of a non-incident edge lying in `Δ` has `β ≤ c`.  (Otherwise the
  edge, whose endpoints are below the level or outside `Δ`, would leave the cap `{β > c} ∩ Δ`
  through a side `u v` or `v w` at a point that is not `u`, `v` or `w`, contradicting
  simplicity; the exit point is found with the intermediate value theorem,
  `exists_zero_of_affine_pair`.)
* If no vertex other than `u, v, w` lies in `Δ`, the chord `w u` is an interior diagonal
  (`chord_base_not_mem_boundary`); otherwise the chord from `v` to a vertex of `Δ` maximising
  `β` is (`chord_apex_not_mem_boundary`).
* The open chord avoids the boundary and is connected, and it is joined to the interior sector
  at `v` (directly, or through the open triangle), so the whole chord lies in `P.filled`
  (`segment_subset_filled_of_open`).
* `isDiagonal_rotate` transfers the conclusion back through the rotation.
-/

namespace Chazelle.Existence

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan
open Chazelle.Programs (lexLE)
open Chazelle.Geometry (lerp lerp_fst lerp_snd det_lerp det_cyclic det_cyclic_right det_swap12
  det_swap13 det_swap23 det_self_left det_self_right det_self_outer exists_lerp_of_det_eq_zero
  det_eq_zero_of_mem_segment lerp_zero lerp_one lerp_injective lerp_mem_segment point_ext
  point_ext_iff mem_segment_iff_lerp ne_of_det_ne_zero continuous_lerp segment_subset_of_convex
  segment_convex convex_triangle vertex_mem_triangle_left vertex_mem_triangle_mid
  vertex_mem_triangle_right bary₁ bary₂ bary₃ bary₁_lerp bary₂_lerp bary₃_lerp
  mem_triangle_iff_bary bary_sum mem_segment_of_bary₁_eq_zero mem_segment_of_bary₃_eq_zero
  bary₁_eq_zero_of_mem_segment bary₃_eq_zero_of_mem_segment bary₁_vertex_left bary₁_vertex_mid
  bary₁_vertex_right bary₂_vertex_left bary₂_vertex_mid bary₂_vertex_right bary₃_vertex_left
  bary₃_vertex_mid bary₃_vertex_right)

/-! ### Affine functions along a segment -/

variable {s₁ s₂ s c σ t₀ : ℝ} {u v w a b p q x y : Point} {P : Polygon} {i k : ℕ}

/-- Composition of `lerp` along one line. -/
theorem lerp_lerp (a b : Point) (s₁ s₂ τ : ℝ) :
    lerp (lerp a b s₁) (lerp a b s₂) τ = lerp a b ((1 - τ) * s₁ + τ * s₂) := by
  grind

/-- A point of a line lying (in parameter) between two points of the line is in their segment. -/
theorem lerp_mem_segment_lerp (a b : Point) (h1 : s₁ ≤ s) (h2 : s ≤ s₂) :
    lerp a b s ∈ Chazelle.segment (lerp a b s₁) (lerp a b s₂) := by
  rcases h1.lt_or_eq with h1 | rfl
  · have hd : 0 < s₂ - s₁ := by linarith
    refine mem_segment_iff_lerp.2 ⟨(s - s₁) / (s₂ - s₁), div_nonneg (by linarith) hd.le,
      (div_le_one hd).2 (by linarith), ?_⟩
    grind
  · exact left_mem_segment _ _

/-- **Exit point.**  Two affine functions on `[0,1]`, both nonnegative at `0` and at least one
of them negative at `1`, have a common point of `[0,1]` where both are nonnegative and one of
them vanishes. -/
theorem exists_zero_of_affine_pair {α γ : ℝ → ℝ}
    (hα : ∀ t, α t = (1 - t) * α 0 + t * α 1) (hγ : ∀ t, γ t = (1 - t) * γ 0 + t * γ 1)
    (h0 : 0 ≤ α 0) (h0' : 0 ≤ γ 0) (h1 : α 1 < 0 ∨ γ 1 < 0) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ α t ∧ 0 ≤ γ t ∧ (α t = 0 ∨ γ t = 0) := by
  have hm : Continuous fun t => min (α t) (γ t) := (show Continuous α by
      rw [funext hα]; fun_prop).min (by rw [funext hγ]; fun_prop)
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc' zero_le_one hm.continuousOn (show 0 ∈ Icc (min (α 1) (γ 1)) (min (α 0) (γ 0)) by
      grind)
  refine ⟨t, ht0, ht1, by grind, by grind, ?_⟩
  grind

/-! ### Leaving a cap of a triangle through a side -/

section
variable (hdet : det u v w ≠ 0)
include hdet

/-- **Side point.**  Let `p` be a point of the segment `a b` lying in the triangle `u v w` with
`bary₂ p > c ≥ 0`, and let the endpoint `b` have `bary₂ b ≥ bary₂ p`, while `bary₂ b ≤ c`
whenever `b` is in the triangle.  Then between `p` and `b` there is a point of the triangle
with `bary₂ > c` on the side `v w` (`bary₁ = 0`) or on the side `u v` (`bary₃ = 0`). -/
theorem exists_side_point (hc : 0 ≤ c)
 (hp : p ∈ Chazelle.segment a b)
    (hpΔ : p ∈ convexHull ℝ ({u, v, w} : Set Point)) (hpc : c < bary₂ u v w p)
    (hb : bary₂ u v w p ≤ bary₂ u v w b)
    (hbΔ : b ∈ convexHull ℝ ({u, v, w} : Set Point) → bary₂ u v w b ≤ c) :
    ∃ y ∈ Chazelle.segment a b, y ∈ convexHull ℝ ({u, v, w} : Set Point) ∧
      c < bary₂ u v w y ∧ (bary₁ u v w y = 0 ∨ bary₃ u v w y = 0) := by
  have hbΔ' : b ∉ convexHull ℝ ({u, v, w} : Set Point) := by grind
  have hbneg : bary₁ u v w b < 0 ∨ bary₃ u v w b < 0 := by
    by_contra hcon
    exact hbΔ' ((mem_triangle_iff_bary hdet).2 (by grind))
  obtain ⟨hp1, -, hp3⟩ := (mem_triangle_iff_bary hdet).1 hpΔ
  obtain ⟨t, ht0, ht1, hαt, hγt, hzero⟩ := auto exists_zero_of_affine_pair
    (α := fun t => bary₁ u v w (lerp p b t)) (γ := fun t => bary₃ u v w (lerp p b t))
    (fun t => by grind [bary₁])
    fun t => by grind [bary₃]
  refine ⟨lerp p b t, ?_, ?_, ?_, hzero⟩
  · exact segment_subset_of_convex (segment_convex a b) hp (right_mem_segment a b)
      (lerp_mem_segment p b ht0 ht1)
  · refine (mem_triangle_iff_bary hdet).2 ⟨hαt, ?_, hγt⟩
    rw [bary₂_lerp]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (by linarith : 0 ≤ bary₂ u v w p),
      mul_nonneg ht0 (by linarith : 0 ≤ bary₂ u v w b)]
  · rw [bary₂_lerp]
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 hb)]

/-- **No transversal crossing of the base.**  Let `E` be a set (an edge) whose points in the
triangle `u v w` all have `bary₂ ≤ 0`, containing the segment from `q` to `b`, where `q` is a
point of the open base `u w` (`bary₁ q, bary₃ q > 0`, `bary₂ q = 0`) and `b` is outside the
triangle with `bary₂ b > 0`.  This is impossible. -/
theorem no_transversal {E : Set Point}
    (hE : ∀ p ∈ E, p ∈ convexHull ℝ ({u, v, w} : Set Point) → bary₂ u v w p ≤ 0)
 (hqb : Chazelle.segment q b ⊆ E)
    (hq1 : 0 < bary₁ u v w q) (hq3 : 0 < bary₃ u v w q) (hq2 : bary₂ u v w q = 0)
    (hb : 0 < bary₂ u v w b) (hbΔ : b ∉ convexHull ℝ ({u, v, w} : Set Point)) : False := by
  have hbneg : bary₁ u v w b < 0 ∨ bary₃ u v w b < 0 := by
    by_contra hcon
    exact hbΔ ((mem_triangle_iff_bary hdet).2 (by grind))
  obtain ⟨t, ht0, ht1, hαt, hγt, hzero⟩ := auto exists_zero_of_affine_pair
    (α := fun t => bary₁ u v w (lerp q b t)) (γ := fun t => bary₃ u v w (lerp q b t))
    (fun t => by grind [bary₁])
    fun t => by grind [bary₃]
  have ht0' : 0 < t := by
    grind
  have := hE _ (hqb (lerp_mem_segment q b ht0 ht1)) (by
      refine (mem_triangle_iff_bary hdet).2 ⟨hαt, ?_, hγt⟩
      rw [bary₂_lerp, hq2]
      nlinarith [mul_pos ht0' hb])
  rw [bary₂_lerp, hq2] at this
  nlinarith [mul_pos ht0' hb]

end

/-- In the open convex sector at `v`: a point with positive first and third barycentric
coordinates with respect to `u v w` satisfies `0 < σ * det u v x` and `0 < σ * det v w x`
whenever `0 < σ * det u v w`. -/
theorem sector_of_bary_pos (hpos : 0 < σ * det u v w)
    (hx1 : 0 < bary₁ u v w x) (hx3 : 0 < bary₃ u v w x) :
    0 < σ * det u v x ∧ 0 < σ * det v w x := by
  constructor
  · rw [show det u v x = bary₃ u v w x * det u v w by
        grind [bary₃], mul_left_comm]
    exact mul_pos hx3 hpos
  · rw [show det v w x = bary₁ u v w x * det u v w by
        grind [bary₁], mul_left_comm]
    exact mul_pos hx1 hpos

/-! ### Edges of a simple polygon and the fan triangle at vertex `0`

Throughout, `u = P.vtx (P.n - 1)`, `v = P.vtx 0`, `w = P.vtx 1`, and the triangle is
`convexHull ℝ {u, v, w}`. -/

section
variable (hP : P.Simple)
include hP

/-- A point of an edge not incident to vertex `0` that lies on one of the two edges at vertex
`0` is the far endpoint of that edge. -/
theorem eq_of_mem_edge_of_mem_side (hi : i < P.n)
    (hi0 : i ≠ 0) (hin : i ≠ P.n - 1) (hy : y ∈ P.edge i)
    (hside : y ∈ Chazelle.segment (P.vtx 0) (P.vtx 1) ∨
      y ∈ Chazelle.segment (P.vtx (P.n - 1)) (P.vtx 0)) :
    y = P.vtx 1 ∨ y = P.vtx (P.n - 1) := by
  have hn := simple_three_le hP
  have h0 : 0 < P.n := by omega
  have hv : P.vtx 0 ∉ P.edge i := by
    intro h
    rcases (simple_vtx_mem_edge_iff hP h0 hi).1 h with h | h
    · omega
    · rw [prevIdx_zero P h0] at h; omega
  rcases hside with h | h
  · rwd [← edge_zero] at h
    rcases simple_endpoint_of_mem_two hP h0 hi (Ne.symm hi0) h hy with h' | h'
    · grind
    · rwd [succ_zero_mod] at h'; grind
  · rw [← edge_last P h0] at h
    rcases auto simple_endpoint_of_mem_two hP _ hi (Ne.symm hin) with h' | h'
    · grind
    · rw [succ_last_mod P h0] at h'; grind

/-- **No crossing.**  Let `c ≥ 0` and suppose every vertex of `P` in the fan triangle
`u v w`, other than `v`, has `bary₂ ≤ c`.  Then every point of an edge not incident to `v`
that lies in the triangle has `bary₂ ≤ c`. -/
theorem bary₂_le_of_mem_edge
    (hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0) (hc : 0 ≤ c)
    (hvert : ∀ j, j < P.n → j ≠ 0 →
      P.vtx j ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1}) →
        bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx j) ≤ c)
 (hi : i < P.n) (hi0 : i ≠ 0) (hin : i ≠ P.n - 1) (hp : p ∈ P.edge i)
    (hpΔ : p ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1})) :
    bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) p ≤ c := by
  have hn := simple_three_le hP
  by_contra_hlt
  have hsucc : (i + 1) % P.n = i + 1 := auto Nat.mod_eq_of_lt
  have key : ∃ y ∈ Chazelle.segment (P.vtx i) (P.vtx ((i + 1) % P.n)),
      y ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1} : Set Point) ∧
        c < bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) y ∧
        (bary₁ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) y = 0 ∨
          bary₃ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) y = 0) := by
    obtain ⟨t, ht0, ht1, hpt⟩ := mem_segment_iff_lerp.1 hp
    rcases le_or_gt (bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx i))
      (bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx ((i + 1) % P.n))) with hab | hab
    · refine exists_side_point hdet hc hp hpΔ hlt ?_ (hvert ((i + 1) % P.n) (auto Nat.mod_lt) (by omega))
      rw [hpt, bary₂_lerp]
      nlinarith [mul_le_mul_of_nonneg_left hab (sub_nonneg.2 ht1)]
    · obtain ⟨y, hy, hyΔ, hyc, hyz⟩ := exists_side_point hdet hc
        (by rwa [segment_comm]) hpΔ hlt (by
          rw [hpt, bary₂_lerp]
          nlinarith [mul_le_mul_of_nonneg_left hab.le ht0]) (hvert i hi hi0)
      exact ⟨y, by rw [segment_comm]; omega, hyΔ, hyc, hyz⟩
  obtain ⟨y, hy, hyΔ, hyc, hyz⟩ := key
  rcases eq_of_mem_edge_of_mem_side hP hi hi0 hin hy (by
      rcases hyz with h | h
      · exact Or.inl (auto mem_segment_of_bary₁_eq_zero)
      · exact Or.inr (auto mem_segment_of_bary₃_eq_zero)) with h | h
  all_goals grind

/-- A vertex of `P` in the fan triangle, other than vertices `0` and `1`, is off the edge
`v w`: its first barycentric coordinate is positive. -/
theorem bary₁_vtx_pos
    (hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0) (hk : k < P.n)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hkΔ : P.vtx k ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1})) :
    0 < bary₁ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx k) := by
  have hn := simple_three_le hP
  obtain ⟨h1, -⟩ := (mem_triangle_iff_bary hdet).1 hkΔ
  refine lt_of_le_of_ne h1 fun h => ?_
  have hmem := mem_segment_of_bary₁_eq_zero hdet hkΔ h.symm
  rwd [← edge_zero] at hmem
  rcases auto eq_endpoint_of_vtx_mem_edge hP hk _ hmem with h' | h'
  · exact hk0 (auto simple_vtx_inj)
  · rwd [succ_zero_mod] at h'
    exact hk1 (auto simple_vtx_inj)

/-- A vertex of `P` in the fan triangle, other than vertices `0` and `n - 1`, is off the edge
`u v`: its third barycentric coordinate is positive. -/
theorem bary₃_vtx_pos
    (hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0) (hk : k < P.n)
    (hk0 : k ≠ 0) (hkn : k ≠ P.n - 1)
    (hkΔ : P.vtx k ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1})) :
    0 < bary₃ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx k) := by
  have hn := simple_three_le hP
  obtain ⟨-, -, h3⟩ := (mem_triangle_iff_bary hdet).1 hkΔ
  refine lt_of_le_of_ne h3 fun h => ?_
  have hmem := mem_segment_of_bary₃_eq_zero hdet hkΔ h.symm
  rwd [← edge_last] at hmem
  rcases auto eq_endpoint_of_vtx_mem_edge hP hk _ hmem with h' | h'
  · exact hkn (auto simple_vtx_inj)
  · rwd [succ_last_mod] at h'
    exact hk0 (auto simple_vtx_inj)

/-- Under the no-crossing hypothesis with level `0`, the open fan triangle avoids the
boundary. -/
theorem interior_fan_not_mem_boundary
    (hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0)
    (hvert : ∀ j, j < P.n → j ≠ 0 →
      P.vtx j ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1}) →
        bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx j) ≤ 0)
 (hx1 : 0 < bary₁ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) x)
    (hx2 : 0 < bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) x)
    (hx3 : 0 < bary₃ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) x) : x ∉ P.boundary := by
  have hn := simple_three_le hP
  rintro ⟨i, hi, hxi⟩
  by_cases hi0 : i = 0
  · subst hi0
    rwd [edge_zero] at hxi
    have := bary₁_eq_zero_of_mem_segment (a := P.vtx (P.n - 1)) hxi
    linarith
  by_cases hin : i = P.n - 1
  · subst hin
    rwd [edge_last] at hxi
    have := bary₃_eq_zero_of_mem_segment (c := P.vtx 1) hxi
    linarith
  have := bary₂_le_of_mem_edge hP hdet le_rfl hvert hi hi0 hin hxi ((mem_triangle_iff_bary hdet).2 (by grind))
  linarith

/-! ### The two candidate chords avoid the boundary -/

/-- **The chord to a maximal vertex avoids the boundary.**  Let `vtx k` (`2 ≤ k ≤ n - 2`) be
a vertex in the fan triangle maximising `bary₂` among the vertices of the triangle other than
`v`.  Then the open chord from `v` to `vtx k` avoids the boundary. -/
theorem chord_apex_not_mem_boundary
    (hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0) (hk : k < P.n)
    (hk2 : 2 ≤ k) (hkn : k + 2 ≤ P.n)
    (hkΔ : P.vtx k ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1}))
    (hmax : ∀ j, j < P.n → j ≠ 0 →
      P.vtx j ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1}) →
        bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx j) ≤
          bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx k)) :
    ∀ q ∈ Chazelle.segment (P.vtx 0) (P.vtx k), q ≠ P.vtx 0 → q ≠ P.vtx k → q ∉ P.boundary := by
  intro q hq hqv hqz hqB
  have hn := simple_three_le hP
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_lerp.1 hq
  have ht0' : 0 < t := by grind
  have hz1 := bary₁_vtx_pos hP hdet hk (by omega) (by omega) hkΔ
  have hz3 := bary₃_vtx_pos hP hdet hk (by omega) (by omega) hkΔ
  obtain ⟨-, hz2, -⟩ := (mem_triangle_iff_bary hdet).1 hkΔ
  have hzsum := bary_sum hdet (P.vtx k)
  have hq2 : bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx k) <
      bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (lerp (P.vtx 0) (P.vtx k) t) := by
    rw [bary₂_lerp, bary₂_vertex_mid hdet]
    nlinarith [mul_pos (sub_pos.2 (show t < 1 by grind)) (add_pos hz1 hz3)]
  obtain ⟨i, hi, hqi⟩ := hqB
  by_cases hi0 : i = 0
  · subst hi0
    rwd [edge_zero] at hqi
    have := bary₁_eq_zero_of_mem_segment (a := P.vtx (P.n - 1)) hqi
    rw [bary₁_lerp, bary₁_vertex_mid] at this
    nlinarith
  by_cases hin : i = P.n - 1
  · subst hin
    rwd [edge_last] at hqi
    have := bary₃_eq_zero_of_mem_segment (c := P.vtx 1) hqi
    rw [bary₃_lerp, bary₃_vertex_mid] at this
    nlinarith
  have := bary₂_le_of_mem_edge hP hdet hz2 hmax hi hi0 hin hqi (segment_subset_of_convex (convex_triangle _ _ _) (vertex_mem_triangle_mid _ _ _) hkΔ hq)
  linarith

end

/-- If no vertex other than `u, v, w` lies in the fan triangle, the no-crossing hypothesis
holds with level `0`. -/
theorem vert_le_zero_of_none
    (hnone : ∀ j, j < P.n →
      P.vtx j ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1}) →
        j = 0 ∨ j = 1 ∨ j = P.n - 1) :
    ∀ j, j < P.n → j ≠ 0 →
      P.vtx j ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1}) →
        bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx j) ≤ 0 := by
  grind [bary₂]

section
variable (hP : P.Simple)
include hP

/-- **The base chord avoids the boundary.**  If no vertex other than `u, v, w` lies in the fan
triangle (and `n ≥ 4`), the open chord from `w = vtx 1` to `u = vtx (n - 1)` avoids the
boundary. -/
theorem chord_base_not_mem_boundary (h4 : 4 ≤ P.n)
    (hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0)
    (hnone : ∀ j, j < P.n →
      P.vtx j ∈ convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1}) →
        j = 0 ∨ j = 1 ∨ j = P.n - 1) :
    ∀ q ∈ Chazelle.segment (P.vtx 1) (P.vtx (P.n - 1)),
      q ≠ P.vtx 1 → q ≠ P.vtx (P.n - 1) → q ∉ P.boundary := by
  intro q hq hqw hqu hqB
  have hvert := vert_le_zero_of_none hnone
  set_u_2
  set v := P.vtx 0 with hv
  set w := P.vtx 1 with hw
  set Δ := convexHull ℝ ({u, v, w} : Set Point) with hΔ
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_lerp.1 hq
  have ht0' : 0 < t := by grind
  have ht1' : t < 1 := by grind
  have hq1 : bary₁ u v w (lerp w u t) = t := by
    grind [bary₁]
  have hq3 : bary₃ u v w (lerp w u t) = 1 - t := by
    grind [bary₃]
  have hq2 : bary₂ u v w (lerp w u t) = 0 := by
    grind [bary₂]
  have hqΔ : lerp w u t ∈ Δ :=
    (mem_triangle_iff_bary hdet).2 (by grind)
  -- `q` is not a vertex
  obtain ⟨i, hi, hqi⟩ := hqB
  by_cases hi0 : i = 0
  · subst hi0
    rwd [edge_zero] at hqi
    have := bary₁_eq_zero_of_mem_segment (a := u) hqi
    linarith
  by_cases hin : i = P.n - 1
  · subst hin
    rwd [edge_last] at hqi
    have := bary₃_eq_zero_of_mem_segment (c := w) hqi
    linarith
  have hD : ∀ p ∈ P.edge i, p ∈ Δ → bary₂ u v w p ≤ 0 := fun p hp hpΔ =>
    auto bary₂_le_of_mem_edge
  have hsucc : (i + 1) % P.n = i + 1 := auto Nat.mod_eq_of_lt
  have haΔ : P.vtx i ∈ Δ → bary₂ u v w (P.vtx i) = 0 := by
    grind [bary₂]
  have hbΔ : P.vtx ((i + 1) % P.n) ∈ Δ → bary₂ u v w (P.vtx ((i + 1) % P.n)) = 0 := by
    intro h
    rcases auto hnone _ _ h with h' | h' | h'
    all_goals grind [bary₂]
  -- transversal case
  by_cases hpos : 0 < bary₂ u v w (P.vtx i) ∨ 0 < bary₂ u v w (P.vtx ((i + 1) % P.n))
  · rcases hpos with h | h
    · exact auto no_transversal hdet hD
        (segment_subset_of_convex (segment_convex _ _) hqi (left_mem_segment _ _))
    · exact auto no_transversal hdet hD
        (segment_subset_of_convex (segment_convex _ _) hqi (right_mem_segment _ _))
  -- collinear case: the edge lies on the line `w u`
  rw [not_or, not_lt, not_lt] at hpos
  obtain ⟨τ, hτ0, hτ1, hqτ⟩ := mem_segment_iff_lerp.1 hqi
  have hβq : (1 - τ) * bary₂ u v w (P.vtx i) + τ * bary₂ u v w (P.vtx ((i + 1) % P.n)) = 0 := by
    rw [← bary₂_lerp, ← hqτ, hq2]
  have hβa : bary₂ u v w (P.vtx i) = 0 := by
    by_contra hne
    have h1 : (1 - τ) * bary₂ u v w (P.vtx i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hpos.1
    have h2 : τ * bary₂ u v w (P.vtx ((i + 1) % P.n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ0 hpos.2
    have h3 : (1 - τ) * bary₂ u v w (P.vtx i) = 0 := by linarith
    grind
  have hcol : ∀ x : Point, bary₂ u v w x = 0 → ∃ s, x = lerp w u s := by
    intro x hx
    unfold bary₂ at hx
    rw [div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · exact auto exists_lerp_of_det_eq_zero
    grind
  obtain ⟨sa, hsa⟩ := hcol _ hβa
  obtain ⟨sb, hsb⟩ := hcol _ (show bary₂ u v w (P.vtx ((i + 1) % P.n)) = 0 by
      grind)
  have hts : t = (1 - τ) * sa + τ * sb := by
    grind
  -- the endpoints are not in the open base
  have hsa' : sa ≤ 0 ∨ 1 ≤ sa := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have haΔ' : P.vtx i ∈ Δ := by
      rw [hsa]
      exact segment_subset_of_convex (convex_triangle _ _ _) (vertex_mem_triangle_right _ _ _)
        (vertex_mem_triangle_left _ _ _) (lerp_mem_segment w u hcon.1.le hcon.2.le)
    grind
  have hsb' : sb ≤ 0 ∨ 1 ≤ sb := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have hbΔ' : P.vtx ((i + 1) % P.n) ∈ Δ := by
      rw [hsb]
      exact segment_subset_of_convex (convex_triangle _ _ _) (vertex_mem_triangle_right _ _ _)
        (vertex_mem_triangle_left _ _ _) (lerp_mem_segment w u hcon.1.le hcon.2.le)
    grind
  -- hence both `u` and `w` lie on the edge
  have hboth : u ∈ Chazelle.segment (P.vtx i) (P.vtx ((i + 1) % P.n)) ∧
      w ∈ Chazelle.segment (P.vtx i) (P.vtx ((i + 1) % P.n)) := by
    rcases hsa' with hsa' | hsa' <;> rcases hsb' with hsb' | hsb'
    · exfalso
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - τ) hsa'
      have := mul_nonpos_of_nonneg_of_nonpos hτ0 hsb'
      linarith
    · rw [hsa, hsb]
      have e1 := lerp_mem_segment_lerp w u (s₁ := sa) (by linarith) hsb'
      have e2 := lerp_mem_segment_lerp w u hsa' (by linarith)
      grind
    · rw [hsa, hsb, segment_comm]
      have e1 := lerp_mem_segment_lerp w u (by linarith) hsa'
      have e2 := lerp_mem_segment_lerp w u (s₂ := sa) hsb' (by linarith)
      grind
    · exfalso
      have := mul_le_mul_of_nonneg_left hsa' (by linarith : 0 ≤ 1 - τ)
      have := mul_le_mul_of_nonneg_left hsb' hτ0
      linarith
  have hu_edge : u = P.vtx i ∨ u = P.vtx ((i + 1) % P.n) :=
    eq_endpoint_of_vtx_mem_edge hP (by omega) hi hboth.1
  have hw_edge : w = P.vtx i ∨ w = P.vtx ((i + 1) % P.n) :=
    eq_endpoint_of_vtx_mem_edge hP (by omega) hi hboth.2
  have hi1 : i = 1 := by
    rcases hw_edge with h | h
    · exact (simple_vtx_inj hP (by omega) hi h).symm
    · have := simple_vtx_inj hP (by omega) (by omega) h
      omega
  rcases hu_edge with h | h
  · grind
  · have := simple_vtx_inj hP (by omega) (by omega) h
    omega

/-! ### From the interior sector to the whole chord -/

/-- If an open segment avoids the boundary of a simple polygon, its endpoints lie in the
filled region and one of its points does, then the whole closed segment lies in the filled
region. -/
theorem segment_subset_filled_of_open
    (ha : a ∈ P.filled) (hb : b ∈ P.filled)
    (hoff : ∀ t ∈ Ioo 0 1, lerp a b t ∉ P.boundary)
 (ht₀ : t₀ ∈ Ioo 0 1) (hin : lerp a b t₀ ∈ P.filled) :
    Chazelle.segment a b ⊆ P.filled := by
  intro p hp
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_lerp.1 hp
  rcases ht0.lt_or_eq with ht0 | rfl
  · rcases ht1.lt_or_eq with ht1 | rfl
    · rw [mem_filled_iff hP (hoff t ⟨ht0, ht1⟩),
        auto parity_eq_of_isPreconnected P (isPreconnected_Ioo.image _ (continuous_lerp a b).continuousOn) _ _ ⟨t₀, ht₀, rfl⟩]
      exact (mem_filled_iff hP (hoff t₀ ht₀)).1 hin
    grind
  grind

/-- Points close to `v` on the open segment from `v` to a point `x` with positive first and
third barycentric coordinates are interior. -/
theorem exists_near_apex_mem_interior
    (hmin : ∀ i, i < P.n → lexLE (P.vtx 0) (P.vtx i)) (hσ : σ = 1 ∨ σ = -1)
    (hpos : 0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1))
    (hx1 : 0 < bary₁ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) x)
    (hx3 : 0 < bary₃ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) x) :
    ∃ s ∈ Ioo 0 1, lerp (P.vtx 0) x s ∈ P.filled \ P.boundary := by
  obtain ⟨r, hr, hsec⟩ := auto sector_subset_interior
  obtain ⟨s, hsb, hs⟩ := (((tendsto_lerp_zero (P.vtx 0) x).eventually
    (isOpen_ball.mem_nhds (mem_ball_self hr))).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have h1 : 0 < bary₁ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (lerp (P.vtx 0) x s) := by
    rw [bary₁_lerp, bary₁_vertex_mid]; nlinarith [mul_pos hs.1 hx1]
  have h3 : 0 < bary₃ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (lerp (P.vtx 0) x s) := by
    rw [bary₃_lerp, bary₃_vertex_mid]; nlinarith [mul_pos hs.1 hx3]
  exact ⟨s, hs, hsec _ hsb (auto sector_of_bary_pos).1 (auto sector_of_bary_pos).2⟩

/-! ### The main theorem -/

/-- **Interior diagonal at a lexicographically smallest vertex.**  A simple polygon with at
least four vertices whose vertex `0` is lexicographically smallest has a diagonal whose chord
lies in the filled region. -/
theorem exists_diagonal_of_lexMin (h4 : 4 ≤ P.n)
    (hmin : ∀ i, i < P.n → lexLE (P.vtx 0) (P.vtx i)) :
    ∃ s L, IsDiagonal P s L ∧
      Chazelle.segment (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) ⊆ P.filled := by
  classical
  have hdet := det_ne_zero_of_lexMin hP hmin
  obtain_σ
  set Δ := convexHull ℝ ({P.vtx (P.n - 1), P.vtx 0, P.vtx 1} : Set Point) with hΔ
  set I := (Finset.range P.n).filter (fun j => 2 ≤ j ∧ j + 2 ≤ P.n ∧ P.vtx j ∈ Δ)
    with hI
  by_cases hne : I.Nonempty
  · -- a vertex inside the fan: the chord from `v` to a maximal one
    obtain ⟨k, hkI, hmax⟩ := Finset.exists_max_image I
      (fun j => bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) (P.vtx j)) hne
    rw [hI, Finset.mem_filter, Finset.mem_range] at hkI
    obtain ⟨hk, hk2, hkn, hkΔ⟩ := hkI
    have hk20 :=
      ((mem_triangle_iff_bary hdet).1 hkΔ).2.1
    have hvz : P.vtx 0 ≠ P.vtx k := simple_vtx_ne hP (by omega) hk (by omega)
    have hchord := chord_apex_not_mem_boundary hP hdet hk hk2 hkn hkΔ (by
        intro j hj hj0 hjΔ
        by_cases hj1 : j = 1
        all_goals grind [bary₂])
    refine ⟨0, k, ⟨hk2, hkn, ?_⟩, ?_⟩
    · rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hk]
      omega
    · rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hk]
      obtain ⟨s, hs, hsin⟩ := exists_near_apex_mem_interior hP hmin hσ hpos (bary₁_vtx_pos hP hdet hk (by omega) (by omega) hkΔ) (bary₃_vtx_pos hP hdet hk (by omega) (by omega) hkΔ)
      exact segment_subset_filled_of_open hP
        (boundary_subset_filled P (vtx_mem_boundary P (by omega)))
        (boundary_subset_filled P (vtx_mem_boundary P hk))
        (fun t ht => hchord _ (lerp_mem_segment _ _ ht.1.le ht.2.le) (lerp_ne_left hvz ht.1)
          (lerp_ne_right hvz ht.2)) hs hsin.1
  · -- no vertex inside the fan: the chord from `w` to `u`
    have hnone : ∀ j, j < P.n → P.vtx j ∈ Δ → j = 0 ∨ j = 1 ∨ j = P.n - 1 := by
      intro j hj hjΔ
      by_contra hcon
      apply hne
      refine ⟨j, ?_⟩
      grind
    have hchord := chord_base_not_mem_boundary hP h4 hdet hnone
    have hL : (1 + (P.n - 2)) % P.n = P.n - 1 := by
      rw [auto Nat.mod_eq_of_lt]; omega
    have h1 : 1 % P.n = 1 := auto Nat.mod_eq_of_lt
    refine ⟨1, P.n - 2, ⟨by omega, by omega, ?_⟩, ?_⟩
    · grind
    · rw [h1, hL]
      -- the midpoint of the base, joined to the sector at `v` through the open triangle
      set m := lerp (P.vtx 1) (P.vtx (P.n - 1)) (1 / 2) with hm
      have hm1 : bary₁ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) m = 1 / 2 := by
        grind [bary₁]
      have hm3 : bary₃ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) m = 1 / 2 := by
        grind [bary₃]
      have hmB :=
        hchord m (auto lerp_mem_segment) (by grind)
          (by grind)
      have hmoff : ∀ s ∈ Ioc 0 1, lerp (P.vtx 0) m s ∉ P.boundary := by
        intro s hs
        rcases hs.2.lt_or_eq with hs1 | rfl
        · apply interior_fan_not_mem_boundary hP hdet (vert_le_zero_of_none hnone)
          · rw [bary₁_lerp, bary₁_vertex_mid, hm1]; grind
          · rw [bary₂_lerp, bary₂_vertex_mid hdet, show bary₂ (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) m = 0 by
                grind [bary₂]]; nlinarith
          · rw [bary₃_lerp, bary₃_vertex_mid, hm3]; grind
        grind
      have hmsub : lerp (P.vtx 0) m '' Ioc 0 1 ⊆ P.boundaryᶜ := by
        grind
      obtain ⟨s, hs, hsin⟩ := exists_near_apex_mem_interior hP hmin hσ hpos
        (by rw [hm1]; norm_num) (by rw [hm3]; norm_num)
      exact segment_subset_filled_of_open hP
        (boundary_subset_filled P (auto vtx_mem_boundary P))
        (boundary_subset_filled P (auto vtx_mem_boundary P))
        (fun t ht => hchord _ (lerp_mem_segment _ _ ht.1.le ht.2.le) (lerp_ne_left (by grind) ht.1)
          (lerp_ne_right (by grind) ht.2)) ⟨by norm_num, by norm_num⟩ (show m ∈ P.filled by
          rw [mem_filled_iff hP hmB]
          have := parity_eq_of_isPreconnected P (isPreconnected_Ioc.image _ (continuous_lerp _ _).continuousOn) hmsub ⟨1, by grind, rfl⟩ ⟨s, by grind, rfl⟩
          rw [lerp_one] at this
          rw [this]
          exact (mem_filled_iff hP hsin.2).1 hsin.1)

end

set_option hygiene false

local macro "have_e2_2" : tactic => `(tactic| (
    have e2 : (P.rotate m).vtx ((s + L) % (P.rotate m).n) = P.vtx ((m + s + L) % P.n) := by
      rw [n_rotate, vtx_rotate P m (auto Nat.mod_lt), Nat.add_mod_mod, Nat.add_assoc]))

/-- A diagonal of the rotated polygon `P.rotate m` is a diagonal of `P`, with the start index
shifted by `m`. -/
theorem isDiagonal_rotate {m s L : ℕ} (hd : IsDiagonal (P.rotate m) s L) :
    IsDiagonal P (m + s) L := by
  obtain ⟨h2, hn, hch⟩ := hd
  rw [n_rotate] at hn
  refine ⟨h2, hn, ?_⟩
  have_e2_2
  rw [show (P.rotate m).vtx (s % (P.rotate m).n) = P.vtx ((m + s) % P.n) by
      rw [n_rotate, vtx_rotate P m (auto Nat.mod_lt), Nat.add_mod_mod], e2, boundary_rotate] at hch
  omega

/-- **Every simple polygon with at least four vertices has an interior diagonal**: a diagonal
`(s, L)` in the sense of `IsDiagonal` (the open chord avoids the boundary) whose closed chord
lies in the filled region. -/
theorem exists_diagonal (hP : P.Simple) (h4 : 4 ≤ P.n) :
    ∃ s L, IsDiagonal P s L ∧
      Chazelle.segment (P.vtx (s % P.n)) (P.vtx ((s + L) % P.n)) ⊆ P.filled := by
  obtain ⟨m, hm, hmin⟩ := auto exists_lexMin P
  obtain ⟨s, L, hd, hsub⟩ := exists_diagonal_of_lexMin (simple_rotate P m hP) (by grind [Polygon.n, Polygon.rotate]) (by rw [n_rotate]; exact rotate_lexMin P hm hmin)
  refine ⟨m + s, L, isDiagonal_rotate hd, ?_⟩
  have_e2_2
  rw [show (P.rotate m).vtx (s % (P.rotate m).n) = P.vtx ((m + s) % P.n) by
      rw [n_rotate, vtx_rotate P m (auto Nat.mod_lt), Nat.add_mod_mod], e2, filled_rotate] at hsub
  omega
