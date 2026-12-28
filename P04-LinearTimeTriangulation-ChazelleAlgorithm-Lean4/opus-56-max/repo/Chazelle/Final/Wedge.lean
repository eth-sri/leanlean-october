module

public import Chazelle.Auto
public import Chazelle.Mountain.Orientation
public import Chazelle.Existence.Convex
public import Chazelle.Split.Once

/-!
# The wedge test at a vertex of a simple polygon

Let `Q` be a simple polygon, `a = Q.vtx k` a vertex with neighbours `p = Q.vtx (prevIdx Q k)` and
`q = Q.vtx (k + 1)`, and `s = ±1` a side.  The **wedge test** `wedgeTest s p a q x` is the
arithmetic (sign-of-`det`) description of the open sector at `a` lying on the `s`-side of both
edges `p → a` and `a → q`:

* strictly convex corner (`0 < s * det p a q`): `0 < s * det p a x ∧ 0 < s * det a q x`;
* strictly reflex corner (`s * det p a q < 0`): `0 < s * det p a x ∨ 0 < s * det a q x`;
* straight corner (`det p a q = 0`): `0 < s * det a q x`.

With `s = orient Q` this is the interior angle of `Q` at `a`, with `s = -orient Q` the exterior
angle.

## Main results

* `sector_spec`: near `a`, every point passing the `s`-test is off the boundary, and it is filled
  iff `s = orient Q` (the sector is connected, avoids the boundary, and contains offset points of
  the edge `a → q` on the `s`-side).
* `wedgeTest_lerp`: the test for `lerp a b ε` (`ε > 0`) is the test for `b` — it only depends on
  the direction from `a`.
* `eventually_interior_of_wedge` (**wedge ⇒ interior**): if `b` passes the `orient Q`-test, then
  `lerp a b ε` is interior for all small `ε > 0`; `exists_interior_of_wedge` gives such an
  `ε ∈ (0, 1)`.
* `wedge_of_interior` (**interior ⇒ wedge**): if the whole open segment from `a` to `b ≠ a` is
  interior, then `b` passes the `orient Q`-test.
* `wedge_of_isDiag`: for a simple sub-polygon `subPoly P l` and an interior diagonal
  `d` of it (`Chazelle.Split.IsDiag`), the far endpoint `P.vtx d.2` passes the
  `orient (subPoly P l)`-test at the position of `d.1` in `l`.
* `orient_arcList`, `orient_splitFst`, `orient_splitSnd`: the two pieces of a split inherit the
  orientation of the split polygon.
-/

namespace Chazelle.Final

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Jordan (prevIdx prevIdx_lt prevIdx_ne prevIdx_succ edge_prevIdx simple_vtx_ne
  simple_vtx_succ_ne simple_three_le convex_det_pos isOpen_det_pos det_reflex_point sqLen
  sqLen_pos det_offset offset eventually_offset_mem tendsto_lerp_zero mem_filled_iff
  parity_eq_of_isPreconnected interior_filled succIdx_lt)
open Chazelle.Geometry (lerp det_lerp det_cyclic det_self_left det_self_right det_self_outer
  det_eq_zero_of_mem_segment exists_lerp_of_det_eq_zero mem_segment_iff_lerp lerp_zero lerp_one
  point_ext segment_comm)
open Chazelle.Mountain (orient orient_eq orient_ne_zero sign_eq_or_eq_neg eventually_offset_orient
  orient_eq_of_filled_subset)

/-! ### The test -/

variable {s D L₁ L₂ ε : ℝ} {p a q x b : Point} {l : List ℕ} {d : ℕ × ℕ}

/-- **The wedge test** at the corner `p → a → q` on the side `s`: the point `x` lies in the open
sector at `a` on the `s`-side of the corner (see the module docstring). -/
def wedgeTest (s : ℝ) (p a q x : Point) : Prop :=
  if 0 < s * det p a q then 0 < s * det p a x ∧ 0 < s * det a q x
  else if s * det p a q < 0 then 0 < s * det p a x ∨ 0 < s * det a q x
  else 0 < s * det a q x

/-- The sign logic of the wedge test, on the three determinants `D = det p a q`,
`L₁ = det p a x`, `L₂ = det a q x`. -/
def wedgeSign (s D L₁ L₂ : ℝ) : Prop :=
  if 0 < s * D then 0 < s * L₁ ∧ 0 < s * L₂
  else if s * D < 0 then 0 < s * L₁ ∨ 0 < s * L₂
  else 0 < s * L₂

/-- The sign logic, normalised: failing the test on both sides for `(c, a₁, a₂)`. -/
theorem wedgeSign_cases_aux (c a₁ a₂ : ℝ)
    (h₁ : ¬ (if 0 < c then 0 < a₁ ∧ 0 < a₂ else if c < 0 then 0 < a₁ ∨ 0 < a₂ else 0 < a₂))
    (h₂ : ¬ (if 0 < -c then 0 < -a₁ ∧ 0 < -a₂ else if -c < 0 then 0 < -a₁ ∨ 0 < -a₂
      else 0 < -a₂)) :
    (a₂ = 0 ∧ 0 ≤ a₁ * c) ∨ (a₁ = 0 ∧ 0 ≤ a₂ * c) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hc' : 0 < -c := by linarith
    rw [ite_eq_right (by linarith), ite_eq_left hc] at h₁
    rw [ite_eq_left hc'] at h₂
    push Not at h₁ h₂
    by_cases hL : a₂ = 0
    · exact Or.inl ⟨hL, by nlinarith⟩
    · exact Or.inr ⟨by grind, by nlinarith⟩
  · grind
  · rw [ite_eq_left hc] at h₁
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith)] at h₂
    push Not at h₁ h₂
    by_cases hL : a₂ = 0
    · exact Or.inl ⟨hL, by nlinarith⟩
    · exact Or.inr ⟨by grind, by nlinarith⟩

/-- **Failing both sides.**  If the determinants fail the wedge sign logic on both sides `s` and
`-s`, then the point lies on one of the two lines through the apex (`L₂ = 0` or `L₁ = 0`), with
the stated sign of the other determinant relative to `D`. -/
theorem wedgeSign_cases (hs : s = 1 ∨ s = -1) (h₁ : ¬ wedgeSign s D L₁ L₂)
    (h₂ : ¬ wedgeSign (-s) D L₁ L₂) :
    (L₂ = 0 ∧ 0 ≤ L₁ * D) ∨ (L₁ = 0 ∧ 0 ≤ L₂ * D) := by
  have hss : s * s = 1 := by grind
  have hs0 : s ≠ 0 := by grind
  unfold wedgeSign at h₁ h₂
  simp only [neg_mul] at h₂
  rcases wedgeSign_cases_aux (s * D) (s * L₁) (s * L₂) h₁ h₂ with ⟨e, h⟩ | ⟨e, h⟩
  · refine Or.inl ⟨by grind, ?_⟩
    rw [show s * L₁ * (s * D) = (s * s) * (L₁ * D) by ring, hss, one_mul] at h
    omega
  · refine Or.inr ⟨by grind, ?_⟩
    rw [show s * L₂ * (s * D) = (s * s) * (L₂ * D) by ring, hss, one_mul] at h
    omega

/-- The wedge test only depends on the direction from the apex: for `ε > 0` the point
`lerp a b ε` passes iff `b` passes. -/
theorem wedgeTest_lerp (s : ℝ) (p a q b : Point) (hε : 0 < ε) :
    wedgeTest s p a q (lerp a b ε) ↔ wedgeTest s p a q b := by
  have h1 : det p a (lerp a b ε) = ε * det p a b := by
    grind
  have h2 : det a q (lerp a b ε) = ε * det a q b := by
    grind
  have k : ∀ u : ℝ, 0 < s * (ε * u) ↔ 0 < s * u := by
    intro u
    rw [show s * (ε * u) = ε * (s * u) by ring]
    exact ⟨fun h => pos_of_mul_pos_right h hε.le, mul_pos hε⟩
  grind [wedgeTest]

/-- A point on the segment `p a` or `a q` fails the wedge test (on either side). -/
theorem not_wedgeTest_of_mem_edges
    (hx : x ∈ Chazelle.segment p a ∨ x ∈ Chazelle.segment a q) : ¬ wedgeTest s p a q x := by
  rcases hx with hx | hx
  · obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_lerp.1 hx
    unfold wedgeTest
    rw [show det p a (lerp p a t) = 0 by grind, show det a q (lerp p a t) = (1 - t) * det p a q by
        grind, mul_zero]
    split_ifs with h h'
    · grind
    · rintro (h'' | h'')
      · grind
      · nlinarith
    · intro h''
      nlinarith
  · obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_lerp.1 hx
    unfold wedgeTest
    rw [show det p a (lerp a q t) = t * det p a q by
        grind, show det a q (lerp a q t) = 0 by grind, mul_zero]
    split_ifs with h h'
    · grind
    · rintro (h'' | h'')
      · nlinarith
      grind
    grind

/-! ### The sector near a vertex -/

section Sector

variable {Q : Polygon} (hQ : Q.Simple) {k : ℕ} (hk : k < Q.n)
include hQ hk

set_option hygiene false

local macro "set_p_2" : tactic => `(tactic| (
    set p := Q.vtx (prevIdx Q k) with hp
    set a := Q.vtx k with ha
    set q := Q.vtx ((k + 1) % Q.n) with hq))

section
variable (hs : s = 1 ∨ s = -1)
include hs

/-- **The sector at a vertex.**  For `s = ±1` there is a ball around `a = Q.vtx k` in which every
point passing the `s`-wedge test at the corner `vtx (k-1) → a → vtx (k+1)` is off the boundary,
and is filled exactly when `s = orient Q`. -/
theorem sector_spec :
    ∃ r > 0, ∀ x ∈ ball (Q.vtx k) r,
      wedgeTest s (Q.vtx (prevIdx Q k)) (Q.vtx k) (Q.vtx ((k + 1) % Q.n)) x →
        x ∉ Q.boundary ∧ (x ∈ Q.filled ↔ s = orient Q) := by
  obtain ⟨r, hr, hball⟩ := Chazelle.Existence.boundary_near_vtx hQ hk
  set_p_2
  set S := ball a r ∩ {x | wedgeTest s p a q x} with hS
  -- the sector avoids the boundary
  have hSb : S ⊆ Q.boundaryᶜ := by
    grind [not_wedgeTest_of_mem_edges]
  -- the sector is preconnected
  have hSc : IsPreconnected S := by
    by_cases hc : 0 < s * det p a q
    · rw [show S = ball a r ∩ ({x | 0 < s * det p a x} ∩ {x | 0 < s * det a q x}) by
          ext x; grind [wedgeTest]]
      exact ((convex_ball a r).inter ((convex_det_pos p a s).inter
        (convex_det_pos a q s))).isPreconnected
    · by_cases hc' : s * det p a q < 0
      · rw [show S = (ball a r ∩ {x | 0 < s * det p a x}) ∪ (ball a r ∩ {x | 0 < s * det a q x}) by
            ext x; grind [wedgeTest]]
        -- a common point of the two half-disks
        obtain ⟨ε, hεb, hε0⟩ :=
          (((show Tendsto (fun ε : ℝ => a + ε • ((a - p) - (q - a))) (𝓝[>] 0) (𝓝 a) by
            have := (show Continuous fun ε : ℝ => a + ε • ((a - p) - (q - a)) by fun_prop).tendsto 0
            simp only [zero_smul, add_zero] at this
            exact this.mono_left nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).and
            self_mem_nhdsWithin).exists
        obtain ⟨e1, e2⟩ := det_reflex_point p a q ε
        refine IsPreconnected.union (a + ε • ((a - p) - (q - a))) ⟨hεb, ?_⟩ ⟨hεb, ?_⟩
          ((convex_ball a r).inter (convex_det_pos p a s)).isPreconnected
          ((convex_ball a r).inter (convex_det_pos a q s)).isPreconnected
        · show 0 < s * det p a (a + ε • ((a - p) - (q - a)))
          rw [e1]; nlinarith
        · show 0 < s * det a q (a + ε • ((a - p) - (q - a)))
          rw [e2]; nlinarith
      · rw [show S = ball a r ∩ {x | 0 < s * det a q x} by
            grind [wedgeTest]]
        exact ((convex_ball a r).inter (convex_det_pos a q s)).isPreconnected
  -- a point of the sector whose membership is known
  set U := ball a r ∩ {x | 0 < s * det p a q → 0 < s * det p a x} with hU
  obtain ⟨t, htU, ht01⟩ := (show ∀ᶠ t in 𝓝[>] 0, lerp a q t ∈ U ∧ t ∈ Ioo 0 1 by
      filter_upwards [(tendsto_lerp_zero a q).eventually (isOpen_ball.mem_nhds (mem_ball_self hr)),
        Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t htb ht
      refine ⟨⟨htb, fun hc => ?_⟩, ht⟩
      rw [det_lerp, det_self_right]
      nlinarith [mul_pos ht.1 hc]).exists
  obtain ⟨δ, hδU, hδor, hδ0⟩ := ((eventually_offset_mem s (by
      by_cases hc : 0 < s * det p a q
      · rw [show U = ball a r ∩ {x | 0 < s * det p a x} by
            grind]; exact isOpen_ball.inter (isOpen_det_pos p a s)
      · rw [show U = ball a r by
            grind]; exact isOpen_ball) htU).and
    ((auto eventually_offset_orient).and self_mem_nhdsWithin)).exists
  set y := offset a q t (s * δ) with hy
  have hyS : y ∈ S := by
    refine ⟨hδU.1, ?_⟩
    have hdet : 0 < s * det a q y := by
      rw [hy, det_offset, show s * (s * δ * sqLen a q) = (s * s) * (δ * sqLen a q) by ring, show s * s = 1 by grind,
        one_mul]
      exact mul_pos hδ0 (sqLen_pos (simple_vtx_succ_ne hQ hk))
    grind [wedgeTest]
  have hyf : y ∈ Q.filled ↔ s = orient Q := by
    rcases sign_eq_or_eq_neg hs (orient_eq Q) with e | e
    all_goals grind
  refine ⟨r, hr, fun x hxb hxw => ?_⟩
  refine ⟨hSb (by grind), ?_⟩
  rw [mem_filled_iff hQ (hSb (by grind)), auto parity_eq_of_isPreconnected Q,
    ← mem_filled_iff hQ (hSb hyS)]
  omega

/-- Along a direction passing the `s`-test, the points `lerp a b ε` near `a` are off the boundary
and filled exactly when `s = orient Q`. -/
theorem eventually_wedge
    (hw : wedgeTest s (Q.vtx (prevIdx Q k)) (Q.vtx k) (Q.vtx ((k + 1) % Q.n)) b) :
    ∀ᶠ ε in 𝓝[>] 0, lerp (Q.vtx k) b ε ∉ Q.boundary ∧
      (lerp (Q.vtx k) b ε ∈ Q.filled ↔ s = orient Q) := by
  obtain ⟨r, hr, hsec⟩ := auto sector_spec
  filter_upwards [(tendsto_lerp_zero (Q.vtx k) b).eventually
    (isOpen_ball.mem_nhds (mem_ball_self hr)), self_mem_nhdsWithin] with ε hεb hε0
  exact hsec _ hεb ((wedgeTest_lerp _ _ _ _ _ hε0).2 hw)

end

section
variable (hw : wedgeTest (orient Q) (Q.vtx (prevIdx Q k)) (Q.vtx k) (Q.vtx ((k + 1) % Q.n)) b)
include hw

/-- **Wedge ⇒ interior.**  If `b` passes the interior-side (`orient Q`) wedge test at vertex `k`,
then `lerp a b ε` is interior for all small `ε > 0`. -/
theorem eventually_interior_of_wedge :
    ∀ᶠ ε in 𝓝[>] 0, lerp (Q.vtx k) b ε ∈ Q.filled \ Q.boundary := by
  filter_upwards [eventually_wedge hQ hk (orient_eq Q) hw] with ε hε
  grind

/-- **Wedge ⇒ interior**, as an existence statement: some `lerp a b ε` with `ε ∈ (0, 1)` is
interior. -/
theorem exists_interior_of_wedge :
    ∃ ε ∈ Ioo 0 1, lerp (Q.vtx k) b ε ∈ Q.filled \ Q.boundary := by
  obtain ⟨ε⟩ := ((auto eventually_interior_of_wedge).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  grind

end

/-- **Interior ⇒ wedge.**  If `b ≠ a` and every point `lerp a b ε`, `ε ∈ (0, 1)`, of the open
segment from `a = Q.vtx k` to `b` is interior, then `b` passes the interior-side (`orient Q`)
wedge test at vertex `k`. -/
theorem wedge_of_interior (hba : b ≠ Q.vtx k)
    (hin : ∀ ε ∈ Ioo 0 1, lerp (Q.vtx k) b ε ∈ Q.filled \ Q.boundary) :
    wedgeTest (orient Q) (Q.vtx (prevIdx Q k)) (Q.vtx k) (Q.vtx ((k + 1) % Q.n)) b := by
  have hn := simple_three_le hQ
  set_p_2
  have hpa : p ≠ a := simple_vtx_ne hQ (prevIdx_lt Q hk) hk (prevIdx_ne Q hn hk)
  have haq : a ≠ q := simple_vtx_succ_ne hQ hk
  have hbd : ∀ ε ∈ Ioo 0 1, lerp a b ε ∉ Q.boundary := by grind
  have seg_aq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → lerp a q t ∈ Q.boundary := fun t h0 h1 =>
    ⟨k, hk, auto mem_segment_iff_lerp.2⟩
  have seg_ap : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → lerp a p t ∈ Q.boundary := fun t h0 h1 =>
    ⟨prevIdx Q k, prevIdx_lt Q hk, by
      rw [edge_prevIdx Q hk, segment_comm]; grind [segment]⟩
  -- a direction along an edge leaves the open segment on the boundary
  have ray : ∀ w : Point, (∀ t : ℝ, 0 ≤ t → t ≤ 1 → lerp a w t ∈ Q.boundary) →
      ∀ μ : ℝ, 0 < μ → b = lerp a w μ → False := by
    intro w hw μ hμ hb
    have e : lerp a b (1 / (μ + 1)) = lerp a w (μ / (μ + 1)) := by
      grind
    have h1 : 1 / (μ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2 : μ / (μ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact auto hbd _ ⟨by positivity, h1⟩
  -- the case of a point on the line through `a` and `q`
  have line_case : det a q b = 0 → 0 ≤ det p a b * det p a q → False := by
    intro hL2 hL1
    obtain ⟨μ, hμ⟩ := exists_lerp_of_det_eq_zero haq hL2
    rw [show det p a b = μ * det p a q by grind] at hL1
    rcases lt_trichotomy μ 0 with h | h | h
    · have hD : det p a q = 0 := mul_self_eq_zero.1 (le_antisymm (by nlinarith) (mul_self_nonneg _))
      obtain ⟨ν, hν⟩ := exists_lerp_of_det_eq_zero haq (show det a q p = 0 by grind)
      rcases lt_trichotomy ν 0 with hν0 | hν0 | hν0
      · refine ray p seg_ap (μ / ν) (div_pos_of_neg_of_neg h hν0) ?_
        grind
      · grind
      · -- the two edges at `a` would overlap
        set t := min ν 1 / 2 with ht
        have ht0 : 0 < t := by grind
        have htν : t < ν := by grind
        have ht1 : t ≤ 1 := by grind
        have hz1 : lerp a q t ∈ Q.edge k := auto mem_segment_iff_lerp.2
        have hz2 : lerp a q t ∈ Q.edge (prevIdx Q k) := by
          rw [edge_prevIdx Q hk, segment_comm, ← hp, ← ha]
          refine mem_segment_iff_lerp.2 ⟨t / ν, by positivity,
            by rw [div_le_one hν0]; grind, ?_⟩
          grind
        have hint := Chazelle.Jordan.simple_edge_inter hQ (prevIdx_lt Q hk) hk
          (prevIdx_ne Q hn hk)
        have hz1' := (show lerp a q t ∈ Q.commonEndpoints (prevIdx Q k) k by
            grind).1
        rw [prevIdx_succ Q hk] at hz1'
        rcases hz1' with e | e
        all_goals grind [Polygon.vtx]
    all_goals grind
  by_contra hw
  by_cases hw' : wedgeTest (-orient Q) p a q b
  · obtain ⟨ε, ⟨-, hf⟩, hε⟩ := ((eventually_wedge hQ hk (by grind [orient]) hw').and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    grind
  · rcases wedgeSign_cases (orient_eq Q) hw hw' with ⟨hL2, hL1⟩ | ⟨hL1, hL2⟩
    · grind
    · obtain ⟨μ, hμ⟩ := exists_lerp_of_det_eq_zero hpa hL1
      rw [show det a q b = (1 - μ) * det p a q by
          grind] at hL2
      rcases lt_trichotomy μ 1 with h | h | h
      · refine ray p seg_ap (1 - μ) (by linarith) ?_
        grind
      · grind
      · have hD : det p a q = 0 := mul_self_eq_zero.1 (le_antisymm (by nlinarith) (mul_self_nonneg _))
        grind

/-- **Exclusion.**  If the open segment from `a = Q.vtx k` to `b` lies in a set `U` disjoint from
the interior of `Q` (e.g. the interior of another piece of a subdivision), then `b` fails the
interior-side wedge test of `Q` at vertex `k`. -/
theorem not_wedge_of_disjoint {U : Set Point}
    (hU : ∀ ε ∈ Ioo 0 1, lerp (Q.vtx k) b ε ∈ U) (hdisj : Disjoint U (Q.filled \ Q.boundary)) :
    ¬ wedgeTest (orient Q) (Q.vtx (prevIdx Q k)) (Q.vtx k) (Q.vtx ((k + 1) % Q.n)) b := by
  grind [exists_interior_of_wedge]

end Sector

/-! ### Diagonals of sub-polygons -/

section SubPoly

open Chazelle.Split (IsDiag innerSeg arcList splitFst splitSnd diagLen diagLen_spec splitPair_split
  getD_arcList length_arcList getD_idxOf)
open Chazelle.EarClip (n_subPoly vtx_subPoly_getD)

variable {P : Polygon}

/-- The open segment of an interior diagonal of a simple sub-polygon is interior. -/
theorem isDiag_lerp_mem_interior (hQ : (P.subPoly l).Simple)
    (hd : IsDiag P l d) (hε : ε ∈ Ioo 0 1) :
    lerp (P.vtx d.1) (P.vtx d.2) ε ∈ (P.subPoly l).filled \ (P.subPoly l).boundary := by
  have hmem : lerp (P.vtx d.1) (P.vtx d.2) ε ∈ innerSeg (P.vtx d.1) (P.vtx d.2) := ⟨ε, hε, rfl⟩
  have hseg := Chazelle.Split.innerSeg_subset _ _ hmem
  obtain ⟨h1, h2⟩ := Chazelle.Split.ne_of_mem_innerSeg (hd.vtx_ne P hQ) hmem
  exact ⟨hd.2.2.2.2 hseg, hd.2.2.2.1 _ hseg h1 h2⟩

/-- **The diagonal passes the wedge test at its first endpoint.**  For a simple sub-polygon
`Q = subPoly P l`, an interior diagonal `d` of it and a position `i` of `d.1` in `l`, the point
`P.vtx d.2` passes the interior-side (`orient Q`) wedge test at the corner
`Q.vtx (i - 1) → Q.vtx i → Q.vtx (i + 1)`. -/
theorem wedge_of_isDiag (hQ : (P.subPoly l).Simple) (hd : IsDiag P l d)
    {i : ℕ} (hi : i < l.length) (hx : l.getD i 0 = d.1) :
    wedgeTest (orient (P.subPoly l)) ((P.subPoly l).vtx (prevIdx (P.subPoly l) i))
      ((P.subPoly l).vtx i) ((P.subPoly l).vtx ((i + 1) % (P.subPoly l).n)) (P.vtx d.2) := by
  have ha : (P.subPoly l).vtx i = P.vtx d.1 := by grind [Polygon.subPoly, Polygon.vtx]
  refine wedge_of_interior hQ (by grind [Polygon.n, Polygon.subPoly]) (by rw [ha]; exact (hd.vtx_ne P hQ).symm) ?_
  grind [isDiag_lerp_mem_interior]

/-- **Orientation of an arc.**  If `subPoly P l` and the sub-polygon of an arc `arcList l s L`
(`1 ≤ L < l.length`) are simple and the arc's filled region lies in that of `subPoly P l`, they
have the same orientation (they share the directed edge `l[s] → l[s+1]`). -/
theorem orient_arcList (hQ : (P.subPoly l).Simple) {s L : ℕ} (hs : s < l.length)
    (hL1 : 1 ≤ L) (hL : L < l.length) (hA : (P.subPoly (arcList l s L)).Simple)
    (hsub : (P.subPoly (arcList l s L)).filled ⊆ (P.subPoly l).filled) :
    orient (P.subPoly (arcList l s L)) = orient (P.subPoly l) := by
  have hlen := length_arcList (s := s) hL
  refine (orient_eq_of_filled_subset hA hQ (i := 0) (j := s) (by grind [Polygon.n, Polygon.subPoly])
    (by grind [Polygon.n, Polygon.subPoly]) ?_ ?_ hsub).symm
  · rwd [vtx_subPoly_getD, vtx_subPoly_getD P _ hs,
      getD_arcList hL (Nat.zero_le _), Nat.add_zero, Nat.mod_eq_of_lt hs]
  · rwd [show ((0 + 1) % (P.subPoly (arcList l s L)).n) = 1 by
        rw [n_subPoly, hlen]; exact auto Nat.mod_eq_of_lt, vtx_subPoly_getD, n_subPoly,
      vtx_subPoly_getD P _ (auto Nat.mod_lt), getD_arcList hL hL1]

/-- **The first piece of a split inherits the orientation.** -/
theorem orient_splitFst (hQ : (P.subPoly l).Simple) (hd : IsDiag P l d) :
    orient (P.subPoly (splitFst l d)) = orient (P.subPoly l) := by
  obtain ⟨hL1, hLn, -⟩ := diagLen_spec hd.1 hd.2.1 hd.2.2.1
  have hsp := splitPair_split hQ hd
  exact orient_arcList hQ (List.idxOf_lt_length_of_mem hd.1) hL1 hLn hsp.simple₁
    hsp.filled_subset

/-- **The second piece of a split inherits the orientation.** -/
theorem orient_splitSnd (hQ : (P.subPoly l).Simple) (hd : IsDiag P l d) :
    orient (P.subPoly (splitSnd l d)) = orient (P.subPoly l) := by
  obtain ⟨hL1, hLn, -⟩ := diagLen_spec hd.1 hd.2.1 hd.2.2.1
  have hsp := splitPair_split hQ hd
  exact auto orient_arcList hQ (List.idxOf_lt_length_of_mem hd.2.1) _ _
    hsp.simple₂ hsp.symm.filled_subset
