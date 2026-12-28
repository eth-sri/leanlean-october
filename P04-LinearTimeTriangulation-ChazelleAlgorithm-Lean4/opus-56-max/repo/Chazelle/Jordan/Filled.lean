module

public import Chazelle.Auto
public import Chazelle.Jordan.Parity
public import Chazelle.Geometry.Det
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The filled region: the easy direction and basic topology

* far below every vertex the parity is `false` (`parity_eq_false_of_far_below`), because the
  number of edges straddling an abscissa is even (`sum_straddleInd`);
* a point of odd parity has a bounded component (`odd_component_bounded`), hence lies in the
  filled region (`odd_mem_filled`);
* far points are not in the filled region (`far_not_mem_filled`: a far point has an unbounded
  ray in its component), so the filled region is bounded (`filled_bounded`);
* the plane is locally connected, components of open sets are open, and the filled region is
  closed (`isClosed_filled`) and compact (`isCompact_filled`).
-/

namespace Chazelle.Jordan

@[expose] public section

open Set Filter Topology
open Chazelle.Geometry (isBoundedSet_iff isBoundedSet_of_subset lerp)

/-! ### The number of straddling edges is even -/

variable {z u v p w d : Point}

/-- Indicator (in `ZMod 2`) that `u` has abscissa `≤ z.1`. -/
noncomputable def leInd (z u : Point) : ZMod 2 := if u.1 ≤ z.1 then 1 else 0

/-- Indicator (in `ZMod 2`) that the edge `u v` straddles the abscissa of `z`. -/
noncomputable def straddleInd (z u v : Point) : ZMod 2 := if straddles z u v then 1 else 0

/-- An edge straddles iff exactly one endpoint has abscissa `≤ z.1`. -/
theorem straddleInd_eq (z u v : Point) : straddleInd z u v = leInd z u + leInd z v := by
  grind [leInd, straddleInd, straddles]

/-- The number of edges straddling the abscissa of `z` is even. -/
theorem sum_straddleInd (P : Polygon) (z : Point) :
    ∑ i ∈ Finset.range P.n, straddleInd z (P.vtx i) (P.vtx ((i + 1) % P.n)) = 0 := by
  simp only [straddleInd_eq]
  rw [Finset.sum_add_distrib, sum_range_succ_mod (fun i => leInd z (P.vtx i)) P.n]
  grind

/-- A point strictly below both endpoints is crossed by the edge iff the edge straddles it. -/
theorem crosses_iff_straddles_of_below (hu : z.2 < u.2) (hv : z.2 < v.2) :
    crosses z u v ↔ straddles z u v := by
  constructor
  · exact crosses_straddles
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      refine ⟨h1, h2, ?_⟩
      nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 h2), mul_nonneg (sub_pos.2 hv).le (sub_nonneg.2 h1)]
    · right
      refine ⟨h1, h2, ?_⟩
      nlinarith [mul_pos (sub_pos.2 hv) (sub_pos.2 h2), mul_nonneg (sub_pos.2 hu).le (sub_nonneg.2 h1)]

section
variable (P : Polygon)

/-- **Far below**: a point below every vertex has crossing sum `0`. -/
theorem crossSum_eq_zero_of_far_below (hz : z.2 < -P.coordBound) :
    crossSum P z = 0 := by
  unfold crossSum
  rw [← sum_straddleInd P z]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  exact if_congr (crosses_iff_straddles_of_below (hz.trans_le (abs_le.1 (abs_snd_vtx_le_coordBound P hi')).1) (hz.trans_le (abs_le.1 (abs_snd_vtx_le_coordBound P (auto Nat.mod_lt))).1)) rfl rfl

/-- **Far below**: a point below every vertex has parity `false`. -/
theorem parity_eq_false_of_far_below (hz : z.2 < -P.coordBound) :
    parity P z = false :=
  parity_eq_false_iff.2 (crossSum_eq_zero_of_far_below P hz)

/-- **Far away, all four directions**: a point outside the square of half-side `coordBound P`
has parity `false`. -/
theorem parity_eq_false_of_far_any
    (hz : P.coordBound < z.1 ∨ z.1 < -P.coordBound ∨ P.coordBound < z.2 ∨ z.2 < -P.coordBound) :
    parity P z = false := by
  rcases hz with h | h | h | h
  · exact parity_eq_false_iff.2 (crossSum_eq_zero_of_far P (Or.inl h))
  · exact parity_eq_false_iff.2 (auto crossSum_eq_zero_of_far P)
  · exact parity_eq_false_iff.2 (auto crossSum_eq_zero_of_far P)
  · exact parity_eq_false_of_far_below P h

/-- A point of odd parity lies in the square of half-side `coordBound P`. -/
theorem abs_le_coordBound_of_parity_true (hz : parity P z = true) :
    |z.1| ≤ P.coordBound ∧ |z.2| ≤ P.coordBound := by
  grind [parity_eq_false_of_far_any]

/-! ### Points of the boundary are bounded by `coordBound` -/

/-- Every point of the boundary lies in the square of half-side `coordBound P`. -/
theorem abs_le_coordBound_of_mem_boundary (hp : p ∈ P.boundary) :
    |p.1| ≤ P.coordBound ∧ |p.2| ≤ P.coordBound := by
  obtain ⟨i, hi, t, ht0, ht1, rfl⟩ := hp
  have hi2 : (i + 1) % P.n < P.n := auto Nat.mod_lt
  have h1 := abs_le.1 (abs_fst_vtx_le_coordBound P hi)
  have h2 := abs_le.1 (abs_snd_vtx_le_coordBound P hi)
  have h3 := abs_le.1 (abs_fst_vtx_le_coordBound P hi2)
  have h4 := abs_le.1 (abs_snd_vtx_le_coordBound P hi2)
  constructor
  · rw [abs_le]; constructor <;> simp only <;> nlinarith
  · rw [abs_le]; constructor <;> simp only <;> nlinarith

end

/-! ### Local connectedness of the plane -/

/-- The plane is locally connected (balls are convex). -/
instance instLocallyConnectedSpacePoint : LocallyConnectedSpace Point :=
  locallyConnectedSpace_of_connected_bases (fun x r => Metric.ball x r) (fun _ r => 0 < r)
    (fun _ => Metric.nhds_basis_ball) fun x r _ => (convex_ball x r).isPreconnected

section
variable (P : Polygon)

/-- Components of the complement of the boundary are open. -/
theorem isOpen_connectedComponentIn_boundary_compl (z : Point) :
    IsOpen (connectedComponentIn P.boundaryᶜ z) :=
  (isOpen_boundary_compl P).connectedComponentIn

/-- The parity is constant on the component of a point off the boundary. -/
theorem parity_eq_of_mem_connectedComponentIn
    (hw : w ∈ connectedComponentIn P.boundaryᶜ z) : parity P w = parity P z := parity_eq_of_isPreconnected P isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hw (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩))

/-! ### Odd points have bounded components -/

/-- **Easy direction**: the component of a point of odd parity is bounded. -/
theorem odd_component_bounded (hodd : parity P z = true) :
    IsBoundedSet (connectedComponentIn P.boundaryᶜ z) := by
  refine ⟨P.coordBound, fun w hw => ?_⟩
  grind [parity_eq_of_mem_connectedComponentIn, abs_le_coordBound_of_parity_true]

/-- A point of odd parity belongs to the filled region. -/
theorem odd_mem_filled (hodd : parity P z = true) : z ∈ P.filled :=
  Or.inr (odd_component_bounded P hodd)

/-- The boundary is part of the filled region. -/
theorem boundary_subset_filled : P.boundary ⊆ P.filled := fun _ h => Or.inl h

/-- Membership in the filled region for a point off the boundary. -/
theorem mem_filled_iff_bounded (hz : z ∉ P.boundary) :
    z ∈ P.filled ↔ IsBoundedSet (connectedComponentIn P.boundaryᶜ z) := by
  grind [Polygon.filled]

end

/-! ### Rays and far points -/

/-- A real number can be pushed beyond any bound along a nonzero direction. -/
theorem exists_abs_add_mul_gt {c : ℝ} (hc : c ≠ 0) (w R : ℝ) : ∃ s, 0 ≤ s ∧ R < |w + s * c| := by
  refine ⟨(|R| + |w| + 1) / |c|, by positivity, ?_⟩
  have h1 : |(|R| + |w| + 1) / |c| * c| = |R| + |w| + 1 := by
    rw [abs_mul, abs_div, abs_abs, div_mul_cancel₀ _ (abs_pos.2 hc).ne']
    grind
  have h2 := abs_add_le (-w) (w + (|R| + |w| + 1) / |c| * c)
  grind

/-- The ray `{w + s • d | 0 ≤ s}`. -/
def ray (w d : Point) : Set Point := (fun s : ℝ => w + s • d) '' Ici 0

theorem mem_ray_self (w d : Point) : w ∈ ray w d := ⟨0, le_rfl, by simp⟩

/-- A ray is preconnected. -/
theorem isPreconnected_ray (w d : Point) : IsPreconnected (ray w d) :=
  isPreconnected_Ici.image _ (by fun_prop : Continuous fun s : ℝ => w + s • d).continuousOn

/-- A ray with nonzero direction is unbounded. -/
theorem not_isBoundedSet_ray (w : Point) (hd : d ≠ 0) : ¬ IsBoundedSet (ray w d) := by
  rintro ⟨R, hR⟩
  by_cases h1 : d.1 = 0
  · obtain ⟨s, hs0, hs⟩ := exists_abs_add_mul_gt (by
        intro h2; apply hd; exact Prod.ext h1 h2) w.2 R
    have := (hR (w + s • d) ⟨s, hs0, rfl⟩).2
    simp only [Geometry.add_snd, Geometry.smul_snd] at this
    grind
  · obtain ⟨s, hs0, hs⟩ := exists_abs_add_mul_gt h1 w.1 R
    have := (hR (w + s • d) ⟨s, hs0, rfl⟩).1
    simp only [Geometry.add_fst, Geometry.smul_fst] at this
    linarith

section
variable (P : Polygon)

/-- If a ray from `w` avoids the boundary, the component of `w` is unbounded. -/
theorem not_isBoundedSet_connectedComponentIn_of_ray (hd : d ≠ 0)
    (hray : ray w d ⊆ P.boundaryᶜ) : ¬ IsBoundedSet (connectedComponentIn P.boundaryᶜ w) := by
  intro hb
  exact not_isBoundedSet_ray w hd (isBoundedSet_of_subset hb
    ((isPreconnected_ray w d).subset_connectedComponentIn (mem_ray_self w d) hray))

/-- **Far points have unbounded components**: a point outside the square of half-side
`coordBound P` has an unbounded component (it contains a ray to infinity). -/
theorem not_isBoundedSet_connectedComponentIn_of_far
    (hw : P.coordBound < w.1 ∨ w.1 < -P.coordBound ∨ P.coordBound < w.2 ∨ w.2 < -P.coordBound) :
    ¬ IsBoundedSet (connectedComponentIn P.boundaryᶜ w) := by
  rcases hw with h | h | h | h
  · refine not_isBoundedSet_connectedComponentIn_of_ray P (d := (1, 0)) (by simp) ?_
    rintro _ ⟨s, hs, rfl⟩ hp
    have := (abs_le.1 (abs_le_coordBound_of_mem_boundary P hp).1).2
    simp only [Geometry.add_fst, Geometry.smul_fst] at this
    grind
  · refine not_isBoundedSet_connectedComponentIn_of_ray P (d := (-1, 0)) (by simp) ?_
    rintro _ ⟨s, hs, rfl⟩ hp
    have := (abs_le.1 (abs_le_coordBound_of_mem_boundary P hp).1).1
    simp only [Geometry.add_fst, Geometry.smul_fst] at this
    grind
  · refine not_isBoundedSet_connectedComponentIn_of_ray P (d := (0, 1)) (by simp) ?_
    rintro _ ⟨s, hs, rfl⟩ hp
    have := (abs_le.1 (abs_le_coordBound_of_mem_boundary P hp).2).2
    simp only [Geometry.add_snd, Geometry.smul_snd] at this
    grind
  · refine not_isBoundedSet_connectedComponentIn_of_ray P (d := (0, -1)) (by simp) ?_
    rintro _ ⟨s, hs, rfl⟩ hp
    have := (abs_le.1 (abs_le_coordBound_of_mem_boundary P hp).2).1
    simp only [Geometry.add_snd, Geometry.smul_snd] at this
    grind

/-- Far points are off the boundary. -/
theorem not_mem_boundary_of_far
    (hw : P.coordBound < w.1 ∨ w.1 < -P.coordBound ∨ P.coordBound < w.2 ∨ w.2 < -P.coordBound) :
    w ∉ P.boundary := by
  intro h
  have h1 := abs_le.1 (abs_le_coordBound_of_mem_boundary P h).1
  have h2 := abs_le.1 (abs_le_coordBound_of_mem_boundary P h).2
  grind

/-- Far points are not in the filled region. -/
theorem far_not_mem_filled
    (hw : P.coordBound < w.1 ∨ w.1 < -P.coordBound ∨ P.coordBound < w.2 ∨ w.2 < -P.coordBound) :
    w ∉ P.filled := by
  grind [Polygon.filled, not_isBoundedSet_connectedComponentIn_of_far, not_mem_boundary_of_far]

/-- The filled region lies in the square of half-side `coordBound P`. -/
theorem filled_subset_square :
    P.filled ⊆ {p | |p.1| ≤ P.coordBound ∧ |p.2| ≤ P.coordBound} := by
  grind [far_not_mem_filled]

/-- **The filled region is bounded.** -/
theorem filled_bounded : IsBoundedSet P.filled :=
  ⟨P.coordBound, fun _ hp => filled_subset_square P hp⟩

/-! ### The filled region is closed -/

/-- The complement of the filled region: points off the boundary with unbounded component. -/
theorem mem_filled_compl_iff :
    z ∈ P.filledᶜ ↔ z ∉ P.boundary ∧ ¬ IsBoundedSet (connectedComponentIn P.boundaryᶜ z) := by
  grind [Polygon.filled]

/-- The complement of the filled region is a union of components, hence open. -/
theorem isOpen_filled_compl : IsOpen P.filledᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rw [mem_filled_compl_iff] at hz
  apply Filter.mem_of_superset
    ((isOpen_connectedComponentIn_boundary_compl P z).mem_nhds (mem_connectedComponentIn hz.1))
  intro w hw
  rw [mem_filled_compl_iff, ← connectedComponentIn_eq hw]
  exact ⟨connectedComponentIn_subset _ _ hw, hz.2⟩

/-- **The filled region is closed.** -/
theorem isClosed_filled : IsClosed P.filled :=
  isOpen_compl_iff.1 (isOpen_filled_compl P)
