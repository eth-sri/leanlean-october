module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDegCount
public import Chazelle.Core.Facts2Chain
public import Chazelle.Core.SpecPhases

/-!
# Degree bound on host curves, part 5: `HostFullDegSpec`

The chain model of a chain `C` of a simple polygon is an instance of `HSegObs.GoodH` with `t` any
bound on the number of vertices of `C.P` at one height (`ChainObs.goodH`); chain edges may now be
horizontal and share heights.  Hence (`HSegObs.deg_leH`) `fullDegLe_host`: the full augmented map
has degree at most `2 (t + 1)`.

For a host polygon `H.poly Q` with `Q` of distinct heights, the vertices at one height number at
most `H.length` (`host_ncard_le`): the points of a run at one height coincide, and a `.pt` item
gives one point.  With `HostOk` (`H.length ≤ 64`): **`hostFullDegSpec : HostFullDegSpec`** with
`D = 130`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg rayPt)
open Chazelle.Geometry (point_ext)

variable {i t j : ℕ}

theorem vtx_mem_vertices {P : Polygon} (hi : i < P.n) : P.vtx i ∈ P.vertices := by
  simp only [Polygon.vtx]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  grind

namespace ChainObs

open SegObs HSegObs

theorem ord_le (u w : Point) : (ord u w).1.2 ≤ (ord u w).2.2 := by
  grind [ord]

variable {C : Chain}

/-- **The segment obstacles of a chain model are `GoodH`** (simple host; `t` bounds the number of
host vertices at one height). -/
theorem goodH (hP : C.P.Simple)
    (ht : ∀ y, {p | p ∈ C.P.vertices ∧ p.2 = y}.ncard ≤ t) :
    GoodH C.radius (segs C) t := by
  have_htop
  · refine_union
  · intro s hs
    rcases_hs
    · exact ord_le _ _
    · rcases hs with rfl | rfl | rfl
      · exact htop.le
      all_goals grind [sideL, sideR]
  · intro_s_4
    · have := C.abs_le_coordBound_of_mem_set h
      grind [Chain.radius]
    · rw [C.mem_slit_iff] at h
      refine ⟨by rw [h.1]; exact abs_top_fst_lt.le, by grind⟩
    all_goals grind
  · intro_s
    have hslitL : ∀ {p : Point}, p ∈ C.slit → p.1 = -C.radius → False := by
      intro p h1 h2
      rw [C.mem_slit_iff] at h1
      have := abs_top_fst_lt (C := C)
      grind
    have hslitR : ∀ {p : Point}, p ∈ C.slit → p.1 = C.radius → False := by
      intro p h1 h2
      rw [C.mem_slit_iff] at h1
      have := abs_top_fst_lt (C := C)
      grind
    rcases_seg_cases
  · intro y hy
    exact (ncard_le_ncard (by
        rintro v ⟨hv, hvy⟩
        obtain ⟨j, -, rfl⟩ := auto vert_eq_vertex
        exact ⟨vtx_mem_vertices (C.edgeIdx_lt j), hvy⟩) ((List.finite_toSet _).subset fun p hp => hp.1)).trans (ht y)

end ChainObs

/-- **The chain half of `HostFullDegSpec`**: for a chain of a simple polygon with at most `t`
vertices at any height, the full augmented map of the chain model has degree at most
`2 (t + 1)`. -/
theorem fullDegLe_host {C : Chain} (hP : C.P.Simple)
    (ht : ∀ y, {p | p ∈ C.P.vertices ∧ p.2 = y}.ncard ≤ t) (Q : Polygon) :
    C.model.FullDegLe Q (2 * (t + 1)) := by
  intro F hF U hU
  have hdom := ChainObs.dom_eq (C := C)
  show {c | c ∈ C.chords ∪ F ∧ TouchesIn C.dom c U}.ncard ≤ 2 * (t + 1)
  rw [← hdom]
  refine HSegObs.deg_leH (ChainObs.goodH hP ht) ?_
    (C.chords_finite.union hF.1) (ChainObs.fullAt subset_union_left) (by rwa [hdom])
  rintro c (hc | hc)
  · obtain_k_2
  · obtain ⟨y, a, b, hh, -, rfl⟩ := hF.2.1 hc
    grind [SegObs.HCD]

/-! ## Host vertices at one height -/

section
variable (Q : Polygon) (hDH : Q.DistinctHeights)
include hDH

/-- Two vertices of `Q` (indices reduced modulo `n`) at one height coincide (distinct heights). -/
theorem vtx_mod_eq
    (h : (Q.vtx (i % Q.n)).2 = (Q.vtx (j % Q.n)).2) : Q.vtx (i % Q.n) = Q.vtx (j % Q.n) := by
  rcases Nat.eq_zero_or_pos Q.n with h0 | h0
  · grind [Polygon.n, Polygon.vtx]
  · by_contra hne
    exact auto hDH _ _ (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) _ h

/-- The points of one host item at one height: at most one. -/
theorem item_ncard_le (it : HostItem) (y : ℝ) :
    {p | p ∈ (it.pts Q.n).map (SymPt.eval Q) ∧ p.2 = y}.ncard ≤ 1 := by
  rw [Set.ncard_le_one ((List.finite_toSet _).subset fun p hp => hp.1)]
  rintro p ⟨hp⟩ p' ⟨hp'⟩
  cases it with
  | run a ℓ =>
    grind [SymPt.eval, vtx_mod_eq, HostItem.pts]
  | pt x =>
    grind [HostItem.pts]

/-- **A host has at most `H.length` vertices at one height.** -/
theorem host_ncard_le (H : Host) (y : ℝ) :
    {p | p ∈ (Host.poly Q H).vertices ∧ p.2 = y}.ncard ≤ H.length := by
  show {p | p ∈ (Host.pts Q.n H).map (SymPt.eval Q) ∧ p.2 = y}.ncard ≤ H.length
  induction H with
  | nil => simp [Host.pts]
  | cons it H ih =>
    have h1 := item_ncard_le Q hDH it y
    calc _ ≤ _ := ncard_le_ncard (show {p | p ∈ (Host.pts Q.n (it :: H)).map (SymPt.eval Q) ∧ p.2 = y} ⊆
        {p | p ∈ (it.pts Q.n).map (SymPt.eval Q) ∧ p.2 = y} ∪
          {p | p ∈ (Host.pts Q.n H).map (SymPt.eval Q) ∧ p.2 = y} by
        grind [Host.pts])
          ((((List.finite_toSet _).subset fun p hp => hp.1)).union
            ((List.finite_toSet _).subset fun p hp => hp.1))
      _ ≤ _ := ncard_union_le _ _
      _ ≤ (it :: H).length := by grind
