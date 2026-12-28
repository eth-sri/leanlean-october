module

public import Chazelle.Auto
public import Chazelle.Mountain.Orientation
public import Chazelle.Chain.Sides

/-!
# Mirror symmetry (F-D7), part 1: the reflection `x ↦ -x` of points and polygons

The down phase handles a clockwise geometry polygon `Q` by working in its mirror image
`Q.mir` (vertices reflected in the vertical axis, same order), which is counterclockwise, and
carrying the results back (design `docs/design-downphase-driver.md` §8, F-D7).

* `mir p = (-p.1, p.2)`: an involutive isometry preserving heights;
* `Polygon.mir`: vertices, edges, boundary, simplicity (`mir_simple`), filled region
  (`mir_filled`, via the image of connected components), and the orientation flips
  (`leftInside_mir`);
* the local geometry: `lerp`, `offset` (the side flips), `det` (the sign flips), `sideCcw` (the
  arc of directions is traversed backwards: `sideCcw_mir`), `sideLeftOf`.
-/

namespace Chazelle.Core.Mir

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Geometry (lerp)
open Chazelle.Jordan (offset nrm)

variable {p q x : Point} {A : Set Point}

/-- **The reflection** in the vertical axis. -/
def mir (p : Point) : Point := (-p.1, p.2)

@[simp] theorem mir_fst (p : Point) : (mir p).1 = -p.1 := rfl
@[simp] theorem mir_snd (p : Point) : (mir p).2 = p.2 := rfl

@[simp] theorem mir_mir (p : Point) : mir (mir p) = p := by
  unfold mir; simp

theorem mir_injective : Function.Injective mir := fun p q h => by
  grind [mir]

theorem mir_eq_iff : mir p = q ↔ p = mir q := by
  grind [mir]

theorem mem_image_mir : x ∈ mir '' A ↔ mir x ∈ A := by
  grind [mir]

theorem image_mir_image_mir (A : Set Point) : mir '' (mir '' A) = A := by
  grind [mir]

theorem dist_mir (p q : Point) : dist (mir p) (mir q) = dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  grind [mir]

theorem continuous_mir : Continuous mir := by
  unfold mir; fun_prop

/-- The reflection as a homeomorphism. -/
def mirHomeo : Point ≃ₜ Point where
  toFun := mir
  invFun := mir
  left_inv := mir_mir
  right_inv := mir_mir
  continuous_toFun := continuous_mir
  continuous_invFun := continuous_mir

@[simp] theorem mirHomeo_apply (p : Point) : mirHomeo p = mir p := rfl

theorem image_connectedComponentIn_mir (A : Set Point) (x : Point) :
    mir '' connectedComponentIn A x = connectedComponentIn (mir '' A) (mir x) := by
  by_cases hx : x ∈ A
  · exact mirHomeo.image_connectedComponentIn hx
  · rw [connectedComponentIn_eq_empty hx, image_empty, connectedComponentIn_eq_empty]
    grind [mir]

theorem mir_lerp (a b : Point) (t : ℝ) : mir (lerp a b t) = lerp (mir a) (mir b) t := by
  grind [mir]

theorem mir_offset (u v : Point) (t δ : ℝ) :
    mir (offset u v t δ) = offset (mir u) (mir v) t (-δ) := by
  apply Prod.ext
  · simp only [mir_fst, mir_snd, Chazelle.Jordan.offset_fst]; ring
  · simp only [mir_fst, mir_snd, Chazelle.Jordan.offset_snd]; ring

theorem mir_sub (p q : Point) : mir p - mir q = mir (p - q) := by
  ext <;> simp; ring

theorem mir_segment (a b : Point) : mir '' Chazelle.segment a b = Chazelle.segment (mir a) (mir b) := by
  ext x
  rw [mem_image_mir]
  constructor
  all_goals grind [mir, segment]

/-! ## Polygons -/

/-- **The mirror image of a polygon** (same vertex order). -/
def _root_.Chazelle.Polygon.mir (P : Polygon) : Polygon := ⟨P.vertices.map Chazelle.Core.Mir.mir⟩

variable (P : Polygon)

@[simp] theorem mir_n : P.mir.n = P.n := by
  simp [Polygon.mir, Polygon.n]

theorem mir_vtx (i : ℕ) : P.mir.vtx i = mir (P.vtx i) := by
  grind [mir, Polygon.mir, Polygon.vtx]

theorem mir_edge (i : ℕ) : P.mir.edge i = mir '' P.edge i := by
  unfold Polygon.edge
  rw [mir_segment, mir_n, mir_vtx, mir_vtx]

theorem mir_boundary : P.mir.boundary = mir '' P.boundary := by
  ext x
  rw [mem_image_mir]
  constructor
  · grind [mem_image_mir, mir_edge, Polygon.boundary, mir_n]
  · rintro ⟨i, hi⟩
    refine ⟨i, by grind [mir_n], ?_⟩
    grind [mir, mir_edge]

theorem mir_commonEndpoints (i j : ℕ) :
    P.mir.commonEndpoints i j = mir '' P.commonEndpoints i j := by
  grind [Polygon.commonEndpoints, mem_image_mir, mir_vtx, mir_eq_iff, mir_n]

/-- **The mirror image of a simple polygon is simple.** -/
theorem mir_simple (hP : P.Simple) : P.mir.Simple := by
  obtain ⟨h3, hinj, hedge⟩ := hP
  refine ⟨by grind [mir_n], fun i j hi hj h => ?_, fun i j hi hj hij => ?_⟩
  · grind [Polygon.n, Polygon.mir, Polygon.vtx, mir_injective]
  · rw [mir_n] at hi hj
    rw [mir_edge, mir_edge, ← image_inter mir_injective, auto hedge i j,
      mir_commonEndpoints]

theorem isBoundedSet_mir (h : IsBoundedSet A) : IsBoundedSet (mir '' A) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun p hp => ?_⟩
  grind [mir]

/-- **The filled region of the mirror image is the mirror image of the filled region.** -/
theorem mir_filled : P.mir.filled = mir '' P.filled := by
  have key : ∀ x : Point, IsBoundedSet (connectedComponentIn P.mir.boundaryᶜ x) ↔
      IsBoundedSet (connectedComponentIn P.boundaryᶜ (mir x)) := by
    intro x
    rw [show connectedComponentIn P.mir.boundaryᶜ x =
        mir '' connectedComponentIn P.boundaryᶜ (mir x) by
        rw [image_connectedComponentIn_mir, mir_mir, mir_boundary,
          image_compl_eq ⟨mir_injective, fun y => ⟨mir y, mir_mir y⟩⟩]]
    constructor
    all_goals grind [isBoundedSet_mir, image_mir_image_mir]
  grind [mem_image_mir, Polygon.filled, mir_boundary]

/-- **The orientation flips.** -/
theorem leftInside_mir (hP : P.Simple) : P.mir.LeftInside ↔ ¬ P.LeftInside := by
  have hn := Chazelle.Jordan.simple_three_le hP
  have hev := auto Mountain.eventually_offset_orient hP (i := 0) _ (t := 1 / 2)
  have ho1 : P.LeftInside → Mountain.orient P = 1 := fun hL => by
    grind [Mountain.orient]
  have ho2 : ¬ P.LeftInside → Mountain.orient P = -1 := fun hL => by
    grind [Mountain.orient]
  unfold Polygon.LeftInside
  simp only [show ∀ δ : ℝ, Chazelle.Jordan.leftPoint P.mir 0 (1 / 2) δ ∈ P.mir.filled ↔
      offset (P.vtx 0) (P.vtx ((0 + 1) % P.n)) (1 / 2) (-δ) ∈ P.filled by
      intro δ
      unfold Chazelle.Jordan.leftPoint
      rw [mir_filled, mem_image_mir, mir_n, mir_vtx, mir_vtx, ← neg_neg δ, ← mir_offset, mir_mir,
        neg_neg]]
  constructor
  · intro h hL
    rw [ho1 hL] at hev
    obtain ⟨δ⟩ := (h.and hev).exists
    grind
  · intro hL
    rw [ho2 hL] at hev
    filter_upwards [hev] with δ hδ
    grind
