module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Final.LinkSplit
public import Chazelle.Core.ShearInv
public import Chazelle.Mountain.BaseSign

/-!
# Transfer between the input polygon and the sheared geometry polygon

The final stage runs on the input polygon `P` (the machine reads `P`'s coordinates) while the
tables describe the geometry polygon `Q = shear ε P` (`Chazelle.Core.ShearRel`).  This file
collects the facts that move every test and every conclusion between the two.

* `nodeWedge_shear`, `findCopy_shear`, `step_shear`, `runState_shear`: the linked-structure
  splitting only uses orientation tests, which are shear-invariant (`Core.det_shearPt`), so it
  computes the same structure on `P` and on `shear ε P`.
* `subPoly_shear`, `rotate_shear`: sub-polygons and rotations commute with the shear.
* `isMountain_of_shear`: a polygon whose vertices are vertices of `P` is a monotone mountain
  as soon as its shear is (the `(y, x)`-order of `P`'s vertices is that of `Q`'s: `YlexAgree`).
* `weakTriangulates_shear`: weak triangulations are transported by the shear.
* `orient_det_pos_of_ylexMin`: for a simple polygon and a `(y, x)`-lexicographically smallest
  vertex `k`, `0 < orient P * det v_{k-1} v_k v_{k+1}` (generalising
  `Chazelle.Mountain.mountain_orient_det`); this is how the machine computes the orientation.
-/

namespace Chazelle.Final

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Core (shear shearPt shear_vtx shear_n det_shearPt YlexAgree ShearRel)
open Chazelle.EarClip (n_subPoly)
open Chazelle.Existence (WeakTriangulates)
open Chazelle.Mountain (IsMountain ylexLT ylexLE orient orient_eq sign_eq_or_eq_neg)

/-! ### The splitting is shear-invariant -/

variable {ε σ : ℝ} {P R : Polygon} {l : List ℕ} {k : ℕ}

/-- The node wedge test reads only orientation signs, which the shear preserves. -/
theorem nodeWedge_shear (ε : ℝ) (P : Polygon) : nodeWedge (shear ε P) = nodeWedge P := by
  funext σ S z w
  simp only [nodeWedge, wedgeTest, shear_vtx, det_shearPt]

/-- The copy search is the same on `P` and on `shear ε P`. -/
theorem findCopy_shear (ε : ℝ) (P : Polygon) : findCopy (shear ε P) = findCopy P := by
  funext σ S v w
  unfold findCopy
  rw [nodeWedge_shear]

/-- One splitting step is the same on `P` and on `shear ε P`. -/
theorem step_shear (ε : ℝ) (P : Polygon) : step (shear ε P) = step P := by
  funext σ S d
  simp only [step, findCopy_shear]

/-- **The linked-structure run is the same on `P` and on `shear ε P`.** -/
theorem runState_shear (ε : ℝ) (P : Polygon) (σ : ℝ) (S : LState) (D : List (ℕ × ℕ)) :
    runState (shear ε P) σ S D = runState P σ S D := by
  induction D generalizing S with
  | nil => rfl
  | cons d D ih => rw [runState_cons, runState_cons, ih, step_shear]

/-! ### Sub-polygons, rotations, mountains -/

theorem subPoly_shear (ε : ℝ) (P : Polygon) (l : List ℕ) :
    (shear ε P).subPoly l = shear ε (P.subPoly l) := by
  simp only [Polygon.subPoly, shear, List.map_map]
  congr 1
  apply List.map_congr_left
  grind [shearPt, Polygon.vtx]

/-- Rotation commutes with the shear. -/
theorem rotate_shear (ε : ℝ) (R : Polygon) (s : ℕ) :
    (shear ε R).rotate s = shear ε (R.rotate s) := by
  unfold Polygon.rotate
  rw [shear_n ε R]
  simp only [shear_vtx]
  simp only [shear, List.map_map]
  rfl

/-- **Mountains transfer back from the shear.**  If every vertex of `R` is a vertex of `P`
(index `< P.n`), `YlexAgree P (shear ε P)` holds and `shear ε R` is a monotone mountain, then so
is `R`. -/
theorem isMountain_of_shear (hag : YlexAgree P (shear ε P))
    (hR : ∀ i < R.n, ∃ j < P.n, R.vtx i = P.vtx j) (hM : IsMountain (shear ε R)) :
    IsMountain R := by
  obtain ⟨hs, hinc⟩ := hM
  refine ⟨?_, fun i hi => ?_⟩
  · have := Chazelle.Core.shear_simple (ε := -ε) hs
    rwa [Chazelle.Core.shear_shear] at this
  · rw [shear_n] at hinc
    have h := hinc i hi
    rw [shear_vtx, shear_vtx] at h
    obtain ⟨j, hj, e⟩ := auto hR i
    obtain ⟨j', hj', e'⟩ := hR (i + 1) hi
    rw [e, e'] at h ⊢
    rw [← shear_vtx, ← shear_vtx] at h
    exact (hag j j' hj hj').2 h

/-- The vertices of a rotated sub-polygon are vertices of `P`. -/
theorem vtx_rotate_subPoly (hl : ∀ x ∈ l, x < P.n) (s : ℕ) :
    ∀ i < ((P.subPoly l).rotate s).n, ∃ j < P.n, ((P.subPoly l).rotate s).vtx i = P.vtx j := by
  intro i hi
  rw [Chazelle.Existence.n_rotate, n_subPoly] at hi
  rw [Chazelle.Existence.vtx_rotate _ _ (by grind [Polygon.n, Polygon.subPoly]), n_subPoly,
    Chazelle.EarClip.vtx_subPoly_getD P l (auto Nat.mod_lt)]
  exact ⟨_, hl _ (getD_mem_of_lt (auto Nat.mod_lt)), rfl⟩

/-- **The mountain hypothesis of the piece triangulator transfers from `Q` to `P`.** -/
theorem mountain_transfer (hag : YlexAgree P (shear ε P))
    (hl : ∀ x ∈ l, x < P.n)
    (h : ∃ s, IsMountain (((shear ε P).subPoly l).rotate s) ∨
      IsMountain (((shear ε P).subPoly l.reverse).rotate s)) :
    ∃ s, IsMountain ((P.subPoly l).rotate s) ∨ IsMountain ((P.subPoly l.reverse).rotate s) := by
  obtain ⟨s, h | h⟩ := h
  · rw [subPoly_shear, rotate_shear] at h
    exact ⟨s, Or.inl (isMountain_of_shear hag (vtx_rotate_subPoly hl s) h)⟩
  · rw [subPoly_shear, rotate_shear] at h
    exact ⟨s, Or.inr (isMountain_of_shear hag
      (vtx_rotate_subPoly (by grind) s) h)⟩

/-! ### Weak triangulations -/

/-- **Weak triangulations are transported by the shear.** -/
theorem weakTriangulates_shear (ε : ℝ) {T : List Polygon.Triangle}
    (h : WeakTriangulates R T) : WeakTriangulates (shear ε R) T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun t ht => (Chazelle.Core.shear_validTriangle_iff ε R t).2 (h1 t ht),
    by grind [shear, Polygon.n], ?_, ?_, ?_⟩
  · rw [Chazelle.Core.shear_union_triSet, Chazelle.Core.shear_filled, h3]
  · refine h4.imp fun {s t} hd => ?_
    rw [Chazelle.Core.shear_triSet, Chazelle.Core.shear_triSet,
      Chazelle.Core.interior_image_shearPt, Chazelle.Core.interior_image_shearPt]
    grind [shearPt]
  · intro t ht i hi hv
    rw [shear_n] at hi
    rw [Chazelle.Core.shear_triSet, shear_vtx,
      (Chazelle.Core.shearPt_injective ε).mem_set_image] at hv
    rw [Chazelle.Core.shear_triVertices, shear_vtx]
    grind

/-! ### The orientation from the lowest vertex -/

section Lowest

open Chazelle.Jordan
open Chazelle.Existence (sector_subset_interior det_ne_zero_of_lexMin)
open Chazelle.Visibility (transpose_n transpose_vtx transpose_simple mem_transpose_filled_iff)
open Chazelle.Programs (lexLE)
open Chazelle.Geometry (lerp det_cyclic)
open Chazelle.Mountain (det_swap_swap_swap swap_mem_ball_swap_iff orient_eq_of_eventually)

/-- The transposed lowest vertex is lexicographically smallest. -/
theorem lexMin_transpose (hmin : ∀ i < P.n, ylexLE (P.vtx 0) (P.vtx i)) :
    ∀ i, i < P.transpose.n → lexLE (P.transpose.vtx 0) (P.transpose.vtx i) := by
  grind [lexLE, Polygon.n, ylexLE, Polygon.transpose, Polygon.vtx]

section
variable (hP : P.Simple) (hmin : ∀ i < P.n, ylexLE (P.vtx 0) (P.vtx i))
include hP hmin

/-- The open sector at a `(y, x)`-smallest vertex `v₀` is interior (generalises
`Chazelle.Mountain.sector_lowest_subset_interior`). -/
theorem sector_ylexMin_subset_interior
    (hσ : σ = 1 ∨ σ = -1)
    (hpos : 0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1)) :
    ∃ r > 0, ∀ y ∈ ball (P.vtx 0) r,
      0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) y → 0 < σ * det (P.vtx 0) (P.vtx 1) y →
        y ∈ P.filled \ P.boundary := by
  set T := P.transpose with hTdef
  have hT : T.Simple := transpose_simple hP
  have hTn : T.n = P.n := transpose_n P
  have_hσ
  obtain ⟨r, hr, hsec⟩ := sector_subset_interior hT (lexMin_transpose hmin) hσ' hposT
  refine_r

/-- **The orientation is the sign of the corner at a `(y, x)`-smallest vertex `0`**
(generalises `Chazelle.Mountain.mountain_orient_det`). -/
theorem orient_det_pos_of_ylexMin0 :
    0 < orient P * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) := by
  have hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0 := by
    have := det_ne_zero_of_lexMin (transpose_simple hP) (lexMin_transpose hmin)
    grind [Polygon.n, Polygon.transpose, Polygon.vtx]
  obtain_σ
  obtain ⟨r, hr, hsec⟩ := auto sector_ylexMin_subset_interior
  set_u_2
  set_v
  have hor : orient P = σ := by
    apply orient_eq_of_eventually hP (i := P.n - 1) (by grind) (t := 1 - s)
      (by grind) hσ
    rw_n
    exact mul_pos hδ0 (sqLen_pos huv)
  grind

end

section
variable (hP : P.Simple) (hk : k < P.n) (hmin : ∀ i < P.n, ylexLE (P.vtx k) (P.vtx i))
include hP hk hmin

/-- **The orientation from any `(y, x)`-smallest vertex `k`**:
`0 < orient P * det v_{k-1} v_k v_{k+1}` (indices modulo `n`). -/
theorem orient_det_pos_of_ylexMin :
    0 < orient P * det (P.vtx ((k + P.n - 1) % P.n)) (P.vtx k) (P.vtx ((k + 1) % P.n)) := by
  have hn := simple_three_le hP
  set R := P.rotate k with hR
  have hRs : R.Simple := Chazelle.Existence.simple_rotate P k hP
  have hRn : R.n = P.n := Chazelle.Existence.n_rotate P k
  have hv0 : R.vtx 0 = P.vtx k := by
    rwd [hR, Chazelle.Existence.vtx_rotate, Nat.add_zero, Nat.mod_eq_of_lt hk]
  have hv1 : R.vtx 1 = P.vtx ((k + 1) % P.n) := by
    grind [Polygon.rotate, Polygon.vtx]
  have hvl : R.vtx (R.n - 1) = P.vtx ((k + P.n - 1) % P.n) := by
    rwd [hRn, hR, Chazelle.Existence.vtx_rotate]
    grind
  have h := orient_det_pos_of_ylexMin0 hRs (by
      intro i hi
      rw [hRn] at hi
      rw [hv0, hR, Chazelle.Existence.vtx_rotate P k hi]
      exact hmin _ (auto Nat.mod_lt))
  have hor : orient P = orient R := by
    refine Chazelle.Mountain.orient_eq_of_filled_subset hRs hP (by omega) hk
      hv0 ?_ (by rw [hR, Chazelle.Existence.filled_rotate])
    rw [hRn, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < P.n), hv1]
  grind

/-- **The orientation as a computable sign.**  If `k` is a `(y, x)`-smallest vertex and `σ`
is `1` when the corner determinant at `k` is positive and `-1` otherwise, then
`σ = orient P`. -/
theorem orient_eq_of_ylexMin
    (hσ : σ = if 0 < det (P.vtx ((k + P.n - 1) % P.n)) (P.vtx k) (P.vtx ((k + 1) % P.n))
      then 1 else -1) : orient P = σ := by
  have h := auto orient_det_pos_of_ylexMin
  split_ifs at hσ with hd
  · rcases orient_eq P with ho | ho
    · grind
    · nlinarith
  · rcases orient_eq P with ho | ho
    · rw [ho] at h; grind
    grind
