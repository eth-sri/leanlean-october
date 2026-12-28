module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Ears.Basic
public import Chazelle.Existence.Diagonal

/-!
# The arithmetic ear test

For a simple polygon `P` with `n ≥ 4` and a vertex `i < n`, with `a = vtx (prev i)`,
`v = vtx i`, `b = vtx (next i)`, vertex `i` is the apex of an ear exactly when

* the triangle `a v b` is nondegenerate (`det a v b ≠ 0`),
* no vertex of `P` other than `a, v, b` lies in the closed triangle `convexHull {a, v, b}`, and
* the midpoint of the chord `a b` has odd parity (it is inside the polygon).

`isEar_iff` proves both directions.

* (⇒) `not_mem_earHull_of_isEar`: the ear arc is a simple triangle whose filled region is the
  closed triangle (`filled_eq_triangle`); a vertex of `P` in it is a vertex of the ear arc
  (`exists_arc_vertex_of_mem_filled`, using that the filled regions of the two arcs meet only on
  the chord).  `parity_mid_of_isEar`: the midpoint is on the open chord, off the boundary and in
  the filled region.
* (⇐) `isDiagonal_of_test`: the no-crossing lemma `chord_base_not_mem_boundary`, stated at vertex
  `0` of `P.rotate i`, shows the open chord avoids the boundary; `chord_subset_filled_of_test`:
  the open chord is connected, off the boundary, and its midpoint is filled
  (`segment_subset_filled_of_open`).
-/

namespace Chazelle.Ears

@[expose] public section

open Chazelle.Jordan Chazelle.Existence
open Chazelle.Geometry (lerp lerp_zero lerp_one lerp_mem_segment)

variable (P : Polygon) (i : ℕ)

/-- The closed ear triangle at vertex `i`. -/
def earHull (P : Polygon) (i : ℕ) : Set Point :=
  convexHull ℝ ({P.vtx (prevIdx P i), P.vtx i, P.vtx ((i + 1) % P.n)})

/-- The two endpoints of the ear chord are distinct. -/
theorem vtx_prev_ne_vtx_succ (hP : P.Simple) (hi : i < P.n) :
    P.vtx (prevIdx P i) ≠ P.vtx ((i + 1) % P.n) :=
  simple_vtx_ne hP (prevIdx_lt P hi) (auto Nat.mod_lt)
    (prevIdx_ne_succIdx P hP.1 hi)

/-- The open ear chord avoids the boundary (the chord condition of `IsEar`, unfolded). -/
theorem open_chord_not_mem_boundary_of_isEar (hi : i < P.n) (he : IsEar P i) :
    ∀ p ∈ Chazelle.segment (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)),
      p ≠ P.vtx (prevIdx P i) → p ≠ P.vtx ((i + 1) % P.n) → p ∉ P.boundary := by
  have h := he.1.2.2
  rw [prevIdx_mod P hi, prevIdx_add_two_mod P hi] at h
  omega

/-! ### The forward direction -/

section
variable (hP : P.Simple) (hi : i < P.n) (he : IsEar P i)
include hP hi he

/-- The filled region of the ear arc is the closed ear triangle. -/
theorem filled_earArc :
    (P.arc (prevIdx P i) 2).filled = earHull P i := by
  rw [filled_eq_triangle _ (simple_earArc P i hP he) (n_arc P _ _)]
  obtain ⟨h0⟩ := vtx_earArc P i hi
  grind [earHull]

/-- **No other vertex in an ear.**  If `i` is the apex of an ear, no vertex of `P` other than
`prev i`, `i`, `next i` lies in the closed ear triangle. -/
theorem not_mem_earHull_of_isEar
    {j : ℕ} (hj : j < P.n) (h1 : j ≠ prevIdx P i) (h2 : j ≠ i) (h3 : j ≠ (i + 1) % P.n) :
    P.vtx j ∉ earHull P i := by
  intro hmem
  rw [← auto filled_earArc P i] at hmem
  obtain ⟨k, hk, hkj⟩ := exists_arc_vertex_of_mem_filled P (prevIdx P i) 2 he.1
    (filled_arcs_meet_on_chord P _ 2 hP he.1 (chord_ear_subset_filled P i hi he)) hj hmem
  obtain ⟨e0, e1, e2⟩ := vtx_earArc P i hi
  interval_cases k
  · rw [e0] at hkj
    exact h1 (simple_vtx_inj hP hj (prevIdx_lt P hi) hkj.symm)
  · rw [e1] at hkj
    exact h2 (simple_vtx_inj hP hj hi hkj.symm)
  · rw [e2] at hkj
    exact h3 (simple_vtx_inj hP hj (auto Nat.mod_lt) hkj.symm)

/-- **The midpoint of an ear chord is inside.** -/
theorem parity_mid_of_isEar :
    parity P (lerp (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)) (1 / 2)) = true := by
  have hab := vtx_prev_ne_vtx_succ P i hP hi
  rw [← mem_filled_iff hP (open_chord_not_mem_boundary_of_isEar P i hi he _
        (auto lerp_mem_segment) (by grind)
        (by grind))]
  exact he.2 (auto lerp_mem_segment)

end

/-! ### The backward direction -/

/-- The three fan vertices of `P.rotate i` are `prev i`, `i`, `next i`. -/
theorem vtx_rotate_fan (hn : 2 ≤ P.n) (hi : i < P.n) :
    (P.rotate i).vtx ((P.rotate i).n - 1) = P.vtx (prevIdx P i) ∧
    (P.rotate i).vtx 0 = P.vtx i ∧
    (P.rotate i).vtx 1 = P.vtx ((i + 1) % P.n) := by
  refine_script
  · grind [Polygon.n, Polygon.rotate, prevIdx, Polygon.vtx]
  · rwd [vtx_rotate, Nat.add_zero, Nat.mod_eq_of_lt hi]
  grind [Polygon.rotate, Polygon.vtx]

section
variable (hP : P.Simple) (h4 : 4 ≤ P.n) (hi : i < P.n)
  (hdet : det (P.vtx (prevIdx P i)) (P.vtx i) (P.vtx ((i + 1) % P.n)) ≠ 0)
  (hnone : ∀ j, j < P.n → j ≠ prevIdx P i → j ≠ i → j ≠ (i + 1) % P.n → P.vtx j ∉ earHull P i)
include hP h4 hi hdet hnone

/-- **No crossing, at an arbitrary vertex.**  If the ear triangle at `i` is nondegenerate and
contains no vertex other than its corners, the open chord from `prev i` to `next i` avoids the
boundary. -/
theorem open_chord_not_mem_boundary_of_test :
    ∀ p ∈ Chazelle.segment (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)),
      p ≠ P.vtx (prevIdx P i) → p ≠ P.vtx ((i + 1) % P.n) → p ∉ P.boundary := by
  set Q := P.rotate i with hQdef
  have hQ : Q.Simple := simple_rotate P i hP
  have hQn : Q.n = P.n := n_rotate P i
  obtain ⟨ea, ev, eb⟩ := auto vtx_rotate_fan P i
  have hchord := chord_base_not_mem_boundary hQ (by omega) (by grind) (by
      intro_j_3
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨hj0, hj1, hjn⟩ := hcon
      refine hnone ((i + j) % P.n) (auto Nat.mod_lt) ?_ ?_ ?_ hmem
      · intro h
        unfold prevIdx at h
        rw [show i + P.n - 1 = i + (P.n - 1) by omega] at h
        exact hjn (auto rot_index_inj)
      · intro h
        exact hj0 (auto rot_index_inj hj _ (by rw [h, Nat.add_zero, Nat.mod_eq_of_lt hi]))
      · intro h
        exact hj1 (auto rot_index_inj))
  rw [ea, eb, boundary_rotate] at hchord
  intro p hp hp1 hp2
  rw [segment_comm] at hp
  grind

/-- **The ear chord is a diagonal** under the arithmetic test. -/
theorem isDiagonal_of_test :
    IsDiagonal P (prevIdx P i) 2 := by
  refine ⟨le_rfl, h4, ?_⟩
  rw [chord_ear_eq P i hi, prevIdx_mod P hi, prevIdx_add_two_mod P hi]
  grind [open_chord_not_mem_boundary_of_test]

end

/-- **The ear chord is inside** under the arithmetic test: its open part avoids the boundary
and its midpoint has odd parity. -/
theorem chord_subset_filled_of_test (hP : P.Simple) (hi : i < P.n)
    (hoff : ∀ p ∈ Chazelle.segment (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)),
      p ≠ P.vtx (prevIdx P i) → p ≠ P.vtx ((i + 1) % P.n) → p ∉ P.boundary)
    (hpar : parity P (lerp (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)) (1 / 2)) = true) :
    Chazelle.segment (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)) ⊆ P.filled := by
  have hab := vtx_prev_ne_vtx_succ P i hP hi
  have hoff' : ∀ t ∈ Set.Ioo 0 1,
      lerp (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)) t ∉ P.boundary :=
    fun t ht => hoff _ (lerp_mem_segment _ _ ht.1.le ht.2.le) (lerp_ne_left hab ht.1)
      (lerp_ne_right hab ht.2)
  exact segment_subset_filled_of_open hP
    (Jordan.boundary_subset_filled P (vtx_mem_boundary P (prevIdx_lt P hi)))
    (Jordan.boundary_subset_filled P (vtx_mem_boundary P (auto Nat.mod_lt)))
    hoff' ⟨by norm_num, by norm_num⟩ ((mem_filled_iff hP (hoff' _ ⟨by norm_num, by norm_num⟩)).2 hpar)

/-! ### The ear test -/

/-- **The arithmetic ear test.**  For a simple polygon with `n ≥ 4` and `i < n`, with
`a = vtx (prev i)`, `v = vtx i`, `b = vtx (next i)`: vertex `i` is the apex of an ear if and
only if `det a v b ≠ 0`, no vertex of `P` other than `prev i`, `i`, `next i` lies in the closed
triangle `convexHull {a, v, b}`, and the midpoint of `a b` has odd parity. -/
theorem isEar_iff (hP : P.Simple) (h4 : 4 ≤ P.n) (hi : i < P.n) :
    IsEar P i ↔
      det (P.vtx (prevIdx P i)) (P.vtx i) (P.vtx ((i + 1) % P.n)) ≠ 0 ∧
      (∀ j, j < P.n → j ≠ prevIdx P i → j ≠ i → j ≠ (i + 1) % P.n →
        P.vtx j ∉ convexHull ℝ
          ({P.vtx (prevIdx P i), P.vtx i, P.vtx ((i + 1) % P.n)})) ∧
      parity P (lerp (P.vtx (prevIdx P i)) (P.vtx ((i + 1) % P.n)) (1 / 2)) = true := by
  constructor
  · intro he
    exact ⟨det_ear_ne_zero P i hP hi he,
      fun j hj h1 h2 h3 => not_mem_earHull_of_isEar P i hP hi he hj h1 h2 h3,
      auto parity_mid_of_isEar P i⟩
  · rintro ⟨hdet, hnone, hpar⟩
    exact ⟨auto isDiagonal_of_test P i, chord_subset_filled_of_test P i hP hi
      (open_chord_not_mem_boundary_of_test P i hP h4 hi hdet hnone) hpar⟩
