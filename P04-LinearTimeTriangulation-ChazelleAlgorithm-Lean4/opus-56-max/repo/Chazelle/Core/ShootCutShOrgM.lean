module

public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShWt

/-!
# WP-G, part 54: the geometry of the origin of the ray

The ray-shooter reads the origin `z` of the ray as a point record (abscissa, height, symbolic
point) and derives from it how to query the Lemma 3.6 structures of the kind-1 pieces.

* `walk_x_bounds`: every walk vertex of a chain model lies in the box horizontally;
* `innerPt_bounds`: an inner point lies strictly inside the height range of the box and inside
  its abscissa range;
* `walk_above`: a position of the walk strictly inside the box that is neither a vertex nor an
  inner point of a tour edge (a position inside the slit) lies above the top of the chain.
-/

namespace Chazelle.Core

@[expose] public section

open Chazelle.Geometry (lerp lerp_fst lerp_snd)

namespace ShootCut

variable {q N e hc : ℕ}

variable (C : Chain)

/-- **All walk abscissae lie in `[-R, R]`.** -/
theorem walk_x_bounds (hq : q < 2 * C.m + 7) :
    -C.radius ≤ (C.model.W.vtx q).1 ∧ (C.model.W.vtx q).1 ≤ C.radius := by
  have ht := abs_lt.1 (abs_top_lt C)
  rcases (show q ≤ 5 ∨ 6 ≤ q by omega) with h | h
  · show -C.radius ≤ ((C.sideWalk C.sideBeta).vtx q).1 ∧
      ((C.sideWalk C.sideBeta).vtx q).1 ≤ C.radius
    interval_cases q
    · rw [C.sideWalk_vtx_zero]; grind [Chain.slitTop]
    · rw [C.sideWalk_vtx_one]; grind
    · rw [C.sideWalk_vtx_two]; grind
    · rw [C.sideWalk_vtx_three]; grind
    · rw [C.sideWalk_vtx_four]; grind
    · rw [C.sideWalk_vtx_five]; grind [Chain.slitTop]
  · obtain_i_2
    show -C.radius ≤ ((C.sideWalk C.sideBeta).vtx (i + 6)).1 ∧
      ((C.sideWalk C.sideBeta).vtx (i + 6)).1 ≤ C.radius
    rwd [C.sideWalk_vtx_tour]
    have := abs_lt.1 (C.set_subset_box (C.vertex_mem_set (C.sideIdx_le C.sideBeta i))).1
    grind [Chain.sideTour]

/-- **An inner point of a chain model** lies strictly inside the height range of the box and
inside its abscissa range. -/
theorem innerPt_bounds {z : Point} (h : C.model.InnerPt z) :
    |z.2| < C.radius ∧ |z.1| ≤ C.radius := by
  obtain ⟨⟨p, q, hp, hq, h1⟩, ⟨p', q', hp', hq', h3⟩⟩ := h
  rw [chainModel_n C] at hp hq hp' hq'
  have a := walk_y_bounds C hp
  have b := walk_y_bounds C hq
  grind [walk_x_bounds]

/-- **A position inside the slit**: a position of the walk strictly inside the box that is
neither on a tour edge (edges `6 … 2m + 5`) nor a vertex lies above the top of the chain. -/
theorem walk_above {Q : Polygon} (hp : C.model.ProperPos Q N ⟨e, hc⟩)
    (hen : e < 2 * C.m + 7)
    (hx : |(C.model.pos Q ⟨e, hc⟩).1| < C.radius)
    (hy : |(C.model.pos Q ⟨e, hc⟩).2| < C.radius)
    (hno : ¬ (6 ≤ e ∧ (e < 2 * C.m + 6 ∨ C.model.param Q ⟨e, hc⟩ = 0))) :
    C.top.2 < (C.model.pos Q ⟨e, hc⟩).2 := by
  have hR := C.radius_pos
  have htop := C.top_snd_lt_radius
  have t0 := hp.1
  have t1 := hp.2.1
  rw [show C.model.pos Q ⟨e, hc⟩ = lerp (C.model.W.vtx e)
      (C.model.W.vtx ((e + 1) % (2 * C.m + 7))) (C.model.param Q ⟨e, hc⟩) by
      rw [← chainModel_n C]; rfl] at hx hy ⊢
  obtain ⟨t, htd⟩ : ∃ t, C.model.param Q ⟨e, hc⟩ = t := by grind
  rw [htd] at hx hy t0 t1 hno ⊢
  simp only [lerp_fst, lerp_snd] at hx hy ⊢
  rw [abs_lt] at hx hy
  have V : ∀ q, C.model.W.vtx q = (C.sideWalk C.sideBeta).vtx q := fun _ => rfl
  have V6 := SweepPrim.walk_vtx_six C
  rcases (show e ≤ 5 ∨ 6 ≤ e by omega) with h5 | h6
  · rwd [Nat.mod_eq_of_lt] at hx hy ⊢
    interval_cases e
    · simp only [V, C.sideWalk_vtx_zero, C.sideWalk_vtx_one, Chazelle.Chain.slitTop] at hy
      grind
    · simp only [V, C.sideWalk_vtx_one, C.sideWalk_vtx_two] at hx
      grind
    · simp only [V, C.sideWalk_vtx_two, C.sideWalk_vtx_three] at hy
      grind
    · simp only [V, C.sideWalk_vtx_three, C.sideWalk_vtx_four] at hx
      grind
    · simp only [V, C.sideWalk_vtx_four, C.sideWalk_vtx_five, Chazelle.Chain.slitTop] at hy
      grind
    · rw [show 5 + 1 = 6 from rfl, V6, V, C.sideWalk_vtx_five]
      unfold Chazelle.Chain.slitTop
      nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < C.radius - C.top.2 by linarith)]
  · have he : e = 2 * C.m + 6 := by
      omega
    subst he
    rw [show 2 * C.m + 6 + 1 = 2 * C.m + 7 by omega, Nat.mod_self, SweepPrim.walk_vtx_last, V,
      C.sideWalk_vtx_zero]
    unfold Chazelle.Chain.slitTop
    nlinarith [mul_pos (show 0 < t by grind) (show 0 < C.radius - C.top.2 by linarith)]
