module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseLocal

/-!
# WP-M (X, part 4): side `A` of the tour of a chain

The tour of the corrected walk `C.sideWalk β` passes every chain edge twice, once with
increasing vertex index (**side `A`**) and once with decreasing index.  `tourA β k` is the tour
index at which chain edge `k` (from vertex `k` to `k + 1`) is walked on side `A`, so walk edge
`tourA β k + 6` goes from `C.vertex k` to `C.vertex (k + 1)`.

Consecutive side-`A` edges are consecutive walk edges except at the tour start
(`k + 1 = sideS β mod 2m`, the top vertex when the slit leaves on side `A`)
(`tourA_succ`).  At side-`A` positions the points and the left sectors are those of the chain
(`sidePt_tourA`, `sideLeft_tourA_vtx`, `sideLeft_tourA_edge`).
-/

namespace Chazelle.Core.TourA

@[expose] public section

open Set
open Chazelle.Chain (sideLeft sideLeftOf sideE)
open Chazelle.Geometry (lerp)

variable {k : ℕ}

variable (C : Chain) (β : Bool)

/-- The start of the tour, reduced. -/
noncomputable def sA : ℕ := C.sideS β % (2 * C.m)

/-- **The side-`A` tour index** of chain edge `k`. -/
noncomputable def tourA (k : ℕ) : ℕ := (k + 2 * C.m - sA C β) % (2 * C.m)

variable {C β}

theorem sA_lt : sA C β < 2 * C.m := Nat.mod_lt _ C.two_m_pos

theorem tourA_lt (k : ℕ) : tourA C β k < 2 * C.m := Nat.mod_lt _ C.two_m_pos

theorem mod_tourA (hk : k < 2 * C.m) : (C.sideS β + tourA C β k) % (2 * C.m) = k := by
  have hs := sA_lt (C := C) (β := β)
  unfold tourA
  rw [Nat.add_mod, show C.sideS β % (2 * C.m) = sA C β from rfl, Nat.mod_mod, show sA C β + (k + 2 * C.m - sA C β) % (2 * C.m) ≡ k [MOD 2 * C.m] by
      have h1 : sA C β + (k + 2 * C.m - sA C β) % (2 * C.m) ≡
          sA C β + (k + 2 * C.m - sA C β) [MOD 2 * C.m] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      rw [show sA C β + (k + 2 * C.m - sA C β) = k + 2 * C.m by omega] at h1
      exact h1.trans (by simp [Nat.ModEq]), Nat.mod_eq_of_lt hk]

section
variable (hk : k < C.m)
include hk

theorem sideIdx_tourA : C.sideIdx β (tourA C β k) = k := by
  grind [Chain.sideIdx, mod_tourA]

theorem sideIdx_tourA_succ : C.sideIdx β (tourA C β k + 1) = k + 1 := by
  rwd [C.sideIdx_succ, mod_tourA]
  grind

theorem vtx_tourA :
    (C.sideWalk β).vtx (tourA C β k + 6) = C.vertex k := by
  rw [C.sideWalk_vtx_tour β (tourA_lt k).le]
  unfold Chain.sideTour; rw [sideIdx_tourA hk]

theorem vtx_tourA_succ :
    (C.sideWalk β).vtx ((tourA C β k + 6 + 1) % (C.sideWalk β).n) = C.vertex (k + 1) := by
  rw [C.sideWalk_next_tour β (tourA_lt k), C.sideWalk_vtx_tour β (tourA_lt k)]
  unfold Chain.sideTour; rw [sideIdx_tourA_succ hk]

/-- **The points of side `A`.** -/
theorem sidePt_tourA (s : ℝ) :
    (C.sideWalk β).sidePt (tourA C β k + 6) s = lerp (C.vertex k) (C.vertex (k + 1)) s := by
  unfold Polygon.sidePt; rw [vtx_tourA hk, vtx_tourA_succ hk]

end

/-- **Contiguity of side `A`**: consecutive side-`A` edges are consecutive walk edges, except at
the tour start. -/
theorem tourA_succ (hk : k + 1 < 2 * C.m) (hne : k + 1 ≠ sA C β) :
    tourA C β (k + 1) = tourA C β k + 1 := by
  have hs := sA_lt (C := C) (β := β)
  unfold tourA
  rcases Nat.lt_or_ge k (sA C β) with h | h
  · -- `k < sA`, so `k + 1 < sA`
    rw [auto Nat.mod_eq_of_lt, auto Nat.mod_eq_of_lt]; omega
  · rw [show k + 1 + 2 * C.m - sA C β = (k + 1 - sA C β) + 2 * C.m by omega,
      show k + 2 * C.m - sA C β = (k - sA C β) + 2 * C.m by omega,
      Nat.add_mod_right, Nat.add_mod_right, auto Nat.mod_eq_of_lt,
      auto Nat.mod_eq_of_lt]
    omega

/-- The side-`A` tour index is positive away from the tour start. -/
theorem tourA_pos (hk : k < 2 * C.m) (hne : k ≠ sA C β) : 0 < tourA C β k := by
  grind [mod_tourA, sA]

/-- **The left sector at a side-`A` vertex** away from the tour start: the corner of the chain. -/
theorem sideLeft_tourA_vtx (h0 : 0 < k) (hk : k < C.m) (hne : k ≠ sA C β) (x : Point) :
    sideLeft (C.sideWalk β) (tourA C β k + 6) 0 x ↔
      sideLeftOf (C.vertex (k - 1)) (C.vertex k) (C.vertex (k + 1)) x := by
  have hsucc : tourA C β k = tourA C β (k - 1) + 1 := by
    have := auto tourA_succ (C := C) (k := k - 1) _ (by rwa [Nat.sub_add_cancel h0])
    rw [Nat.sub_add_cancel h0] at this; exact this
  rw [C.sideLeft_tour_inner β (tourA_pos ((by omega)) hne) (tourA_lt k)]
  grind [sideIdx_tourA, Chain.sideTour, sideIdx_tourA_succ]

/-- **The left sector inside a side-`A` edge**: the left half-plane of the chain edge. -/
theorem sideLeft_tourA_edge (hP : C.P.Simple) (hk : k < C.m) {s : ℝ}
    (hs : s ∈ Ioo 0 1) (x : Point) :
    sideLeft (C.sideWalk β) (tourA C β k + 6) s x ↔
      0 < Chazelle.det (C.vertex k) (C.vertex (k + 1)) x := by
  rw [Chazelle.Chain.sideLeft_edge (by rw [vtx_tourA hk, vtx_tourA_succ hk]; exact C.sideVertex_succ_ne hP k) hs, vtx_tourA hk, vtx_tourA_succ hk]

/-- The side-`A` walk edges are counted. -/
theorem counted_tourA (k : ℕ) : C.model.counted (tourA C β k + 6) := by
  grind [tourA_lt, Chain.model]
