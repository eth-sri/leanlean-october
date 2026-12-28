module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Mountain.Stack
public import Chazelle.Visibility.Ray

/-!
# The orientation of a mountain from its lowest corner

For a monotone mountain the orientation sign `orient P` (the side of the edges on which the
interior lies) is the sign of the determinant of the corner at the lowest vertex `v₀`:

  `0 < orient P * det v_{n-1} v₀ v₁`   (`mountain_orient_det`).

This is the value a machine can compute in constant time before running the stack walk;
`mountain_triangulates_of_sign` restates the correctness theorem for the sign
`σ = ±1` with `0 < σ * det v_{n-1} v₀ v₁`.

The proof transposes the coordinates (`Chazelle.Visibility.transpose`): the `(y, x)`-smallest
vertex of `P` is the `(x, y)`-smallest vertex of the transpose, whose open convex sector is
interior (`Chazelle.Existence.sector_subset_interior`); transposing back, the sector at `v₀` on
the side of `det v_{n-1} v₀ v₁` is interior, and `orient_eq_of_eventually` identifies the
orientation.
-/

namespace Chazelle.Mountain

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan Chazelle.Existence
open Chazelle.Visibility (transpose_n transpose_vtx transpose_simple mem_transpose_filled_iff)
open Chazelle.Programs (lexLE)
open Chazelle.Geometry (lerp det_cyclic point_ext)

variable {r σ : ℝ}

/-- Swapping the coordinates negates the determinant. -/
theorem det_swap_swap_swap (a b c : Point) : det a.swap b.swap c.swap = -det a b c := by
  grind

/-- Balls of the sup metric are symmetric under swapping the coordinates. -/
theorem swap_mem_ball_swap_iff {y v : Point} : y.swap ∈ ball v.swap r ↔ y ∈ ball v r := by
  rw [mem_ball_iff_abs, mem_ball_iff_abs]
  grind

variable (P : Polygon)

section
variable (hM : IsMountain P)
include hM

/-- The lowest vertex of a mountain is `ylexLE`-smallest. -/
theorem ylexLE_zero {i : ℕ} (hi : i < P.n) : ylexLE (P.vtx 0) (P.vtx i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact ylexLE_refl _
  · exact ylexLE_of_ylexLT (auto ylexLT_of_lt P)

/-- **The open sector at the lowest vertex of a mountain is interior**, on the side of
`det v_{n-1} v₀ v₁`: for `σ = ±1` with `0 < σ * det v_{n-1} v₀ v₁` there is `r > 0` such that
every point of the ball of radius `r` around `v₀` with `0 < σ * det v_{n-1} v₀ x` and
`0 < σ * det v₀ v₁ x` lies in `P.filled \ P.boundary`. -/
theorem sector_lowest_subset_interior (hσ : σ = 1 ∨ σ = -1)
    (hpos : 0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1)) :
    ∃ r > 0, ∀ y ∈ ball (P.vtx 0) r,
      0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) y → 0 < σ * det (P.vtx 0) (P.vtx 1) y →
        y ∈ P.filled \ P.boundary := by
  have hP := hM.1
  set T := P.transpose with hTdef
  have hT : T.Simple := transpose_simple hP
  have hTn : T.n = P.n := transpose_n P
  have hmin : ∀ i, i < T.n → lexLE (T.vtx 0) (T.vtx i) := by
    intro i hi
    rw [hTdef, transpose_vtx, transpose_vtx]
    grind [lexLE, ylexLE, ylexLE_zero]
  have_hσ
  obtain ⟨r, hr, hsec⟩ := auto sector_subset_interior
  refine_r

/-- **The orientation of a mountain is the sign of its lowest corner**:
`0 < orient P * det v_{n-1} v₀ v₁`. -/
theorem mountain_orient_det :
    0 < orient P * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) := by
  have hdet : det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) ≠ 0 := by
    have := det_ne_zero_of_lexMin (transpose_simple hM.1) (by
      intro i hi
      rw [transpose_n] at hi
      rw [transpose_vtx, transpose_vtx]
      grind [lexLE, ylexLE, ylexLE_zero])
    grind [Polygon.n, Polygon.transpose, Polygon.vtx]
  obtain_σ
  obtain ⟨r, hr, hsec⟩ := auto sector_lowest_subset_interior P
  set_u_2
  set_v
  have hor : orient P = σ := by
    apply orient_eq_of_eventually hM.1 (i := P.n - 1) (by grind) (t := 1 - s)
      (by grind) hσ
    rw_n
    exact mul_pos hδ0 (sqLen_pos huv)
  grind

/-- **Correctness with the computable sign.**  For a mountain `P` and any `σ = ±1` with
`0 < σ * det v_{n-1} v₀ v₁`, the stack walk with sign `σ` triangulates `P` and performs at most
`2 * n` corner tests. -/
theorem mountain_triangulates_of_sign (hσ : σ = 1 ∨ σ = -1)
    (hpos : 0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1)) :
    P.Triangulates (mountainTriangulation P σ) ∧ mountainTests P σ ≤ 2 * P.n := by
  have hor : σ = orient P := by
    have h := mountain_orient_det P hM
    rcases sign_eq_or_eq_neg hσ (orient_eq P) with h' | h'
    · omega
    · rw [h', neg_mul] at hpos; linarith
  exact ⟨mountain_triangulates P hM hor, mountainTests_le P hM hor⟩
