module

public import PottsDiscontinuity.Torus.LoopCrossings

/-!
# Discrete vertical homology of the smoothed loop cycles

An elementary coboundary calculation shows that a closed orbit has the same signed
intersection with every horizontal reference row. Summing those intersections gives
its lifted vertical displacement. Thus the crossing statistic has its actual winding
meaning, independently of any turning-number classification.
-/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

theorem loopSum_sub (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (f g : Dart N M → ℤ) (q : DirectedLoop ω s h) :
    loopSum ω s h (fun d => f d - g d) q = loopSum ω s h f q - loopSum ω s h g q := by
  simp_all [loopSum]

/-- Reindexing a cyclic orbit by its path step does not change its sum. -/
theorem loopSum_step (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (f : Dart N M → ℤ) (q : DirectedLoop ω s h) :
    loopSum ω s h (fun d => f (stepPerm s d)) q = loopSum ω s h f q := by
  classical
  unfold loopSum
  simp  [Finset.sum_filter]
  refine Fintype.sum_equiv (directedStep ω s h) _ _ ?_
  simp_all [directedLoopOf_step]

/-- A row-indicator potential on the initial vertex of a dart. -/
def rowPotential (j : Fin M) (d : Dart N M) : ℤ := if d.1.2 = j then 1 else 0

/-- Adjacent reference-row cocycles differ by a vertex coboundary. -/
theorem verticalCross_sub_prv (s : Smoothing N M) (j : Fin M) (d : Dart N M) :
    verticalCross j d - verticalCross (prv j) d =
      rowPotential j d - rowPotential j (stepPerm s d) := by
  rcases d with ⟨⟨i, k⟩, p⟩
  have hn : nxt k = j ↔ k = prv j := by
    grind
  have hp : prv k = prv j ↔ k = j := (finRotate M).symm.injective.eq_iff
  cases p <;>
    simp only [verticalCross, rowPotential, stepPerm_apply, strandReverse,
      edgeReverse, sub_self]
  all_goals omega

/-- A closed loop has equal intersection with two adjacent horizontal reference rows. -/
theorem loopVertical_prv (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) (q : DirectedLoop ω s h) :
    loopVertical ω s h j q = loopVertical ω s h (prv j) q := by
  have hb : loopSum ω s h (fun d => verticalCross j d - verticalCross (prv j) d) q = 0 := by
    simp_rw [verticalCross_sub_prv s j]
    rw [loopSum_sub, loopSum_step, sub_self]
  rw [loopSum_sub] at hb
  exact sub_eq_zero.mp hb

/-- The intersection number is independent of the chosen horizontal reference row. -/
theorem loopVertical_eq (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j k : Fin M) (q : DirectedLoop ω s h) :
    loopVertical ω s h j q = loopVertical ω s h k q := by
  have hM  := j.pos
  have hz : ∀ l : Fin M, loopVertical ω s h l q = loopVertical ω s h ⟨0, hM⟩ q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    intro l
    induction l using Fin.induction with
    | zero => rfl
    | succ l ih =>
      grind [loopVertical_prv, prv_succ]
  grind

/-- Vertical displacement in the integer lift of one directed torus edge. -/
def verticalIncrement : Dart N M → ℤ
  | (_, .north) => 1
  | (_, .south) => -1
  | (_, .west) => 0
  | (_, .east) => 0

theorem sum_verticalCross_rows (d : Dart N M) :
    ∑ j : Fin M, verticalCross j d = verticalIncrement d := by
  rcases d with ⟨⟨i, k⟩, p⟩
  cases p <;> simp [verticalCross, verticalIncrement]

/-- The winding is exactly the lifted vertical displacement divided by the vertical period:
this integral identity avoids division and has no zero-period fallback. -/
theorem loop_vertical_displacement (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (j : Fin M) (q : DirectedLoop ω s h) :
    loopSum ω s h verticalIncrement q = M * loopVertical ω s h j q := by
  classical
  calc
    loopSum ω s h verticalIncrement q =
        ∑ k : Fin M, loopVertical ω s h k q := by
      simp [loopVertical, loopSum, Finset.sum_comm, sum_verticalCross_rows]
    _ = ∑ _k : Fin M, loopVertical ω s h j q :=
      by grind [loopVertical_eq]
    _ = M * loopVertical ω s h j q := by simp

end PottsDiscontinuity.Torus
