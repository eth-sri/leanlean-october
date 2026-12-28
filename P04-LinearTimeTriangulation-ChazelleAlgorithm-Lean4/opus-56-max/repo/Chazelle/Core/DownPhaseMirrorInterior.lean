module

public import Chazelle.Core.DownPhaseMirrorModel
public import Chazelle.Core.FactsInterior

/-!
# Mirror symmetry (F-D7), part 5: the interior model of the mirrored polygon

For a simple polygon `Q`, the interior model of `Q.mir` is the mirror image of the interior model
of `Q`, the walk traversed backwards with shift `n - 1` (`modelMir_interior`): the orientation
flips (`leftInside_mir`), so exactly one of the two interior walks is reversed.  The horizontal
chords and the vertex chords (`Visibility.chords`) of `Q.mir` are the mirrored ones, the
direction `σ` of a vertex chord becoming `-σ`.
-/

namespace Chazelle.Core.Mir

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (IsHChordIn)
open Chazelle.Visibility (hseg rayPt)

variable {Q : Polygon}

/-- The interior of the mirrored polygon. -/
theorem mir_interior (Q : Polygon) :
    Q.mir.filled \ Q.mir.boundary = mir '' (Q.filled \ Q.boundary) := by
  rw [mir_filled, mir_boundary, image_sdiff mir_injective]

theorem hitSet_mir (Q : Polygon) (p : Point) (σ : ℝ) :
    Visibility.hitSet Q.mir (mir p) (-σ) = Visibility.hitSet Q p σ := by
  ext t
  simp only [Visibility.hitSet, mem_ofPred_eq, ← mir_rayPt, mir_boundary, mem_image_mir, mir_mir]

theorem chordSet_mir (Q : Polygon) (i : ℕ) (σ : ℝ) :
    Visibility.chordSet Q.mir i (-σ) = mir '' Visibility.chordSet Q i σ := by
  unfold Visibility.chordSet Visibility.chordEnd Visibility.chordParam Visibility.hitParam
  rw [mir_vtx, hitSet_mir, mir_segment, mir_rayPt]

theorem dirInterior_mir (Q : Polygon) (i : ℕ) (σ : ℝ) :
    Visibility.DirInterior Q.mir i (-σ) ↔ Visibility.DirInterior Q i σ := by
  unfold Visibility.DirInterior
  simp only [mir_vtx, ← mir_rayPt, mir_interior, mem_image_mir, mir_mir]

/-- **The vertex chords of the mirrored polygon.** -/
theorem chords_mir (Q : Polygon) : Visibility.chords Q.mir = mirF (Visibility.chords Q) := by
  ext c
  rw [mem_mirF]
  constructor
  · rintro ⟨i, σ, hi, hσ, hD, rfl⟩
    rw [mir_n] at hi
    refine ⟨i, -σ, hi, by grind, ?_, ?_⟩
    · rw [← dirInterior_mir, neg_neg]; omega
    · rw [← neg_neg σ, chordSet_mir, image_mir_image_mir, neg_neg]
  · rintro ⟨i, σ, hi, hσ, hD, hc⟩
    refine ⟨i, -σ, by grind [Polygon.n, Polygon.mir], by grind,
      (dirInterior_mir Q i σ).2 hD, ?_⟩
    grind [chordSet_mir, mir]

/-- **The horizontal chords of the mirrored interior.** -/
theorem adm_mir (D : Set Point) :
    {c | ∃ y a b, IsHChordIn (mir '' D) y a b ∧ c = hseg y a b} =
      mirF {c | ∃ y a b, IsHChordIn D y a b ∧ c = hseg y a b} := by
  ext c
  rw [mem_mirF]
  constructor
  · rintro ⟨y, a, b, hch, rfl⟩
    refine ⟨y, -b, -a, ?_, hseg_mir y a b⟩
    rw [← isHChordIn_mir, neg_neg, neg_neg]; omega
  · rintro ⟨y, a, b, hch, hc⟩
    refine ⟨y, -b, -a, isHChordIn_mir.2 hch, ?_⟩
    rw [← hseg_mir, ← hc, image_mir_image_mir]

theorem interiorWalk_n (Q : Polygon) : Q.interiorWalk.n = Q.n := by
  grind [Polygon.n, Polygon.interiorWalk]

/-- **The interior walk of the mirrored polygon.** -/
theorem walkMir_interior (hQ : Q.Simple) :
    WalkMir Q.interiorWalk Q.mir.interiorWalk (Q.n - 1) := by
  have h3 := Chazelle.Jordan.simple_three_le hQ
  have hL := leftInside_mir Q hQ
  have hWn := interiorWalk_n Q
  refine ⟨by rw [interiorWalk_n, interiorWalk_n, mir_n], by omega, fun j hj => ?_⟩
  rw [hWn] at hj ⊢
  have hidx : (Q.n - 1 + Q.n - j) % Q.n = Q.n - 1 - j := by
    rwd [show Q.n - 1 + Q.n - j = (Q.n - 1 - j) + Q.n * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt]
  grind [Polygon.n, Polygon.mir, Polygon.vtx, Polygon.interiorWalk]

/-- **The interior model of the mirrored polygon is the mirrored interior model.** -/
theorem modelMir_interior (hQ : Q.Simple) :
    ModelMir Q.interiorModel Q.mir.interiorModel (Q.n - 1) where
  D := mir_interior Q
  walk := walkMir_interior hQ
  counted _ _ := Iff.rfl
  Adm := by
    show {c | ∃ y a b : ℝ, IsHChordIn (Q.mir.filled \ Q.mir.boundary) y a b ∧ c = hseg y a b} = _
    rw [mir_interior]; exact adm_mir _
  Full := chords_mir Q
