module

public import Glennie.Sector
public import Glennie.Theorems.CubicNorm
public import Glennie.Theorems.Frames
public import Glennie.Obligations

public section
namespace Glennie
noncomputable section

theorem diagonalAlbert_representation (x : Albert) (hx : IsDiagonal x) :
    x = diagonalAlbert x.d0 x.d1 x.d2 := by
  apply Albert.ext <;> simp [diagonalAlbert, hx.1, hx.2.1, hx.2.2]

theorem jordan_diagonalAlbert (a b c d e f : ℝ) :
    jordan (diagonalAlbert a b c) (diagonalAlbert d e f) =
      diagonalAlbert (a * d) (b * e) (c * f) := by
  ext <;> simp [diagonalAlbert, jordan_d0, jordan_d1, jordan_d2,
    jordan_o01, jordan_o02, jordan_o12, octDot_coordinates, octMul, octConj,
    octNormSq, Quaternion.normSq_def']

theorem frame_projectors_diagonal (p : Fin 3 → Albert) (hp : Frame p)
    (he : IsDiagonal (encoder p)) (i : Fin 3) : IsDiagonal (p i) := by
  have hs : IsDiagonal (jordan (encoder p) (encoder p)) := by
    rw [diagonalAlbert_representation (encoder p) he, jordan_diagonalAlbert]
    simp [IsDiagonal, diagonalAlbert]
  match i with
  | 0 => rw [← frame_projector_first p hp]; simp [IsDiagonal, hs.1, hs.2.1, hs.2.2, he.1, he.2.1, he.2.2]
  | 1 => rw [← frame_projector_middle p hp]; simp [IsDiagonal, hs.1, hs.2.1, hs.2.2, unit, octScalar]
  | 2 => rw [← frame_projector_last p hp]; simp [IsDiagonal, hs.1, hs.2.1, hs.2.2, he.1, he.2.1, he.2.2]

theorem diagonal_frame_encoder_cubic_zero (p : Fin 3 → Albert) (hp : Frame p)
    (he : IsDiagonal (encoder p)) :
    (encoder p).d0 * (encoder p).d1 * (encoder p).d2 = 0 := by
  have h := frame_encoder_cubicNorm p hp
  rw [diagonalAlbert_representation (encoder p) he, newtonCubicNorm_coordinates] at h
  simpa [diagonalAlbert, octNormSq, Quaternion.normSq_def', octMul, octConj, octRe] using h

end
end Glennie
