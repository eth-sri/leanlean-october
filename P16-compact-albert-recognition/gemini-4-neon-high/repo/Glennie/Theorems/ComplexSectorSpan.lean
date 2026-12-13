module

public import Glennie.SectorSubspace
public import Glennie.Theorems.Frames

public section
namespace Glennie
noncomputable section

theorem complexProjection_sub (x y : Albert) :
    complexProjection (x - y) = complexProjection x - complexProjection y := by
  ext <;> simp [complexProjection, complexOct, complexPart]

theorem complexProjection_add (x y : Albert) :
    complexProjection (x + y) = complexProjection x + complexProjection y := by
  ext <;> simp [complexProjection, complexOct, complexPart]

theorem complexProjection_smul (a : ℝ) (x : Albert) :
    complexProjection (a • x) = a • complexProjection x := by
  ext <;> simp [complexProjection, complexOct, complexPart, smul_eq_mul]

theorem complexProjection_unit : complexProjection (1 : Albert) = 1 := by
  ext <;> simp [complexProjection, complexOct, complexPart, unit, octScalar]

theorem frame_in_complexSector (p : Fin 3 → Albert) (hp : Frame p)
    (he : InComplexSector (encoder p)) (i : Fin 3) : p i ∈ complexSector := by
  have he' : encoder p ∈ complexSector := (complexSector_mem_iff _).mpr he
  have hs : jordan (encoder p) (encoder p) ∈ complexSector :=
    (complexSector_mem_iff _).mpr (complexSector_jordan _ _ he he)
  have hu : (1 : Albert) ∈ complexSector := by
    rw [complexSector_mem_iff]; simp [InComplexSector, OctInComplex, unit, octScalar]
  match i with
  | 0 => rw [← frame_projector_first p hp]; exact complexSector.smul_mem _ (complexSector.sub_mem hs he')
  | 1 => rw [← frame_projector_middle p hp]; exact complexSector.sub_mem hu hs
  | 2 => rw [← frame_projector_last p hp]; exact complexSector.smul_mem _ (complexSector.add_mem hs he')

end
end Glennie
