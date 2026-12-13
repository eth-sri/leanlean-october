module

public import Mathlib.Data.Set.Basic
public import PDEFoundation.Ambient.Basis

/-!
# Affine set operations on native vectors

Pure set-theoretic translation identities. Measure-preserving and integral
transport statements belong in the later measure layer.
-/

@[expose] public noncomputable section

namespace PDE

section
variable {d : ℕ}

/-- Translate a set of native vectors by `z`. -/
def translateSet (z : Vec d) (U : Set (Vec d)) : Set (Vec d) :=
  {x | ∃ y ∈ U, x = y + z}

theorem mem_translateSet_iff_sub_mem
    {z x : Vec d} {U} :
    x ∈ translateSet z U ↔ x - z ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa
  · intro hx
    refine ⟨x - z, hx, ?_⟩
    ext i
    simp

theorem preimage_subRight_eq_translateSet
    z U :
    (fun x : Vec d => x - z) ⁻¹' U = translateSet z U := by
  ext x
  simp [mem_translateSet_iff_sub_mem]

theorem preimage_addNeg_eq_translateSet
    z U :
    (fun x : Vec d => x + -z) ⁻¹' U = translateSet z U := by
  ext x
  simp [mem_translateSet_iff_sub_mem, sub_eq_add_neg]

theorem preimage_addRight_translateSet_eq
    z U :
    (fun x : Vec d => x + z) ⁻¹' translateSet z U = U := by
  ext x
  simp [mem_translateSet_iff_sub_mem, sub_eq_add_neg, add_assoc]

theorem image_addRight_eq_translateSet
    z U :
    (fun x : Vec d => x + z) '' U = translateSet z U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

@[simp]
theorem translateSet_zero U :
    translateSet (0 : Vec d) U = U := by
  ext x
  simp [translateSet]

theorem translateSet_translateSet
    (z w : Vec d) U :
    translateSet w (translateSet z U) = translateSet (z + w) U := by
  ext x
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, by simp [add_assoc]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u + z, ⟨u, hu, rfl⟩, by simp [add_assoc]⟩

end

end PDE
