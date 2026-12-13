module

public import PDEFoundation.Geometry.ConvexDomain

/-!
# Axis-aligned boxes

This file extracts the open coordinate-box geometry already used by the
application repositories into the shared native-vector foundation. An
`axisBox a b` is the product `∏ i, (a i, b i)`. Axis cubes remain the
equal-side special case.
-/

@[expose] public section

namespace PDE
open Set

section
variable {d : ℕ} (a b : Vec d)

/-- The open axis box `∏ i, (a i, b i)` in the native `Vec d` ambient
space. -/
def axisBox : Set (Vec d) :=
  pi univ fun i => Ioo (a i) (b i)

theorem isOpen_axisBox :
    IsOpen (axisBox a b) := by
  dsimp [axisBox]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isBoundedDomain_axisBox :
    IsBoundedDomain (axisBox a b) := by
  dsimp [axisBox]
  exact Bornology.IsBounded.isBoundedDomain <|
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _

end

end PDE
