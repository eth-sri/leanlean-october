module

public import Erdos821.S2Empty.BoundaryAssembly
public import Erdos821.S2.MassDecomposition

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Empty

theorem fintype_sum_const_mul {α } [Fintype α] (c) (f : α → ℝ) :
    ∑ x, c * f x = c * ∑ x, f x := by
  classical
  exact (Finset.mul_sum (s := Finset.univ) f c).symm
