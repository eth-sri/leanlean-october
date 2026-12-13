/- Shear in the third slot follows from the hidden determinant. Interpolate
just the middle coefficient of the shear identity to swap the two slots. -/
module
public import Glennie.Native.PairReduction
public import Glennie.SectorFactor

public section
namespace Glennie

set_option maxHeartbeats 2000000 in
theorem phi_swap_first_third (x y z : Albert) : phi z y x = -phi x y z := by
  have h (t : ℝ) : phi (x+t • z) y x = phi (x+t • z) y ((-t) • z) := by
    obtain ⟨g,n,d,e⟩ := normal_pair (x+t • z) y
    have a := hiddenMatrix_eq_zero _ (diagonal_inComplex _ d)
    rw [map_add,map_smul,map_add,map_smul,add_eq_zero_iff_eq_neg] at a
    rw [← g.phi_map _ _ x,← g.phi_map _ _ ((-t) • z),e,
      phi_of_diagonal_complex _ _ _ d n.sector,phi_of_diagonal_complex _ _ _ d n.sector,
      map_smul,map_smul,neg_smul,a]
  simp only [phi,U,jordan_add_left,jordan_smul_left,jordan_add_right,jordan_smul_right,jordan_sub_right,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right] at h ⊢
  linarith only [h 1,h (-1),h 2,h (-2),h 3,h (-3)]
end Glennie
