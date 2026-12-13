/- Factor the degree-nine invariant for any diagonal/complex pair. -/
module
public import Glennie.Native.SectorTrace

@[expose] public section
noncomputable section
namespace Glennie
open Response
set_option maxHeartbeats 1500000
local notation "C" => sectorComplexMatrix
local notation "M" => hiddenMatrix

theorem diagonal_inComplex (x : Albert) (h : IsDiagonal x) : InComplexSector x := by
  simp [InComplexSector,OctInComplex,h.1,h.2.1,h.2.2]

private theorem weight (x y : Albert) (hx : IsDiagonal x) :
    (S (C x) (C y)*B (C x) (C y)).trace =
    ⟨0,-(x.d0-x.d1)*(x.d1-x.d2)*(x.d2-x.d0)*
      (complexPart y.o01*complexPart y.o12*star (complexPart y.o02)).im⟩ := by
  apply Complex.ext <;> simp [S,B,sectorComplexMatrix,
    complexPart,hx.1,hx.2.1,hx.2.2,Matrix.adjugate_fin_three,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,smul_eq_mul,
    Complex.mul_re, Complex.mul_im] <;> ring

theorem phi_of_diagonal_complex (x y z : Albert) (hx : IsDiagonal x)
    (hy : InComplexSector y) :
    phi x y z = (2*(x.d0-x.d1)*(x.d1-x.d2)*(x.d2-x.d0)*
      (complexPart y.o01*complexPart y.o12*star (complexPart y.o02)).im)*
      (hiddenMatrix z).det.im := by
  have mx := hiddenMatrix_eq_zero _ (diagonal_inComplex _ hx)
  have my := hiddenMatrix_eq_zero _ hy
  have m : M (jordan x y) = 0 := by rw [hiddenMatrix_jordan,mx,my,Response.hidden]; simp
  have v : C (jordan x y) = B (C x) (C y) := by rw [sectorComplexMatrix_jordan,mx,visible]
  have e : C (U x (U y z) - U y (U x z)) = Q (C x) (C y) (C z) ∧
      M (U x (U y z) - U y (U x z)) = M z * S (C x) (C y) := by
    simp only [map_sub,U_lead mx,U_lead my,Q,S,mul_assoc,mul_sub]; trivial
  have d : C x = Matrix.diagonal ![(x.d0:ℂ),x.d1,x.d2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sectorComplexMatrix,
      complexPart,hx.1,hx.2.1,hx.2.2,Complex.ext_iff]
  rw [phi,inner_sector_model,e.1,e.2,(U_arg m _).1,(U_arg m _).2,v,
    contract _ _ _ _ (sectorComplexMatrix_isHermitian _) (sectorComplexMatrix_isHermitian _)
      (sectorComplexMatrix_isHermitian _) (by rw [d]; exact mixed_diagonal _ _ _ _ _),weight _ _ hx]
  simp [Complex.mul_re]; ring
end Glennie
