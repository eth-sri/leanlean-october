module
public import Glennie.SectorModel

@[expose] public section
noncomputable section
namespace Glennie.Response
open scoped Matrix
set_option maxHeartbeats 3000000

def B (D H : SectorMatrix) := (1/2:ℂ) • (D*H+H*D)
def delta (K A : SectorMatrix) := (K*A).trace • (1:SectorMatrix) - K*A
def gamma (G A : SectorMatrix) := G*A+A*G-A.trace • G-G.trace • A+
    (G.trace*A.trace-(G*A).trace) • (1:SectorMatrix)
local notation "C" => sectorComplexMatrix
local notation "M" => hiddenMatrix

theorem visible (H K Y : SectorMatrix) : sectorProductComplex H 0 K Y = B H K := by
  simp [sectorProductComplex,B]

theorem hidden (H K Y : SectorMatrix) : sectorProductHidden H 0 K Y =
    (1/2:ℂ) • (Y*(H.trace • (1:SectorMatrix)-H)) := by
  simp [sectorProductHidden,sectorPolarAdjugate,sectorAdjointAdjugate]

theorem U_lead {x} (h : M x = 0) (z) :
    C (U x z) = C x*C z*C x ∧ M (U x z) = M z*(C x).adjugate := by
  have m : M (jordan x x) = 0 := by rw [hiddenMatrix_jordan,h,hidden]; simp
  simp only [U,map_sub,two_smul,map_add,m,sectorComplexMatrix_jordan,hiddenMatrix_jordan,h,visible,hidden]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [B,Matrix.adjugate_fin_three,Matrix.mul_apply,Matrix.trace,Matrix.diag,
      Matrix.one_apply,Fin.sum_univ_three,smul_eq_mul] <;> ring

set_option maxHeartbeats 5000000 in
theorem U_arg {x} (h : M x = 0) (z) :
    C (U z x) = C z*C x*C z + gamma ((M z)ᴴ*M z) (C x) ∧
    M (U z x) = M z*delta (C z) (C x) + sectorAdjointAdjugate (M z)*C x := by
  have hx := (sectorComplexMatrix_isHermitian x).apply
  simp only [U,map_sub,two_smul,map_add,jordan_comm z x,jordan_comm (jordan z z) x,
    sectorComplexMatrix_jordan,hiddenMatrix_jordan,h,visible,hidden]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sectorProductComplex,sectorProductHidden,sectorPolarAdjugate,sectorAdjointAdjugate,gamma,B,delta,
      Matrix.adjugate_fin_three,Matrix.mul_apply,Matrix.trace,Matrix.diag,
      Matrix.conjTranspose_apply,Fin.sum_univ_three,smul_eq_mul,
      -Complex.star_def,hx] <;> ring
end Glennie.Response
