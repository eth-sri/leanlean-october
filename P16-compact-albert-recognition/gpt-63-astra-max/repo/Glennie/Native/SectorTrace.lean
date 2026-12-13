/- Compute the response in the complex sector model. -/
module
public import Glennie.Native.SectorAction

@[expose] public section
noncomputable section
namespace Glennie.Response
open scoped Matrix
set_option maxHeartbeats 2000000

def Q (D H K : SectorMatrix) := D*H*K*H*D-H*D*K*D*H
def S (D H : SectorMatrix) := H.adjugate*D.adjugate-D.adjugate*H.adjugate
private theorem pure_tr (D H K : SectorMatrix) : (Q D H K * (K * B D H * K)).trace = 0 := by
  have comm (X Y : SectorMatrix) : ((X*Y-Y*X)*(X+Y)).trace = 0 := by
    simp only [sub_mul,mul_add,Matrix.trace_sub,Matrix.trace_add,
      ← Matrix.trace_mul_cycle Y X X, Matrix.trace_mul_cycle X Y Y]
    ring
  rw [mul_assoc K,← mul_assoc, show Q D H K*K = (D*H*K)*(H*D*K)-(H*D*K)*(D*H*K) by
    simp [Q,sub_mul,mul_assoc]]
  simp only [B,Matrix.smul_mul,add_mul,Matrix.mul_smul,Matrix.trace_smul,comm,smul_zero]

private theorem transfer (C G A : SectorMatrix) :
    (C*gamma G A).trace = (G*gamma C A).trace := by
  simp only [gamma,mul_add,mul_sub,Matrix.mul_smul,mul_one,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [← Matrix.trace_mul_cycle' G A C, Matrix.trace_mul_cycle' C A G,Matrix.trace_mul_comm C G]
  ring

/-- Skew-adjointness makes the two mixed traces conjugates. -/
private theorem mixed (G W D : SectorMatrix) (g : Gᴴ = G) (w : Wᴴ = -W) :
    (G*(D*W-W*Dᴴ)).trace.re = 2*(W*(G*D)).trace.re := by
  have h : (G*(W*Dᴴ)).trace = -star (W*(G*D)).trace := by
    rw [Matrix.trace_mul_cycle',← Matrix.trace_conjTranspose]
    simp [w,g,mul_assoc]
  rw [mul_sub,Matrix.trace_sub,h,Matrix.trace_mul_cycle']
  simp; ring

/-- Collect the pure, mixed and cubic contractions before opening any entries. -/
theorem contract (D H K M : SectorMatrix) (d : Dᴴ = D) (h : Hᴴ = H) (k : Kᴴ = K)
    (e : gamma (Q D H K) (B D H) = delta K (B D H)*S D H-S D H*delta (B D H) K) :
    (Q D H K * (K*B D H*K + gamma (Mᴴ*M) (B D H))).trace.re +
      2*((M*S D H)ᴴ*(M*delta K (B D H)+sectorAdjointAdjugate M*B D H)).trace.re =
    -2*(star M.det * (S D H*B D H).trace).re := by
  have w : (S D H)ᴴ = - S D H := by
    simp [S,Matrix.adjugate_conjTranspose,d,h]
  have a : (B D H)ᴴ = B D H := by simp [B,d,h,add_comm]
  have adj : Mᴴ * sectorAdjointAdjugate M = star M.det • (1:SectorMatrix) := by
    rw [sectorAdjointAdjugate,← Matrix.conjTranspose_mul,Matrix.adjugate_mul]
    simp
  have t : (delta K (B D H))ᴴ = delta (B D H) K := by
    simp [delta,← Matrix.trace_conjTranspose,a,k]
  rw [mul_add,Matrix.trace_add,pure_tr,zero_add,transfer,e,← t,mixed _ _ _ (by simp) w,
    mul_add,Matrix.trace_add,Complex.add_re,Matrix.conjTranspose_mul M (S D H),w]
  simp only [neg_mul,mul_assoc,← mul_assoc Mᴴ (sectorAdjointAdjugate M),adj,
    Matrix.smul_mul,one_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.trace_neg,Complex.neg_re]
  ring

/- The remaining polynomial identity involves no conjugations and only
 the first matrix is restricted. -/
set_option maxHeartbeats 8000000

theorem mixed_diagonal (a b c : ℂ) (H K : SectorMatrix) :
    let D := Matrix.diagonal ![a,b,c]
    gamma (Q D H K) (B D H) = delta K (B D H)*S D H-S D H*delta (B D H) K := by
  dsimp only
  simp only [S,Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [delta,gamma,Q,B,Matrix.vecMul_apply_eq_sum,Matrix.mul_apply,Matrix.diagonal_apply,
      Matrix.trace,Matrix.diag,Fin.sum_univ_three,smul_eq_mul] <;> ring
end Glennie.Response
