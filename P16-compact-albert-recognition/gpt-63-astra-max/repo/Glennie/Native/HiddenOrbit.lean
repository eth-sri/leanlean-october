/- Given the visible parts of z and z², the missing matrix is determined
up to left unitary action. The cubic fixes the real part of its determinant. -/
module
public import Glennie.SectorModel
public import Glennie.Compactness
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace Glennie
open scoped Matrix
set_option maxHeartbeats 3000000

section
local notation "C" => sectorComplexMatrix
local notation "M" => hiddenMatrix
/-- SU(3) fixes the visible part, updating only the hidden matrix. -/
theorem sector_left (s : SectorMatrix) (hs : sᴴ*s = 1) (hd : s.det = 1) :
    ∃ g : CompactAutomorphism, (∀ x, C (g.equiv x) = C x) ∧ ∀ x, M (g.equiv x) = s*M x := by
  let f := fun x => x + hiddenAlbert (s*M x-M x)
  have h (X) : M (hiddenAlbert X) = X ∧ C (hiddenAlbert X) = 0 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [sectorComplexMatrix,hiddenMatrix,hiddenAlbert,hiddenOct,hiddenColumn,complexPart]
  have a x : C (f x) = C x := by unfold f; rw [map_add,(h _).2,add_zero]
  have b x : M (f x) = s*M x := by unfold f; rw [map_add,(h _).1,add_sub_cancel]
  have gram (X Y : SectorMatrix) : (s*X)ᴴ*(s*Y) = Xᴴ*Y := by
    rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc sᴴ,hs,one_mul]
  have adj (X) : sectorAdjointAdjugate (s*X) = s*sectorAdjointAdjugate X := by
    have e : s.adjugate = sᴴ := by
      rw [← one_mul s.adjugate,← hs,mul_assoc,Matrix.mul_adjugate,hd,one_smul,mul_one]
    simp [sectorAdjointAdjugate,Matrix.adjugate_mul_distrib,e]
  have p (X Y) : sectorPolarAdjugate (s*X) (s*Y) = s*sectorPolarAdjugate X Y := by
    rw [sectorPolarAdjugate,← mul_add,adj,adj,adj,sectorPolarAdjugate,mul_sub,mul_sub]
  refine ⟨mkAuto f ?_ ?_ ?_ ?_,a,b⟩
  · intros; apply native_sector_ext <;> simp [a,b,mul_add]
  · intros; apply native_sector_ext <;> simp [a,b]
  · intro; simp [f,trace,hiddenAlbert]
  · intros; apply native_sector_ext
    · simp only [a,sectorComplexMatrix_jordan,b,sectorProductComplex,gram]
    · simp only [b,hiddenMatrix_jordan,a,sectorProductHidden,p,mul_add,Matrix.mul_smul,mul_assoc]

end
private theorem real_det (z : Albert) :
    6 * (hiddenMatrix z).det.re = inner z (jordan z z) -
      3*(sectorComplexMatrix z * sectorComplexMatrix (jordan z z)).trace.re +
      2*(sectorComplexMatrix z ^ 3).trace.re := by
  simp [inner_coordinates,sectorComplexMatrix,complexPart,pow_succ,
    Matrix.mul_apply,Matrix.trace,Matrix.diag,Fin.sum_univ_three,
    jordan_coord,oct_coord, hiddenMatrix, hiddenColumn,
    Matrix.det_fin_three,Complex.mul_re,Complex.mul_im]
  ring

private theorem left_action {M N : SectorMatrix} (g : Mᴴ * M = Nᴴ * N)
    (hu : IsUnit M.det) (e : M.det = N.det) :
    ∃ s : SectorMatrix, sᴴ*s = 1 ∧ s.det = 1 ∧ s*M = N := by
  have h : (N*M⁻¹)ᴴ * (N*M⁻¹) = 1 := by
    rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Nᴴ, ← g,
      mul_assoc Mᴴ, ← mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu]
    simp
  refine ⟨_,h,?_,?_⟩
  · rw [Matrix.det_mul,← e,← Matrix.det_mul,Matrix.mul_nonsing_inv _ hu, Matrix.det_one]
  · rw [mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]

/-- The remaining ambiguity at a regular point is a sign and an SU(3) action. -/
theorem hidden_orbit {z w} (e : inner z (jordan z z) = inner w (jordan w w))
    (h : sectorComplexMatrix z = sectorComplexMatrix w)
    (h2 : sectorComplexMatrix (jordan z z) = sectorComplexMatrix (jordan w w)) :
    (hiddenMatrix z).det.im ^ 2 = (hiddenMatrix w).det.im ^ 2 ∧
    ((hiddenMatrix z).det.im ≠ 0 → (hiddenMatrix z).det.im = (hiddenMatrix w).det.im →
      ∃ g : CompactAutomorphism, (∀ x, InComplexSector x → g.equiv x = x) ∧ g.equiv z = w) := by
  have gram : (hiddenMatrix z)ᴴ * hiddenMatrix z = (hiddenMatrix w)ᴴ * hiddenMatrix w := by
    have e := gram_pair z z
    dsimp only at e
    rw [h,h2,← gram_pair w w,← two_smul ℂ,← two_smul ℂ] at e
    exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) e
  have re : (hiddenMatrix z).det.re = (hiddenMatrix w).det.re := by
    apply mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
    rw [real_det,real_det,h,h2,e]
  refine ⟨?_,fun hn him => ?_⟩
  · have e := congrArg (fun M => (Matrix.det M).re) gram
    simp [Matrix.det_mul,Matrix.det_conjTranspose,Complex.mul_re,re] at e
    linarith
  · obtain ⟨s,hu,hs,he⟩ := left_action gram
      (isUnit_iff_ne_zero.mpr fun e => hn (by rw [e]; rfl)) (Complex.ext re him)
    obtain ⟨f,a,b⟩ := sector_left _ hu hs
    refine ⟨f,fun x k => native_sector_ext (a _) ?_,native_sector_ext ((a _).trans h) ((b _).trans he)⟩
    rw [b,hiddenMatrix_eq_zero _ k,mul_zero]
end Glennie
