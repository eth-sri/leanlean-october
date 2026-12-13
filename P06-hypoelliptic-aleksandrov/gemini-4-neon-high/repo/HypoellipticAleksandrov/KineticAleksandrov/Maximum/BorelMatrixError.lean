module

public import HypoellipticAleksandrov.LinearAlgebra.LoewnerEntryBound
public import HypoellipticAleksandrov.Ambient.MatrixContraction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Normed

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open scoped Matrix.Norms.Frobenius
open scoped MatrixOrder

section
variable {d : ℕ}

/-- Every column has Euclidean norm at most the upper ellipticity constant. -/
theorem borel_matrix_column_sq_sum_le {lam Lam : ℝ} {A : Mat d}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hlo : lam • (1 : Mat d) ≤ A) (hhi : A ≤ Lam • (1 : Mat d))
    (j : Fin d) : ∑ i, (A i j) ^ 2 ≤ Lam ^ 2 := by
  classical
  have hLam0 := hlam.le.trans hLam
  have hpos := (HypoellipticAleksandrov.posDef_of_loewner_lower hlam hlo).posSemidef
  have hgap := Matrix.le_iff.mp hhi
  have hcomm : Commute A (Lam • (1 : Mat d) - A) := by
    unfold Commute SemiconjBy
    simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul]
  have hgprod := hcomm.mul_nonneg hpos.nonneg hgap.nonneg
  have hd := (Matrix.nonneg_iff_posSemidef.mp hgprod).diag_nonneg (i := j)
  have hjj := hgap.diag_nonneg (i := j)
  have hs := Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian
  have he : ∑ i, A j i * A i j = ∑ i, (A i j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hs.apply j i,pow_two]
  have heprod : A * (Lam • (1 : Mat d) - A) = Lam • A - A * A := by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  rw [heprod] at hd
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,he] at hd
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_left,
    smul_eq_mul,mul_one,sub_nonneg] at hjj
  nlinarith only [hd,hjj,hLam0]

/-- Mathlib's Frobenius norm, named to make the Euclidean normalization explicit. -/
def borelFrobeniusNorm (M : Mat d) : ℝ := ‖M‖

/-- The Frobenius norm is the square root of the sum of squared entries. -/
theorem borelFrobeniusNorm_eq (M : Mat d) :
    borelFrobeniusNorm M = Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) := by
  simp only [borelFrobeniusNorm,Matrix.frobenius_norm_def,Real.rpow_two,
    Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow]

/-- The sharp ellipticity-to-Frobenius bound has the source factor sqrt d. -/
theorem borel_frobenius_norm_le {lam Lam : ℝ} {A : Mat d}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hlo : lam • (1 : Mat d) ≤ A) (hhi : A ≤ Lam • (1 : Mat d)) :
    borelFrobeniusNorm A ≤ Real.sqrt d * Lam := by
  have hn := hlam.le.trans hLam
  have hs : (∑ i, ∑ j, (A i j) ^ 2) ≤ (d : ℝ) * Lam ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : Fin d, Lam ^ 2 := Finset.sum_le_sum fun j _ =>
        borel_matrix_column_sq_sum_le hlam hLam hlo hhi j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [borelFrobeniusNorm_eq]
  have hnon : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by positivity
  have hsq := Real.sq_sqrt hnon
  have hdim := Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hr := Real.sqrt_nonneg (∑ i, ∑ j, (A i j) ^ 2)
  have hd := Real.sqrt_nonneg (d : ℝ)
  apply (sq_le_sq₀ hr (mul_nonneg hd hn)).mp
  calc
    _ = _ := hsq
    _ ≤ _ := hs
    _ = _ := by rw [mul_pow,hdim]

/-- Finite-dimensional Cauchy--Schwarz for the literal entrywise contraction. -/
theorem borel_matrix_contraction_le (M H : Mat d) :
    |matrixContraction M H| ≤ borelFrobeniusNorm M * borelFrobeniusNorm H := by
  have hplus := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun ij : Fin d × Fin d => M ij.1 ij.2) (fun ij => H ij.1 ij.2)
  have hminus := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun ij : Fin d × Fin d => -M ij.1 ij.2) (fun ij => H ij.1 ij.2)
  simp only [Fintype.sum_prod_type,neg_mul,Finset.sum_neg_distrib,neg_sq] at hplus hminus
  rw [borelFrobeniusNorm_eq,borelFrobeniusNorm_eq,abs_le]
  exact ⟨neg_le.mp hminus,hplus⟩

/-- The source error domination retains exactly 2 sqrt d times the upper bound. -/
theorem borel_coefficient_error_bound {lam Lam : ℝ} {A C : Mat d}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hAl : lam • (1 : Mat d) ≤ A) (hAu : A ≤ Lam • (1 : Mat d))
    (hCl : lam • (1 : Mat d) ≤ C) (hCu : C ≤ Lam • (1 : Mat d))
    (H : Mat d) :
    |matrixContraction (C - A) H| ≤ 2 * Real.sqrt d * Lam * borelFrobeniusNorm H := by
  have hnorm : borelFrobeniusNorm (C - A) ≤ 2 * Real.sqrt d * Lam := by
    have hA := borel_frobenius_norm_le hlam hLam hAl hAu
    have hC := borel_frobenius_norm_le hlam hLam hCl hCu
    have ht := norm_sub_le C A
    change borelFrobeniusNorm (C - A) ≤ borelFrobeniusNorm C + borelFrobeniusNorm A at ht
    linarith
  exact (borel_matrix_contraction_le (C - A) H).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg H))

end

end HypoellipticAleksandrov.KineticAleksandrov
