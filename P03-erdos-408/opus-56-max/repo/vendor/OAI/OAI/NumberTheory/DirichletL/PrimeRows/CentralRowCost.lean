module

public import OAI.NumberTheory.DirichletL.Detector.CentralRepeatedProduct
public import OAI.NumberTheory.DirichletL.PrimeRows.RowPartition

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeInverseAmplification ProbeCentralRepeatedProduct ProbeRowReflectedAllocation ProbeRowRadicalConductor HeckeReciprocalGrowth

local notation "O" => HeckeFamily.O

theorem central_rowCost_bound (S) (hS : ∀P∈S,Prime P)
    (e eps) (he : 0<e) (heps : 0<eps) :
    ∃C,0<C ∧ ∀ u a H,51/100≤a → a≤1 → 0≤H →
      rowCost S hS u a e eps H≤
        C*rowNorm u^(a-1/2+12*e+4*eps)*(3+H)^(2+2*eps) := by
  let F : ℝ := fixedConductorConstant S
  have hF : 1≤F := by
    dsimp [F]
    exact_mod_cast fixedConductorConstant_pos S hS
  have hFp := zero_lt_one.trans_le hF
  refine ⟨2^eps*F^(1/2+12*e+4*eps),by positivity,?_⟩
  intro u a H ha ha1 hH
  let N : ℝ := F*rowNorm u
  let L : ℝ := 3+H
  let A : ℝ := a-1/2+6*e
  let R : ℝ := 6*e+2*eps
  have hn := zero_lt_one.trans_le (rowNorm_ge_one u)
  have hN := mul_pos hFp hn
  have hL : 0<L := by positivity
  have hrad := original_row_deletion_radical_le S hS u
  have hq : (rowCharacter S hS u).modulus.absNorm ≤N := original_row_conductor_le S hS u
  have hbound : rowCost S hS u a e eps H≤N^A*N^R*L^2*(2*N^2*L^2)^eps := by
    unfold rowCost
    apply mul_le_mul _ (Real.rpow_le_rpow (by
          unfold presentationComplexity HeckeLogarithmic.complexity;positivity) (by
              unfold presentationComplexity HeckeLogarithmic.complexity
              rw [abs_of_nonneg hH]
              calc
                _ ≤ N*(2*N*L^2) := by
                  apply mul_le_mul hrad _ (by positivity) hN.le
                  gcongr
                _ = _ := by ring) heps.le) (Real.rpow_nonneg (by
      unfold presentationComplexity HeckeLogarithmic.complexity;positivity) _) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad (show 0≤R by positivity)) (Real.rpow_nonneg hN.le _)
  rw [show N^A*N^R*L^2*(2*N^2*L^2)^eps= (2:ℝ)^eps*N^(A+R+2*eps)*L^(2+2*eps) by
      have hp : (2*N^2*L^2)^eps=2^eps*N^(2*eps)*L^(2*eps) := by
        rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity), ←Real.rpow_two N,←Real.rpow_two L,←Real.rpow_mul hN.le,←Real.rpow_mul hL.le]
      rw [hp]
      calc
        _ = 2^eps*(N^A*N^R*N^(2*eps))*(L^2*L^(2*eps)) := by ring
        _ = _ := by
          rw [←Real.rpow_add hN,←Real.rpow_add hN,←Real.rpow_two L,←Real.rpow_add hL], show A+R+2*eps=a-1/2+12*e+4*eps by ring] at hbound
  apply hbound.trans
  rw [Real.mul_rpow hFp.le hn.le]
  have hf := Real.rpow_le_rpow_of_exponent_le hF
    (show a-1/2+12*e+4*eps≤1/2+12*e+4*eps by linarith)
  calc
    _ = 2^eps*F^(a-1/2+12*e+4*eps) *rowNorm u^(a-1/2+12*e+4*eps)*L^(2+2*eps) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn.le _)
      gcongr
