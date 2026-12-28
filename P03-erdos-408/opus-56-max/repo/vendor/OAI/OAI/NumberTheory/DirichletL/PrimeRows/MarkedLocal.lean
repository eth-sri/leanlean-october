module

public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedEuler
public import OAI.NumberTheory.DirichletL.Detector.HighExcludedLocal
public import OAI.NumberTheory.DirichletL.Detector.HighEulerRational

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (η : HeckeFamily.Character) (u : O) (P : PrimeIdeal) (x w z : ℂ)

def idealRowMarkedLocalFactor  :=
  ∑e : Fin 2,∑'l,∑'k,∑'m,
    completedValuationMark P ((e.val,l),(k,m))*rowHighPrimeTerm η u x w z P ((e.val,l),(k,m))

lemma markedRowPrimeTerm_tsum
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    ∑'b : HighValuation,completedValuationMark P b*rowHighPrimeTerm η u x w z P b =
      idealRowMarkedLocalFactor η u P x w z := by
  have hs := (show Summable (fun b : HighValuation=>‖completedValuationMark P b*rowHighPrimeTerm η u x w z P b‖) by
      apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (rowHighPrimeTerm_summable_norm η u x w z hx hw hz P)
      intro b
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (completedValuationMark_norm P b)).of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) : ∑'b : ℕ×ℕ,completedValuationMark P ((e,l),b)*rowHighPrimeTerm η u x w z P ((e,l),b) =
      ∑'k,∑'m,completedValuationMark P ((e,l),(k,m))*rowHighPrimeTerm η u x w z P ((e,l),(k,m)) :=
    (hs.prod_factor (e,l)).tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) (fun e he=>by
    simp only [rowHighPrimeTerm_zero_of_two_le η u x w z P e _ _ _ (by grind),mul_zero,tsum_zero]),
    ←Fin.sum_univ_eq_sum_range]
  rfl

end

lemma selectedRowLocal_outside (S) (hS : ∀P∈S,Prime P) (T)
    (η) (u) (P) (hP : P.val∉S) (x w z)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    ∑'b : HighValuation,ProbeEulerFinsupp.markedLocal T completedValuationMark
      (excludedRowPrimeTerm S η u x w z) P b =
      if P∈T then idealRowMarkedLocalFactor η u P x w z else idealRowHighLocalFactor η u P.val x w z := by
  have he (b : HighValuation) : excludedRowPrimeTerm S η u x w z P b=rowHighPrimeTerm η u x w z P b := by
    simp only [excludedRowPrimeTerm,excludedRowArray,markedIdealHighSummand,
      highIdealMask_prime_outside S hS P hP,one_mul,rowHighPrimeTerm]
  simp only [ProbeEulerFinsupp.markedLocal,he]
  by_cases hPT : P∈T
  · grind [markedRowPrimeTerm_tsum]
  · simp only [ite_eq_right hPT,one_mul]
    exact rowHighPrimeTerm_tsum_eq_localFactor η u x w z hx hw hz P
