module

public import OAI.NumberTheory.DirichletL.Detector.MarkedEuler
public import OAI.NumberTheory.DirichletL.Detector.HighRowsPrime
public import OAI.NumberTheory.DirichletL.Detector.HighEulerRational

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open ActualEisensteinCubic ProbeEulerFinsupp ProbePhysical

section
variable (S : EisIdeals)

def excludedRowArray (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ) (a : HighIdeal) : ℂ :=
  markedIdealHighSummand S 1 η u x w z a.1.1 a.1.2 a.2.1 a.2.2

section
variable (hS : ∀P∈S,Prime P) (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)
include hS

lemma excludedRowArray_one : excludedRowArray S η u x w z 1=1 := by
  simp only [excludedRowArray,Prod.fst_one,Prod.snd_one,markedIdealHighSummand,
    highIdealMask_unmarked_one S hS,bareIdealHighSummand_row_one,one_mul]

lemma excludedRowArray_mul (a b : HighIdeal)
    (hc : IsCoprime (a.1.1*a.1.2*a.2.1*a.2.2) <| b.1.1*b.1.2*b.2.1*b.2.2) :
    excludedRowArray S η u x w z (a*b)=excludedRowArray S η u x w z a*excludedRowArray S η u x w z b := by
  simp only [excludedRowArray,Prod.fst_mul,Prod.snd_mul,markedIdealHighSummand,
    highIdealMask_unmarked_mul S hS a b,
    bareIdealHighSummand_row_mul η u x w z _ _ _ _ _ _ _ _ hc]
  ring

end

def excludedRowPrimeTerm (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)
    (P : PrimeIdeal) (b : HighValuation) : ℂ :=
  excludedRowArray S η u x w z ((P.val^b.1.1,P.val^b.1.2),(P.val^b.2.1,P.val^b.2.2))

variable (hS : ∀P∈S,Prime P)
include hS

lemma excludedRowArray_prod
    (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ) (v : PrimeIdeal→₀HighValuation) :
    excludedRowArray S η u x w z (highIdeals v)=v.prod (excludedRowPrimeTerm S η u x w z) :=
  highArray_val_prod _ (excludedRowArray_one S hS η u x w z) (excludedRowArray_mul S hS η u x w z) v

variable (T : Finset PrimeIdeal) (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)

lemma markedRowArray_val (v : PrimeIdeal→₀HighValuation) :
    markedIdealHighSummand S (∏P∈T,P.val) η u x w z
      (highIdeals v).1.1 (highIdeals v).1.2 (highIdeals v).2.1 (highIdeals v).2.2=
        markedArray T completedValuationMark (excludedRowPrimeTerm S η u x w z) v := by
  rw [markedIdealHighSummand_mark,markedArray,completedValuationMark_product]
  change _*excludedRowArray S η u x w z (highIdeals v)=_
  rw [excludedRowArray_prod S hS]

theorem markedRowSeries_hasProd (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    HasProd (∑'b : HighValuation,
      markedLocal T completedValuationMark (excludedRowPrimeTerm S η u x w z) · b)
      <| markedIdealHighSeries S (∏P∈T,P.val) η u x w z := by
  have h0 (P : PrimeIdeal) : excludedRowPrimeTerm S η u x w z P 0=1 := by
    simp only [excludedRowPrimeTerm,Prod.fst_zero,Prod.snd_zero,pow_zero]
    exact excludedRowArray_one S hS η u x w z
  have hs := markedIdealHighSummand_summable S 1 η u x w z hx hw hz |>.norm.comp_injective highIdeals_injective
  change Summable fun v=>‖excludedRowArray S η u x w z <| highIdeals v‖ at hs
  simp only [excludedRowArray_prod S hS] at hs
  have he := marked_hasProd T completedValuationMark (excludedRowPrimeTerm S η u x w z) h0 hs
    fun P _ b=>completedValuationMark_norm P b
  have hsum : (∑'v : PrimeIdeal→₀HighValuation,
      markedArray T completedValuationMark (excludedRowPrimeTerm S η u x w z) v)=
      markedIdealHighSeries S (∏P∈T,P.val) η u x w z := by
    simp only [←markedRowArray_val S hS T η u x w z]
    unfold markedIdealHighSeries
    apply highIdeals_injective.tsum_eq (f:=fun a : HighIdeal=>
      markedIdealHighSummand S (∏P∈T,P.val) η u x w z a.1.1 a.1.2 a.2.1 a.2.2)
    intro a ha
    have hc := bareIdealHighSummand_support η u x w z a.1.1 a.1.2 a.2.1 a.2.2 (mul_ne_zero_iff.mp ha).2
    let b : (NonzeroIdeal×NonzeroIdeal)×NonzeroIdeal×NonzeroIdeal :=
      ((⟨a.1.1,hc.2.1.1⟩,⟨a.1.2,hc.2.2.1.1⟩),(⟨a.2.1,hc.2.2.2.1.1⟩,⟨a.2.2,hc.2.2.2.2.1⟩))
    refine ⟨highValuationEquiv b,?_⟩
    rw [highIdeals_eq_equiv,highValuationEquiv.symm_apply_apply]
  simpa only [hsum] using he

end

section
variable (η : HeckeFamily.Character) (u : Eis) (P : PrimeIdeal) (x w z : ℂ)

def idealRowMarkedLocalFactor : ℂ :=
  ∑e : Fin 2,∑'l,∑'k,∑'m,
    completedValuationMark P ((e.val,l),(k,m))*rowHighPrimeTerm η u x w z P ((e.val,l),(k,m))

variable (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re)
include hx hw hz

lemma markedRowPrimeTerm_summable_norm :
    Summable fun b : HighValuation=>‖completedValuationMark P b*rowHighPrimeTerm η u x w z P b‖ := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ <| rowHighPrimeTerm_summable_norm η u x w z hx hw hz P
  intro b
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| completedValuationMark_norm P b

lemma markedRowPrimeTerm_tsum :
    (∑'b : HighValuation,completedValuationMark P b*rowHighPrimeTerm η u x w z P b)=
      idealRowMarkedLocalFactor η u P x w z := by
  have hs := markedRowPrimeTerm_summable_norm η u P x w z hx hw hz |>.of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) :=
    hs.prod_factor (e,l) |>.tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) fun e he=>by
    simp only [rowHighPrimeTerm_zero_of_two_le η u x w z P e _ _ _ <| Nat.le_of_not_gt <| by simpa only [Finset.mem_range] using he,mul_zero,tsum_zero],
    ←Fin.sum_univ_eq_sum_range]
  rfl

end

lemma selectedRowLocal_outside (S : EisIdeals) (hS : ∀P∈S,Prime P) (T : Finset PrimeIdeal)
    (η : HeckeFamily.Character) (u : Eis) (P : PrimeIdeal) (hP : P.val∉S) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    (∑'b : HighValuation,ProbeEulerFinsupp.markedLocal T completedValuationMark
      (excludedRowPrimeTerm S η u x w z) P b)=
      if P∈T then idealRowMarkedLocalFactor η u P x w z else idealRowHighLocalFactor η u P.val x w z := by
  have he (b : HighValuation) : excludedRowPrimeTerm S η u x w z P b=rowHighPrimeTerm η u x w z P b := by
    simp only [excludedRowPrimeTerm,excludedRowArray,markedIdealHighSummand,
      highIdealMask_prime_outside S hS P hP,one_mul,rowHighPrimeTerm]
  simp only [ProbeEulerFinsupp.markedLocal,he]
  by_cases hPT : P∈T
  · simp only [ite_eq_left hPT]
    apply markedRowPrimeTerm_tsum <;> assumption
  · simp only [ite_eq_right hPT,one_mul]
    apply rowHighPrimeTerm_tsum_eq_localFactor <;> assumption

end OAI.SevenEighths.ProbeHighRowFamily
