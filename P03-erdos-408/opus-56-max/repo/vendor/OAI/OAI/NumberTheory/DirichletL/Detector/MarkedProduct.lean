module

public import OAI.NumberTheory.DirichletL.Detector.MarkedLocal
public import OAI.NumberTheory.DirichletL.Detector.SourceExclusions

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ProbeEuler ProbeEulerFinsupp

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (S : Finset Id) (hS : SourceExclusions S)
include hS

lemma source_idealHighLocalFactor_ne_zero
    (η) (P : PrimeIdeal) (hP : P.val∉S) (x w z)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    idealHighLocalFactor η P.val x w z≠0 := by
  rw [idealHighLocalFactor_rational η P (outside_prime_supported S hS.bad P hP) x w z hx hw hz]
  have hQ : (1:ℝ)<Ideal.absNorm P.val := by
    have hh := hS.tail.norm_four P hP
    exact_mod_cast (by omega : 1<Ideal.absNorm P.val)
  have hQ0 : (0:ℝ)<Ideal.absNorm P.val := by linarith
  have hD : ‖HeckeFamily.idealCoeff η P.val*(Ideal.absNorm P.val:ℂ)^(-x)‖<1 := by
    rw [norm_mul,Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hQ0),Complex.neg_re]
    apply (mul_le_of_le_one_left (Real.rpow_nonneg hQ0.le _) (HeckeFamily.idealCoeff_norm_le_one η P.val)).trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)
  have hV : ‖(Ideal.absNorm P.val:ℂ)^(-6*z)‖<1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hQ0)]
    apply Real.rpow_lt_one_of_one_lt_of_neg hQ
    norm_num [Complex.mul_re]
    linarith
  have hW : ‖(Ideal.absNorm P.val:ℂ)^(-w)‖<1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hQ0),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)
  apply mul_ne_zero
  · exact div_ne_zero (one_sub_ne_zero_of_norm_lt_one _ hD)
      (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one _ hV) (one_sub_ne_zero_of_norm_lt_one _ hW))
  · exact factor_ne_zero_of_defect _ ((idealClosedCorrection_bound η P (hS.tail.norm_four P hP)
      x w z (by linarith) (by linarith) (by linarith)).trans (hS.tail.half ⟨P,hP⟩))

theorem markedIdealHighSeries_eq_product
    (T) (hT : ∀P∈T,P.val∉S) (η) (x w z)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    markedIdealHighSeries S (∏P∈T,P.val) η 1 x w z=
      markedIdealHighSeries S 1 η 1 x w z *
        ∏P∈T,idealMarkedLocalFactor η P x w z/idealHighLocalFactor η P.val x w z := by
  let R := fun P : PrimeIdeal=>if P∈T then
    idealMarkedLocalFactor η P x w z/idealHighLocalFactor η P.val x w z else 1
  have heq (P : PrimeIdeal) :
      (∑'b : HighValuation,excludedHighPrimeTerm S η x w z P b)*R P=
      ∑'b : HighValuation,markedLocal T completedValuationMark (excludedHighPrimeTerm S η x w z) P b := by
    by_cases hp : P∈T
    · rw [show ∑'b : HighValuation,ProbeEulerFinsupp.markedLocal T completedValuationMark (excludedHighPrimeTerm S η x w z) P b = if P∈T then idealMarkedLocalFactor η P x w z else idealHighLocalFactor η P.val x w z by
        have he (b : HighValuation) : excludedHighPrimeTerm S η x w z P b=highPrimeTerm η x w z P b := by
          simp only [excludedHighPrimeTerm,excludedHighArray,markedIdealHighSummand,
            highIdealMask_prime_outside S hS.prime P (hT P hp),one_mul,highPrimeTerm]
        simp only [ProbeEulerFinsupp.markedLocal,he]
        by_cases hPT : P∈T
        · grind [markedPrimeTerm_tsum]
        · simp only [ite_eq_right hPT,one_mul]
          exact highPrimeTerm_tsum_eq_localFactor η x w z hx hw hz P,ite_eq_left hp]
      have hu : ∑'b : HighValuation,excludedHighPrimeTerm S η x w z P b =idealHighLocalFactor η P.val x w z := by
        simpa only [excludedHighPrimeTerm,excludedHighArray,ite_eq_right (hT P hp)] using
          excludedHighLocalFactor S hS.prime η x w z hx hw hz P
      grind [source_idealHighLocalFactor_ne_zero]
    · simp only [R,hp,ite_false,mul_one,markedLocal,one_mul]
  exact (show HasProd (fun P : PrimeIdeal=>∑'b : HighValuation, markedLocal T completedValuationMark (excludedHighPrimeTerm S η x w z) P b) (markedIdealHighSeries S (∏P∈T,P.val) η 1 x w z) by
      have hS := hS.prime
      have h0 (P : PrimeIdeal) : excludedHighPrimeTerm S η x w z P 0=1 := by
        exact excludedHighArray_one S hS η x w z
      have hs := (markedIdealHighSummand_summable S 1 η 1 x w z hx hw hz).norm.comp_injective highIdeals_injective
      change Summable (fun v=>‖excludedHighArray S η x w z (highIdeals v)‖) at hs
      simp only [excludedHighArray_prod S hS] at hs
      have he := marked_hasProd T completedValuationMark (excludedHighPrimeTerm S η x w z) h0 hs
        (fun P _ b=>completedValuationMark_norm P b)
      have hsum : ∑'v : PrimeIdeal→₀HighValuation,
          markedArray T completedValuationMark (excludedHighPrimeTerm S η x w z) v =
          markedIdealHighSeries S (∏P∈T,P.val) η 1 x w z := by
        simp only [←markedHighArray_val S hS T η x w z]
        unfold markedIdealHighSeries
        apply highIdeals_injective.tsum_eq (f:=fun a=>
          markedIdealHighSummand S (∏P∈T,P.val) η 1 x w z a.1.1 a.1.2 a.2.1 a.2.2)
        intro a ha
        have hc := bareIdealHighSummand_support η 1 x w z a.1.1 a.1.2 a.2.1 a.2.2 ((mul_ne_zero_iff.mp ha).2)
        let b : (NonzeroIdeal×NonzeroIdeal)× NonzeroIdeal×NonzeroIdeal :=
          ((⟨a.1.1,hc.2.1.1⟩,⟨a.1.2,hc.2.2.1.1⟩),(⟨a.2.1,hc.2.2.2.1.1⟩,⟨a.2.2,hc.2.2.2.2.1⟩))
        refine ⟨highValuationEquiv b,?_⟩
        rw [highIdeals_eq_equiv,highValuationEquiv.symm_apply_apply]
      grind).unique (by
      convert (excludedIdealHighSeries_hasProd S hS.prime η x w z hx hw hz).mul (by
          simpa only [R,Finset.prod_ite_mem,Finset.inter_self] using hasProd_prod_of_ne_finset_one (s:=T) (f:=R) (L:=SummationFilter.unconditional PrimeIdeal) (fun P hP=>ite_eq_right hP)) using 1
      funext P
      exact (heq P).symm)
