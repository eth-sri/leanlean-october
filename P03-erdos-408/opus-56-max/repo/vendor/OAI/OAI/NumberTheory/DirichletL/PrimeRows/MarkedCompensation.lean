module

public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedSubset
public import OAI.NumberTheory.DirichletL.PrimeRows.FiniteNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

def compensatedLocalCorrection (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (x w z B q : ℂ) : ℂ :=
  B*markedLocalCorrection η u P x w z-q*localCorrection η u P x w z

theorem compensatedLocalCorrection_eq_raw (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (x w z B q : ℂ) :
    compensatedLocalCorrection η u P x w z B q=
      (B*idealRowMarkedLocalFactor η u.val P x w z-q*idealRowHighLocalFactor η u.val P.val x w z)*
        localNormalization η u P x w z := by
  rw [compensatedLocalCorrection,markedLocalCorrection,localCorrection_eq_normalization]
  ring

theorem spectralCompensatedRow_original_L_factorization
    (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (η : Character) (u : FreeRow)
    (x w z : ℂ) (B q : PrimeIdeal→ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    spectralCompensatedRow S T η u.val x w z B q=
      LFunction (fixedSourcePrincipal S hS) (6*z)*LFunction (rowCharacter S hS u) w/
        LFunction ((targetRow η u).excludePrimes S hS) x *
      (globalCorrection (markExclusions S T) η u x w z*
        ∏P∈T,compensatedLocalCorrection η u P x w z (B P) (q P)) := by
  have hx1 : 1<x.re := by linarith
  have hZ := LFunction_ne_zero_of_one_lt_re (fixedSourcePrincipal S hS) (show 1<(6*z).re by
      norm_num [Complex.mul_re]
      linarith)
  have hW := LFunction_ne_zero_of_one_lt_re (rowCharacter S hS u) (show 1<w.re by linarith)
  have hD := LFunction_ne_zero_of_one_lt_re ((targetRow η u).excludePrimes S hS) hx1
  have hn := show (markedIdealHighSeries (markExclusions S T) 1 η u.val x w z*∏P∈T,(fun P=>B P*idealRowMarkedLocalFactor η u.val P x w z-q P*idealRowHighLocalFactor η u.val P.val x w z) P)* globalNormalization S hS η u x w z= globalCorrection (markExclusions S T) η u x w z* ∏P∈T,(fun P=>B P*idealRowMarkedLocalFactor η u.val P x w z-q P*idealRowHighLocalFactor η u.val P.val x w z) P*localNormalization η u P x w z by
      rw [show globalNormalization S hS η u x w z= globalNormalization (markExclusions S T) (markExclusions_prime S hS T) η u x w z* ∏P∈T,localNormalization η u P x w z by
          have hx : 1<x.re := (by linarith)
          have hw : 1<w.re := (by linarith)
          have hz : 1<(6*z).re := (by
                norm_num [Complex.mul_re]
                linarith)
          let R := fun P=>if P∈T then localNormalization η u P x w z else 1
          apply (localNormalization_hasProd S hS hbad η u x w z hx hw hz).unique
          convert (localNormalization_hasProd (markExclusions S T) (markExclusions_prime S hS T)
                (hbad.trans Finset.subset_union_left) η u x w z hx hw hz).mul (show HasProd R (∏P∈T,localNormalization η u P x w z) by
              have hh := hasProd_prod_of_ne_finset_one (s:=T) (f:=R)
                (L:=SummationFilter.unconditional PrimeIdeal) (fun P hP=>ite_eq_right hP)
              simpa only [R,Finset.prod_ite_mem,Finset.inter_self] using hh) using 1
          · funext P
            by_cases hP : P∈T
            · simp only [ite_eq_right (hT P hP),mem_markExclusions,hP,or_true,ite_true,R,ite_eq_left hP,one_mul]
            · simp only [mem_markExclusions,hP,or_false,R,ite_eq_right hP,mul_one]
          · rfl,
        globalCorrection,(localCorrection_hasProd (markExclusions S T) (markExclusions_prime S hS T)
          (hbad.trans Finset.subset_union_left) η u x w z hx hw hz).tprod_eq,
        Finset.prod_mul_distrib,globalNormalization]
      ring
  simp_rw [←compensatedLocalCorrection_eq_raw] at hn
  rw [← show spectralCompensatedRow S T η u.val x w z B q= markedIdealHighSeries (markExclusions S T) 1 η u.val x w z* ∏P∈T,(B P*idealRowMarkedLocalFactor η u.val P x w z- q P*idealRowHighLocalFactor η u.val P.val x w z) by
      rw [spectralCompensatedRow,Finset.prod_sub,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [show markedIdealHighSeries S (∏P∈T\J,P.val) η u.val x w z= markedIdealHighSeries (markExclusions S T) 1 η u.val x w z* (∏P∈T\J,idealRowMarkedLocalFactor η u.val P x w z)* ∏P∈J,idealRowHighLocalFactor η u.val P.val x w z by
          let A := fun P=>if P∈T\J then idealRowMarkedLocalFactor η u.val P x w z else 1
          let B := fun P=>if P∈J then idealRowHighLocalFactor η u.val P.val x w z else 1
          have he := ((excludedIdealHighSeries_row_hasProd (markExclusions S T)
            (markExclusions_prime S hS T) η u.val x w z hx hw hz).mul (by
                have hh := hasProd_prod_of_ne_finset_one (s:=T\J) (f:=A)
                  (L:=SummationFilter.unconditional PrimeIdeal) (fun P hP=>ite_eq_right hP)
                simpa only [A,Finset.prod_ite_mem,Finset.inter_self] using hh)).mul (by
                have hh := hasProd_prod_of_ne_finset_one (s:=J) (f:=B)
                  (L:=SummationFilter.unconditional PrimeIdeal) (fun P hP=>ite_eq_right hP)
                simpa only [B,Finset.prod_ite_mem,Finset.inter_self] using hh)
          have heq (P : PrimeIdeal) :
              (∑'b : HighValuation,markedIdealHighSummand (markExclusions S T) 1 η u.val x w z
                (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2))*A P *B P=
              ∑'b : HighValuation,OAI.SevenEighths.ProbeEulerFinsupp.markedLocal (T\J) completedValuationMark
                (excludedRowPrimeTerm S η u.val x w z) P b := by
            rw [excludedRowHighLocalFactor _ (markExclusions_prime S hS T) η u.val x w z hx hw hz]
            by_cases hPJ : P∈J
            · have hPT := (Finset.mem_powerset.mp hJ) hPJ
              rw [ite_eq_left ((mem_markExclusions S T P).mpr (Or.inr hPT)),
                selectedRowLocal_outside S hS (T\J) η u.val P (hT P hPT) x w z hx hw hz,ite_eq_right (by grind)]
              grind
            · by_cases hPT : P∈T
              · rw [ite_eq_left ((mem_markExclusions S T P).mpr (Or.inr hPT)),
                  selectedRowLocal_outside S hS (T\J) η u.val P (hT P hPT) x w z hx hw hz,ite_eq_left (by grind)]
                grind
              · simp only [A,B,ite_eq_right (show P∉T\J by grind),ite_eq_right hPJ,mul_one,OAI.SevenEighths.ProbeEulerFinsupp.markedLocal,one_mul]
                change _=∑'b : HighValuation,markedIdealHighSummand S 1 η u.val x w z
                  (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)
                rw [excludedRowHighLocalFactor S hS η u.val x w z hx hw hz]
                simp only [mem_markExclusions,hPT,or_false]
          apply (show HasProd (fun P : PrimeIdeal=>∑'b : HighValuation, OAI.SevenEighths.ProbeEulerFinsupp.markedLocal (T\J) completedValuationMark (excludedRowPrimeTerm S η u.val x w z) P b) (markedIdealHighSeries S (∏P∈ T\J,P.val) η u.val x w z) by
              have h0 (P : PrimeIdeal) : excludedRowPrimeTerm S η u.val x w z P 0=1 := by
                exact excludedRowArray_one S hS η u.val x w z
              have hs := (markedIdealHighSummand_summable S 1 η u.val x w z hx hw hz).norm.comp_injective highIdeals_injective
              change Summable (fun v=>‖excludedRowArray S η u.val x w z (highIdeals v)‖) at hs
              simp only [excludedRowArray_prod S hS] at hs
              have he := OAI.SevenEighths.ProbeEulerFinsupp.marked_hasProd (T\J) completedValuationMark (excludedRowPrimeTerm S η u.val x w z) h0 hs
                (fun P _ b=>completedValuationMark_norm P b)
              have hsum : ∑'v : PrimeIdeal→₀HighValuation,
                  OAI.SevenEighths.ProbeEulerFinsupp.markedArray (T\J) completedValuationMark (excludedRowPrimeTerm S η u.val x w z) v =
                  markedIdealHighSeries S (∏P∈ T\J,P.val) η u.val x w z := by
                simp only [←markedRowArray_val S hS (T\J) η u.val x w z]
                unfold markedIdealHighSeries
                apply highIdeals_injective.tsum_eq (f:=fun a=>
                  markedIdealHighSummand S (∏P∈ T\J,P.val) η u.val x w z a.1.1 a.1.2 a.2.1 a.2.2)
                intro a ha
                have hc := bareIdealHighSummand_support η u.val x w z a.1.1 a.1.2 a.2.1 a.2.2 ((mul_ne_zero_iff.mp ha).2)
                let b : (OAI.SevenEighths.ProbePhysical.NonzeroIdeal×OAI.SevenEighths.ProbePhysical.NonzeroIdeal)× OAI.SevenEighths.ProbePhysical.NonzeroIdeal×OAI.SevenEighths.ProbePhysical.NonzeroIdeal :=
                  ((⟨a.1.1,hc.2.1.1⟩,⟨a.1.2,hc.2.2.1.1⟩),(⟨a.2.1,hc.2.2.2.1.1⟩,⟨a.2.2,hc.2.2.2.2.1⟩))
                refine ⟨highValuationEquiv b,?_⟩
                rw [highIdeals_eq_equiv,highValuationEquiv.symm_apply_apply]
              grind).unique
          grind]
      simp only [Finset.prod_mul_distrib]
      ring] at hn
  rw [←hn,globalNormalization]
  field_simp
