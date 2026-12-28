module

public import OAI.NumberTheory.DirichletL.PrimeRows.SelectedAgreement
public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedExclusions

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

def continuedCompensatedRow (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (η : Character) (u : FreeRow)
    (x w z : ℂ) (B q : PrimeIdeal→ℂ) : ℂ :=
  LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
    HeckeOrigin.continued (rowCharacter S hS.prime u) w*
    HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x *
  (continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z*
    ∏P∈T.attach,continuedCompensatedLocal η u P.val
      (outside_prime_supported S hS.bad P.val (hT P.val P.property)) x w z (B P.val) (q P.val))

theorem continuedCompensatedRow_eq_initial (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (η : Character) (u : FreeRow)
    (x w z : ℂ) (B q : PrimeIdeal→ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    continuedCompensatedRow S hS T hT η u x w z B q=spectralCompensatedRow S T η u.val x w z B q := by
  unfold continuedCompensatedRow
  rw [HeckeOrigin.continued_eq _ (by
      intro h
      simp only [h,Complex.zero_re] at hw
      linarith) (by
      intro h
      simp only [h,Complex.one_re] at hw
      linarith),HeckeReciprocal.reciprocal_eq_inv _ (by
      intro h
      simp only [h,Complex.zero_re] at hx
      linarith) (by
      intro h
      simp only [h,Complex.one_re] at hx
      linarith),
    continuedCorrection_eq_initial (markExclusions S T) (markedSourceExclusions S hS T) η u x w z hx hw hz]
  simp_rw [continuedCompensatedLocal_eq_initial η u _ _ x w z _ _ hx hw hz]
  rw [Finset.prod_attach T (fun P=>compensatedLocalCorrection η u P x w z (B P) (q P)),spectralCompensatedRow_original_L_factorization S hS.prime hS.bad T hT η u x w z B q hx hw hz,
    div_eq_mul_inv]

theorem continuedCompensatedRow_eq_indexed {K : ℕ}
    (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (P : Fin K→PrimeIdeal) (hP : Function.Injective P) (hPS : ∀i,(P i).val∉S)
    (η : Character) (u : FreeRow) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    let hT : ∀Q∈Finset.univ.image P,Q.val∉S := by
      grind
    continuedCompensatedRow S hS (Finset.univ.image P) hT η u x w z
      (fun Q=>star (idealCoeff η Q.val)*(Q.val.absNorm:ℂ)^x)
      (fun Q=>(Q.val.absNorm:ℂ)^(-w))=
      indexedCompensatedHigh η S (fun i=>CompletedGauss.primaryGenerator (P i).val) u.val x w z := by
  dsimp only
  rw [continuedCompensatedRow_eq_initial _ _ _ _ _ _ _ _ _ _ _ hx hw hz,
    show indexedCompensatedHigh η S (fun i=>CompletedGauss.primaryGenerator (P i).val) u.val x w z= spectralCompensatedRow S (Finset.univ.image P) η u.val x w z (fun Q=>star (idealCoeff η Q.val)*(Q.val.absNorm:ℂ)^x) (fun Q=>(Q.val.absNorm:ℂ)^(-w)) by
        have hs := (fun i=>outside_prime_supported S hS.bad (P i) (hPS i))
        unfold indexedCompensatedHigh spectralCompensatedRow
        rw [Finset.powerset_image,Finset.sum_image (Finset.image_injective hP).injOn]
        apply Finset.sum_congr rfl
        intro J hJ
        rw [Finset.card_image_of_injective J hP,←Finset.image_sdiff _ _ hP]
        simp only [Finset.prod_image hP.injOn]
        have hnorm (i : Fin K) : (elementNorm (CompletedGauss.primaryGenerator (P i).val):ℂ)=
            ((P i).val.absNorm:ℂ) := by
          rw [primaryTuple_norm (P i) (hs i)]
          norm_cast
        have hc (i : Fin K) : elementCoeff η (CompletedGauss.primaryGenerator (P i).val)=
            idealCoeff η (P i).val := targetMonoid_primaryGenerator η (P i).val (hs i)
        simp only [tupleIndexedCoefficient,hnorm,hc,span_tupleProduct,
          span_primaryGenerator_of_supported _ (hs _)]]
