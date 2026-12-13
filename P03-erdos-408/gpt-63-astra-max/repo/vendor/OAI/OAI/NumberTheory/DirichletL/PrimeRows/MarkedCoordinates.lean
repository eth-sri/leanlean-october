module

public import OAI.NumberTheory.DirichletL.PrimeRows.FiniteNormalization
public import OAI.NumberTheory.DirichletL.Detector.TuplePrime
public import OAI.NumberTheory.DirichletL.PrimeRows.Continuation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily ProbePhysical ProbeEulerFinsupp

section
variable (S : HeckeIdeals)

theorem markedRowSeries_subset_replacement (hS : ∀P∈S,Prime P)
    (T J : Finset PrimeIdeal) (hJ : J⊆T) (hT : ∀P∈T,P.val∉S)
    (η : Character) (u : HeckeO) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    markedIdealHighSeries S (∏P∈T\J,P.val) η u x w z=
      markedIdealHighSeries (markExclusions S T) 1 η u x w z*
        (∏P∈T\J,idealRowMarkedLocalFactor η u P x w z)*
        (∏P∈J,idealRowHighLocalFactor η u P.val x w z) := by
  let A := fun P : PrimeIdeal=>if P∈T\J then idealRowMarkedLocalFactor η u P x w z else 1
  let B := fun P : PrimeIdeal=>if P∈J then idealRowHighLocalFactor η u P.val x w z else 1
  have hA : HasProd A <| ∏P∈T\J,idealRowMarkedLocalFactor η u P x w z := by
    simpa only [A,Finset.prod_ite_mem,Finset.inter_self] using (hasProd_prod_of_ne_finset_one (s:=T\J) (f:=A)
      (L:=SummationFilter.unconditional PrimeIdeal) fun P hP=>ite_eq_right hP)
  have he := excludedIdealHighSeries_row_hasProd (markExclusions S T)
    (markExclusions_prime S hS T) η u x w z hx hw hz |>.mul hA |>.mul <| by
      have hh := hasProd_prod_of_ne_finset_one (s:=J) (f:=B)
        (L:=SummationFilter.unconditional PrimeIdeal) fun P hP=>ite_eq_right hP
      simpa only [B,Finset.prod_ite_mem,Finset.inter_self] using hh
  have heq (P : PrimeIdeal) :
      (∑'b : HighValuation,markedIdealHighSummand (markExclusions S T) 1 η u x w z
        (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2))*A P*B P=
      ∑'b : HighValuation,markedLocal (T\J) completedValuationMark
        (excludedRowPrimeTerm S η u x w z) P b := by
    rw [excludedRowHighLocalFactor _ (markExclusions_prime S hS T) η u x w z hx hw hz]
    by_cases hPJ : P∈J
    · have hPT := hJ hPJ
      have hPA : P∉T\J := by simp only [Finset.mem_sdiff]; tauto
      rw [ite_eq_left <| mem_markExclusions S T P |>.mpr <| Or.inr hPT,
        selectedRowLocal_outside S hS (T\J) η u P (hT P hPT) x w z hx hw hz,ite_eq_right hPA]
      simp only [A,B,ite_eq_right hPA,ite_eq_left hPJ,one_mul]
    · by_cases hPT : P∈T
      · have hPA := Finset.mem_sdiff.mpr ⟨hPT,hPJ⟩
        rw [ite_eq_left <| mem_markExclusions S T P |>.mpr <| Or.inr hPT,
          selectedRowLocal_outside S hS (T\J) η u P (hT P hPT) x w z hx hw hz,ite_eq_left hPA]
        simp only [A,B,ite_eq_left hPA,ite_eq_right hPJ,one_mul,mul_one]
      · simp only [A,B,ite_eq_right fun h=>hPT (Finset.mem_sdiff.mp h).1,ite_eq_right hPJ,mul_one,markedLocal,one_mul]
        change _=∑'b : HighValuation,markedIdealHighSummand S 1 η u x w z
          (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)
        rw [excludedRowHighLocalFactor S hS η u x w z hx hw hz]
        simp only [mem_markExclusions,hPT,or_false]
  apply markedRowSeries_hasProd S hS (T\J) η u x w z hx hw hz |>.unique
  convert he using 1
  funext P
  exact heq P |>.symm

variable (hS : ∀P∈S,Prime P) (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (η : Character) (u : HeckeO)
  (x w z : ℂ) (B q : PrimeIdeal→ℂ)

def spectralCompensatedRow : ℂ :=
  ∑J∈T.powerset,(-1:ℂ)^J.card*(∏P∈J,q P)*(∏P∈T\J,B P)*
    markedIdealHighSeries S (∏P∈T\J,P.val) η u x w z

include hS hT in
theorem spectralCompensatedRow_eq_product
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    spectralCompensatedRow S T η u x w z B q=
      markedIdealHighSeries (markExclusions S T) 1 η u x w z*
        ∏P∈T,(B P*idealRowMarkedLocalFactor η u P x w z-
          q P*idealRowHighLocalFactor η u P.val x w z) := by
  rw [spectralCompensatedRow,Finset.prod_sub,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [markedRowSeries_subset_replacement S hS T J (Finset.mem_powerset.mp hJ) hT η u x w z hx hw hz]
  simp only [Finset.prod_mul_distrib]
  ring

end

theorem indexedCompensatedHigh_eq_spectral {K : ℕ} (η : Character) (S : HeckeIdeals)
    (P : Fin K→PrimeIdeal) (hP : Function.Injective P)
    (hs : ∀i,CanonicalQuadraticSieve.Supported (P i).val) (u : HeckeO) (x w z : ℂ) :
    indexedCompensatedHigh η S (fun i=>CompletedGauss.primaryGenerator (P i).val) u x w z=
      spectralCompensatedRow S (Finset.univ.image P) η u x w z
        (fun Q=>star (idealCoeff η Q.val)*(Q.val.absNorm:ℂ)^x)
        (fun Q=>(Q.val.absNorm:ℂ)^(-w)) := by
  unfold indexedCompensatedHigh spectralCompensatedRow
  rw [Finset.powerset_image,Finset.sum_image (Finset.image_injective hP).injOn]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.card_image_of_injective J hP,←Finset.image_sdiff _ _ hP]
  simp only [Finset.prod_image hP.injOn]
  have hnorm (i : Fin K) : (elementNorm <| CompletedGauss.primaryGenerator (P i).val:ℂ)=
      (P i |>.val.absNorm:ℂ) := by
    rw [primaryTuple_norm (P i) <| hs i]
    norm_cast
  have hc (i : Fin K) : elementCoeff η (CompletedGauss.primaryGenerator (P i).val)=
      idealCoeff η (P i).val := targetMonoid_primaryGenerator η (P i).val <| hs i
  simp only [tupleIndexedCoefficient,hnorm,hc,span_tupleProduct,
    span_primaryGenerator_of_supported _ <| hs _]

open HeckeInverseAmplification

section
variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z B q : ℂ)

def compensatedLocalCorrection : ℂ :=
  B*markedLocalCorrection η u P x w z-q*localCorrection η u P x w z

theorem compensatedLocalCorrection_eq_raw :
    compensatedLocalCorrection η u P x w z B q=
      (B*idealRowMarkedLocalFactor η u.val P x w z-q*idealRowHighLocalFactor η u.val P.val x w z)*
        localNormalization η u P x w z := by
  rw [compensatedLocalCorrection,markedLocalCorrection,localCorrection_eq_normalization]
  ring

end

theorem spectralCompensatedRow_original_L_factorization
    (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (η : Character) (u : FreeRow)
    (x w z : ℂ) (B q : PrimeIdeal→ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    spectralCompensatedRow S T η u.val x w z B q=
      LFunction (fixedSourcePrincipal S hS) (6*z)*LFunction (rowCharacter S hS u) w/
        LFunction (targetRow η u |>.excludePrimes S hS) x*
      (globalCorrection (markExclusions S T) η u x w z*
        ∏P∈T,compensatedLocalCorrection η u P x w z (B P) (q P)) := by
  have hx1 : 1<x.re := by linarith
  have hw1 : 1<w.re := by linarith
  have hz1 : 1<(6*z).re := by norm_num [Complex.mul_re];linarith
  have hZ := LFunction_ne_zero_of_one_lt_re (fixedSourcePrincipal S hS) hz1
  have hW := LFunction_ne_zero_of_one_lt_re (rowCharacter S hS u) hw1
  have hD := LFunction_ne_zero_of_one_lt_re (targetRow η u |>.excludePrimes S hS) hx1
  have hn := finite_replacement_normalized S hS hbad T hT η u x w z
    (fun P=>B P*idealRowMarkedLocalFactor η u.val P x w z-q P*idealRowHighLocalFactor η u.val P.val x w z)
    hx hw hz
  simp_rw [←compensatedLocalCorrection_eq_raw] at hn
  rw [←spectralCompensatedRow_eq_product S hS T hT η u.val x w z B q hx hw hz] at hn
  rw [←hn,globalNormalization]
  field_simp

open ProbeEuler ProbeRow CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val) (x w z : ℂ)

def continuedMarkedLocal : ℂ :=
  let p := primaryGenerator P.val
  let hp := supported_primeGenerator_prime P hs
  let : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let hsp : Supported ⟮p⟯ := (span_primaryGenerator_of_supported P.val hs).symm ▸ hs
  let hg := supported_prime_data p hp hsp |>.1
  rowClosedMarked p hp hg (targetMonoid η p) (actualACube η p)
    ((P.val.absNorm:ℂ)^(-x)) ((P.val.absNorm:ℂ)^(-w)) (coordV P.val.absNorm z)
    (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ <| unitPart u p hp)
    (multiplicity p u.val)

theorem idealRowMarkedLocalFactor_eq_source :
    let p := primaryGenerator P.val
    let hp := supported_primeGenerator_prime P hs
    let : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    let hsp : Supported ⟮p⟯ := (span_primaryGenerator_of_supported P.val hs).symm ▸ hs
    let hg := supported_prime_data p hp hsp |>.1
    idealRowMarkedLocalFactor η u.val P x w z=
      rowMarkedSeries p hp hg (targetMonoid η p) (actualACube η p)
        ((P.val.absNorm:ℂ)^(-x)) ((P.val.absNorm:ℂ)^(-w)) (coordV P.val.absNorm z)
        (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ <| unitPart u p hp)
        (multiplicity p u.val) := by
  dsimp only
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hprimary := primaryGenerator_spec P.val (supported_primaryGenerator_ne_zero P.val hs) |>.2
  unfold idealRowMarkedLocalFactor rowMarkedSeries rowInner
  apply Finset.sum_congr rfl
  intro e he
  apply tsum_congr
  intro l
  apply tsum_congr
  intro k
  apply tsum_congr
  intro m
  change completedValuationMark P ((e.val,l),(k,m))*bareIdealHighSummand η u.val x w z
    (P.val^e.val) (P.val^l) (P.val^k) (P.val^m)=_
  have ht := bareIdealHighSummand_row_at_prime η p hp hg.1 hg.2 hprimary hsp
    (unitPart u p hp) (unitPart_coprime u p hp) (multiplicity p u.val) e.val l k m (by omega) x w z
  rw [←canonical_decomposition u p hp |>.1] at ht
  conv_lhs at ht => rw [hspan]
  rw [ht]
  by_cases hzero : e.val+3*l=0
  · simp only [completedValuationMark,hzero,ne_eq,not_true_eq_false,ite_false,zero_mul,
      rowMarkedTerm,ite_true]
  · simp only [completedValuationMark,hzero,ne_eq,not_false_eq_true,ite_true,one_mul]
    simpa only [hspan] using sourceRowTerm_pos p hp hg.1 (targetMonoid η p) (actualACube η p)
      (actualSextic ⟮p⟯ hg.1 <| Ideal.Quotient.mk _ <| unitPart u p hp) x w z
      (multiplicity p u.val) e.val l k m hzero

theorem continuedMarkedLocal_eq_initial
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    continuedMarkedLocal η u P hs x w z=idealRowMarkedLocalFactor η u.val P x w z := by
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hρ := actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 <| unitPart_coprime u p hp
  have hgeom := row_initial_geometric η p hp hg.1 hg.2 (unitPart u p hp)
    (unitPart_coprime u p hp) x w z hx hw hz
  have hQ0 :=
    HeckeDyadic.norm_pos ⟨⟮p⟯,Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero⟩
  have he := evenRatio_eq_coordR 𝒩 ⟮p⟯ hQ0 (actualACube η p) x z
  simp only [Complex.ofReal_natCast] at he
  have hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) (actualACube η p)
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) <| coordV (Ideal.absNorm ⟮p⟯) z‖<1 := by
    rw [he]
    exact hgeom.2.1
  rw [idealRowMarkedLocalFactor_eq_source η u P hs x w z]
  unfold continuedMarkedLocal
  symm
  simpa only [hspan] using rowMarkedSeries_eq_closed p hp hg.1 hg.2 (targetMonoid η p)
    (actualACube η p) ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
    ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
    _ hρ hgeom.1 hR (multiplicity p u.val) <| multiplicity_lt_six u p hp

end OAI.SevenEighths.ProbeHighRowFamily
