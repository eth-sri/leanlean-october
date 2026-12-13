module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsEuler
public import OAI.NumberTheory.DirichletL.Detector.HighExcludedLocal
public import OAI.NumberTheory.DirichletL.Detector.LocalUnitFrequency
public import OAI.NumberTheory.DirichletL.Detector.HighRowsSeries

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic

theorem excludedIdealHighSeries_row_hasProd (S : EisIdeals) (hS : ∀P∈S,Prime P)
    (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    HasProd (fun P : PrimeIdeal=>∑' b : HighValuation,
      markedIdealHighSummand S 1 η u x w z (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2))
      <| markedIdealHighSeries S 1 η u x w z := by
  apply highArray_hasProd fun a =>markedIdealHighSummand S 1 η u x w z a.1.1 a.1.2 a.2.1 a.2.2
  · simp only [Prod.fst_one,Prod.snd_one,markedIdealHighSummand,
      highIdealMask_unmarked_one S hS,bareIdealHighSummand_row_one,one_mul]
  · intro a b hc
    simp only [Prod.fst_mul,Prod.snd_mul,markedIdealHighSummand,
      highIdealMask_unmarked_mul S hS a b,
      bareIdealHighSummand_row_mul η u x w z _ _ _ _ _ _ _ _ hc]
    ring
  · intro a ha
    have hs := bareIdealHighSummand_support η u x w z a.1.1 a.1.2 a.2.1 a.2.2 (mul_ne_zero_iff.mp ha).2
    exact ⟨hs.2.1.1,hs.2.2.1.1,hs.2.2.2.1.1,hs.2.2.2.2.1⟩
  · exact markedIdealHighSummand_summable S 1 η u x w z hx hw hz |>.norm

section
variable (η : HeckeFamily.Character) (u : Eis)

def rowHighPrimeTerm (x w z : ℂ)
    (P : PrimeIdeal) (b : HighValuation) : ℂ :=
  bareIdealHighSummand η u x w z (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) <| P.val^b.2.2

def idealRowHighLocalFactor (P : EisIdeal) (x w z : ℂ) : ℂ :=
  ∑ e : Fin 2, ∑' l : ℕ, ∑' k : ℕ, ∑' m : ℕ,
    bareIdealHighSummand η u x w z (P^e.val) (P^l) (P^k) (P^m)

variable (x w z : ℂ)

lemma rowHighPrimeTerm_summable_norm
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P : PrimeIdeal) :
    Summable (‖rowHighPrimeTerm η u x w z P ·‖) := by
  simpa only [Function.comp_def,highIdeals_single,rowHighPrimeTerm] using (bareIdealHighSummand_summable η u x w z hx hw hz |>.norm.comp_injective
    highIdeals_injective |>.comp_injective <| Finsupp.single_injective P)

lemma rowHighPrimeTerm_zero_of_two_le
    (P : PrimeIdeal) (e l k m : ℕ) (he : 2≤e) :
    rowHighPrimeTerm η u x w z P ((e,l),(k,m))=0 := by
  by_contra hn
  have hc := bareIdealHighSummand_support η u x w z (P.val^e) (P.val^l) (P.val^k) (P.val^m) hn |>.1.eq_zero_or_one_of_pow_of_not_isUnit P.property.not_isUnit
  omega

theorem rowHighPrimeTerm_tsum_eq_localFactor
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P : PrimeIdeal) :
    (∑' b : HighValuation,rowHighPrimeTerm η u x w z P b)=
      idealRowHighLocalFactor η u P.val x w z := by
  have hs := rowHighPrimeTerm_summable_norm η u x w z hx hw hz P |>.of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) :=
    hs.prod_factor (e,l) |>.tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) fun e he=>by
    simp only [rowHighPrimeTerm_zero_of_two_le η u x w z P e _ _ _ <| Nat.le_of_not_gt <| by simpa only [Finset.mem_range] using he,tsum_zero],
    ←Fin.sum_univ_eq_sum_range]
  rfl

end

variable (S : EisIdeals) (hS : ∀P∈S,Prime P) (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)
  (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re)
include hS hx hw hz

theorem excludedRowHighLocalFactor (P : PrimeIdeal) :
    (∑' b : HighValuation,markedIdealHighSummand S 1 η u x w z
      (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)) =
      if P.val∈S then 1 else idealRowHighLocalFactor η u P.val x w z := by
  by_cases hP : P.val∈S
  · rw [ite_eq_left hP]
    have he (b : HighValuation) : markedIdealHighSummand S 1 η u x w z
        (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)=if b=0 then 1 else 0 := by
      rw [markedIdealHighSummand,highIdealMask_prime_inside S hS P hP b]
      by_cases hb : b=0
      · subst b
        norm_num
      · simp only [ite_eq_right hb,zero_mul]
    simp only [he,tsum_ite_eq]
  · rw [ite_eq_right hP]
    simp only [markedIdealHighSummand,highIdealMask_prime_outside S hS P hP,one_mul]
    apply rowHighPrimeTerm_tsum_eq_localFactor <;> assumption

theorem excludedIdealHighSeries_row_hasProd_outside :
    HasProd (fun P : {P : PrimeIdeal // P.val∉S}=>idealRowHighLocalFactor η u P.val.val x w z)
      <| markedIdealHighSeries S 1 η u x w z := by
  have h := excludedIdealHighSeries_row_hasProd S hS η u x w z hx hw hz
  simp only [excludedRowHighLocalFactor S hS η u x w z hx hw hz] at h
  apply hasProd_subtype_iff_mulIndicator
    (s:={P : PrimeIdeal | P.val∉S})
    (f:=fun P : PrimeIdeal=>idealRowHighLocalFactor η u P.val x w z) |>.mpr
  convert h using 1
  funext P
  simp only [Set.mulIndicator,Set.mem_ofPred_eq]
  split_ifs <;> simp_all

end OAI.SevenEighths.ProbePhysical

namespace OAI
open scoped Classical

namespace SevenEighths.ProbeEuler
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower

variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (eta a rho x w z : ℂ) (j e l k m : ℕ)

def sourceRowTerm : ℂ :=
  rho^k/rho^(e+3*l)*sourceWeightedScalar (Ideal.absNorm ⟮p⟯) eta a
    (localGamma p hp.ne_zero hg 1) (star <| localGamma p hp.ne_zero hg 3)
    (actualSextic ⟮p⟯ hg <| -1) x w z
    (sourceScalar p hp hg (e+3*l) k <| j+6*m) e l k m

theorem sourceRowTerm_pos (ht : e+3*l≠0) :
    sourceRowTerm p hp hg eta a rho x w z j e l k m=
      rowMarkedTerm p hp hg eta a ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z)
        rho j e l k m := by
  unfold sourceRowTerm
  rw [sourceWeightedScalar_actual p hp hg]
  simp only [rowMarkedTerm,rowWeightedScalar,sourceScalar,ite_eq_right ht,coordV,Complex.ofReal_natCast]

end SevenEighths.ProbeEuler

namespace SevenEighths.ProbePhysical
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve
open ConcretePrimeRowBridge ProbeEuler ProbePrimePower ProbeRow

variable (η : HeckeFamily.Character)

theorem bareSourceCoefficient_unit_frequency
    (I : EisIdeal) (hI : primaryGenerator I≠0) (A s : Eis)
    (hA : Supported ⟮A⟯) (hs : Supported ⟮s⟯)
    (b H : Eis) (hcop : IsCoprime b <| A*s) :
    bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) (b*H)=
      (idealRowHom b ⟮A⟯)⁻¹*idealRowHom b ⟮s⟯*
        bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) H := by
  unfold bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  rw [bareCongruenceCoefficient_unit_frequency A s hA hs b H hcop]
  ring

variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]

section
variable (hg : goodLambda∉⟮p⟯) (hchar : ringChar (Eis ⧸ ⟮p⟯)≠2)
  (hprimary : goodLambda^2∣p-1) (hs : Supported ⟮p⟯) (b : Eis) (hb : IsCoprime b p)
include hchar hprimary hs hb

theorem bareSourceCoefficient_row_prime_formula
    (e l k j : ℕ) (he : e≤1) (hI : primaryGenerator ⟮p^e⟯≠0) :
    bareSourceCoefficient η ⟮p^e⟯ hI (p^(e+3*l)) (p^k)
      (pow_ne_zero _ hp.ne_zero) (b*p^j)=
    ((actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b)^k /
      (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b)^(e+3*l)) *
    ((-1:ℂ)^e * ((localGamma p hp.ne_zero hg 1)⁻¹)^e * (targetMonoid η p)^e *
      (star (FiniteGaussPhase.angularFactor p)^3 * (targetMonoid η p)^3 *
        star (localGamma p hp.ne_zero hg 3))^l *
      (actualSextic ⟮p⟯ hg <| -1)^((e+3*l)*k+e*l+l.choose 2) *
      sourceScalar p hp hg (e+3*l) k j) := by
  rw [bareSourceCoefficient_unit_frequency η _ hI _ _
    (supported_element_power p hs _) (supported_element_power p hs _) b _
    <| hb.pow_right.mul_right hb.pow_right,
    bareSourceCoefficient_prime_formula η p hp hg hchar hprimary hs e l k j he hI,
    idealRowHom_prime_power_value p b hg,idealRowHom_prime_power_value p b hg]
  ring

theorem bareSourceCoefficient_row_weighted_prime (j e l k m : ℕ) (he : e≤1)
    (hI : primaryGenerator ⟮p^e⟯≠0) (x w z : ℂ) :
    bareSourceCoefficient η ⟮p^e⟯ hI (p^(e+3*l)) (p^k)
      (pow_ne_zero _ hp.ne_zero) (b*p^(j+6*m)) *
      (Ideal.absNorm ⟮p⟯:ℂ)^(-(x+1/2)*(e:ℂ)-(1+3*x)*(l:ℂ)-w*(k:ℂ)-6*z*(m:ℂ)) =
    sourceRowTerm p hp hg (targetMonoid η p) (actualACube η p)
      (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b) x w z j e l k m := by
  rw [bareSourceCoefficient_row_prime_formula η p hp hg hchar hprimary hs b hb e l k (j+6*m) he hI]
  unfold sourceRowTerm sourceWeightedScalar
  simp only [zpow_neg,zpow_natCast,←inv_pow,Complex.ofReal_natCast]
  have hpdiag := source_signed_phase
    (actualACube η p*star (localGamma p hp.ne_zero hg 3))
    (actualSextic ⟮p⟯ hg <| -1) (actualSextic_neg_one_sq _ hg) e l k
  simp only [localCubePhase] at hpdiag
  have ha : actualACube η p=
      star (FiniteGaussPhase.angularFactor p)^3*targetMonoid η p^3 := rfl
  grind

end

theorem bareIdealHighCoefficient_row_at_prime (hprimary : goodLambda^2∣p-1)
    (hs : Supported ⟮p⟯) (u : Eis) (e l k m : ℕ) (he : e≤1) :
    bareIdealHighCoefficient η u (⟮p⟯^e) (⟮p⟯^l)
      (⟮p⟯^k) (⟮p⟯^m) =
    bareSourceCoefficient η ⟮p^e⟯
      (by rw [← Ideal.span_singleton_pow,primaryGenerator_prime_power p hp.ne_zero hprimary e];
          exact pow_ne_zero _ hp.ne_zero)
      (p^(e+3*l)) (p^k) (pow_ne_zero _ hp.ne_zero) (u*p^(6*m)) := by
  have hguard : Squarefree (⟮p⟯^e) ∧ Supported (⟮p⟯^e) ∧
      Supported (⟮p⟯^l) ∧ Supported (⟮p⟯^k) ∧ Supported (⟮p⟯^m) :=
    ⟨prime_power_small_squarefree p hp e he,supported_pow hs e,supported_pow hs l,supported_pow hs k,supported_pow hs m⟩
  unfold bareIdealHighCoefficient
  rw [dite_eq_left hguard]
  simp only [primaryGenerator_prime_power p hp.ne_zero hprimary]
  have hA : p^e*(p^l)^3=p^(e+3*l) := by rw [←pow_mul,Nat.mul_comm l 3,←pow_add]
  simp only [hA,show (p^m)^6=p^(6*m) by rw [←pow_mul,Nat.mul_comm m 6],Ideal.span_singleton_pow]

variable (hg : goodLambda∉⟮p⟯) (hchar : ringChar (Eis ⧸ ⟮p⟯)≠2)
  (hprimary : goodLambda^2∣p-1) (hs : Supported ⟮p⟯) (b : Eis) (hb : IsCoprime b p)
include hchar hprimary hs hb

theorem bareIdealHighSummand_row_at_prime
    (j e l k m : ℕ) (he : e≤1) (x w z : ℂ) :
    bareIdealHighSummand η (b*p^j) x w z (⟮p⟯^e) (⟮p⟯^l)
      (⟮p⟯^k) (⟮p⟯^m)=
      sourceRowTerm p hp hg (targetMonoid η p) (actualACube η p)
        (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b) x w z j e l k m := by
  unfold bareIdealHighSummand
  rw [bareIdealHighCoefficient_row_at_prime η p hp hprimary hs (b*p^j) e l k m he,
    show b*p^j*p^(6*m)=b*p^(j+6*m) by ring]
  have hw := prime_spectral_weights p hp.ne_zero e l k m x w z
  simp only [mul_assoc] at hw ⊢
  rw [hw]
  simpa only [mul_assoc] using
    bareSourceCoefficient_row_weighted_prime η p hp hg hchar hprimary hs b hb j e l k m he _ x w z

theorem idealRowHighLocalFactor_eq_source (j : ℕ) (x w z : ℂ) :
    idealRowHighLocalFactor η (b*p^j) ⟮p⟯ x w z=
      ∑ e : Fin 2,∑' l,∑' k,∑' m,sourceRowTerm p hp hg (targetMonoid η p) (actualACube η p)
        (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ b) x w z j e.val l k m := by
  unfold idealRowHighLocalFactor
  apply Finset.sum_congr rfl
  intro e he
  apply tsum_congr
  intro l
  apply tsum_congr
  intro k
  apply tsum_congr
  intro m
  exact bareIdealHighSummand_row_at_prime η p hp hg hchar hprimary hs b hb j e.val l k m (by omega) x w z

end SevenEighths.ProbePhysical

end OAI
