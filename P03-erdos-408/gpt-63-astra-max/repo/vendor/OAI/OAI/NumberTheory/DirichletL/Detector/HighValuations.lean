module

public import OAI.NumberTheory.DirichletL.Detector.IdealFactorization
public import OAI.NumberTheory.DirichletL.Detector.SourcePrime

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open ActualEisensteinCubic CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CubicEisenstein ProbePhase

lemma supported_one_ideal : Supported (1 : EisIdeal) := by
  refine ⟨one_ne_zero,?_⟩
  intro P hP
  simp only [UniqueFactorizationMonoid.normalizedFactors_one,Multiset.notMem_zero] at hP

lemma G_one : G (1:Eis)=1 := by
  have ho := supported_residue_odd (1:Eis) <| by
    rw [Ideal.span_singleton_one,←Ideal.one_eq_top]
    exact supported_one_ideal
  have hn : G (1:Eis)≠0 := by
    intro hz
    have hh := G_norm_one_of_odd (1:Eis) ho
    rw [hz,norm_zero] at hh
    norm_num at hh
  have he := G_mul (1:Eis) 1 ho ho
  rw [one_mul,reciprocitySign_one_left (1:Eis) ho,mul_one] at he
  exact mul_left_cancel₀ hn <| by simpa using he.symm

lemma angularFactor_one : FiniteGaussPhase.angularFactor (1:Eis)=1 := by
  simp only [FiniteGaussPhase.angularFactor,map_one,norm_one,Complex.ofReal_one,div_one]

@[simp] theorem bareIdealHighCoefficient_one (η : HeckeFamily.Character) :
    bareIdealHighCoefficient η 1 1 1 1 1=1 := by
  have hs := supported_one_ideal
  unfold bareIdealHighCoefficient
  rw [dite_eq_left ⟨squarefree_one,hs,hs,hs,hs⟩]
  simp only [primaryGenerator_one,one_pow,one_mul]
  unfold bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  rw [gaussTwo_one,G_one,angularFactor_one]
  rw [reciprocitySign_one_left (1:Eis) <| supported_residue_odd (1:Eis) <| by
    rw [Ideal.span_singleton_one,←Ideal.one_eq_top];exact hs,
    bareCongruenceCoefficient_inner_one 1 one_ne_zero,outerQuotient_mk]
  simp only [map_one,star_one,one_mul,Ideal.span_singleton_one,←Ideal.one_eq_top]

@[simp] theorem bareIdealHighSummand_one (η : HeckeFamily.Character) (x w z : ℂ) :
    bareIdealHighSummand η 1 x w z 1 1 1 1=1 := by
  have hw (t : ℂ) : fullIdealWeight t (1:EisIdeal)=1 := IdealEuler.normWeight t |>.map_one
  simp only [bareIdealHighSummand,bareIdealHighCoefficient_one,hw,one_mul]

end
open scoped Classical

abbrev HighIdeal := (EisIdeal×EisIdeal)×EisIdeal×EisIdeal

section
variable (v : PrimeIdeal→₀HighValuation)

def highIdeals : HighIdeal :=
  ((idealFromValuations <| v.mapRange (fun b=>b.1.1) rfl,
    idealFromValuations <| v.mapRange (fun b=>b.1.2) rfl),
   (idealFromValuations <| v.mapRange (fun b=>b.2.1) rfl,
    idealFromValuations <| v.mapRange (fun b=>b.2.2) rfl))

lemma highIdeals_eq_equiv :
    highIdeals v =
      ((highValuationEquiv.symm v |>.1.1.val,highValuationEquiv.symm v |>.1.2.val),
       (highValuationEquiv.symm v |>.2.1.val,highValuationEquiv.symm v |>.2.2.val)) := by
  apply Prod.ext <;> apply Prod.ext
  all_goals
    apply congrArg idealFromValuations
    ext P
    rfl

end

lemma highIdeals_injective : Function.Injective highIdeals := by
  intro v w h
  apply highValuationEquiv.symm.injective
  rw [highIdeals_eq_equiv,highIdeals_eq_equiv] at h
  apply Prod.ext
  · grind
  grind

lemma highIdeals_zero : highIdeals 0=1 := by
  simp only [highIdeals,Finsupp.mapRange_zero,idealFromValuations_zero]
  rfl

lemma highIdeals_single (P : PrimeIdeal) (b : HighValuation) :
    highIdeals (Finsupp.single P b)=((P.val^b.1.1,P.val^b.1.2),(P.val^b.2.1,P.val^b.2.2)) := by
  simp only [highIdeals,Finsupp.mapRange_single,idealFromValuations_single]

lemma highIdeals_add (v w : PrimeIdeal→₀HighValuation) :
    highIdeals (v+w)=highIdeals v*highIdeals w := by
  have hproj (f : HighValuation→ℕ) (hf0 : f 0=0) (hf : ∀a b,f (a+b)=f a+f b) :
      (v+w).mapRange f hf0=v.mapRange f hf0+w.mapRange f hf0 := by
    ext P
    simp only [Finsupp.mapRange_apply,Finsupp.add_apply,hf]
  simp only [highIdeals,hproj (·.1.1) rfl fun _ _=>rfl,
    hproj (·.1.2) rfl fun _ _=>rfl,hproj (·.2.1) rfl fun _ _=>rfl,
    hproj (·.2.2) rfl fun _ _=>rfl,idealFromValuations_add]
  rfl

lemma prime_coprime_highIdeals (P : PrimeIdeal) (v : PrimeIdeal→₀HighValuation)
    (hv : v P=0) : IsCoprime P.val
      <| (highIdeals v).1.1*(highIdeals v).1.2*(highIdeals v).2.1*(highIdeals v).2.2 := by
  have hc (f : HighValuation→ℕ) (hf0 : f 0=0) :
      IsCoprime P.val <| idealFromValuations <| v.mapRange f hf0 := by
    apply prime_coprime_idealFromValuations
    simp only [Finsupp.mapRange_apply,hv,hf0]
  exact (hc _ rfl |>.mul_right <| hc _ rfl).mul_right (hc _ rfl) |>.mul_right (hc _ rfl)

variable (η : HeckeFamily.Character) (x w z : ℂ)

def highValuationTerm (v : PrimeIdeal→₀HighValuation) : ℂ :=
  bareIdealHighSummand η 1 x w z (highIdeals v).1.1 (highIdeals v).1.2
    (highIdeals v).2.1 (highIdeals v).2.2

def highPrimeTerm (P : PrimeIdeal) (b : HighValuation) : ℂ :=
  bareIdealHighSummand η 1 x w z (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) <| P.val^b.2.2

lemma highPrimeTerm_zero (P : PrimeIdeal) :
    highPrimeTerm η x w z P 0=1 := by
  simp only [highPrimeTerm,Prod.fst_zero,Prod.snd_zero,pow_zero,bareIdealHighSummand_one]

theorem highValuationTerm_eq_prod (v : PrimeIdeal→₀HighValuation) :
    highValuationTerm η x w z v=v.prod (highPrimeTerm η x w z) := by
  induction v using Finsupp.induction with
  | zero =>
    simp only [highValuationTerm,highIdeals_zero,Prod.fst_one,Prod.snd_one,
      bareIdealHighSummand_one,Finsupp.prod_zero_index]
  | @single_add P b v hP hb ih =>
    have hc := prime_coprime_highIdeals P v <| Finsupp.notMem_support_iff.mp hP
    rw [Finsupp.prod_add_index_of_disjoint <| by
      rw [Finsupp.support_single _ hb]
      exact Finset.disjoint_singleton_left.mpr hP,Finsupp.prod_single_index <| highPrimeTerm_zero η x w z P,←ih]
    unfold highValuationTerm
    rw [highIdeals_add,highIdeals_single]
    exact bareIdealHighSummand_mul η x w z _ _ _ _ _ _ _ _ <| hc.pow_left.mul_left hc.pow_left |>.mul_left hc.pow_left |>.mul_left hc.pow_left

theorem highValuationTerm_summable_norm
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    Summable (‖highValuationTerm η x w z ·‖) :=
  bareIdealHighSummand_summable η 1 x w z hx hw hz |>.norm.comp_injective highIdeals_injective

end OAI.SevenEighths.ProbePhysical
