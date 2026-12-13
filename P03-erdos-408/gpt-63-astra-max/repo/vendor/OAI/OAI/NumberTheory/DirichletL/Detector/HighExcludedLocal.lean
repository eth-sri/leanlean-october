module

public import OAI.NumberTheory.DirichletL.Detector.HighEulerGeneral
public import OAI.NumberTheory.DirichletL.Detector.RadialIdentity

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical

section
variable (η : HeckeFamily.Character) (x w z : ℂ)

lemma highPrimeTerm_summable_norm
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P : PrimeIdeal) :
    Summable (‖highPrimeTerm η x w z P ·‖) := by
  simpa only [Function.comp_def,highValuationTerm_eq_prod,
    Finsupp.prod_single_index <| highPrimeTerm_zero η x w z P] using (highValuationTerm_summable_norm η x w z hx hw hz |>.comp_injective
      <| Finsupp.single_injective P)

lemma highPrimeTerm_zero_of_two_le (P : PrimeIdeal) (e l k m : ℕ) (he : 2≤e) :
    highPrimeTerm η x w z P ((e,l),(k,m))=0 := by
  by_contra hn
  have hc := bareIdealHighSummand_support η 1 x w z (P.val^e) (P.val^l) (P.val^k) (P.val^m) hn |>.1.eq_zero_or_one_of_pow_of_not_isUnit P.property.not_isUnit
  omega

theorem highPrimeTerm_tsum_eq_localFactor
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P : PrimeIdeal) :
    (∑' b : HighValuation,highPrimeTerm η x w z P b)=
      idealHighLocalFactor η P.val x w z := by
  have hs := highPrimeTerm_summable_norm η x w z hx hw hz P |>.of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) :=
    hs.prod_factor (e,l) |>.tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) fun e he=>by
    simp only [highPrimeTerm_zero_of_two_le η x w z P e _ _ _ <| Nat.le_of_not_gt <| by simpa only [Finset.mem_range] using he,tsum_zero],
    ←Fin.sum_univ_eq_sum_range]
  rfl

end
open ProbeCompleted

variable (S : EisIdeals) (hS : ∀P∈S,Prime P)
include hS

lemma outside_mul (A B : EisIdeal) :
    (∀P∈S,¬P∣A*B) ↔ (∀P∈S,¬P∣A) ∧ (∀P∈S,¬P∣B) := by
  constructor
  · intro h
    constructor
    · intro P hP hd
      exact h P hP <| hS P hP |>.dvd_mul.mpr <| Or.inl hd
    · intro P hP hd
      exact h P hP <| hS P hP |>.dvd_mul.mpr <| Or.inr hd
  · rintro ⟨hA,hB⟩ P hP hd
    exact hS P hP |>.dvd_mul.mp hd |>.elim (hA P hP) <| hB P hP

lemma outside_cube (A : EisIdeal) :
    (∀P∈S,¬P∣A^3) ↔ ∀P∈S,¬P∣A := by
  constructor
  · intro h P hP hd
    exact h P hP <| dvd_trans hd <| dvd_pow_self A (by decide : (3:ℕ)≠0)
  · intro h P hP hd
    exact h P hP <| hS P hP |>.dvd_of_dvd_pow hd

def highExclusion : EisIdeal→*ℂ where
  toFun A := if ∀P∈S,¬P∣A then 1 else 0
  map_one' := by
    rw [ite_eq_left]
    intro P hP hd
    exact hS P hP |>.not_isUnit <| isUnit_of_dvd_one hd
  map_mul' A B := by
    simp only [outside_mul S hS A B]
    split_ifs <;> simp_all

lemma highExclusion_cube (A : EisIdeal) :
    highExclusion S hS (A^3)=highExclusion S hS A := by
  change (if ∀P∈S,¬P∣A^3 then (1:ℂ) else 0)=_
  simp only [outside_cube S hS]
  rfl

theorem highIdealMask_unmarked (I J K L : EisIdeal) :
    highIdealMask S 1 I J K L =
      highExclusion S hS I*highExclusion S hS J*highExclusion S hS K*highExclusion S hS L := by
  have he : completedMask S 1 I J=highExclusion S hS (I*J^3) := by
    simp only [completedMask,one_dvd,true_and]
    rfl
  unfold highIdealMask
  rw [he,map_mul,highExclusion_cube]
  rfl

lemma highIdealMask_unmarked_one :
    highIdealMask S 1 1 1 1 1=1 := by
  rw [highIdealMask_unmarked S hS]
  norm_num

lemma highIdealMask_unmarked_mul (a b : HighIdeal) :
    highIdealMask S 1 (a.1.1*b.1.1) (a.1.2*b.1.2) (a.2.1*b.2.1) (a.2.2*b.2.2)=
      highIdealMask S 1 a.1.1 a.1.2 a.2.1 a.2.2 * highIdealMask S 1 b.1.1 b.1.2 b.2.1 b.2.2 := by
  simp only [highIdealMask_unmarked S hS,map_mul]
  ring

theorem excludedIdealHighSeries_hasProd (η : HeckeFamily.Character) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    HasProd (fun P : PrimeIdeal=>∑' b : HighValuation,
      markedIdealHighSummand S 1 η 1 x w z (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2))
      <| markedIdealHighSeries S 1 η 1 x w z := by
  apply highArray_hasProd fun a =>markedIdealHighSummand S 1 η 1 x w z a.1.1 a.1.2 a.2.1 a.2.2
  · simp only [Prod.fst_one,Prod.snd_one,markedIdealHighSummand,
      highIdealMask_unmarked_one S hS,bareIdealHighSummand_one,one_mul]
  · intro a b hc
    simp only [Prod.fst_mul,Prod.snd_mul,markedIdealHighSummand,
      highIdealMask_unmarked_mul S hS a b,
      bareIdealHighSummand_mul η x w z _ _ _ _ _ _ _ _ hc]
    ring
  · intro a ha
    have hs := bareIdealHighSummand_support η 1 x w z a.1.1 a.1.2 a.2.1 a.2.2 (mul_ne_zero_iff.mp ha).2
    exact ⟨hs.2.1.1,hs.2.2.1.1,hs.2.2.2.1.1,hs.2.2.2.2.1⟩
  · exact markedIdealHighSummand_summable S 1 η 1 x w z hx hw hz |>.norm

section
variable (P : PrimeIdeal)

lemma highExclusion_prime :
    highExclusion S hS P.val=if P.val∈S then 0 else 1 := by
  change (if ∀Q∈S,¬Q∣P.val then (1:ℂ) else 0)=_
  by_cases hP : P.val∈S
  · rw [ite_eq_right (· P.val hP <| dvd_refl _),ite_eq_left hP]
  · have houtside : ∀Q∈S,¬Q∣P.val := by
      intro Q hQ hd
      exact hS Q hQ |>.not_isUnit <| primeIdeal_coprime ⟨Q,hS Q hQ⟩ P (by
        intro hh
        exact hP <| (congrArg Subtype.val hh) ▸ hQ) |>.isUnit_of_dvd hd
    rw [ite_eq_left houtside,ite_eq_right hP]

lemma highIdealMask_prime_outside (hP : P.val∉S) (b : HighValuation) :
    highIdealMask S 1 (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)=1 := by
  simp only [highIdealMask_unmarked S hS,map_pow,highExclusion_prime S hS P,
    ite_eq_right hP,one_pow,one_mul]

lemma highIdealMask_prime_inside (hP : P.val∈S) (b : HighValuation) :
    highIdealMask S 1 (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)=
      if b=0 then 1 else 0 := by
  rcases b with ⟨⟨e,l⟩,k,m⟩
  simp only [highIdealMask_unmarked S hS,map_pow,highExclusion_prime S hS P,ite_eq_left hP]
  by_cases he : e=0 <;> by_cases hl : l=0 <;> by_cases hk : k=0 <;> by_cases hm : m=0 <;>
    simp [he,hl,hk,hm,Prod.mk_eq_zero]

end

variable (η : HeckeFamily.Character) (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re)
include hx hw hz

theorem excludedHighLocalFactor (P : PrimeIdeal) :
    (∑' b : HighValuation,markedIdealHighSummand S 1 η 1 x w z
      (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)) =
      if P.val∈S then 1 else idealHighLocalFactor η P.val x w z := by
  by_cases hP : P.val∈S
  · rw [ite_eq_left hP]
    have he (b : HighValuation) : markedIdealHighSummand S 1 η 1 x w z
        (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)=if b=0 then 1 else 0 := by
      rw [markedIdealHighSummand,highIdealMask_prime_inside S hS P hP b]
      by_cases hb : b=0
      · subst b
        norm_num
      · simp only [ite_eq_right hb,zero_mul]
    simp only [he,tsum_ite_eq]
  · rw [ite_eq_right hP]
    simp only [markedIdealHighSummand,highIdealMask_prime_outside S hS P hP,one_mul]
    apply highPrimeTerm_tsum_eq_localFactor <;> assumption

theorem excludedIdealHighSeries_hasProd_outside :
    HasProd (fun P : {P : PrimeIdeal // P.val∉S}=>idealHighLocalFactor η P.val.val x w z)
      <| markedIdealHighSeries S 1 η 1 x w z := by
  have h := excludedIdealHighSeries_hasProd S hS η x w z hx hw hz
  simp only [excludedHighLocalFactor S hS η x w z hx hw hz] at h
  apply hasProd_subtype_iff_mulIndicator
    (s:={P : PrimeIdeal | P.val∉S})
    (f:=fun P : PrimeIdeal=>idealHighLocalFactor η P.val x w z) |>.mpr
  convert h using 1
  funext P
  simp only [Set.mulIndicator,Set.mem_ofPred_eq]
  split_ifs <;> simp_all

end OAI.SevenEighths.ProbePhysical
