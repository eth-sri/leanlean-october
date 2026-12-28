module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsExcluded

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (η : HeckeFamily.Character) (u : O)

def rowHighPrimeTerm (x w z)
    (P : PrimeIdeal) (b : HighValuation)  :=
  bareIdealHighSummand η u x w z (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)

def idealRowHighLocalFactor (P) (x w z)  :=
  ∑ e : Fin 2, ∑' l : ℕ, ∑' k : ℕ, ∑' m : ℕ,
    bareIdealHighSummand η u x w z (P^e.val) (P^l) (P^k) (P^m)

section
variable (x w z : ℂ)

lemma rowHighPrimeTerm_summable_norm
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P) :
    Summable (fun b =>‖rowHighPrimeTerm η u x w z P b‖) := by
  have hs := ((bareIdealHighSummand_summable η u x w z hx hw hz).norm.comp_injective
    highIdeals_injective).comp_injective (Finsupp.single_injective P)
  simpa only [Function.comp_def,highIdeals_single,rowHighPrimeTerm] using hs

lemma rowHighPrimeTerm_zero_of_two_le
    (P) (e l k m) (he : 2≤e) :
    rowHighPrimeTerm η u x w z P ((e,l),(k,m))=0 := by
  by_contra hn
  have hc := (bareIdealHighSummand_support η u x w z (P.val^e) (P.val^l) (P.val^k) (P.val^m) hn).1.eq_zero_or_one_of_pow_of_not_isUnit P.property.not_isUnit
  omega

theorem rowHighPrimeTerm_tsum_eq_localFactor
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P) :
    ∑' b : HighValuation,rowHighPrimeTerm η u x w z P b =
      idealRowHighLocalFactor η u P.val x w z := by
  have hs := (rowHighPrimeTerm_summable_norm η u x w z hx hw hz P).of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) :
      ∑' b : ℕ×ℕ, rowHighPrimeTerm η u x w z P ((e,l),b) =
        ∑' k,∑' m,rowHighPrimeTerm η u x w z P ((e,l),(k,m)) :=
    (hs.prod_factor (e,l)).tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) (fun e he=>by
    simp only [rowHighPrimeTerm_zero_of_two_le η u x w z P e _ _ _ (by grind),tsum_zero]),
    ←Fin.sum_univ_eq_sum_range]
  rfl

end

end

theorem excludedRowHighLocalFactor (S) (hS : ∀P∈S,Prime P)
    (η) (u) (x w z)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P : PrimeIdeal) :
    ∑' b : HighValuation,markedIdealHighSummand S 1 η u x w z
      (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2) =
      if P.val∈S then 1 else idealRowHighLocalFactor η u P.val x w z := by
  by_cases hP : P.val∈S
  · rw [ite_eq_left hP]
    have he (b : HighValuation) : markedIdealHighSummand S 1 η u x w z
        (P.val^b.1.1) (P.val^b.1.2) (P.val^b.2.1) (P.val^b.2.2)=if b=0 then 1 else 0 := by
      rw [markedIdealHighSummand,highIdealMask_prime_inside S hS P hP b]
      by_cases hb : b=0
      · subst b
        simp only [Prod.fst_zero,Prod.snd_zero,pow_zero,bareIdealHighSummand_row_one,mul_one]
      grind
    simp only [he,tsum_ite_eq]
  · rw [ite_eq_right hP]
    simp only [markedIdealHighSummand,highIdealMask_prime_outside S hS P hP,one_mul]
    exact rowHighPrimeTerm_tsum_eq_localFactor η u x w z hx hw hz P
