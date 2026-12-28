module

public import OAI.NumberTheory.DirichletL.Detector.HighEuler

public section

namespace OAI.SevenEighths.ProbePhysical

variable (η : HeckeFamily.Character) (x w z : ℂ)

lemma highPrimeTerm_summable_norm
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P) :
    Summable (fun b =>‖highPrimeTerm η x w z P b‖) := by
  have hs := (show Summable (fun v : PrimeIdeal→₀HighValuation=>‖highValuationTerm η x w z v‖) from (bareIdealHighSummand_summable η 1 x w z hx hw hz).norm.comp_injective highIdeals_injective).comp_injective
    (Finsupp.single_injective P)
  simpa only [Function.comp_def,highValuationTerm_eq_prod,
    Finsupp.prod_single_index (highPrimeTerm_zero η x w z P)] using hs

lemma highPrimeTerm_zero_of_two_le
    (P) (e l k m) (he : 2≤e) :
    highPrimeTerm η x w z P ((e,l),(k,m))=0 := by
  by_contra hn
  have hc := (bareIdealHighSummand_support η 1 x w z (P.val^e) (P.val^l) (P.val^k) (P.val^m) hn).1.eq_zero_or_one_of_pow_of_not_isUnit P.property.not_isUnit
  omega

theorem highPrimeTerm_tsum_eq_localFactor
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) (P) :
    ∑' b : HighValuation,highPrimeTerm η x w z P b =
      idealHighLocalFactor η P.val x w z := by
  have hs := (highPrimeTerm_summable_norm η x w z hx hw hz P).of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) :
      ∑' b : ℕ×ℕ, highPrimeTerm η x w z P ((e,l),b) =
        ∑' k,∑' m,highPrimeTerm η x w z P ((e,l),(k,m)) :=
    (hs.prod_factor (e,l)).tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) (fun e he=>by
    simp only [highPrimeTerm_zero_of_two_le η x w z P e _ _ _ (by grind),tsum_zero]),
    ←Fin.sum_univ_eq_sum_range]
  rfl
