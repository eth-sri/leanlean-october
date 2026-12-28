module

public import OAI.NumberTheory.DirichletL.Detector.MarkedEuler
public import OAI.NumberTheory.DirichletL.Detector.HighExcludedLocal
public import OAI.NumberTheory.DirichletL.Detector.HighEulerRational

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss ProbeEuler ProbeRow

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (η : HeckeFamily.Character) (P : PrimeIdeal) (x w z : ℂ)

def idealMarkedLocalFactor  :=
  ∑e : Fin 2,∑'l,∑'k,∑'m,
    completedValuationMark P ((e.val,l),(k,m))*highPrimeTerm η x w z P ((e.val,l),(k,m))

lemma markedPrimeTerm_tsum
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    ∑'b : HighValuation,completedValuationMark P b*highPrimeTerm η x w z P b =
      idealMarkedLocalFactor η P x w z := by
  have hs := (show Summable (fun b : HighValuation=>‖completedValuationMark P b*highPrimeTerm η x w z P b‖) by
      apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (highPrimeTerm_summable_norm η x w z hx hw hz P)
      intro b
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (completedValuationMark_norm P b)).of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) : ∑'b : ℕ×ℕ,completedValuationMark P ((e,l),b)*highPrimeTerm η x w z P ((e,l),b) =
      ∑'k,∑'m,completedValuationMark P ((e,l),(k,m))*highPrimeTerm η x w z P ((e,l),(k,m)) :=
    (hs.prod_factor (e,l)).tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) (fun e he=>by
    simp only [highPrimeTerm_zero_of_two_le η x w z P e _ _ _ (by grind),mul_zero,tsum_zero]),
    ←Fin.sum_univ_eq_sum_range]
  rfl

end

lemma idealMarkedLocalFactor_eq_source (η) (P)
    (hs : Supported P.val) (x w z) :
    let p := primaryGenerator P.val
    let hp := supported_primeGenerator_prime P hs
    letI : (Ideal.span {p}:Id).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    let hg := (supported_prime_data p hp ((span_primaryGenerator_of_supported P.val hs).symm ▸ hs)).1
    idealMarkedLocalFactor η P x w z=
      principalMarkedSeries p hp hg (targetMonoid η p) (actualACube η p)
        (Ideal.absNorm P.val ^(-x)) (Ideal.absNorm P.val ^(-w))
        (coordV (Ideal.absNorm P.val) z) := by
  dsimp only
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan : Ideal.span {p}=P.val := span_primaryGenerator_of_supported P.val hs
  let : (Ideal.span {p}:Id).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported (Ideal.span {p}) := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hprimary := (primaryGenerator_spec P.val (supported_primaryGenerator_ne_zero P.val hs)).2
  apply Finset.sum_congr rfl
  intro e he
  apply tsum_congr
  intro l
  apply tsum_congr
  intro k
  apply tsum_congr
  intro m
  change completedValuationMark P ((e.val,l),(k,m))*bareIdealHighSummand η 1 x w z
    (P.val^e.val) (P.val^l) (P.val^k) (P.val^m)=_
  have hterm := bareIdealHighSummand_at_prime η p hp hg.1 hg.2 hprimary hsp e.val l k m (by omega) x w z
  conv_lhs at hterm => rw [hspan]
  rw [hterm]
  by_cases ht : e.val+3*l=0
  · have he0 : e.val=0 := by omega
    have hl0 : l=0 := by omega
    simp only [completedValuationMark,ht,ne_eq,not_true_eq_false,ite_false,zero_mul]
    rw [he0,hl0]
    simpa only [hspan] using (markedTerm_zero_index p hp hg.1 (targetMonoid η p)
      (actualACube η p) ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-x))
      ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-w)) (coordV (Ideal.absNorm (Ideal.span {p})) z) k m).symm
  · simp only [completedValuationMark,ht,ne_eq,not_false_eq_true,ite_true,one_mul]
    simpa only [hspan] using sourcePrincipalTerm_pos p hp hg.1 (targetMonoid η p) (actualACube η p) x w z e.val l k m ht
