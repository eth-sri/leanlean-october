module

public import OAI.NumberTheory.DirichletL.Detector.MarkedEuler
public import OAI.NumberTheory.DirichletL.Detector.HighEulerRational

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss ProbeEuler ProbeRow

section
variable (η : HeckeFamily.Character) (P : PrimeIdeal) (x w z : ℂ)

def idealMarkedLocalFactor : ℂ :=
  ∑e : Fin 2,∑'l,∑'k,∑'m,
    completedValuationMark P ((e.val,l),(k,m))*highPrimeTerm η x w z P ((e.val,l),(k,m))

variable (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re)
include hx hw hz

lemma markedPrimeTerm_summable_norm :
    Summable fun b : HighValuation=>‖completedValuationMark P b*highPrimeTerm η x w z P b‖ := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ <| highPrimeTerm_summable_norm η x w z hx hw hz P
  intro b
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| completedValuationMark_norm P b

lemma markedPrimeTerm_tsum :
    (∑'b : HighValuation,completedValuationMark P b*highPrimeTerm η x w z P b)=
      idealMarkedLocalFactor η P x w z := by
  have hs := markedPrimeTerm_summable_norm η P x w z hx hw hz |>.of_norm
  rw [hs.tsum_prod,hs.prod.tsum_prod]
  have he (e l : ℕ) :=
    hs.prod_factor (e,l) |>.tsum_prod
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 2) fun e he=>by
    simp only [highPrimeTerm_zero_of_two_le η x w z P e _ _ _ <| Nat.le_of_not_gt <| by simpa only [Finset.mem_range] using he,mul_zero,tsum_zero],
    ←Fin.sum_univ_eq_sum_range]
  rfl

end

lemma selectedLocal_outside (S : EisIdeals) (hS : ∀P∈S,Prime P) (T : Finset PrimeIdeal)
    (η : HeckeFamily.Character) (P : PrimeIdeal) (hP : P.val∉S) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    (∑'b : HighValuation,ProbeEulerFinsupp.markedLocal T completedValuationMark
      (excludedHighPrimeTerm S η x w z) P b)=
      if P∈T then idealMarkedLocalFactor η P x w z else idealHighLocalFactor η P.val x w z := by
  have he (b : HighValuation) : excludedHighPrimeTerm S η x w z P b=highPrimeTerm η x w z P b := by
    simp only [excludedHighPrimeTerm,excludedHighArray,markedIdealHighSummand,
      highIdealMask_prime_outside S hS P hP,one_mul,highPrimeTerm]
  simp only [ProbeEulerFinsupp.markedLocal,he]
  by_cases hPT : P∈T
  · simp only [ite_eq_left hPT]
    apply markedPrimeTerm_tsum <;> assumption
  · simp only [ite_eq_right hPT,one_mul]
    apply highPrimeTerm_tsum_eq_localFactor <;> assumption

lemma idealMarkedLocalFactor_eq_source (η : HeckeFamily.Character) (P : PrimeIdeal)
    (hs : Supported P.val) (x w z : ℂ) :
    let p := primaryGenerator P.val
    let hp := supported_primeGenerator_prime P hs
    letI : (⟮p⟯:EisIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    let hg := supported_prime_data p hp ((span_primaryGenerator_of_supported P.val hs).symm ▸ hs) |>.1
    idealMarkedLocalFactor η P x w z=
      principalMarkedSeries p hp hg (targetMonoid η p) (actualACube η p)
        ((Ideal.absNorm P.val:ℂ)^(-x)) ((Ideal.absNorm P.val:ℂ)^(-w))
        (coordV (Ideal.absNorm P.val) z) := by
  dsimp only
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hprimary := primaryGenerator_spec P.val (supported_primaryGenerator_ne_zero P.val hs) |>.2
  unfold idealMarkedLocalFactor principalMarkedSeries principalInner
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
    simpa only [hspan] using markedTerm_zero_index p hp hg.1 (targetMonoid η p)
      (actualACube η p) ((Ideal.absNorm ⟮p⟯:ℂ)^(-x))
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-w)) (coordV (Ideal.absNorm ⟮p⟯) z) k m |>.symm
  · simp only [completedValuationMark,ht,ne_eq,not_false_eq_true,ite_true,one_mul]
    simpa only [hspan] using sourcePrincipalTerm_pos p hp hg.1 (targetMonoid η p) (actualACube η p) x w z e.val l k m ht

end
open ActualEisensteinCubic CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss ProbeEuler
open ProbeRow

variable (η : HeckeFamily.Character) (P : PrimeIdeal)

def idealMarkedClosed (x w z : ℂ) : ℂ :=
  let Q : ℝ := Ideal.absNorm P.val
  let R := coordR Q (actualAPhase η <| primaryGenerator P.val) x z
  markedFactor R (coordV Q z) (Q:ℂ)⁻¹ (coordK Q (HeckeFamily.idealCoeff η P.val) x w)
    (-coordD Q (HeckeFamily.idealCoeff η P.val) 1 x+coordW Q 1 w*R) 1

theorem idealMarkedLocalFactor_rational
    (hs : Supported P.val) (x w z : ℂ) (hx : 3/2<x.re) (hz : 1/6<z.re) :
    idealMarkedLocalFactor η P x w z=idealMarkedClosed η P x w z := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hg := supported_prime_data p hp <| hspan.symm ▸ hs
  have hQ2 : (2:ℝ)≤Ideal.absNorm ⟮p⟯ := by
    rw [hspan]
    exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le P
  have hQ0 : (0:ℝ)<Ideal.absNorm ⟮p⟯ := by linarith
  have hQ1 : (1:ℝ)<Ideal.absNorm ⟮p⟯ := by linarith
  have hV : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1 := by
    rw [coordV_norm _ hQ0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 <| by linarith
  have hR : ‖coordR (Ideal.absNorm ⟮p⟯) (actualACube η p^2) x z‖<1 := by
    rw [actualACube_sq]
    apply coordR_norm_le _ hQ0 _ x z (actualAPhase_norm_le_one η p) |>.trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 <| by linarith
  have hr := evenRatio_eq_coordR 𝒩 ⟮p⟯ hQ0 (actualACube η p) x z
  simp only [Complex.ofReal_natCast] at hr
  have he := principalMarkedSeries_eq p hp hg.1 hg.2 (targetMonoid η p) (actualACube η p)
    ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) ((Ideal.absNorm ⟮p⟯:ℂ)^(-w))
    (coordV (Ideal.absNorm ⟮p⟯) z) hV <| by simpa only [hr] using hR
  have hsource := idealMarkedLocalFactor_eq_source η P hs x w z
  dsimp only at hsource
  rw [hsource]
  have hk := coordK_eq_geometric 𝒩 ⟮p⟯ hQ0 (targetMonoid η p) x w
  simp only [Complex.ofReal_natCast] at hr hk
  rw [hr,←hk] at he
  simp only [actualACube_sq] at he
  convert he using 1
  · congr 2 <;> simp only [hspan,p]
  · simp only [idealMarkedClosed,coordD,coordW,star_one,mul_one,one_mul]
    simp only [hspan,p,targetMonoid_primaryGenerator η P.val hs,Complex.ofReal_natCast,neg_mul]

end OAI.SevenEighths.ProbePhysical
