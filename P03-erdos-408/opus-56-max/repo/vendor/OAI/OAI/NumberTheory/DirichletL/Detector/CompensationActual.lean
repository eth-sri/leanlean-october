module

public import OAI.NumberTheory.DirichletL.Detector.SpectralCompensation

public section

namespace OAI.SevenEighths.ProbePhysical

open ProbeEuler ProbeLocal

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (η : HeckeFamily.Character) (P : PrimeIdeal) (x w z : ℂ)

lemma initialPrime_denominators
    (hx : 0<x.re) (hw : 0<w.re) (hz : 0<z.re) :
    let Q : ℝ := Ideal.absNorm P.val
    1-coordV Q z≠0 ∧ 1-coordW Q 1 w≠0 ∧
      1-coordD Q (HeckeFamily.idealCoeff η P.val) 1 x≠0 := by
  dsimp only
  have hQ : (1:ℝ)<Ideal.absNorm P.val := by
    have hh := SmoothMobiusCorrection.prime_norm_two_le P
    exact_mod_cast (by omega : 1<Ideal.absNorm P.val)
  have hQ0 : (0:ℝ)<Ideal.absNorm P.val := by linarith
  constructor
  · apply one_sub_ne_zero_of_norm_lt_one
    rw [coordV_norm _ hQ0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)
  constructor
  · apply one_sub_ne_zero_of_norm_lt_one
    apply (coordW_norm_le _ hQ0 1 w (by simp)).trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)
  · apply one_sub_ne_zero_of_norm_lt_one
    apply (coordD_norm_le _ hQ0 _ 1 x (HeckeFamily.idealCoeff_norm_le_one η P.val) (by simp)).trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)

lemma idealClosedCorrection_eq_continued :
    let Q : ℝ := Ideal.absNorm P.val
    idealClosedCorrection η P x w z=continuedCorrection (coordV Q z) (coordW Q 1 w)
      (coordD Q (HeckeFamily.idealCoeff η P.val) 1 x) (idealMarkedClosed η P x w z) := rfl

end

lemma standardFactor_times_continued (V W D M)
    (hV : 1-V≠0) (hW : 1-W≠0) (hD : 1-D≠0) :
    (1-D)/((1-V)*(1-W))*continuedCorrection V W D M=localFactor V W M := by
  unfold continuedCorrection localFactor
  field_simp
  ring

lemma idealHighLocalFactor_eq_raw (η) (P)
    (hs : CanonicalQuadraticSieve.Supported P.val) (x w z)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    let Q : ℝ := Ideal.absNorm P.val
    idealHighLocalFactor η P.val x w z=
      localFactor (coordV Q z) (coordW Q 1 w) (idealMarkedClosed η P x w z) := by
  have hd := initialPrime_denominators η P x w z (by linarith) (by linarith) (by linarith)
  have he := idealHighLocalFactor_rational η P hs x w z hx hw hz
  have hc := standardFactor_times_continued (coordV (Ideal.absNorm P.val) z)
    (coordW (Ideal.absNorm P.val) 1 w) (coordD (Ideal.absNorm P.val) (HeckeFamily.idealCoeff η P.val) 1 x)
    (idealMarkedClosed η P x w z) hd.1 hd.2.1 hd.2.2
  rw [←idealClosedCorrection_eq_continued] at hc
  rw [he]
  simpa only [coordV,coordW,coordD,star_one,mul_one,one_mul] using hc

variable (S : Finset Id) (hS : SourceExclusions S)
include hS

theorem idealCompensatedRatio_eq_continued
    (η) (P) (hP : P.val∉S) (x w z B q)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    let Q : ℝ := Ideal.absNorm P.val
    B*idealMarkedLocalFactor η P x w z/idealHighLocalFactor η P.val x w z-q=
      compensatedReplacement (coordV Q z) (coordW Q 1 w)
        (coordD Q (HeckeFamily.idealCoeff η P.val) 1 x) (idealMarkedClosed η P x w z) B q /
          idealClosedCorrection η P x w z := by
  have hs := outside_prime_supported S hS.bad P hP
  have hd := initialPrime_denominators η P x w z (by linarith) (by linarith) (by linarith)
  have hraw := idealHighLocalFactor_eq_raw η P hs x w z hx hw hz
  have hn := source_idealHighLocalFactor_ne_zero S hS η P hP x w z hx hw hz
  rw [hraw] at hn
  have hH : idealClosedCorrection η P x w z≠0 :=
    factor_ne_zero_of_defect _ ((idealClosedCorrection_bound η P (hS.tail.norm_four P hP)
      x w z (by linarith) (by linarith) (by linarith)).trans (hS.tail.half ⟨P,hP⟩))
  have he := compensatedReplacement_eq_raw (coordV (Ideal.absNorm P.val) z)
    (coordW (Ideal.absNorm P.val) 1 w) (coordD (Ideal.absNorm P.val) (HeckeFamily.idealCoeff η P.val) 1 x)
    (idealMarkedClosed η P x w z) B q hd.1 hd.2.1 hd.2.2 hn
  rw [←continuedCorrection_eq_raw _ _ _ _ hd.1 hd.2.1 hd.2.2,
    ←idealClosedCorrection_eq_continued] at he
  dsimp only at hraw he ⊢
  rw [show idealMarkedLocalFactor η P x w z=idealMarkedClosed η P x w z by
      let p := OAI.CompletedGauss.primaryGenerator P.val
      have hp := supported_primeGenerator_prime P hs
      have hspan := span_primaryGenerator_of_supported P.val hs
      let : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
      have hg := OAI.CanonicalRowCompletion.supported_prime_data p hp (hspan.symm ▸ hs)
      have hQ2 : (2:ℝ)≤Ideal.absNorm (Ideal.span {p}) := by
        rw [hspan]
        exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le P
      have hQ0 : (0:ℝ)<Ideal.absNorm (Ideal.span {p}) := by linarith
      have hQ1 : (1:ℝ)<Ideal.absNorm (Ideal.span {p}) := by linarith
      have hV : ‖coordV (Ideal.absNorm (Ideal.span {p})) z‖<1 := by
        rw [coordV_norm _ hQ0]
        exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 (by linarith)
      have hR : ‖coordR (Ideal.absNorm (Ideal.span {p})) (actualACube η p ^2) x z‖<1 := by
        rw [actualACube_sq]
        apply (coordR_norm_le _ hQ0 _ x z (actualAPhase_norm_le_one η p)).trans_lt
        exact Real.rpow_lt_one_of_one_lt_of_neg hQ1 (by linarith)
      have hr := evenRatio_eq_coordR (Ideal.absNorm (Ideal.span {p}):ℝ) hQ0 (actualACube η p) x z
      simp only [Complex.ofReal_natCast] at hr
      have he := principalMarkedSeries_eq p hp hg.1 hg.2 (OAI.SevenEighths.ProbeRow.targetMonoid η p) (actualACube η p)
        ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-x)) ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-w))
        (coordV (Ideal.absNorm (Ideal.span {p})) z) hV (by grind)
      have hsource := idealMarkedLocalFactor_eq_source η P hs x w z
      dsimp only at hsource
      rw [hsource]
      have hk := coordK_eq_geometric (Ideal.absNorm (Ideal.span {p}):ℝ) hQ0 (OAI.SevenEighths.ProbeRow.targetMonoid η p) x w
      simp only [Complex.ofReal_natCast] at hr hk
      rw [hr,←hk] at he
      simp only [actualACube_sq] at he
      convert he using 1
      · grind
      · simp only [idealMarkedClosed,coordD,coordW,star_one,mul_one,one_mul]
        simp only [hspan,p,targetMonoid_primaryGenerator η P.val hs,Complex.ofReal_natCast,neg_mul],hraw,he]
  grind

theorem spectralCompensatedHigh_continued
    (T) (hT : ∀P∈T,P.val∉S) (η)
    (x w z) (B q)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    spectralCompensatedHigh S T η x w z B q=
      HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) (6*z) *
       HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) w /
       HeckeFamily.LFunction (η.excludePrimes S hS.prime) x * globalClosedCorrection η S x w z *
        ∏P∈T, compensatedReplacement (coordV (Ideal.absNorm P.val) z)
          (coordW (Ideal.absNorm P.val) 1 w)
          (coordD (Ideal.absNorm P.val) (HeckeFamily.idealCoeff η P.val) 1 x)
          (idealMarkedClosed η P x w z) (B P) (q P) / idealClosedCorrection η P x w z := by
  rw [show spectralCompensatedHigh S T η x w z B q= HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) (6*z) * HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) w / HeckeFamily.LFunction (η.excludePrimes S hS.prime) x * globalClosedCorrection η S x w z * ∏P∈T,(B P*idealMarkedLocalFactor η P x w z/idealHighLocalFactor η P.val x w z-q P) by
      rw [show spectralCompensatedHigh S T η x w z B q= markedIdealHighSeries S 1 η 1 x w z * ∏P∈T,(B P*idealMarkedLocalFactor η P x w z/idealHighLocalFactor η P.val x w z-q P) by
          rw [spectralCompensatedHigh,Finset.prod_sub,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro J hJ
          rw [markedIdealHighSeries_eq_product S hS (T\J)
            (fun P hP=>hT P (Finset.mem_sdiff.mp hP).1) η x w z hx hw hz]
          simp only [mul_div_assoc,Finset.prod_mul_distrib]
          ring,
        principalHigh_L_factorization S hS.prime (outside_prime_supported S hS.bad) hS.tail η x w z hx hw hz]]
  congr 1
  apply Finset.prod_congr rfl
  intro P hP
  grind [idealCompensatedRatio_eq_continued]
