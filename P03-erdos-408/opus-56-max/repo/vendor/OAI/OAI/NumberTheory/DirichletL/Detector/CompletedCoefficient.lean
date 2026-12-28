module

public import OAI.NumberTheory.DirichletL.Detector.ReciprocityCRT
public import OAI.NumberTheory.DirichletL.Detector.CubicGaussCRT
public import OAI.NumberTheory.DirichletL.Detector.CompletedCRTPhase

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge ProbePhase

local notation "O" => ActualEisensteinCubic.O

section
variable (c n : O)

lemma supported_completed (hc : Supported (Ideal.span {c}))
    (hn : Supported (Ideal.span {n})) : Supported (Ideal.span {c*n^3}) := by
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
  apply (supported_mul_iff _ _).mpr
  refine ⟨hc,?_⟩
  have hn2 := (supported_mul_iff _ _).mpr ⟨hn,hn⟩
  simpa only [pow_succ, pow_zero, one_mul] using (supported_mul_iff _ _).mpr ⟨hn2,hn⟩

lemma primary_completed (hc : goodLambda^2∣c-1)
    (hn : goodLambda^2∣n-1) : goodLambda^2∣c*n^3-1 := by
  convert dvd_add (dvd_mul_of_dvd_left hc (n^3))
        (dvd_mul_of_dvd_left hn (n^2+n+1)) using 1 ; ring

end

def correctedFiniteCoefficient (I : Ideal O) (hI : primaryGenerator I≠0)
    (A s : O) (hA : A≠0) (H)  :=
  gaussTwo I hI * star (G A) * reciprocityCoefficient A s hA H

theorem correctedFiniteCoefficient_product (I J)
    (hI : CubicSieve.Admissible I) (hJ : CubicSieve.Admissible J)
    (hIJ : CubicSieve.Admissible (I*J)) (hIJcop : IsCoprime I J)
    (n m s r : O)
    (hc : Supported (Ideal.span {primaryGenerator I})) (hd : Supported (Ideal.span {primaryGenerator J}))
    (hn : Supported (Ideal.span {n})) (hm : Supported (Ideal.span {m}))
    (hs : Supported (Ideal.span {s})) (hr : Supported (Ideal.span {r}))
    (hpc : goodLambda^2∣primaryGenerator I-1) (hpd : goodLambda^2∣primaryGenerator J-1)
    (hpn : goodLambda^2∣n-1) (hpm : goodLambda^2∣m-1)
    (hps : goodLambda^2∣s-1) (hpr : goodLambda^2∣r-1)
    (hcop : IsCoprime (primaryGenerator I*n^3 *s) (primaryGenerator J*m^3 *r)) (H) :
    let A := primaryGenerator I*n^3
    let B := primaryGenerator J*m^3
    let hA := supportedElement_ne_zero A (supported_completed _ _ hc hn)
    let hB := supportedElement_ne_zero B (supported_completed _ _ hd hm)
    correctedFiniteCoefficient (I*J) hIJ.2 (A*B) (s*r) (mul_ne_zero hA hB) H =
      correctedFiniteCoefficient I hI.2 A s hA H * correctedFiniteCoefficient J hJ.2 B r hB H := by
  dsimp only
  let c := primaryGenerator I
  let d := primaryGenerator J
  let A := c*n^3
  let B := d*m^3
  have hAs := supported_completed c n hc hn
  have hBs := supported_completed d m hd hm
  have hAB := hcop.of_mul_left_left.of_mul_right_left
  have hnA : n∣A := by refine ⟨c*n^2,?_⟩; ring
  have hmB : m∣B := by refine ⟨d*m^2,?_⟩; ring
  have hcA := dvd_mul_right c (n^3)
  have hdB := dvd_mul_right d (m^3)
  have hphase := show sexticPair (c*n^3) (d*m^3) * sexticPair c d^2 * star (reciprocitySign (c*n^3) (d*m^3)) = 1 by
      have hcd3 := sexticPair_cube_supported c d hc hd hpc hpd ((hAB.of_isCoprime_of_dvd_left hcA).of_isCoprime_of_dvd_right hdB)
      have hcm3 := sexticPair_cube_supported c m hc hm hpc hpm ((hAB.of_isCoprime_of_dvd_left hcA).of_isCoprime_of_dvd_right hmB)
      have hnd3 := sexticPair_cube_supported n d hn hd hpn hpd ((hAB.of_isCoprime_of_dvd_left hnA).of_isCoprime_of_dvd_right hdB)
      have hnm3 := sexticPair_cube_supported n m hn hm hpn hpm ((hAB.of_isCoprime_of_dvd_left hnA).of_isCoprime_of_dvd_right hmB)
      have hRnm := reciprocitySign_sq n m (supported_residue_odd n hn) (supported_residue_odd m hm)
      rw [show sexticPair (c*n^3) (d*m^3)*sexticPair c d^2 = reciprocitySign (c*n^3) (d*m^3) by
          calc
            _ = sexticPair c d^3 * sexticPair c m^3 * sexticPair n d^3 *
                (sexticPair n m^3)^3 := by
              rw [sexticPair_mul_left, sexticPair_mul_right, sexticPair_mul_right,
                sexticPair_cube_left, sexticPair_cube_left, sexticPair_cube_right,
                sexticPair_cube_right]
              ring
            _ = reciprocitySign c d * reciprocitySign c m * reciprocitySign n d * reciprocitySign n m := by
              grind
            _ = _ := by
              rw [reciprocitySign_mul_left, reciprocitySign_mul_right, reciprocitySign_mul_right,
                reciprocitySign_cube_right c m (supported_residue_odd c hc) (supported_residue_odd m hm),
                reciprocitySign_symm (n^3) d,
                reciprocitySign_cube_right d n (supported_residue_odd d hd) (supported_residue_odd n hn),
                reciprocitySign_symm d n,
                reciprocitySign_cube_right (n^3) m (odd_residue_pow n (supported_residue_odd n hn) 3)
                  (supported_residue_odd m hm), reciprocitySign_symm (n^3) m,
                reciprocitySign_cube_right m n (supported_residue_odd m hm) (supported_residue_odd n hn),
                reciprocitySign_symm m n]
              ring,reciprocitySign_star,←pow_two]
      exact reciprocitySign_sq _ _
        (by simpa only [ActualEisensteinCoordinates.residue_mul] using
          (EisensteinEPrimaryPhase.odd_mul _ _ (supported_residue_odd c hc)
            (odd_residue_pow n (supported_residue_odd n hn) 3)))
        (by simpa only [ActualEisensteinCoordinates.residue_mul] using
          (EisensteinEPrimaryPhase.odd_mul _ _ (supported_residue_odd d hd)
            (odd_residue_pow m (supported_residue_odd m hm) 3)))
  change gaussTwo (I*J) hIJ.2 * star (G (A*B)) *
      reciprocityCoefficient (A*B) (s*r) _ H =
    gaussTwo I hI.2 * star (G A) * reciprocityCoefficient A s _ H *
    (gaussTwo J hJ.2 * star (G B) * reciprocityCoefficient B r _ H)
  rw [show gaussTwo (I*J) hIJ.2 = ProbePhase.sexticPair (primaryGenerator I) (primaryGenerator J)^2 * gaussTwo I hI.2 * gaussTwo J hJ.2 by
      rw [show gaussTwo (I*J) hIJ.2 = CubicSieve.cubicRow I (primaryGenerator J) * CubicSieve.cubicRow J (primaryGenerator I) * gaussTwo I hI.2 * gaussTwo J hJ.2 by
          let a := primaryGenerator I
          let b := primaryGenerator J
          let := OAI.ConcreteTraceCRT.finite_quotient_span hI.2
          let := OAI.ConcreteTraceCRT.finite_quotient_span hJ.2
          let := OAI.ConcreteTraceCRT.finite_quotient_span (mul_ne_zero hI.2 hJ.2)
          let : Fintype (OAI.SevenEighths.CenteredMomentCommonSupport.Residue a) := Fintype.ofFinite _
          let : Fintype (OAI.SevenEighths.CenteredMomentCommonSupport.Residue b) := Fintype.ofFinite _
          let : Fintype (OAI.SevenEighths.CenteredMomentCommonSupport.Residue (a*b)) := Fintype.ofFinite _
          have he := OAI.SevenEighths.CenteredMomentFirstPoisson.coprime_character_fourier a b hI.2 hJ.2 (by
              rw [← Ideal.isCoprime_span_singleton_iff]
              simpa only [a,b,(primaryGenerator_spec I hI.2).1,(primaryGenerator_spec J hJ.2).1] using hIJcop)
            (CubicSieve.principalCubicCharacter I hI) (CubicSieve.principalCubicCharacter J hJ) 1
          simp only [map_one] at he
          rw [gaussTwo_eq_elementFourier _ hIJ, gaussTwo_eq_elementFourier I hI,
            gaussTwo_eq_elementFourier J hJ]
          have hgen := primaryGenerator_mul I J
          rw [elementFourier_congr _ (a*b) hIJ.2 (mul_ne_zero hI.2 hJ.2) _ 1 hgen, show elementFourier (a*b) (mul_ne_zero hI.2 hJ.2) (CubicSieve.cubicRow (I*J)) 1 = CubicSieve.cubicRow I b * CubicSieve.cubicRow J a * elementFourier a hI.2 (CubicSieve.cubicRow I) 1 * elementFourier b hJ.2 (CubicSieve.cubicRow J) 1 by
              unfold elementFourier
              rw [tsum_fintype, tsum_fintype, tsum_fintype]
              calc
                _ = _ := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  obtain ⟨m,rfl⟩ := Ideal.Quotient.mk_surjective x
                  rw [CubicSieve.cubicRow_mul, show CubicSieve.cubicRow I (OAI.GaussianShiftedPartition.representative (a*b) (Ideal.Quotient.mk _ m)) = CubicSieve.cubicRow I m by
                      rw [← CubicSieve.principalCubicCharacter_mk I hI, ← CubicSieve.principalCubicCharacter_mk I hI]
                      congr 1
                      apply Ideal.Quotient.eq.mpr
                      exact Ideal.mem_span_singleton.mpr ((dvd_mul_right a b).trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (OAI.GaussianShiftedPartition.representative_spec (a*b) (Ideal.Quotient.mk _ m))))),show CubicSieve.cubicRow J (OAI.GaussianShiftedPartition.representative (a*b) (Ideal.Quotient.mk _ m)) = CubicSieve.cubicRow J m by
                      rw [← CubicSieve.principalCubicCharacter_mk J hJ, ← CubicSieve.principalCubicCharacter_mk J hJ]
                      congr 1
                      apply Ideal.Quotient.eq.mpr
                      exact Ideal.mem_span_singleton.mpr ((dvd_mul_left b a).trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (OAI.GaussianShiftedPartition.representative_spec (a*b) (Ideal.Quotient.mk _ m)))))]
                  simp only [OAI.SevenEighths.CenteredMomentFourier.frequencyReduction_mk, map_one, one_mul]
                  rw [CubicSieve.principalCubicCharacter_mk I hI m, CubicSieve.principalCubicCharacter_mk J hJ m]
                _ = _ := he
                _ = _ := by
                  rw [CubicSieve.principalCubicCharacter_mk I hI b,
                    CubicSieve.principalCubicCharacter_mk J hJ a,
                    residueGauss_principalCubicCharacter I hI, residueGauss_principalCubicCharacter J hJ]
                  simp only [elementFourier, tsum_fintype]
                  rfl, hgen, map_mul, norm_mul, Complex.ofReal_mul]
          ring]
      simp only [CubicSieve.cubicRow, ← idealRowHom_square, ProbePhase.sexticPair,
        (primaryGenerator_spec I hI.2).1, (primaryGenerator_spec J hJ.2).1, mul_pow],
    G_mul A B (supported_residue_odd A hAs) (supported_residue_odd B hBs),
    reciprocityCoefficient_product A B s r hAs hBs hs hr
      (primary_completed c n hpc hpn) (primary_completed d m hpd hpm) hps hpr hcop H]
  simp only [star_mul]
  change sexticPair c d^2 * gaussTwo I hI.2 * gaussTwo J hJ.2 *
    (star (reciprocitySign A B)*(star (G B)*star (G A))) *
    (sexticPair A B * reciprocityCoefficient A s _ H * reciprocityCoefficient B r _ H) = _
  grind
