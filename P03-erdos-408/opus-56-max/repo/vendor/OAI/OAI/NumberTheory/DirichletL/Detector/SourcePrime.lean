module

public import OAI.NumberTheory.DirichletL.Detector.SourceCoefficient
public import OAI.NumberTheory.DirichletL.Detector.PhysicalLocalEuler

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge ProbePhase ProbePrimePower FiniteGaussPhase QuadraticGaussRay

local notation "O" => ActualEisensteinCubic.O

section
variable (p : O)

theorem gaussTwo_prime_localGamma (hp : Prime p)
    [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p})
    (hprimary : goodLambda^2∣p-1) (hI : primaryGenerator (Ideal.span {p})≠0) :
    gaussTwo (Ideal.span {p}) hI=localGamma p hp.ne_zero hg 2 := by
  let pp : Unit→O := fun _=>p
  have hpp : ∀i,pp i≠0 := fun _=>hp.ne_zero
  have hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {pp i})) := by
    simp
  have he := gaussTwo_eq_canonicalProductGauss pp hpp hcop (fun _=>hg) (fun _=>hprimary) (by simpa [pp] using hI)
  rw [canonicalProductGauss_cross_factors pp hpp hcop (fun _ => hg) (fun _ => 2)] at he
  simpa [pp,localGamma,ConcreteBreveE.normalizedTraceGauss] using he

lemma angularFactor_pow (n : ℕ) : angularFactor (p^n)=angularFactor p^n := by
  simp only [angularFactor,map_pow,norm_pow,Complex.ofReal_pow,div_pow]

end

lemma gaussTwo_one : gaussTwo (1:Ideal O) (by rw [primaryGenerator_one]; exact one_ne_zero)=1 := by
  rw [gaussTwo_eq_elementFourier 1 ⟨squarefree_one,by rw [primaryGenerator_one]; exact one_ne_zero⟩]
  simp only [primaryGenerator_one,map_one,norm_one,Complex.ofReal_one,div_one]
  have hrow (a : O) : CubicSieve.cubicRow 1 a=1 := by
    rw [CubicSieve.cubicRow,←idealRowHom_square,map_one,one_pow]
  rw [show CubicSieve.cubicRow 1=(fun _=>1) from funext hrow, show elementFourier 1 one_ne_zero (fun _=>1) 1=sexticGauss 1 one_ne_zero 1 by
      unfold elementFourier sexticGauss
      apply tsum_congr
      intro x
      simp only [Ideal.span_singleton_one,←Ideal.one_eq_top,map_one,one_mul],sexticGauss_one]

lemma corrected_prime_cubic_signal (p) (hp : p≠0)
    [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p})
    (hchar : ringChar (O ⧸ Ideal.span {p})≠2) (hprimary : goodLambda^2∣p-1)
    (hs : Supported (Ideal.span {p})) :
    localGamma p hp hg 2 * star (angularFactor p) * star (G p) = -(localGamma p hp hg 1)⁻¹ := by
  have hsig := show localGamma p hp hg 1 * localGamma p hp hg 2 = -FiniteGaussPhase.angularFactor p * G p by
      rw [show G p=MixedGaussConversion.localG p hp hg by
          let pp : Unit→O := fun _=>p
          have hpp : ∀i,pp i≠0 := fun _=>hp
          have hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {pp i})) := by
            simp
          have he := canonicalProductG_eq_fixedGValue pp hpp hcop (fun _=>hg)
            (fun _=>hchar) (fun _=>hprimary)
          unfold canonicalProductG at he
          rw [canonicalProductGauss_cross_factors pp hpp hcop (fun _ => hg) (fun _ => 3)] at he
          simpa [pp,G,fixedGQuotientValue,MixedGaussConversion.localG,breveLocalG,breveGamma3,
            ConcreteBreveE.normalizedTraceGauss] using he.symm]
      have he := breveGamma1_gamma2_eq_neg_alpha_G (Ideal.span {p}) hg hchar p rfl hp hprimary
      simpa only [localGamma, ConcreteBreveE.normalizedTraceGauss, pow_one,
        breveGamma1, breveGamma2, MixedGaussConversion.localG, FiniteGaussPhase.angularFactor,
        neg_div] using he
  have hn := localGamma_norm_one p hp hg hchar 1 (by decide) (by decide)
  have hne : localGamma p hp hg 1≠0 := by intro h; rw [h,norm_zero] at hn; norm_num at hn
  apply mul_left_cancel₀ hne
  calc
    _ = localGamma p hp hg 1*localGamma p hp hg 2 *star (angularFactor p)*star (G p) := by ring
    _ = -1 := by
      rw [hsig]
      calc
        _ = -(angularFactor p*star (angularFactor p))*(G p*star (G p)) := by ring
        _ = _ := by rw [show angularFactor p * star (angularFactor p) = 1 by
            rw [← starRingEnd_apply, Complex.mul_conj', norm_angularFactor p hp]
            norm_num,show G p*star (G p)=1 by
            rw [mul_comm]
            have hn := G_norm_one p (supported_residue_odd p hs) (cubicTwo_isUnit_of_odd p (supported_residue_odd p hs))
            rw [show star (G p) = (G p)⁻¹ from (Complex.inv_eq_conj hn).symm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by positivity))]; ring
    _ = _ := by grind
