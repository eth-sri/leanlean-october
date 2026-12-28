module

public import OAI.NumberTheory.DirichletL.Detector.SourceCoefficient

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalRowCompletion CanonicalQuadraticSieve CubicEisenstein CompletedGauss ConcreteTraceCRT CenteredMomentCommonSupport ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

lemma supported_sixth_value (A v : O) (hA : Supported (Ideal.span {A}))
    (hcop : IsCoprime A v) : idealRowHom (v^6) (Ideal.span {A})=1 := by
  rw [idealRowHom_sixth_mask _ _ hA, ite_eq_left ((Ideal.isCoprime_span_singleton_iff A v).mpr hcop)]

variable (η : HeckeFamily.Character) (I : Ideal O)

theorem bareSourceCoefficient_sixth_frequency (hI : primaryGenerator I≠0) (A s : O)
    (hA : Supported (Ideal.span {A})) (hs : Supported (Ideal.span {s}))
    (v H : O) (hcop : IsCoprime v (A*s)) :
    bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) (v^6*H) =
      bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) H := by
  unfold bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  rw [show bareCongruenceCoefficient A s (supportedElement_ne_zero A hA) (v^6*H) = bareCongruenceCoefficient A s (supportedElement_ne_zero A hA) H by
      have he := show barePhysicalFourier A s (supportedElement_ne_zero A hA) (supportedElement_ne_zero s hs) (v^6*H) = barePhysicalFourier A s (supportedElement_ne_zero A hA) (supportedElement_ne_zero s hs) H by
          have hAs := mul_ne_zero (supportedElement_ne_zero A hA) (supportedElement_ne_zero s hs)
          let := finite_quotient_span hAs
          let : Fintype (Residue (A*s)) := Fintype.ofFinite _
          let u := residueUnit (A*s) (v^6) hcop.pow_left.symm
          have hF (x : Residue (A*s)) :
              movingQuotient A s (supportedElement_ne_zero s hs) ((u:Residue (A*s))*x) =
                movingQuotient A s (supportedElement_ne_zero s hs) x := by
            rw [show (u:Residue (A*s))=Ideal.Quotient.mk _ (v^6) by rfl,
              movingQuotient_unit_scale A s hs (v^6) hcop.of_mul_right_right.pow_left,
              supported_sixth_value A v hA hcop.of_mul_right_left.symm,
              supported_sixth_value s v hs hcop.of_mul_right_right.symm,inv_one,one_mul,one_mul]
          unfold barePhysicalFourier elementFourier
          simp only [tsum_fintype]
          change ∑ x,movingQuotient A s (supportedElement_ne_zero s hs) x *
            quotientTrace (A*s) hAs (Ideal.Quotient.mk _ (v^6*H)*x) =
            ∑ x,movingQuotient A s (supportedElement_ne_zero s hs) x *
              quotientTrace (A*s) hAs (Ideal.Quotient.mk _ H*x)
          simpa only [u,residueUnit_coe,map_mul] using show ∑ x,(movingQuotient A s (supportedElement_ne_zero s hs)) x*(quotientTrace (A*s) hAs) ((u: OAI.SevenEighths.CenteredMomentCommonSupport.Residue (A * s))* Ideal.Quotient.mk _ H *x) = ∑ x,(movingQuotient A s (supportedElement_ne_zero s hs)) x*(quotientTrace (A*s) hAs) (Ideal.Quotient.mk _ H *x) by
              symm
              rw [← Equiv.sum_comp u.mulLeft (fun x=>(movingQuotient A s (supportedElement_ne_zero s hs)) x*(quotientTrace (A*s) hAs) _)]
              simp only [Units.mulLeft_apply,hF]
              ring
      simp only [barePhysicalFourier_eq] at he
      have hn : (Ideal.absNorm (Ideal.span {s}):ℂ)≠0 := by
        exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr
          (Ideal.span_singleton_eq_bot.not.mpr (supportedElement_ne_zero s hs))
      grind]

theorem bareSourceCoefficient_product_frequency (J)
    (hI : CubicSieve.Admissible I) (hJ : CubicSieve.Admissible J)
    (hIJ : CubicSieve.Admissible (I*J)) (hIJcop : IsCoprime I J)
    (n m s r : O)
    (hc : Supported (Ideal.span {primaryGenerator I})) (hd : Supported (Ideal.span {primaryGenerator J}))
    (hn : Supported (Ideal.span {n})) (hm : Supported (Ideal.span {m}))
    (hs : Supported (Ideal.span {s})) (hr : Supported (Ideal.span {r}))
    (hpc : goodLambda^2∣primaryGenerator I-1) (hpd : goodLambda^2∣primaryGenerator J-1)
    (hpn : goodLambda^2∣n-1) (hpm : goodLambda^2∣m-1)
    (hps : goodLambda^2∣s-1) (hpr : goodLambda^2∣r-1)
    (hcop : IsCoprime (primaryGenerator I*n^3 *s) (primaryGenerator J*m^3 *r)) (a b : O)
    (hba : IsCoprime b (primaryGenerator I*n^3 *s))
    (hab : IsCoprime a (primaryGenerator J*m^3 *r)) :
    let A := primaryGenerator I*n^3
    let B := primaryGenerator J*m^3
    let hA := supportedElement_ne_zero A (supported_completed _ _ hc hn)
    let hB := supportedElement_ne_zero B (supported_completed _ _ hd hm)
    bareSourceCoefficient η (I*J) hIJ.2 (A*B) (s*r) (mul_ne_zero hA hB) ((a*b)^6) =
      bareSourceCoefficient η I hI.2 A s hA (a^6) * bareSourceCoefficient η J hJ.2 B r hB (b^6) := by
  have he := bareSourceCoefficient_product η I J hI hJ hIJ hIJcop n m s r
    hc hd hn hm hs hr hpc hpd hpn hpm hps hpr hcop ((a*b)^6)
  have hi := bareSourceCoefficient_sixth_frequency η I hI.2 _ s
    (supported_completed _ _ hc hn) hs b (a^6) hba
  have hj := bareSourceCoefficient_sixth_frequency η J hJ.2 _ r
    (supported_completed _ _ hd hm) hr a (b^6) hab
  rw [show b^6*a^6=(a*b)^6 by ring] at hi
  rw [show a^6*b^6=(a*b)^6 by ring] at hj
  grind
