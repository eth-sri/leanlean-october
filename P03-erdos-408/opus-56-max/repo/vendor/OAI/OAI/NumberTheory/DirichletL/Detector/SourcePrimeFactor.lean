module

public import OAI.NumberTheory.DirichletL.Detector.SourcePrime

public section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge ProbePhase ProbeEuler ProbePrimePower ProbeRow

local notation "O" => ActualEisensteinCubic.O

variable (η : HeckeFamily.Character) (p : O) (hp : Prime p) [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p}) (hchar : ringChar (O ⧸ Ideal.span {p})≠2) (hprimary : goodLambda^2∣p-1) (hs : Supported (Ideal.span {p})) (e l k : ℕ)
include hchar hprimary hs

theorem bareSourceCoefficient_prime_formula (j) (he : e≤1)
    (hI : primaryGenerator (Ideal.span {p^e})≠0) :
    bareSourceCoefficient η (Ideal.span {p^e}) hI (p^(e+3*l)) (p^k)
      (pow_ne_zero _ hp.ne_zero) (p^j) =
    (-1)^e * (localGamma p hp.ne_zero hg 1)⁻¹ ^e * targetMonoid η p ^e *
      (star (FiniteGaussPhase.angularFactor p)^3 * targetMonoid η p ^3 *
        star (localGamma p hp.ne_zero hg 3))^l *
      actualSextic (Ideal.span {p}) hg (-1) ^((e+3*l)*k+e*l+l.choose 2) *
      sourceScalar p hp hg (e+3*l) k j := by
  have ho := supported_residue_odd p hs
  have hself := reciprocitySign_self_eq_sextic_neg_one p hp.ne_zero hg hchar ho
  have hstar : star (actualSextic (Ideal.span {p}) hg (-1))=
      actualSextic (Ideal.span {p}) hg (-1) := by
    rw [←hself,reciprocitySign_star]
  unfold bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  rw [show gaussTwo (Ideal.span {p^e}) hI=localGamma p hp.ne_zero hg 2^e by
      rcases show e=0 ∨ e=1 by omega with rfl|rfl
      · simpa  using gaussTwo_one
      grind [gaussTwo_prime_localGamma],
    bareCongruenceCoefficient_all_prime_powers p hp hg,
    angularFactor_pow,map_pow,
    show G (p ^ (e + 3 * l)) = G p ^ e * G (p ^ 3) ^ l * reciprocitySign p p ^ (e * l + l.choose 2) by
        rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
        · grind [G_cube_power]
        · rw [pow_add, pow_one, G_mul p (p ^ (3 * l)) ho (odd_residue_pow p ho _),
            G_cube_power p ho l, pow_mul, reciprocitySign_pow_right p _ ho l,
            reciprocitySign_cube_right p p ho ho]
          ring,
    show G (p ^ 3) = ConcreteBreveE.normalizedTraceGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg ^ 3) by
        rw [G_cube p ho (cubicTwo_isUnit_of_odd p ho)]
        exact quadraticRayValue_eq_normalizedTraceGauss p hp.ne_zero hg hchar,
    reciprocitySign_pow_left p _ (odd_residue_pow p ho k),reciprocitySign_pow_right p p ho,
    hself]
  simp only [star_mul,star_pow,hstar]
  change targetMonoid η p ^(e+3*l) * star (FiniteGaussPhase.angularFactor p)^(e+3*l) *
    (localGamma p hp.ne_zero hg 2^e *
      (actualSextic (Ideal.span {p}) hg (-1) ^(e*l+l.choose 2) *
        (star (localGamma p hp.ne_zero hg 3)^l * star (G p)^e)) *
      ((actualSextic (Ideal.span {p}) hg (-1) ^k)^(e+3*l) *
        sourceScalar p hp hg (e+3*l) k j)) = _
  calc
    _ = (localGamma p hp.ne_zero hg 2 * star (FiniteGaussPhase.angularFactor p) * star (G p))^e *
      targetMonoid η p ^e *
      (star (FiniteGaussPhase.angularFactor p)^3* targetMonoid η p ^3*
        star (localGamma p hp.ne_zero hg 3))^l *
      actualSextic (Ideal.span {p}) hg (-1) ^((e+3*l)*k+e*l+l.choose 2) *
      sourceScalar p hp hg (e+3*l) k j := by
        ring
    _ = _ := by
      rw [corrected_prime_cubic_signal p hp.ne_zero hg hchar hprimary hs, neg_eq_neg_one_mul ((localGamma p hp.ne_zero hg 1)⁻¹),mul_pow]

theorem bareSourceCoefficient_weighted_prime (m : ℕ) (he : e≤1)
    (hI : primaryGenerator (Ideal.span {p^e})≠0) (x w z) :
    bareSourceCoefficient η (Ideal.span {p^e}) hI (p^(e+3*l)) (p^k)
      (pow_ne_zero _ hp.ne_zero) (p^(6*m)) *
      (Ideal.absNorm (Ideal.span {p}):ℂ)^(-(x+1/2)*(e:ℂ)-(1+3*x)*(l:ℂ)-w*(k:ℂ)-6*z*(m:ℂ)) =
    sourcePrincipalTerm p hp hg (targetMonoid η p) (actualACube η p) x w z e l k m := by
  rw [bareSourceCoefficient_prime_formula η p hp hg hchar hprimary hs e l k _ he hI]
  unfold sourcePrincipalTerm sourceWeightedScalar
  simp only [zpow_neg,zpow_natCast,←inv_pow,Complex.ofReal_natCast]
  have hpdiag := source_signed_phase
    (actualACube η p*star (localGamma p hp.ne_zero hg 3))
    (actualSextic (Ideal.span {p}) hg (-1)) (actualSextic_neg_one_sq _ hg) e l k
  simp only [localCubePhase] at hpdiag
  have ha : actualACube η p=
      star (FiniteGaussPhase.angularFactor p)^3* targetMonoid η p ^3 := rfl
  grind
