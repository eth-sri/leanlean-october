module

public import OAI.NumberTheory.DirichletL.Detector.SourcePrime
public import OAI.NumberTheory.DirichletL.Detector.HighSeries
public import OAI.NumberTheory.DirichletL.IdealEuler

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve
open ConcretePrimeRowBridge ProbePhase ProbeEuler ProbePrimePower ProbeRow

section
variable (η : HeckeFamily.Character) (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hchar : ringChar (Eis ⧸ ⟮p⟯)≠2)
  (hprimary : goodLambda^2∣p-1) (hs : Supported ⟮p⟯)
include hchar hprimary hs

theorem bareSourceCoefficient_prime_formula (e l k j : ℕ) (he : e≤1)
    (hI : primaryGenerator ⟮p^e⟯≠0) :
    bareSourceCoefficient η ⟮p^e⟯ hI (p^(e+3*l)) (p^k)
      (pow_ne_zero _ hp.ne_zero) (p^j) =
    (-1:ℂ)^e * ((localGamma p hp.ne_zero hg 1)⁻¹)^e * (targetMonoid η p)^e *
      (star (FiniteGaussPhase.angularFactor p)^3 * (targetMonoid η p)^3 *
        star (localGamma p hp.ne_zero hg 3))^l *
      (actualSextic ⟮p⟯ hg <| -1)^((e+3*l)*k+e*l+l.choose 2) *
      sourceScalar p hp hg (e+3*l) k j := by
  have ho := supported_residue_odd p hs
  have hself := reciprocitySign_self_eq_sextic_neg_one p hp.ne_zero hg hchar ho
  have hstar : star (actualSextic ⟮p⟯ hg <| -1)=
      actualSextic ⟮p⟯ hg (-1) := by
    rw [←hself,reciprocitySign_star]
  unfold bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  rw [gaussTwo_prime_power_small p hp hg hprimary e he hI,
    bareCongruenceCoefficient_all_prime_powers p hp hg,
    angularFactor_pow,map_pow,
    G_completed_prime_power p ho e l he,
    G_cube_eq_normalizedTraceGauss p hp.ne_zero hg hchar ho,
    reciprocitySign_pow_left p _ <| odd_residue_pow p ho k,reciprocitySign_pow_right p p ho,
    hself]
  change _ = _
  simp only [star_mul,star_pow,hstar]
  change (targetMonoid η p)^(e+3*l) * star (FiniteGaussPhase.angularFactor p)^(e+3*l) *
    (localGamma p hp.ne_zero hg 2^e *
      ((actualSextic ⟮p⟯ hg <| -1)^(e*l+l.choose 2) *
        (star (localGamma p hp.ne_zero hg 3)^l * star (G p)^e)) *
      (((actualSextic ⟮p⟯ hg <| -1)^k)^(e+3*l) *
        sourceScalar p hp hg (e+3*l) k j)) = _
  calc
    _ = (localGamma p hp.ne_zero hg 2 * star (FiniteGaussPhase.angularFactor p) * star (G p))^e *
      (targetMonoid η p)^e *
      (star (FiniteGaussPhase.angularFactor p)^3*(targetMonoid η p)^3*
        star (localGamma p hp.ne_zero hg 3))^l *
      (actualSextic ⟮p⟯ hg <| -1)^((e+3*l)*k+e*l+l.choose 2) *
      sourceScalar p hp hg (e+3*l) k j := by
        ring
    _ = _ := by
      rw [corrected_prime_cubic_signal p hp.ne_zero hg hchar hprimary hs]
      ring

theorem bareSourceCoefficient_weighted_prime (e l k m : ℕ) (he : e≤1)
    (hI : primaryGenerator ⟮p^e⟯≠0) (x w z : ℂ) :
    bareSourceCoefficient η ⟮p^e⟯ hI (p^(e+3*l)) (p^k)
      (pow_ne_zero _ hp.ne_zero) (p^(6*m)) *
      (Ideal.absNorm ⟮p⟯:ℂ)^(-(x+1/2)*(e:ℂ)-(1+3*x)*(l:ℂ)-w*(k:ℂ)-6*z*(m:ℂ)) =
    sourcePrincipalTerm p hp hg (targetMonoid η p) (actualACube η p) x w z e l k m := by
  rw [bareSourceCoefficient_prime_formula η p hp hg hchar hprimary hs e l k (6*m) he hI]
  unfold sourcePrincipalTerm sourceWeightedScalar
  simp only [zpow_neg,zpow_natCast,←inv_pow,Complex.ofReal_natCast]
  have hpdiag := source_signed_phase
    (actualACube η p*star (localGamma p hp.ne_zero hg 3))
    (actualSextic ⟮p⟯ hg <| -1) (actualSextic_neg_one_sq _ hg) e l k
  simp only [localCubePhase] at hpdiag
  have ha : actualACube η p=
      star (FiniteGaussPhase.angularFactor p)^3*targetMonoid η p^3 := rfl
  grind

end
open scoped Classical
open CubicEisenstein

lemma primaryGenerator_prime_power (p : Eis) (hp : p≠0) (hprimary : goodLambda^2∣p-1) (e : ℕ) :
    primaryGenerator (⟮p⟯^e)=p^e := by
  rw [primaryGenerator_pow,primaryGenerator_span p hp hprimary]

section
variable (η : HeckeFamily.Character) (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
include hp

lemma prime_power_small_squarefree (e : ℕ) (he : e≤1) :
    Squarefree <| ⟮p⟯^e := by
  have hP :=
    Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero) inferInstance
  have hcases : e=0 ∨ e=1 := by omega
  rcases hcases with rfl|rfl
  · exact (squarefree_one : Squarefree (1:EisIdeal))
  · simpa using hP.squarefree

theorem bareIdealHighCoefficient_at_prime (hprimary : goodLambda^2∣p-1)
    (hs : Supported ⟮p⟯) (e l k m : ℕ) (he : e≤1) :
    bareIdealHighCoefficient η 1 (⟮p⟯^e) (⟮p⟯^l)
      (⟮p⟯^k) (⟮p⟯^m) =
    bareSourceCoefficient η ⟮p^e⟯
      (by rw [← Ideal.span_singleton_pow,primaryGenerator_prime_power p hp.ne_zero hprimary e];
          exact pow_ne_zero _ hp.ne_zero)
      (p^(e+3*l)) (p^k) (pow_ne_zero _ hp.ne_zero) (p^(6*m)) := by
  have hguard : Squarefree (⟮p⟯^e) ∧ Supported (⟮p⟯^e) ∧
      Supported (⟮p⟯^l) ∧ Supported (⟮p⟯^k) ∧ Supported (⟮p⟯^m) :=
    ⟨prime_power_small_squarefree p hp e he,supported_pow hs e,supported_pow hs l,supported_pow hs k,supported_pow hs m⟩
  unfold bareIdealHighCoefficient
  rw [dite_eq_left hguard]
  simp only [primaryGenerator_prime_power p hp.ne_zero hprimary,one_mul]
  have hA : p^e*(p^l)^3=p^(e+3*l) := by rw [←pow_mul,Nat.mul_comm l 3,←pow_add]
  simp only [hA,show (p^m)^6=p^(6*m) by rw [←pow_mul,Nat.mul_comm m 6],Ideal.span_singleton_pow]

end

lemma fullIdealWeight_power (s : ℂ) (I : EisIdeal) (n : ℕ) :
    fullIdealWeight s (I^n)=fullIdealWeight s I^n := IdealEuler.normWeight s |>.map_pow I n

lemma prime_spectral_weights (p : Eis) (hp : p≠0) (e l k m : ℕ) (x w z : ℂ) :
    fullIdealWeight (x+1/2) (⟮p⟯^e) *
      fullIdealWeight (1+3*x) (⟮p⟯^l) *
      fullIdealWeight w (⟮p⟯^k) * fullIdealWeight (6*z) (⟮p⟯^m) =
    (Ideal.absNorm ⟮p⟯:ℂ)^(-(x+1/2)*(e:ℂ)-(1+3*x)*(l:ℂ)-w*(k:ℂ)-6*z*(m:ℂ)) := by
  have hI : (⟮p⟯:EisIdeal)≠0 := Ideal.span_singleton_eq_bot.not.mpr hp
  have hQ : (Ideal.absNorm ⟮p⟯:ℂ)≠0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hI
  simp only [fullIdealWeight_power]
  simp only [fullIdealWeight,ite_eq_right hI]
  rw [←Complex.cpow_mul_nat,←Complex.cpow_mul_nat,←Complex.cpow_mul_nat,←Complex.cpow_mul_nat,
    ←Complex.cpow_add _ _ hQ,←Complex.cpow_add _ _ hQ,←Complex.cpow_add _ _ hQ]
  congr 1
  ring

variable (η : HeckeFamily.Character)

theorem bareIdealHighSummand_at_prime (p : Eis) (hp : Prime p)
    [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)
    (hchar : ringChar (Eis ⧸ ⟮p⟯)≠2) (hprimary : goodLambda^2∣p-1)
    (hs : Supported ⟮p⟯) (e l k m : ℕ) (he : e≤1) (x w z : ℂ) :
    bareIdealHighSummand η 1 x w z (⟮p⟯^e) (⟮p⟯^l)
      (⟮p⟯^k) (⟮p⟯^m) =
    sourcePrincipalTerm p hp hg (targetMonoid η p) (actualACube η p) x w z e l k m := by
  unfold bareIdealHighSummand
  rw [bareIdealHighCoefficient_at_prime η p hp hprimary hs e l k m he]
  have hw := prime_spectral_weights p hp.ne_zero e l k m x w z
  simp only [mul_assoc] at hw ⊢
  rw [hw]
  simpa only [mul_assoc] using
    bareSourceCoefficient_weighted_prime η p hp hg hchar hprimary hs e l k m he _ x w z

def idealHighLocalFactor (P : EisIdeal) (x w z : ℂ) : ℂ :=
  ∑ e : Fin 2, ∑' l, ∑' k, ∑' m,
    bareIdealHighSummand η 1 x w z (P^e.val) (P^l) (P^k) (P^m)

variable (p : Eis) (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal]
  (hg : goodLambda∉⟮p⟯) (hchar : ringChar (Eis ⧸ ⟮p⟯)≠2)
  (hprimary : goodLambda^2∣p-1) (hs : Supported ⟮p⟯) (x w z : ℂ)
include hp hg hchar hprimary hs

theorem idealHighLocalFactor_eq_source :
    idealHighLocalFactor η ⟮p⟯ x w z =
      sourcePrincipalSeries p hp hg (targetMonoid η p) (actualACube η p) x w z := by
  unfold idealHighLocalFactor sourcePrincipalSeries
  apply Finset.sum_congr rfl
  intro e he
  apply tsum_congr
  intro l
  apply tsum_congr
  intro k
  apply tsum_congr
  intro m
  exact bareIdealHighSummand_at_prime η p hp hg hchar hprimary hs e.val l k m (by omega) x w z

theorem idealHighLocalFactor_euler_identity
    (hV : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1)
    (hR : ‖coordR (Ideal.absNorm ⟮p⟯) (actualACube η p^2) x z‖<1)
    (hW : ‖coordW (Ideal.absNorm ⟮p⟯) 1 w‖<1)
    (hD : 1-coordD (Ideal.absNorm ⟮p⟯) (targetMonoid η p) 1 x≠0) :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    idealHighLocalFactor η ⟮p⟯ x w z =
      (1-coordD Q (targetMonoid η p) 1 x) / ((1-coordV Q z)*(1-coordW Q 1 w)) *
        unramifiedClosed Q (actualACube η p^2) (targetMonoid η p) 1 x w z := by
  rw [idealHighLocalFactor_eq_source η p hp hg hchar hprimary hs]
  apply sourcePrincipalSeries_euler_identity <;> assumption

end OAI.SevenEighths.ProbePhysical
