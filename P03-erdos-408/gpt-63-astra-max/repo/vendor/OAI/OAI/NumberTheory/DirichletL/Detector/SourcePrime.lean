module

public import OAI.NumberTheory.DirichletL.Detector.LocalPhysical
public import OAI.NumberTheory.DirichletL.Detector.SourceLocal
public import OAI.NumberTheory.DirichletL.Detector.SourceCoefficient

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge CanonicalRowCompletion GaussianShiftedPartition
open ProbeEuler

lemma outerQuotient_mk (s H : Eis) :
    outerQuotient s (Ideal.Quotient.mk _ H)=idealRowHom H ⟮s⟯ := by
  unfold outerQuotient
  apply idealRowHom_congr_mod
  exact Ideal.Quotient.eq.mp <| representative_spec _ _

theorem bareCongruenceCoefficient_all_prime_powers (p : Eis) (hp : Prime p)
    [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯) (t k j : ℕ) :
    bareCongruenceCoefficient (p^t) (p^k) (pow_ne_zero _ hp.ne_zero) (p^j) =
      sourceScalar p hp hg t k j := by
  cases t with
  | zero =>
    simp only [pow_zero]
    rw [bareCongruenceCoefficient_inner_one _ <| pow_ne_zero _ hp.ne_zero, outerQuotient_mk]
    unfold sourceScalar
    rw [ite_eq_left rfl]
    by_cases hk : k=0
    · subst k
      simp only [pow_zero, Ideal.span_singleton_one, ← Ideal.one_eq_top, map_one, ite_true]
    · rw [ite_eq_right hk, ← Ideal.span_singleton_pow, map_pow, idealRowHom_prime _ _ hg,
        MulChar.pow_apply' _ hk]
  | succ n =>
    rw [bareCongruenceCoefficient_prime_power p hp hg n k j]
    rfl

open CompletedGauss CanonicalQuadraticSieve ProbePhase ProbePrimePower FiniteGaussPhase
open QuadraticGaussRay

section
variable (p : Eis)

theorem gaussTwo_prime_localGamma (hp : Prime p)
    [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)
    (hprimary : goodLambda^2∣p-1) (hI : primaryGenerator ⟮p⟯≠0) :
    gaussTwo ⟮p⟯ hI=localGamma p hp.ne_zero hg 2 := by
  let pp : Unit→Eis := fun _=>p
  have hpp : ∀i,pp i≠0 := fun _=>hp.ne_zero
  have hcop : CoprimeSpans pp := fun i j hij => hij (Subsingleton.elim i j) |>.elim
  have he := gaussTwo_eq_canonicalProductGauss pp hpp hcop (fun _=>hg) (fun _=>hprimary) <| by simpa [pp] using hI
  rw [canonicalProductGauss_cross_factors pp hpp hcop (fun _ => hg) fun _ => 2] at he
  simpa [pp,localGamma,ConcreteBreveE.normalizedTraceGauss] using he

section
variable (hp : p≠0) [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)
  (hchar : ringChar (Eis ⧸ ⟮p⟯)≠2) (hprimary : goodLambda^2∣p-1)
include hchar hprimary

theorem G_prime_localG :
    G p=MixedGaussConversion.localG p hp hg := by
  let pp : Unit→Eis := fun _=>p
  have hpp : ∀i,pp i≠0 := fun _=>hp
  have hcop : CoprimeSpans pp := fun i j hij => hij (Subsingleton.elim i j) |>.elim
  have he := canonicalProductG_eq_fixedGValue pp hpp hcop (fun _=>hg)
    (fun _=>hchar) fun _=>hprimary
  unfold canonicalProductG at he
  rw [canonicalProductGauss_cross_factors pp hpp hcop (fun _ => hg) fun _ => 3] at he
  simpa [pp,G,fixedGQuotientValue,MixedGaussConversion.localG,breveLocalG,breveGamma3,
    ConcreteBreveE.normalizedTraceGauss] using he.symm

theorem localGamma_one_two_full_signal :
    localGamma p hp hg 1 * localGamma p hp hg 2 =
      -FiniteGaussPhase.angularFactor p * G p := by
  rw [G_prime_localG p hp hg hchar hprimary]
  apply localGamma_one_two_signal <;> assumption

end

lemma angularFactor_pow (n : ℕ) : angularFactor (p^n)=angularFactor p^n := by
  simp only [angularFactor,map_pow,norm_pow,Complex.ofReal_pow,div_pow]

end

lemma gaussTwo_one : gaussTwo (1:EisIdeal) (by rw [primaryGenerator_one]; exact one_ne_zero)=1 := by
  rw [gaussTwo_eq_elementFourier (1:EisIdeal) ⟨squarefree_one,by rw [primaryGenerator_one]; exact one_ne_zero⟩]
  simp only [primaryGenerator_one,map_one,norm_one,Complex.ofReal_one,div_one]
  have hrow (a : Eis) : CubicSieve.cubicRow (1:EisIdeal) a=1 := by
    rw [CubicSieve.cubicRow,←idealRowHom_square,map_one,one_pow]
  rw [show CubicSieve.cubicRow (1:EisIdeal)=(fun _=>1) from funext hrow]
  rw [show elementFourier 1 one_ne_zero (fun _=>1) 1=sexticGauss 1 one_ne_zero 1 by
    unfold elementFourier sexticGauss
    apply tsum_congr
    intro x
    simp only [Ideal.span_singleton_one,←Ideal.one_eq_top,map_one,one_mul],sexticGauss_one]

lemma gaussTwo_prime_power_small (p : Eis) (hp : Prime p)
    [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)
    (hprimary : goodLambda^2∣p-1) (e : ℕ) (he : e≤1)
    (hI : primaryGenerator ⟮p^e⟯≠0) :
    gaussTwo ⟮p^e⟯ hI=localGamma p hp.ne_zero hg 2^e := by
  have hcases : e=0 ∨ e=1 := by omega
  rcases hcases with rfl|rfl
  · simpa using gaussTwo_one
  · have hi : primaryGenerator ⟮p⟯≠0 := by simpa only [pow_one] using hI
    simpa using gaussTwo_prime_localGamma p hp hg hprimary hi

lemma corrected_prime_cubic_signal (p : Eis) (hp : p≠0)
    [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)
    (hchar : ringChar (Eis ⧸ ⟮p⟯)≠2) (hprimary : goodLambda^2∣p-1)
    (hs : Supported ⟮p⟯) :
    localGamma p hp hg 2 * star (angularFactor p) * star (G p) = -(localGamma p hp hg 1)⁻¹ := by
  have hsig := localGamma_one_two_full_signal p hp hg hchar hprimary
  have hn := localGamma_norm_one p hp hg hchar 1 (by decide) <| by decide
  have hne : localGamma p hp hg 1≠0 := by intro h; rw [h,norm_zero] at hn; norm_num at hn
  have hG : G p*star (G p)=1 := by
    rw [mul_comm]
    exact G_conjugate_cancel p (supported_residue_odd p hs)
      <| cubicTwo_isUnit_of_odd p <| supported_residue_odd p hs
  apply mul_left_cancel₀ hne
  calc
    _ = localGamma p hp hg 1*localGamma p hp hg 2*star (angularFactor p)*star (G p) := by ring
    _ = -1 := by
      rw [hsig]
      trans -(angularFactor p*star (angularFactor p))*(G p*star (G p))
      · ring
      · rw [angularFactor_mul_star p hp,hG]; ring
  rw [mul_neg,mul_inv_cancel₀ hne]

end OAI.SevenEighths.ProbePhysical
