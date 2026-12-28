module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationEnergy
public import OAI.NumberTheory.DirichletL.Moments.Extraction

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationShortening

open CanonicalQuadraticSieve CanonicalRowCompletion ConcretePrimeRowBridge CenteredMomentGaussEnergy CenteredMomentSupportedCorrelation CenteredMomentUnequal CenteredMomentAmplification CenteredMomentAmplificationLocal ProbePhysical

local notation "O" => ActualEisensteinCubic.O

variable (p : O)

def residualCharacter (k) (u)  :=
  sexticReciprocityPhase p u ^ k * idealRowHom u (Ideal.span {p}) ^ (2*k)

theorem gauss_primary_power_product (u : O) (k : ℕ)
    (hp : Supported (Ideal.span {p})) (hu : Supported (Ideal.span {u}))
    (hpp : goodLambda^2 ∣ p-1) (hup : goodLambda^2 ∣ u-1)
    (hcop : IsCoprime p u) (h : O) :
    sexticGauss (p^k*u) (mul_ne_zero (pow_ne_zero _ (supportedElement_ne_zero p hp))
      (supportedElement_ne_zero u hu)) h =
      residualCharacter p k u * sexticGauss (p^k) (pow_ne_zero _ (supportedElement_ne_zero p hp)) h *
        sexticGauss u (supportedElement_ne_zero u hu) h := by
  rw [sexticGauss_coprime_product (p^k) u (supported_power p hp k) hu hcop.pow_left,
    show idealRowHom u (Ideal.span {p^k}) * idealRowHom (p^k) (Ideal.span {u}) = residualCharacter p k u by
        rw [← Ideal.span_singleton_pow,map_pow,idealRowHom_argument_pow p k _ hu,
          idealRowHom_primary_reciprocity u p hup hpp hu hp,
          sexticReciprocityPhase_symm u p,mul_pow]
        unfold residualCharacter
        rw [show 2*k=k+k by omega,pow_add]
        ring]

section
variable (k : ℕ)

def primeRoot  :=
  (Real.sqrt (Ideal.absNorm (Ideal.span {p}) ^k) : ℂ)

theorem primeRoot_sq :
    primeRoot p k * primeRoot p k = Ideal.absNorm (Ideal.span {p}) ^k := by
  rw [primeRoot,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_pow,
    Complex.ofReal_natCast]

end

section
variable (u : O)

section
variable (k : ℕ)

theorem modulusRoot_product :
    Real.sqrt (Ideal.absNorm (Ideal.span {p^k*u})) =
      primeRoot p k * Real.sqrt (Ideal.absNorm (Ideal.span {u})) := by
  simp only [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow,
    map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity :
      0 ≤ (Ideal.absNorm (Ideal.span {p}) : ℝ)^k),Complex.ofReal_mul,primeRoot]

theorem gaussRow_shortening
    (hp : Supported (Ideal.span {p})) (hu : Supported (Ideal.span {u}))
    (hpp : goodLambda^2 ∣ p-1) (hup : goodLambda^2 ∣ u-1)
    (hcop : IsCoprime p u) (h : O) :
    gaussRow (p^k*u) (supported_mul_elements _ _ (supported_power p hp k) hu) h =
      residualCharacter p k u *
        (sexticGauss (p^k) (pow_ne_zero _ (supportedElement_ne_zero p hp)) h / primeRoot p k) *
          gaussRow u hu h := by
  unfold gaussRow
  grind [gauss_primary_power_product, modulusRoot_product]

end

theorem supported_phase_sq (hp : Supported (Ideal.span {p}))
    (hu : Supported (Ideal.span {u})) : sexticReciprocityPhase p u ^ 2 = 1 := by
  unfold sexticReciprocityPhase
  exact_mod_cast QuadraticAllOddCRT.quadraticRaySign_sq _ _
    (supported_residue_odd p hp) (supported_residue_odd u hu)

end

def errorScalar (hp : p ≠ 0) (n) (h : O)  :=
  centralLocal p hp n h - centralLocal p hp n (p^6*h)

theorem centralLocal_unit_zero (hp : Prime p) [(Ideal.span {p}).IsMaximal]
    (hs : Supported (Ideal.span {p})) (hg : goodLambda ∉ Ideal.span {p})
    (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2) (n) (hn : n ≠ 0)
    (h : O) (hph : ¬p ∣ h) : centralLocal p hp.ne_zero n h = 0 := by
  unfold centralLocal
  rw [← mul_one h,sexticGauss_unit_scale _ (supported_power p hs (n+1)) h 1
    ((hp.irreducible.coprime_iff_not_dvd.mpr hph).symm.pow_right),
    gauss_prime_power_one p hp hg hc]
  grind
