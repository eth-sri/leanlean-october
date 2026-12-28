module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceSupport
public import OAI.NumberTheory.DirichletL.Moments.FirstActiveRadicalBudget

public section

namespace OAI.SevenEighths.CenteredMomentFirstNonexceptionalPrefactor

open ActualEisensteinCubic ConcretePrimeRowBridge HeckeFamily

lemma scalar_conductor_algebra (s μ K T N E r C F q q₁ q₂)
    (_hs:0≤s)(hμ:0≤μ)(hK:0≤K)(_hT:0<T)(hN:0<N)(hE:0<E)(hr:0<r)
    (hC:0≤C)(hF:0≤F)(hq:0≤q)(h₁:0≤q₁)(h₂:0≤q₂)
    (hscalar:s*T≤μ*C*K*Real.sqrt N/(E*r))
    (hc₁:q₁≤F*q*E*r^2)(hc₂:q₂≤F*q*E*r^2):
    s*T/N*Real.sqrt (q₁*q₂)≤μ*C*F*K*q*(r/Real.sqrt N) := by
  calc
    _≤_:=
      mul_le_mul (div_le_div_of_nonneg_right hscalar hN.le) (show Real.sqrt (q₁*q₂)≤ F * q * E * r ^ 2 by
          have hB : 0≤ F * q * E * r ^ 2 := (by positivity)
          have hh:=mul_le_mul hc₁ hc₂ h₂ hB
          simpa only [←pow_two,Real.sqrt_sq hB] using Real.sqrt_le_sqrt hh)
        (Real.sqrt_nonneg _) (by positivity)
    _=_:=by
      grind
