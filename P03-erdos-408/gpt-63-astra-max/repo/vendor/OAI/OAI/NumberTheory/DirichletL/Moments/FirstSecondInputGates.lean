module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonGates

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstChildLower
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput
open CenteredMomentCommonExceptionalGates CenteredMomentCommonAllocationSum
variable {ι:Type*}[Fintype ι]

theorem child_lower (s:Input ι)(C R:HeckeIdeal)(hC:C≠0)
    (B:actualAllocations s.pools C)(τ:Character)(t Z r:ℝ)(hZ:1<Z)
    (hX₁:Z^r≤s.X₁)(hX₂:Z^r≤s.X₂)(hY₁:Z^r≤s.Y₁)(hY₂:Z^r≤s.Y₂):
    let d:=child s C R B τ t
    Z^(r-Real.logb Z 𝒩 C)≤d.X₁ ∧
    Z^(r-Real.logb Z 𝒩 C)≤d.X₂ ∧
    Z^(r-Real.logb Z 𝒩 C)≤d.Y₁ ∧
    Z^(r-Real.logb Z 𝒩 C)≤d.Y₂:=⟨extracted_lower s C hC B (Sum.inr 0) Z r s.X₁ hZ hX₁,
    extracted_lower s C hC B (Sum.inr 1) Z r s.X₂ hZ hX₂,
    extracted_lower s C hC B (Sum.inr 0) Z r s.Y₁ hZ hY₁,
    extracted_lower s C hC B (Sum.inr 1) Z r s.Y₂ hZ hY₂⟩

end OAI.SevenEighths.CenteredMomentFirstChildLower

namespace OAI.SevenEighths.CenteredMomentFirstSecondInputGates
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput
open CenteredMomentAmplificationChildSourceCaps CenteredMomentOriginalCommonHarmonic
open CenteredMomentOriginalChildEnergy CenteredMomentGaussEnergy CenteredMomentSectorLocalization

def exponent (A D P q ε ξ:ℝ):ℝ:=
  max (A+ε) <| max (2*A+D+ε+ξ/2) <| max (A+P+ε) q

structure Ready {ι:Type*}[Fintype ι](s:Input ι)(R:HeckeIdeal)(K Z ξ B:ℝ):Prop where
  puncture_ne : R≠0
  scale_pos : 0<K
  volume_cap : volume s≤Z^B
  source_nonneg : 0≤sourceRadius s
  source_cap : sourceRadius s≤Z^B
  conductor_cap : (s.η.modulus.absNorm:ℝ)≤Z^B
  puncture_cap : 𝒩 R≤Z^B
  nominal_pos : 0<nominal s K
  nominal_cap : nominal s K≤Z^B
  frequency_pos : 0<frequencyRadius (nominal s K) Z ξ
  frequency_cap : frequencyRadius (nominal s K) Z ξ≤Z^B

theorem normalized_zero {ι:Type*}[Fintype ι](s:Input ι)(R seed:HeckeIdeal)
    (hz:∀I:HeckeIdeal,(original s R seed).beta I=0)(W:𝒮ℂ)(K:ℝ):
    normalizedGaussSource s R seed W K=0:=by
  simp [normalizedGaussSource,sourceGaussEnergy,gaussEnergy,gaussPolynomial,hz]

end OAI.SevenEighths.CenteredMomentFirstSecondInputGates
