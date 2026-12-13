module

public import OAI.NumberTheory.DirichletL.Energy.PhysicalEntry
public import OAI.NumberTheory.DirichletL.Moments.AllocatedNaturalRadial

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceState
open scoped Classical
open HeckeFamily ConcreteTraceCRT CenteredMomentEnergyState CenteredMomentRadialEligibleEnergy
open CenteredMomentOriginalRadialComparison CenteredMomentNaturalRowSource
open CenteredMomentAllocatedNaturalRadial

def effectiveRadial (r:Radial):Radial:=
  {r with keep:=fun z=>r.keep z ∧ r.profile (‖eisEmbedding z‖^2/r.scale)≠0}

lemma radialEnergy_effective (r:Radial)(f:HeckeO→ℂ):
    radialEnergy f (effectiveRadial r).keep r.profile r.scale=
      radialEnergy f r.keep r.profile r.scale:=by
  unfold radialEnergy
  apply tsum_congr
  intro z
  by_cases hk:r.keep z <;> by_cases hz:r.profile (‖eisEmbedding z‖^2/r.scale)=0 <;>
    simp [effectiveRadial,hk,hz]

section
variable {Z Bmask bΦ:ℝ} (s:NaturalState Z Bmask bΦ)

def effectiveState :NaturalState Z Bmask bΦ:=
  {s with radial:=effectiveRadial s.radial
          row_ne_zero:=fun z hz=>s.row_ne_zero z hz.1
          nonexceptional:=fun z hz=>s.nonexceptional z hz.1}

section
variable (z:HeckeO) (hz:effectiveState s |>.radial.keep z)
include hz

lemma effective_row_norm :
    𝒩 ⟮z⟯≤bΦ*Z^s.rowWidth:=by
  rw [←ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,←s.scale_eq]
  exact div_le_iff₀ s.radial.scale_pos |>.mp <| s.radial_support hz.2

lemma effective_character_nonprincipal :
    (naturalCharacter s.character z).residue≠1:=by
  have hn:=s.row_ne_zero z hz.1
  rw [naturalCharacter_eq s.character z hn]
  exact naturalRow s.character z hn |>.nonprincipal hn s.fixedModulus s.puncture
    s.puncture_ne_zero <| s.nonexceptional z hz.1

end

lemma effective_character_cap (hbΦ:0≤bΦ)
    (z:HeckeO)(hz:effectiveState s |>.radial.keep z):
    (naturalCharacter s.character z |>.modulus.absNorm:ℝ)≤
      (fixedConductorFactor:ℝ)*bΦ*Z^s.width:=by
  have hn:=s.row_ne_zero z hz.1
  rw [naturalCharacter_eq s.character z hn]
  simpa only [NaturalState.width,add_comm s.characterWidth s.rowWidth] using (naturalRow s.character z hn |>.modulus_power_bound Z s.characterWidth s.rowWidth bΦ
    (zero_lt_one.trans_le s.base_ge_one) hbΦ s.modulus_bound <| effective_row_norm s z hz)

end

def comparisonFirst (Z M:ℝ):ℝ:=Z^(M/4)

variable (Z M X₁ X₂:ℝ)

def comparisonSecond :ℝ:=X₁*X₂/comparisonFirst Z M

lemma comparison_positive (hZ:0<Z)(hX₁:0<X₁)(hX₂:0<X₂):
    0<comparisonFirst Z M ∧ 0<comparisonSecond Z M X₁ X₂:=
  ⟨Real.rpow_pos_of_pos hZ _,div_pos (mul_pos hX₁ hX₂) <| Real.rpow_pos_of_pos hZ _⟩

lemma comparison_same_product (hZ:0<Z):
    comparisonFirst Z M*comparisonSecond Z M X₁ X₂=X₁*X₂:=by
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hZ <| M/4).ne'

lemma comparison_second_power (hZ:1<Z)(hX₁:0<X₁)(hX₂:0<X₂):
    comparisonSecond Z M X₁ X₂=Z^(Real.logb Z (X₁*X₂)-M/4):=by
  rw [Real.rpow_sub <| zero_lt_one.trans hZ,
    Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' <| mul_pos hX₁ hX₂]
  rfl

end OAI.SevenEighths.CenteredMomentEnergyReferenceState

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceReflection
open scoped Classical ContDiff
open HeckeFamily CenteredMomentNaturalRowSource

lemma conductorFactor_pos : 0<(fixedConductorFactor:ℝ):=by
  unfold fixedConductorFactor
  norm_cast
  apply Nat.mul_pos
  · exact Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr CenteredMomentSecondHeightFamily.fixedBadMask_ne_zero
  simp

end OAI.SevenEighths.CenteredMomentEnergyReferenceReflection

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceDivisors
open scoped Classical
open HeckeFamily CenteredMomentEnergyState

lemma divisor_norm {Z Bmask bΦ:ℝ}(s:NaturalState Z Bmask bΦ)
    (D:HeckeIdeals)(hD:D∈(CompletedGauss.primeSupport s.puncture).powerset):
    1≤𝒩 (∏P∈D,P) ∧ 𝒩 (∏P∈D,P)≤Z^Bmask:=by
  have hs :=Finset.mem_powerset.mp hD
  have hn:=IdealMobiusDivisorSum.support_product_ne_zero hs
  refine ⟨by exact_mod_cast (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hn),?_⟩
  apply le_trans _ s.puncture_bound
  exact_mod_cast Nat.le_of_dvd
    (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr s.puncture_ne_zero)
    <| map_dvd Ideal.absNorm <| IdealMobiusDivisorSum.support_product_dvd s.puncture_ne_zero hs

lemma divided_scale_power (Z Y N:ℝ)(hZ:1<Z)(hY:0<Y)(hN:0<N):
    Z^(Real.logb Z Y-Real.logb Z N)=Y/N:=by
  rw [Real.rpow_sub <| zero_lt_one.trans hZ,
    Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hY,
    Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hN]

theorem divisor_reflection_range {Z Bmask bΦ:ℝ}(s:NaturalState Z Bmask bΦ)
    (hZ:1<Z)(L Y:ℝ)(hwidth:s.width≤L)(hY:1≤Y)
    (D:HeckeIdeals)(hD:D∈(CompletedGauss.primeSupport s.puncture).powerset):
    let a:=Real.logb Z Y-Real.logb Z 𝒩 (∏P∈D,P);
    -Bmask≤a ∧ s.width≤L+Bmask+a ∧
      Z^a=Y/𝒩 (∏P∈D,P):=by
  dsimp only
  obtain ⟨hn,hcap⟩:=divisor_norm s D hD
  have hp :=zero_lt_one.trans_le hn
  have hlogN :=
    Real.logb_le_iff_le_rpow hZ hp |>.mpr hcap
  have hlogY:=Real.logb_nonneg hZ hY
  refine ⟨by linarith,by linarith,divided_scale_power Z Y _ hZ (zero_lt_one.trans_le hY) hp⟩

end OAI.SevenEighths.CenteredMomentEnergyReferenceDivisors
