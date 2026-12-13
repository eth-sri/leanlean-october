module

public import OAI.NumberTheory.DirichletL.Detector.LowGramFixedCoefficient
public import OAI.NumberTheory.DirichletL.Detector.GramMeanLift

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion

variable (u : Eisˣ) (a b : ℕ)

def numeratorExtension (r : Eis) (hr : Supported ⟮r⟯) : Eis→*ℂ :=
  numeratorBadTwist u a b r hr*movingNumeratorRow r hr

section
variable (r k n : Eis) (hr : Supported ⟮r⟯) (hpr : λ₀^2∣r-1)
  (hk : k=u.val*λ₀^a*(2:Eis)^b*r) (hn : Supported ⟮n⟯) (hpn : λ₀^2∣n-1)
include hpr hk hn hpn

lemma numeratorExtension_primary :
    numeratorExtension u a b r hr n=idealRowHom k ⟮n⟯ := by
  rw [hk]
  exact idealRowHom_factor_numerator u a b r n hr hpr hn hpn |>.symm

lemma numeratorExtension_neg_primary :
    numeratorExtension (-u) a b r hr n=idealRowHom (-k) ⟮n⟯ := by
  apply numeratorExtension_primary _ _ _ _ _ _ hr hpr _ hn hpn
  simp only [Units.val_neg,hk]
  ring

end

lemma numerator_good_norm_le (r k : Eis)
    (hk : k=u.val*λ₀^a*(2:Eis)^b*r) (hk0 : k≠0) :
    Ideal.absNorm ⟮r⟯≤Ideal.absNorm ⟮k⟯ := by
  apply Nat.le_of_dvd
  · exact Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hk0
  · simp [*]

end

section
open scoped Classical
open ProbePhysical CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

section
variable (σ : RayRing) (n : Eis)

def primaryCoefficient : ℂ :=
  if λ₀^2∣n-1 then gramCoefficientExtension S hS σ n else 0

lemma primaryCoefficient_norm :
    ‖primaryCoefficient S hS σ n‖≤1 := by
  unfold primaryCoefficient
  split_ifs
  · apply gramCoefficientExtension_norm
  · simp

end

def jointFixedModulus : EisIdeal :=
  gramFixedModulus S hS*⟮λ₀^2⟯*⟮(72:Eis)⟯

lemma jointFixedModulus_nonzero : jointFixedModulus S hS≠0 := by
  apply mul_ne_zero
  · apply mul_ne_zero <| gramFixedModulus_nonzero S hS
    exact Ideal.span_singleton_eq_bot.not.mpr <| pow_ne_zero _ ConcretePrimeRowBridge.goodLambda_prime.ne_zero
  simp

variable (σ : RayRing)

lemma primaryCoefficient_periodic (x y : Eis) (hxy : x-y∈jointFixedModulus S hS) :
    primaryCoefficient S hS σ x=primaryCoefficient S hS σ y := by
  have hg := gramCoefficientExtension_periodic S hS σ x y <| Ideal.mul_le_left <| Ideal.mul_le_left hxy
  have hp := Ideal.mem_span_singleton.mp <| Ideal.mul_le_right <| Ideal.mul_le_left hxy
  simp only [primaryCoefficient,show λ₀^2∣x-1↔λ₀^2∣y-1 by
    constructor
    · intro h
      convert dvd_sub h hp using 1 ; ring
    · intro h
      convert dvd_add hp h using 1 ; ring,hg]

variable (C : Eis) (u : Eisˣ) (a b : ℕ) (r : Eis) (hr : Supported ⟮r⟯)

def jointFixed (n₁ n₂ : Eis) : ℂ :=
  primaryCoefficient S hS σ (C*n₁)*star (primaryCoefficient S hS σ <| C*n₂)*
    numeratorBadTwist u a b r hr n₁*star (numeratorBadTwist (-u) a b r hr n₂)*
      sexticReciprocityPhase n₁ n₂

lemma jointFixed_norm (n₁ n₂ : Eis) :
    ‖jointFixed S hS σ C u a b r hr n₁ n₂‖≤1 := by
  unfold jointFixed
  simp only [norm_mul,norm_star]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans <| sexticReciprocityPhase_norm _ _
  refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans <| numeratorBadTwist_norm _ _ _ _ _ _
  refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans <| numeratorBadTwist_norm _ _ _ _ _ _
  exact mul_le_of_le_one_left (norm_nonneg _) (primaryCoefficient_norm _ _ _ _) |>.trans <| primaryCoefficient_norm _ _ _ _

lemma jointFixed_periodic (n₁ n₂ m₁ m₂ : Eis)
    (h₁ : n₁-m₁∈jointFixedModulus S hS) (h₂ : n₂-m₂∈jointFixedModulus S hS) :
    jointFixed S hS σ C u a b r hr n₁ n₂=jointFixed S hS σ C u a b r hr m₁ m₂ := by
  have hc₁ := primaryCoefficient_periodic S hS σ (C*n₁) (C*m₁)
    <| by rw [←mul_sub];exact jointFixedModulus S hS |>.mul_mem_left C h₁
  have hc₂ := primaryCoefficient_periodic S hS σ (C*n₂) (C*m₂)
    <| by rw [←mul_sub];exact jointFixedModulus S hS |>.mul_mem_left C h₂
  have hb₁ := numeratorBadTwist_periodic u a b r hr n₁ m₁ <| Ideal.mul_le_right h₁
  have hb₂ := numeratorBadTwist_periodic (-u) a b r hr n₂ m₂ <| Ideal.mul_le_right h₂
  have hfour (x y : Eis) (h : x-y∈jointFixedModulus S hS) :=
    (show (4:Eis)∣72 from ⟨18,by norm_num⟩).trans <| Ideal.mem_span_singleton.mp <| Ideal.mul_le_right h
  simp only [jointFixed,hc₁,hc₂,hb₁,hb₂,show sexticReciprocityPhase n₁ n₂=sexticReciprocityPhase m₁ m₂ by
    unfold sexticReciprocityPhase
    rw [QuadraticGaussRay.residue_eq_of_four_dvd_sub n₁ m₁ <| hfour _ _ h₁,
      QuadraticGaussRay.residue_eq_of_four_dvd_sub n₂ m₂ <| hfour _ _ h₂]]

end
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion
variable {ι : Type*} [Fintype ι]

section
variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

section
variable (σ : RayRing) (C k : Eis) (u : Eisˣ) (a b : ℕ) (r : Eis) (hr : Supported ⟮r⟯)
  (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)

def jointExtension (n₁ n₂ : Eis) : ℂ :=
  jointFixed S hS σ C u a b r hr n₁ n₂*
    (idealRowHom n₁ ⟮r⟯*star (idealRowHom n₂ ⟮r⟯))*
      globalExtension P hg c n₁ n₂ k

lemma jointExtension_norm (hc : ∀i,1≤c i)
    (n₁ n₂ : Eis) : ‖jointExtension S hS σ C k u a b r hr P hg c n₁ n₂‖≤Ideal.absNorm (∏i,P i^c i) := by
  rw [jointExtension,norm_mul]
  have ha : ‖jointFixed S hS σ C u a b r hr n₁ n₂*
      (idealRowHom n₁ ⟮r⟯*star (idealRowHom n₂ ⟮r⟯))‖≤1 := by
    rw [norm_mul,norm_mul,norm_star]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) <| norm_nonneg _)
      (jointFixed_norm _ _ _ _ _ _ _ _ _ _ _) |>.trans
      <| mul_le_of_le_one_left (norm_nonneg _) (idealRowHom_norm _ _) |>.trans <| idealRowHom_norm _ _
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _) |>.trans <| by simpa using globalExtension_norm P hg c hc n₁ n₂ k

end

def jointPeriod (P : ι→EisIdeal) (r : Eis) : EisIdeal :=
  jointFixedModulus S hS*(∏i,P i)*⟮r⟯

variable (σ : RayRing) (C k : Eis) (u : Eisˣ) (a b : ℕ) (r : Eis) (hr : Supported ⟮r⟯)
  (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)

lemma jointExtension_periodic
    (n₁ n₂ m₁ m₂ : Eis) (h₁ : n₁-m₁∈jointPeriod S hS P r) (h₂ : n₂-m₂∈jointPeriod S hS P r) :
    jointExtension S hS σ C k u a b r hr P hg c n₁ n₂=
      jointExtension S hS σ C k u a b r hr P hg c m₁ m₂ := by
  have hf := jointFixed_periodic S hS σ C u a b r hr n₁ n₂ m₁ m₂
    (Ideal.mul_le_left <| Ideal.mul_le_left h₁) <| Ideal.mul_le_left <| Ideal.mul_le_left h₂
  have hm₁ := idealRowHom_congr_mod ⟮r⟯ n₁ m₁ <| Ideal.mul_le_right h₁
  have hm₂ := idealRowHom_congr_mod ⟮r⟯ n₂ m₂ <| Ideal.mul_le_right h₂
  simp only [jointExtension,hf,hm₁,hm₂,globalExtension_periodic P hg c n₁ n₂ m₁ m₂ k k
    (Ideal.mul_le_right <| Ideal.mul_le_left h₁) (Ideal.mul_le_right <| Ideal.mul_le_left h₂) <| by simp]

lemma jointExtension_dilation_periodic
    (d n₁ n₂ m₁ m₂ : Eis) (h₁ : n₁-m₁∈jointPeriod S hS P r) (h₂ : n₂-m₂∈jointPeriod S hS P r) :
    jointExtension S hS σ C k u a b r hr P hg c (d*n₁) (d*n₂)=
      jointExtension S hS σ C k u a b r hr P hg c (d*m₁) (d*m₂) := by
  apply jointExtension_periodic
  · rw [←mul_sub];exact jointPeriod S hS P r |>.mul_mem_left d h₁
  · rw [←mul_sub];exact jointPeriod S hS P r |>.mul_mem_left d h₂

end
open ProbePhysical CompletedGauss CenteredMomentSupportedCorrelation

variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

theorem jointExtension_source (σ : RayRing)
    (C k : Eis) (hC : Supported ⟮C⟯)
    (u : Eisˣ) (a b : ℕ) (r : Eis) (hr : Supported ⟮r⟯)
    (hpr : λ₀^2∣r-1) (hk : k=u.val*λ₀^a*(2:Eis)^b*r)
    (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)
    (hc : ∀i,1≤c i) (hcop : Pairwise <| Function.onFun IsCoprime P)
    (he : ⟮C⟯=∏i,P i^c i)
    [Fintype <| Eis⧸∏i,P i^c i] [∀i,Fintype <| Eis⧸P i^c i]
    (n₁ n₂ : Eis) (h₁ : Supported ⟮n₁⟯) (h₂ : Supported ⟮n₂⟯)
    (hp₁ : λ₀^2∣n₁-1) (hp₂ : λ₀^2∣n₂-1) (hn : IsCoprime n₁ n₂) :
    jointExtension S hS σ C k u a b r hr P hg c n₁ n₂=
      primaryCoefficient S hS σ (C*n₁)*star (primaryCoefficient S hS σ <| C*n₂)*
        actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
          (supported_mul_elements C n₂ hC h₂) (C*k) := by
  rw [actual_common_lift C n₁ n₂ k hC h₁ h₂ hp₁ hp₂ hn,
    actualCommon_eq_globalExtension C hC P hg c hc hcop he n₁ n₂ k hn,
    ←numeratorExtension_primary u a b r k n₁ hr hpr hk h₁ hp₁,
    ←numeratorExtension_neg_primary u a b r k n₂ hr hpr hk h₂ hp₂]
  simp only [jointExtension,jointFixed,numeratorExtension,MonoidHom.mul_apply,
    movingNumeratorRow,MonoidHom.coe_mk,OneHom.coe_mk,star_mul]
  ring

lemma lowGramCoefficient_eq_primary
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (s : {I : EisIdeal // Supported I}) :
    lowGramCoefficient (calibrationForSet S hS) σ s=
      primaryCoefficient S hS σ (primaryGenerator s.val) := by
  have hp : λ₀^2∣primaryGenerator s.val-1 := primaryGenerator_spec s.val
    (supported_primaryGenerator_ne_zero s.val s.property) |>.2
  rw [primaryCoefficient,ite_eq_left hp]
  exact lowGramCoefficient_eq_extension S hS hbad σ s

end OAI.SevenEighths.ProbeGramCommon
