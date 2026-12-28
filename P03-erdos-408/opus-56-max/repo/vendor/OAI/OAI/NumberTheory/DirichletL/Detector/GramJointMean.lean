module

public import OAI.NumberTheory.DirichletL.Detector.GramJointSource
public import OAI.NumberTheory.DirichletL.Detector.GramMeanLift

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss RayFourExpansion ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {ι : Type*} [Fintype ι]

variable (S : Finset Id) (hS : ∀P∈S,P.IsMaximal) (σ : RayRing) (C k : O) (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r})) (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,goodLambda∉P i) (c : ι→ℕ) (J : Id)

def jointRemainder (n₁ n₂)  :=
  jointFixed S hS σ C u a b r hr n₁ n₂*
    (idealRowHom n₁ J*star (idealRowHom n₂ (Ideal.span {r})))*globalExtension P hg c n₁ n₂ k

theorem jointExtension_local_factor (p : Id) [p.IsMaximal] (hgp : goodLambda∉p) (e : ℕ) (he : e≠0)
    (hfactor : Ideal.span {r}=J*p^e) (n₁ n₂ : O) :
    jointExtension S hS σ C k u a b r hr P hg c n₁ n₂=
      (actualSextic p hgp^e) (Ideal.Quotient.mk p n₁)*
        jointRemainder S hS σ C k u a b r hr P hg c J n₁ n₂ := by
  rw [jointExtension,show idealRowHom n₁ (Ideal.span {r})= idealRowHom n₁ J*(actualSextic p hgp^e) (Ideal.Quotient.mk p n₁) by rw [hfactor,map_mul,map_pow,idealRowHom_prime n₁ p hgp,MulChar.pow_apply' _ he],jointRemainder]
  ring

lemma jointRemainder_periodic_first (n m y) (h : n-m∈jointFixedModulus S hS*(∏i,P i)*J) :
    jointRemainder S hS σ C k u a b r hr P hg c J n y=
      jointRemainder S hS σ C k u a b r hr P hg c J m y := by
  simp only [jointRemainder,jointFixed_periodic S hS σ C u a b r hr n y m y
        (Ideal.mul_le_left (Ideal.mul_le_left h)) (by simp),idealRowHom_congr_mod J n m (Ideal.mul_le_right h),globalExtension_periodic P hg c n y m y k k
        (Ideal.mul_le_right (Ideal.mul_le_left h)) (by simp) (by simp)]
