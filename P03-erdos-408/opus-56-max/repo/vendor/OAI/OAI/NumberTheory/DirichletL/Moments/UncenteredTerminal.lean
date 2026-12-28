module

public import OAI.NumberTheory.DirichletL.Moments.TerminalEnergy
public import OAI.NumberTheory.DirichletL.Moments.AbsoluteEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentUncenteredTerminal

open CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform CenteredMomentRectangle

local notation "O" => ActualEisensteinCubic.O

def uncenteredProfileCoefficient {ι } [Fintype ι]
    (R) (ν : ι → Ideal O → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂) (B₁ B₂ s) (v)  :=
  (∏ j,ν j (v (Sum.inl j))*Wslot j (Ideal.absNorm (v (Sum.inl j)) /P j))*
    (if IsCoprime (finiteTupleProduct v) R then 1 else 0)*
    (W₁ (Ideal.absNorm (B₁*v (Sum.inr 0)) /X₁)*
      W₂ (Ideal.absNorm (B₂*v (Sum.inr 1)) /X₂))*
    if s∣finiteTupleProduct v then 1 else 0

def comparisonScale (b : ℝ)  := 1/(2*max 1 b)

theorem comparison_first_zero (W : ℝ→ℂ) (a b) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) (B I : Ideal O) (hB : B≠0) :
    W ((Ideal.absNorm (B*I):ℝ)/comparisonScale b)=0 := by
  by_contra h
  have ht := hs h
  by_cases hI : I=0
  · simp only [hI,mul_zero,map_zero,Nat.cast_zero,zero_div,Set.mem_Icc] at ht
    grind
  have hn : 1≤(Ideal.absNorm (B*I):ℝ) :=
    QuadraticMainBoundary.norm_one_le (mul_ne_zero hB hI)
  have hmax : 1≤max 1 b := le_max_left _ _
  have hb : b≤max 1 b := le_max_right _ _
  rw [show Ideal.absNorm (B*I) /comparisonScale b= (Ideal.absNorm (B*I):ℝ)*(2*max 1 b) by simp [comparisonScale,div_eq_mul_inv]] at ht
  have hupper := ht.2
  nlinarith

theorem profileCoefficient_eq_uncentered {ι } [Fintype ι]
    (R : Ideal O) (ν : ι → Ideal O → ℂ) (Wslot) (P)
    (W₁ W₂) (a₁ b₁) (ha₁ : 0<a₁)
    (hs₁ : Function.support W₁⊆Set.Icc a₁ b₁)
    (X₁ X₂ Y₂) (B₁ B₂ s : Ideal O) (hB₁ : B₁≠0) :
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ (comparisonScale b₁) Y₂ B₁ B₂ s=
      uncenteredProfileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ B₁ B₂ s := by
  funext v
  simp only [profileCoefficient,idealRectangle,
    comparison_first_zero W₁ a₁ b₁ ha₁ hs₁ B₁ _ hB₁,
    zero_mul,sub_zero,uncenteredProfileCoefficient]
