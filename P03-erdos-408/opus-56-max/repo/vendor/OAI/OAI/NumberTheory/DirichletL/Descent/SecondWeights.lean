module

public import OAI.NumberTheory.DirichletL.Descent.SecondSourceProfile

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

section
variable (Ψ : Eis →* ℂ) (m c d : Eis) (z : SecondRayIndex)

def secondSignedSourceWeight
    (x)  :=
  (‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) x.sourceCommon‖^2 : ℝ) *
    UniqueFactorizationMonoid.moebius (∏ i ∈ x.divisor, Ideal.span {p i}) *
    secondCommonWeight p hp hcop hg (secondRayMinus Ψ z) (secondRayPlus Ψ z)
      m (secondExpansionQuotient p x) c d (primeSubsetGenerator (fun i => Ideal.span {p i}) x.divisor)
      x.frequency (-x.frequency) x.overlap

theorem expansionProfileWeight_eq_signed (Y) (x) :
    expansionProfileWeight p hp hcop hg Ψ m c d z Y x =
      Y *secondRayCoefficient z*secondSignedSourceWeight p hp hcop hg Ψ m c d z x := by
  simp only [expansionProfileWeight,secondSignedSourceWeight,secondTotalWeight]
  ring

end

theorem secondSignedSourceWeight_norm_le_one
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    (Ψ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (m c d) (z)
    (x) :
    ‖secondSignedSourceWeight p hp hcop hg Ψ m c d z x‖ ≤ 1 := by
  simp only [secondSignedSourceWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg (‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) x.sourceCommon‖))]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (by
        simpa  using pow_le_pow_left₀ (norm_nonneg _)
          ((secondInputCoefficient_norm_le p hg Ψ m c d x.sourceCommon).trans (hΨ _)) 2)).trans (QuadraticInitialBound.norm_ideal_moebius_le_one
          (∏ i ∈ x.divisor,Ideal.span {p i})))).trans (by
        apply (secondCommonWeight_norm_le p hp hcop hg hinj hc
              (secondRayMinus Ψ z) (secondRayPlus Ψ z) m (secondExpansionQuotient p x) c d
              (primeSubsetGenerator (fun i => Ideal.span {p i}) x.divisor) x.frequency (-x.frequency) x.overlap).trans
        exact (mul_le_of_le_one_left (norm_nonneg _)
          ((secondRayMinus_norm_le Ψ z _).trans (hΨ _))).trans
          ((secondRayPlus_norm_le Ψ z _).trans (hΨ _)))
