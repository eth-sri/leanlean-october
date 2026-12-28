module

public import OAI.NumberTheory.DirichletL.Descent.SecondSourceAttachment
public import OAI.NumberTheory.DirichletL.Inversion.SecondPrincipalCaller

public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels SecondPassArithmetic

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) [∀ i,(Ideal.span {p i}).IsMaximal] (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

omit [DecidableEq ι] in
theorem secondInputCoefficient_old_divisor_mask (Ψ : Eis →* ℂ) (m c d : Eis)
    (H) (S) :
    secondInputCoefficient p hg Ψ (m*d) c d H S = secondInputCoefficient p hg Ψ m c d H S := by
  rw [secondInputCoefficient_fixed_mask p hg Ψ m d c d H S]
  have hd := row_power_mul_mask_power (fun i => Ideal.span {p i}) hg S d 1 1 (by decide)
  unfold secondInputCoefficient
  grind

variable (F : Finset ι) (Ψ : Eis →* ℂ)

theorem inputConjugateRow_old_divisor_mask (m c d : Eis)
    (H) (k : Eis) :
    inputConjugateRow p hg F Ψ (m*d) c d H k = inputConjugateRow p hg F Ψ m c d H k := by
  simp only [inputConjugateRow,FirstCauchyArithmetic.supportConjugateSum,secondInputCoefficient_old_divisor_mask]

theorem inputConjugateRow_puncture_span (m₁ m₂ c d : Eis)
    (hspan : Ideal.span {m₁} = (Ideal.span {m₂} : Ideal Eis)) (H) (k : Eis) :
    inputConjugateRow p hg F Ψ m₁ c d H k = inputConjugateRow p hg F Ψ m₂ c d H k := by
  simp only [inputConjugateRow,FirstCauchyArithmetic.supportConjugateSum,secondInputCoefficient,
    rowCoprimeMask_eq_of_span_eq (fun i => Ideal.span {p i}) _ hspan]
