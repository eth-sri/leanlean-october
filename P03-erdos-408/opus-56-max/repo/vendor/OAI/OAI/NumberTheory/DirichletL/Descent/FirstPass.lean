module

public import OAI.NumberTheory.DirichletL.Descent.SecondPass

public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic FirstCauchyArithmetic RayFourExpansion

noncomputable section

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal] (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

theorem firstCoreInputRow_marked_priority
    (F D B A) (v) (ε₁ ε₂)
    (negative) (χ) (Ψ : Eis →* ℂ) (m : Eis)
    (slots : Finset σ) (lists) (a)
    (H : Finset ι → ℂ) (V) (y)
    (c d : Eis) (r) (t) (z : Eis) :
    firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m
      (fun U => primeMark slots lists a (A ∪ U) * H U) V y c d r t z =
    ∑ J ∈ slots.powerset, primeMark J lists a (A ∪ D) *
      firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m
        (fun U => primeMark (slots \ J) (fun i => lists i \ (A ∪ D)) a U * H U)
        V y c d r t z := by
  unfold firstCoreInputRow inputConjugateRow supportConjugateSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  have he := primeMark_priority slots lists a (A ∪ D) U
  simp only [secondInputCoefficient, firstCoreTest, ← Finset.union_assoc]
  rw [he]
  simp only [Finset.sum_mul, Finset.mul_sum, ← primeMark_residual_lists, show (D ∪ U) \ (A ∪ D) = U \ (A ∪ D) by grind]
  grind
