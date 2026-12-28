module

public import OAI.NumberTheory.DirichletL.Descent.MarkedTwists

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CanonicalRowCompletion CubicEisenstein

open scoped Classical

noncomputable section

variable {ι : Type*}

variable (p : ι → Eis)

def markTwist (T)  :=
  ∏ i ∈ T, coprimalityMask (p i)

variable (S : Finset ι)

theorem markTwist_periodic (T) (hTS : T ⊆ S) :
    CanonicalCoefficientClass.FactorsModulo (Ideal.span {∏ i ∈ S, p i}) (markTwist p T) := by
  intro x y hxy
  simp only [markTwist, MonoidHom.finsetProd_apply]
  apply Finset.prod_congr rfl
  intro i hi
  apply coprimalityMask_periodic (p i) x y
  apply Ideal.mem_span_singleton.mpr
  exact (Finset.dvd_prod_of_mem p (hTS hi)).trans (Ideal.mem_span_singleton.mp hxy)

def markedThetaQuotient (Ψ) (c)
    (x)  :=
  fixedThetaQuotient Ψ c x * ∏ i ∈ S, if p i ∣ Quotient.out x then 1 else 0

theorem markedThetaQuotient_twists
    (hp : ∀ i ∈ S, Prime (p i)) (Ψ) (c)
    (x) :
    markedThetaQuotient p S Ψ c x =
      ∑ T ∈ S.powerset, (-1) ^ T.card * fixedThetaQuotient (markTwist p T * Ψ) c x := by
  have hmark (i : ι) (hi : i ∈ S) :
      (if p i ∣ Quotient.out x then 1 else 0) =
        1 - coprimalityMask (p i) (Quotient.out x) := by
    change (if p i ∣ Quotient.out x then 1 else 0) =
      1 - if IsCoprime (p i) (Quotient.out x) then 1 else 0
    rw [(hp i hi).coprime_iff_not_dvd]
    grind
  unfold markedThetaQuotient
  rw [Finset.prod_congr rfl hmark, Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [show markTwist p T * Ψ = Ψ * markTwist p T from mul_comm _ _]
  simp only [fixedThetaQuotient, fixedThetaTwist_mul, markTwist, MonoidHom.finsetProd_apply]
  ring
