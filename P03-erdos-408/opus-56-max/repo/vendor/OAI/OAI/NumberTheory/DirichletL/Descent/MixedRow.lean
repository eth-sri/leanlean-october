module

public import OAI.NumberTheory.DirichletL.Descent.ActiveCusp

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss CubicEisenstein

open scoped Classical

noncomputable section

noncomputable local instance mixedQuotientFintype (P : Ideal Eis) [P.IsMaximal] :
    Fintype (Eis ⧸ P) := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι]

variable (p : ι → Eis)

section
variable [∀ i, (Ideal.span {p i}).IsMaximal] (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j : ι → ℕ) (S : Finset ι)

def unmarkedSexticTwist : Eis →* ℂ where
  toFun n := ∏ i ∈ (Finset.univ : Finset ι) \ S,
    (actualSextic (Ideal.span {p i}) (hg i) ^ j i) (Ideal.Quotient.mk _ n)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, Finset.prod_mul_distrib]

def mixedPrimeFunction
    (i) (x)  :=
  if i ∈ S then zeroMark x else (actualSextic (Ideal.span {p i}) (hg i) ^ j i) x

theorem unmarkedSexticTwist_norm (n) :
    ‖unmarkedSexticTwist p hg j S n‖ ≤ 1 := by
  change ‖∏ i ∈ Finset.univ \ S,
    (actualSextic (Ideal.span {p i}) (hg i) ^ j i) (Ideal.Quotient.mk _ n)‖ ≤ 1
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i hi => norm_nonneg _)
    (fun i hi => FiniteRayExpansion.norm_char_le_one _ _)

theorem unmarkedSexticTwist_periodic :
    CanonicalCoefficientClass.FactorsModulo (Ideal.span {∏ i, p i}) (unmarkedSexticTwist p hg j S) := by
  intro x y hxy
  apply Finset.prod_congr rfl
  intro i hi
  have he : Ideal.Quotient.mk (Ideal.span {p i}) x = Ideal.Quotient.mk _ y := by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    exact (Finset.dvd_prod_of_mem p (Finset.mem_univ i)).trans (Ideal.mem_span_singleton.mp hxy)
  grind

theorem mixedPrimeFunction_product (n) :
    ∏ i, mixedPrimeFunction p hg j S i (Ideal.Quotient.mk _ n) =
      unmarkedSexticTwist p hg j S n * ∏ i ∈ S, if p i ∣ n then 1 else 0 := by
  rw [← Finset.prod_sdiff (Finset.subset_univ S), show ∏ i ∈ S, mixedPrimeFunction p hg j S i (Ideal.Quotient.mk _ n) = ∏ i ∈ S, if p i ∣ n then 1 else 0 by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [mixedPrimeFunction, hi, ite_true, zeroMark,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [mixedPrimeFunction, (Finset.mem_sdiff.mp hi).2, ite_false]

end

omit [Fintype ι] in
theorem markedThetaQuotient_mk (S)
    (Ψ) (Q) (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c) (hcQ : Ideal.span {c} ≤ Ideal.span { 9 } * (Q * Ideal.span {∏ i ∈ S, p i}))
    (n) :
    markedThetaQuotient p S Ψ c (Ideal.Quotient.mk _ n) =
      fixedThetaTwist Ψ n * ∏ i ∈ S, if p i ∣ n then 1 else 0 := by
  unfold markedThetaQuotient
  rw [fixedThetaQuotient_mk Ψ Q hΨ c (hcQ.trans (Ideal.mul_mono_right Ideal.mul_le_left))]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [dvd_iff_dvd_of_dvd_sub ((Finset.dvd_prod_of_mem p hi).trans (Ideal.mem_span_singleton.mp
        (Ideal.mul_le_right (Ideal.mul_le_right (hcQ (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {c}) n))))))))]
