module

public import OAI.NumberTheory.DirichletL.MeanSquare.RetainedDensity

public section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

namespace SecondPassArithmetic

section

open FirstPassCubeLabels

open ConcreteTraceCRT (eisEmbedding)

lemma firstTail_inverse_scale_bound (K D U:ℝ) (hK:0<K) (hD:0<D) (hU:D≤U):
    (min 1 (K/D))⁻¹ ^2≤(1+U/K)^2 := by
  have hU0:0≤U/K:=div_nonneg (hD.le.trans hU) hK.le
  exact pow_le_pow_left₀ (inv_nonneg.mpr (le_min zero_le_one (div_pos hK hD).le)) (by
      by_cases h:1≤K/D
      · grind
      · rw [min_eq_right (le_of_lt (lt_of_not_ge h)),inv_div]
        exact (div_le_div_of_nonneg_right hU hK.le).trans (by linarith)) 2

variable {ι:Type*} [DecidableEq ι]
  (p:ι→ActualEisensteinCubic.O) (hp:∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]

include hp

variable (b : CubeCoordinates ι)

omit [∀ i, (span {p i}).IsMaximal] in
lemma cubeCoordinates_radical_bound (B) (hB:0≤B)
    (hb₁:‖eisEmbedding (primeProduct p b.support b.leftExponent)‖^2≤B)
    (hb₂:‖eisEmbedding (primeProduct p b.support b.rightExponent)‖^2≤B):
    primeProductNorm p b.support≤B^2 := by
  have hn:=element_norm_le_of_dvd (mul_ne_zero (primeProduct_ne_zero p hp b.support b.leftExponent)
        (primeProduct_ne_zero p hp b.support b.rightExponent)) (show ∏i∈b.support,p i ∣primeProduct p b.support b.leftExponent*primeProduct p b.support b.rightExponent by
      rw [←primeProduct_add]
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      simpa only [pow_one] using pow_dvd_pow (p i) (b.support_pos i hi))
  simp only [map_mul,norm_mul,mul_pow] at hn
  exact hn.trans (by nlinarith)

omit [∀ i, (span {p i}).IsMaximal] in
lemma cubeSourceDivisor_norm_bound (C D) (B lengthScale)
    (hB:0≤B) (hL:0≤lengthScale) (hCB:Disjoint C b.support)
    (hb₁:‖eisEmbedding (primeProduct p b.support b.leftExponent)‖^2≤B)
    (hb₂:‖eisEmbedding (primeProduct p b.support b.rightExponent)‖^2≤B)
    (hC:primeProductNorm p C≤lengthScale)
    (hD:D⊆C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit):
    primeProductNorm p D≤lengthScale*B^2 := by
  calc
    _ ≤ _:=primeProductNorm_mono p hp
      (hD.trans (Finset.union_subset_union_right (Finset.filter_subset _ _)))
    _ = _:=primeProductNorm_union p _ _ hCB
    _ ≤ _:=mul_le_mul hC (cubeCoordinates_radical_bound p hp b B hB hb₁ hb₂)
      (primeProductNorm_pos p hp _).le hL
