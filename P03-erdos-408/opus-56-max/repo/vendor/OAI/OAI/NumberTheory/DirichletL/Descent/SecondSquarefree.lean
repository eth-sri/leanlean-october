module

public import OAI.NumberTheory.DirichletL.Descent.SecondMarkedEnergy
public import OAI.NumberTheory.DirichletL.Descent.SecondWeights

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open scoped Classical

open InverseInitialArithmetic (sourceIdeal sourcePrime)

noncomputable section

variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

section
variable (S : Finset ι)

include hcop in
omit [DecidableEq ι] in
theorem sourceIdeal_squarefree : Squarefree (sourceIdeal p S) := by
  rw [sourceIdeal,FiniteGaussPhase.span_finset_prod]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    exact (hcop hij).isRelPrime
  · intro i hi
    exact (sourcePrime p i).property.squarefree

omit [DecidableEq ι] in
theorem sourceIdeal_coprime_of_not_mem (c)
    (hc : ∀ i ∈ S, c ∉ Ideal.span {p i}) :
    IsCoprime (sourceIdeal p S) (Ideal.span {c}) := by
  rw [sourceIdeal,FiniteGaussPhase.span_finset_prod]
  exact IsCoprime.prod_left (fun i hi => by
      apply Ideal.isCoprime_iff_sup_eq.mpr
      by_contra hne
      apply hc i hi
      rw [(inferInstance : (Ideal.span {p i}).IsMaximal).eq_of_le hne le_sup_left]
      exact (show Ideal.span {c} ≤ Ideal.span {p i} ⊔ Ideal.span {c} from le_sup_right)
        (Ideal.subset_span (by simp)))

end

theorem secondSignedSourceWeight_nonzero_masks
    (Ψ) (m c d) (z) (x)
    (hE : x.divisor ⊆ x.sourceCommon)
    (hw : secondSignedSourceWeight p hp hcop hg Ψ m c d z x ≠ 0) :
    IsCoprime (sourceIdeal p x.sourceCommon) (Ideal.span {c}) ∧
    IsCoprime (sourceIdeal p x.overlap) (sourceIdeal p x.sourceCommon * Ideal.span {c}) := by
  constructor
  · apply sourceIdeal_coprime_of_not_mem p
    intro i hi hc
    apply hw
    simp only [secondSignedSourceWeight, show secondInputCoefficient p hg Ψ m c d (fun _ => 1) x.sourceCommon = 0 by
        have hr := row_zero_of_mask_zero (fun i => Ideal.span {p i}) hg x.sourceCommon c (by simp only [rowCoprimeMask,ite_eq_left (show ∃ i ∈ x.sourceCommon,c ∈ Ideal.span {p i} from ⟨i,hi,hc⟩)])
        simp only [secondInputCoefficient,hr,zero_pow (by decide : 4 ≠ 0),mul_zero,zero_mul],norm_zero,zero_pow (by decide : 2 ≠ 0),
      Complex.ofReal_zero,zero_mul]
  · change IsCoprime (sourceIdeal p x.overlap) (Ideal.span {∏ i ∈ x.sourceCommon,p i} * Ideal.span {c})
    rw [Ideal.span_singleton_mul_span_singleton]
    apply sourceIdeal_coprime_of_not_mem p
    intro i hi hc
    let e := primeSubsetGenerator (fun i => Ideal.span {p i}) x.divisor
    let r := secondExpansionQuotient p x
    have her : e*r = ∏ j ∈ x.sourceCommon,p j := by
      dsimp only [r]
      rw [secondExpansionQuotient_of_subset p x hE]
      exact (secondMaskQuotient_spec p _ _ hE).symm
    have hz := show secondPreColumn p hp hcop hg (secondRayPlus Ψ z) (m * (e * r)) c d e (-x.frequency) (fun _ => 1) x.overlap = 0 by
        have hc : m * (e * r) *c ∈ Ideal.span {p i} := (show m*(e*r) *c ∈ Ideal.span {p i} by
              rw [her,mul_assoc]
              exact Ideal.mul_mem_left _ m hc)
        rcases (inferInstance : (Ideal.span {p i}).IsPrime).mem_or_mem hc with hm|hc
        · simp only [secondPreColumn,show rowCoprimeMask (fun i => Ideal.span {p i}) x.overlap (m * (e * r)) = 0 by simp only [rowCoprimeMask,ite_eq_left (show ∃ i ∈ x.overlap, m * (e * r) ∈ Ideal.span {p i} from ⟨i,hi,hm⟩)],mul_zero,zero_mul]
        · simp only [secondPreColumn,row_zero_of_mask_zero (fun i => Ideal.span {p i}) hg x.overlap c (by simp only [rowCoprimeMask,ite_eq_left (show ∃ i ∈ x.overlap,c ∈ Ideal.span {p i} from ⟨i,hi,hc⟩)]),zero_pow (by decide : 4 ≠ 0),mul_zero,zero_mul]
    dsimp only [e,r] at hz
    apply hw
    simp only [secondSignedSourceWeight,secondCommonWeight,hz,mul_zero]

def actualSecondSignedWeight {Jo Jn } (Ψ) (m) (z)
    (x : MarkedSecondSource ι Jo Jn)  :=
  let d := primeSubsetGenerator (fun i => Ideal.span {p i}) x.firstDivisor
  let c := (∏ i ∈ x.firstCommon,p i)*jLabel p x.cube.support
    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit
  secondSignedSourceWeight p hp hcop hg Ψ
    (m*b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)
      x.cube.leftBit x.cube.rightBit*d) c d z x.second
