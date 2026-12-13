module

public import OAI.NumberTheory.DirichletL.Descent.SecondPuncture

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open InverseInitialArithmetic (sourceIdeal)
variable {ι σ : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

def actualSecondRawInheritedPuncture {Jo Jn : ℕ} (m : Eis) (x : MarkedSecondSource ι Jo Jn) : Eis :=
  m*ConcretePrimeRowBridge.idealGenerator x.quotient*b0Label p x.cube.support
    (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit*
    secondExpansionQuotient p x.second

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem actual_parent_deleted_prime_killed {Jo Jn : ℕ}
    (x : MarkedSecondSource ι Jo Jn) (_hb : x.cube.Admissible)
    (hE : x.second.divisor⊆x.second.sourceCommon) (m : Eis) (i : ι)
    (hi : i∈x.cube.support∪x.firstCommon ∨ (⟮p i⟯:EisIdeal)∣x.quotient) :
    actualSecondRawInheritedPuncture p m x*actualSecondRawLabel p x∈⟮p i⟯ := by
  rcases hi with hi|hi
  · have hk := actual_second_extracted_support_killed p
      x.cube.support x.firstCommon x.second.sourceCommon x.second.divisor x.second.overlap
      (x.cube.support∪x.firstCommon) hE Finset.subset_union_left
      (fun j=>x.cube.leftExponent j+x.cube.rightExponent j) x.cube.leftBit x.cube.rightBit (by
          intro j hj
          simp only [CubeCoordinates.support,Finset.mem_union,Finsupp.mem_support_iff] at hj
          omega)
      (m*ConcretePrimeRowBridge.idealGenerator x.quotient) i hi
    simpa only [actualSecondRawInheritedPuncture,actualSecondRawLabel,
      secondExpansionQuotient_of_subset p x.second hE] using hk
  · have hq : ConcretePrimeRowBridge.idealGenerator x.quotient∈⟮p i⟯ := by
      apply (Ideal.dvd_iff_le.mp hi)
      have hmem : ConcretePrimeRowBridge.idealGenerator x.quotient∈
          ⟮ConcretePrimeRowBridge.idealGenerator x.quotient⟯ := Ideal.subset_span <| by simp
      simpa only [ConcretePrimeRowBridge.span_idealGenerator] using hmem
    exact Ideal.mul_mem_right _ _ <| Ideal.mul_mem_right _ _
      <| Ideal.mul_mem_right _ _ <| Ideal.mul_mem_left _ _ hq

end OAI.SevenEighths.InverseMoment
