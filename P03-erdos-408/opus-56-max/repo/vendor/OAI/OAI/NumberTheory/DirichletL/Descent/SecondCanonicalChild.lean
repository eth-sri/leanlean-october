module

public import OAI.NumberTheory.DirichletL.Descent.ActualSecondEnergy
public import OAI.NumberTheory.DirichletL.Descent.SecondFixedFamily

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic CompletedGauss InverseSecondFibers

open InverseInitialArithmetic (sourceIdeal sourceIdeal_gen)

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

include hp

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem primaryGenerator_primeProduct
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) (S) (v) :
    primaryGenerator (Ideal.span {primeProduct p S v}) = primeProduct p S v := by
  apply primaryGenerator_span _ (primeProduct_ne_zero p hp S v)
  unfold primeProduct
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, show p i^v i* ∏ j ∈ S,p j^v j -1 = (p i^v i-1)* ∏ j ∈ S,p j^v j +(∏ j ∈ S,p j^v j -1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (show ConcretePrimeRowBridge.goodLambda^2 ∣ p i^v i-1 by simpa  using (hpr i).trans (sub_dvd_pow_sub_pow (p i) 1 (v i))) _) ih

def actualSecondPuncture (m : Eis) (γ : OuterTriple)  :=
  m*primaryGenerator γ.q0 *primaryGenerator γ.residual

def actualSecondRawLabel {Jo Jn } (x : MarkedSecondSource ι Jo Jn)  :=
  (∏ i ∈ x.firstCommon,p i)*jLabel p x.cube.support
    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit *
    primeSubsetGenerator (fun i => Ideal.span {p i}) x.second.divisor * ∏ i ∈ x.second.overlap,p i

variable (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)
include hpr

theorem actual_second_puncture_span
    (hE : x.second.divisor ⊆ x.second.sourceCommon) (u v) (m : Eis) :
    Ideal.span { (m*b0Label p x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)*
      secondExpansionQuotient p x.second } =
    Ideal.span {actualSecondPuncture m (actualSecondChild p u v x).1} := by
  change Ideal.span { m*b0Label p _ _ _ _ *secondExpansionQuotient p x.second} =
    Ideal.span { m*primaryGenerator (Ideal.span {b0Label p _ _ _ _}) *
      primaryGenerator (sourceIdeal p (x.second.sourceCommon\x.second.divisor))}
  rw [show primaryGenerator (Ideal.span {(b0Label p x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)}) =
      b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)
        x.cube.leftBit x.cube.rightBit from primaryGenerator_primeProduct p hp hpr _ _,
    sourceIdeal_gen p hp hpr,secondExpansionQuotient_of_subset p x.second hE]
  simp only [←Ideal.span_singleton_mul_span_singleton,secondMaskQuotient_span,
    FiniteGaussPhase.span_finset_prod]

theorem actual_second_generator_sectors :
    ∃ u v,
      actualSecondRawLabel p x = u *primaryGenerator (actualSecondChild p u v x).2.1 ∧
      primeSubsetGenerator (fun i => Ideal.span {p i}) x.firstDivisor *
        primeSubsetGenerator (fun i => Ideal.span {p i}) x.second.divisor =
        v *(primaryGenerator (sourceIdeal p x.firstDivisor)*primaryGenerator (sourceIdeal p x.second.divisor)) := by
  let L := (markedSecondOriginal p x).J * sourceIdeal p x.firstCommon *
    sourceIdeal p x.second.divisor * sourceIdeal p x.second.overlap
  have hs (S : Finset ι) : Ideal.span {primeSubsetGenerator (fun i => Ideal.span {p i}) S} = sourceIdeal p S := by
    simp only [primeSubsetGenerator,ConcretePrimeRowBridge.span_idealGenerator,sourceIdeal]
    exact (FiniteGaussPhase.span_finset_prod S p).symm
  have hgp (S : Finset ι) : primaryGenerator (sourceIdeal p S) ≠ 0 := by
    rw [sourceIdeal_gen p hp hpr]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  obtain ⟨u,v,hu,hv⟩ := exists_second_generator_sectors (actualSecondRawLabel p x)
    (primeSubsetGenerator (fun i => Ideal.span {p i}) x.firstDivisor)
    (primeSubsetGenerator (fun i => Ideal.span {p i}) x.second.divisor)
    L (sourceIdeal p x.firstDivisor) (sourceIdeal p x.second.divisor)
    (by
        unfold actualSecondRawLabel L
        simp only [←Ideal.span_singleton_mul_span_singleton,hs,sourceIdeal,markedSecondOriginal,cubeSecondSource]
        ring) (hs _) (hs _) (by
        dsimp only [L]
        rw [primaryGenerator_mul,primaryGenerator_mul,primaryGenerator_mul]
        apply mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (hgp _)) (hgp _)) (hgp _)
        change primaryGenerator (Ideal.span {jLabel p _ _ _ _}) ≠ 0
        rw [show primaryGenerator (Ideal.span {(jLabel p x.cube.support
          (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)}) =
          jLabel p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)
            x.cube.leftBit x.cube.rightBit from primaryGenerator_primeProduct p hp hpr _ _]
        exact primeProduct_ne_zero p hp _ _) (hgp _) (hgp _)
  exact ⟨u,v,hu,hv⟩
