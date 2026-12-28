module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceOverlap
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference

open InverseInitialConjugateEnergy InverseInitialPoissonBridge UniqueFactorizationMonoid ActualEisensteinCubic

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem remaining_moebius (L)(hprime:∀i,∀P∈L i,Prime P)
    (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)
    (J)(y) :
    moebius (remainingIdeal L J y) =(-1:ℂ)^Fintype.card {i:ι // i∉J} := by
  let:∀i:{i:ι // i∉J},((y i).val).IsMaximal:=fun i=>
    (Ideal.isPrime_of_prime (hprime i.val _ (y i).property)).isMaximal
      (hprime i.val _ (y i).property).ne_zero
  simpa only [remainingIdeal,Finset.card_univ] using prime_product_moebius
    (fun i=>(y i).val) (fun i=>hprime i.val _ (y i).property)
    (by
        intro i j he
        apply Subtype.ext
        by_contra hij
        exact Finset.disjoint_left.mp (hdis (Finset.mem_univ i.val) (Finset.mem_univ j.val) hij)
          (y i).property (by grind)) Finset.univ

variable (S : Finset (Ideal O)) (L : ι→Finset (Ideal O))

def remainingPolynomial(J)
    (x)(coeff:ι→Ideal O→ℂ)(η:Ideal O→*ℂ)
    (W:ℝ→ℂ)(Z r z G)(u:O)  :=
  ∑y:Remaining L J,(∏i:{i:ι // i∉J},star (coeff i.val (y i).val))*
    residualNormalizedPolynomial S (assignedIdeal L J x*remainingIdeal L J y)
      (assignedIdeal L J x) (conjugateIdealCharacter η) (fun _=>1)
      (fun v=>star (W v)) Z r z G u

theorem remainingResidual_eq_polynomial(hprime:∀i,∀P∈L i,Prime P)
    (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)
    (J)(x)(coeff)(η)
    (W)(Z r z G)(u) :
    remainingResidual S L J x coeff η (fun _=>1) W Z r z G u=
      (-1)^Fintype.card {i:ι // i∉J}*
      remainingPolynomial S L J x coeff η W Z r z G u := by
  unfold remainingResidual remainingPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [remaining_moebius L hprime hdis]
  simp only [star_mul,star_prod,star_pow,star_neg,star_one,conjugatedResidual]
  ring
