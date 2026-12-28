module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceProducts

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference

open InverseInitialConjugateEnergy InverseInitialPoissonBridge InverseInitialOverlap UniqueFactorizationMonoid CanonicalRowCompletion

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (S : Finset (Ideal O)) (L : ι→Finset (Ideal O))

def remainingResidual(J)
    (x)(coeff:ι→Ideal O→ℂ)(η:Ideal O→*ℂ)(a:Ideal O→ℂ)
    (W)(Z r z G)(u:O)  :=
  ∑y:Remaining L J,star ((∏i:{i:ι // i∉J},coeff i.val (y i).val)*
    moebius (remainingIdeal L J y))*
    conjugatedResidual S (assignedIdeal L J x*remainingIdeal L J y)
      (assignedIdeal L J x) η a W Z r z G u

theorem assigned_source_eq_remainingResidual(hprime:∀i,∀P∈L i,Prime P)
    (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)
    (J)(x)(coeff)
    (η:Ideal O→*ℂ)(a:Ideal O→ℂ)(W)(Z r z G)(hZ:0<Z)(u:O) :
    ∑y:Remaining L J,(∏i:{i:ι // i∉J},coeff i.val (y i).val)*
      originalFixedPolynomial S (assignedIdeal L J x*remainingIdeal L J y)
        (assignedIdeal L J x) η a W Z r z u =
    (moebius (assignedIdeal L J x):ℂ)*(Z^(-G):ℝ)*η (assignedIdeal L J x)^2*
      idealRowHom u (assignedIdeal L J x) ^2*
      star (remainingResidual S L J x coeff η a W Z r z G u) := by
  unfold remainingResidual
  simp only [star_sum,star_mul,star_star,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [originalFixedPolynomial_eq_conjugatedResidual S
    (by
        rw [←joinTuple_product]
        exact tuple_product_squarefree _ (fun i=>hprime i _ (joinTuple L J x y i).property)
          (tuple_injective L hdis _)) (dvd_mul_right _ _) η a W hZ r z G,
    InverseInitialOverlap.residual,quotient_mul_cancel (show assignedIdeal L J x≠0 from Finset.prod_ne_zero_iff.mpr (fun i _hi=>(hprime i.val _ (x i).property).ne_zero))]
  ring
