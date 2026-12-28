module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceRemaining

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference

open InverseInitialPoissonBridge InverseInitialConjugateEnergy InverseInitialCommonRatios

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def remainingIndexEquiv (J) : {i:ι // i∉J} ≃ ↥(Finset.univ\J) where
  toFun i:=⟨i.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,i.property⟩⟩
  invFun i:=⟨i.val,(Finset.mem_sdiff.mp i.property).2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem remaining_product_attach {A }[CommMonoid A]
    (J)(f:{i:ι // i∉J}→A) :
    ∏i,f i =∏i∈(Finset.univ\J).attach,f ⟨i.val,(Finset.mem_sdiff.mp i.property).2⟩ := ((remainingIndexEquiv J).symm.prod_comp f).symm

section
variable (L : ι→Finset (Ideal O)) (J : Finset ι)

def remainingPi(q:Remaining L J) :
    ∀i∈Finset.univ\J,Ideal O := fun i hi=>(q ⟨i,(Finset.mem_sdiff.mp hi).2⟩).val

theorem sum_remaining_original
    (f:(∀i∈Finset.univ\J,Ideal O)→ℂ) :
    ∑q:Remaining L J,f (remainingPi L J q) =∑q∈(Finset.univ\J).pi L,f q := by
  symm
  apply Finset.sum_bij (fun q hq i=>⟨q i.val _,
    Finset.mem_pi.mp hq i.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,i.property⟩)⟩)
  · grind
  · intro q hq r hr he
    funext i hi
    exact congrArg Subtype.val (congrFun he ⟨i,(Finset.mem_sdiff.mp hi).2⟩)
  · intro q hq
    refine ⟨remainingPi L J q,Finset.mem_pi.mpr (fun i hi=>(q _).property),?_⟩
    funext i
    rfl
  · intro q hq
    rfl

end

theorem remainingPolynomial_original_pi (S)(L)(J:Finset ι)
    (x)(coeff)(η)
    (W)(Z r z G)(u) :
    remainingPolynomial S L J x coeff η W Z r z G u=
      ∑q∈(Finset.univ\J).pi L,(∏i∈(Finset.univ\J).attach,star (coeff i.val (q i.val i.property)))*
        residualNormalizedPolynomial S (assignedIdeal L J x*survivingProduct (Finset.univ\J) q)
          (assignedIdeal L J x) (conjugateIdealCharacter η) (fun _=>1)
          (fun v=>star (W v)) Z r z G u := by
  rw [←sum_remaining_original]
  unfold remainingPolynomial
  apply Finset.sum_congr rfl
  intro q hq
  unfold remainingIdeal survivingProduct remainingPi
  grind [remaining_product_attach]
