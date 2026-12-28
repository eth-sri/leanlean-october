module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedInactive

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalRowCompletion

open scoped Classical

noncomputable section

variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype σ]

section
variable (e : α⊕β≃γ)

def joinedFiberEquiv : α⊕ β⊕σ ≃γ⊕σ :=
  (Equiv.sumAssoc α β σ).symm.trans (Equiv.sumCongr e (Equiv.refl σ))

def markedActiveSet (B : Finset β) (T : Finset σ) : Finset (γ⊕σ) :=
  residualActivePrimes (joinedFiberEquiv (σ:=σ) e) ∪
    (B.disjSum T).image (fun x => joinedFiberEquiv e (Sum.inr x))

end

lemma inactive_product_disjSum (z : β⊕σ→ℂ) (B) (T) :
    ∏ x∈(Finset.univ:Finset (β⊕σ))\B.disjSum T,z x =
    (∏ b∈(Finset.univ:Finset β)\B,z (Sum.inl b))*
    ∏ t∈(Finset.univ:Finset σ)\T,z (Sum.inr t) := by
  rw [show Finset.univ\B.disjSum T= (Finset.univ\B).disjSum (Finset.univ\T) by
      ext x
      cases x <;> simp,Finset.prod_disjSum]
