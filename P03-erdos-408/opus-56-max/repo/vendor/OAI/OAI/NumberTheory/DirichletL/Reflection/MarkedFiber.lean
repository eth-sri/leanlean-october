module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedActiveSets
public import OAI.NumberTheory.DirichletL.Reflection.MarkedLevel

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open InverseMoment

open scoped Classical

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

section
variable (P : PrimeFamily ι) (S : PrimeFamily σ)

def joinedInactiveCoefficient (j : ι→ℕ)  :=
  Sum.elim (fun i => if j i=0 then 1-(Ideal.absNorm (P.ideal i):ℂ)⁻¹ else 0)
    (fun i => (Ideal.absNorm (S.ideal i))⁻¹)

lemma joined_inactive_weight
    (hP : ∀ i, ringChar (Eis⧸P.ideal i)≠2) (hS : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    (j) (hj : ∀ i, j i<6) (A : Finset (ι⊕σ)) :
    localInactiveWeight (P.sum S).generator (P.sum S).generator_ne_zero
      (mixedPrimeFunction (P.sum S).generator (P.sum S).generator_good
        (Sum.elim j (fun _ => 0)) markedSumSlots) A =
    ∏ i∈ Finset.univ \A, joinedInactiveCoefficient P S j i := by
  rw [mixed_inactive_weight (P.sum S) (by
      intro i
      cases i with
      | inl i => exact hP i
      | inr i => exact hS i) _ (by grind)]
  apply Finset.prod_congr (by grind)
  intro i hi
  cases i <;> simp [markedSumSlots,joinedInactiveCoefficient,PrimeFamily.sum]
  rfl

end

theorem joined_inactive_three_blocks {α β } [Fintype α] [Fintype β]
    (P : PrimeFamily ι) (S)
    (hP : ∀ i, ringChar (Eis⧸P.ideal i)≠2) (hS : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    (j) (hj : ∀ i, j i<6) (e : α⊕β≃ι) (he : ∀ a, j (e (Sum.inl a))=1)
    (F : Finset (ι⊕σ)→ℂ) :
    ∑ A : Finset (ι⊕σ),
      localInactiveWeight (P.sum S).generator (P.sum S).generator_ne_zero
        (mixedPrimeFunction (P.sum S).generator (P.sum S).generator_good
          (Sum.elim j (fun _ => 0)) markedSumSlots) A * F A =
    ∑ B : Finset β, ∑ T : Finset σ,
      ((∏ b∈(Finset.univ:Finset β)\B,
        if j (e (Sum.inr b))=0 then 1-(Ideal.absNorm (P.ideal (e (Sum.inr b))):ℂ)⁻¹ else 0)*
        ∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm (S.ideal t):ℂ)⁻¹)*F (markedActiveSet e B T) := by
  refine Eq.trans ?_ (show ∑ A : Finset (ι⊕σ), (∏ x∈(Finset.univ:Finset (ι⊕σ))\A,(joinedInactiveCoefficient P S j) x)*F A = ∑ B : Finset β, ∑ T : Finset σ, ((∏ b∈(Finset.univ:Finset β)\B,(joinedInactiveCoefficient P S j) (Sum.inl (e (Sum.inr b))))* ∏ t∈(Finset.univ:Finset σ)\T,(joinedInactiveCoefficient P S j) (Sum.inr t))*F (markedActiveSet e B T) by
      have hz : ∀ a, (joinedInactiveCoefficient P S j) (Sum.inl (e (Sum.inl a)))=0 := (by
                intro a
                simp [joinedInactiveCoefficient,he a])
      have he := OAI.CanonicalRowCompletion.inactive_weight_nonresidual_subsets (joinedFiberEquiv e) (joinedInactiveCoefficient P S j) hz F
      refine Eq.trans ?_ (Eq.trans he ?_)
      · grind
      · rw [← Fintype.sum_prod_type']
        apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
        intro B
        have hB : B=B.toLeft.disjSum B.toRight := (Finset.toLeft_disjSum_toRight).symm
        conv_lhs => rw [hB]
        congr 1
        · refine Eq.trans ?_ (inactive_product_disjSum (fun x => (joinedInactiveCoefficient P S j) (joinedFiberEquiv e (Sum.inr x))) B.toLeft B.toRight)
          grind
        · apply congrArg F
          ext x
          simp only [markedActiveSet,Finset.sumEquiv,Equiv.coe_fn_mk,Finset.mem_union,Finset.mem_image])
  apply Finset.sum_congr (by simp)
  intro A hA
  congr 1
  exact joined_inactive_weight P S hP hS j hj A
