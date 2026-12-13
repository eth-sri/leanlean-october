module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical ContDiff
open InverseMoment
variable {ι : Type*} [Fintype ι]

section
variable (A S : Finset ι)

def activeMarks : Finset A := Finset.univ.filter fun i => i.val∈S

omit [Fintype ι] in
lemma mem_activeMarks (i : A) : i∈activeMarks A S ↔ i.val∈S := by
  simp [activeMarks]

end

section
variable (P : PrimeFamily ι) (j : ι→ℕ) (A S : Finset ι)

omit [Fintype ι] in
lemma mixedPrimeFunction_restrict
    (i : A) (x : Eis⧸⟮P.generator i.val⟯) :
    mixedPrimeFunction (P.restrict A).generator (P.restrict A).generator_good
      (fun i => j i.val) (activeMarks A S) i x =
    mixedPrimeFunction P.generator P.generator_good j S i.val x := by
  simp only [mixedPrimeFunction,mem_activeMarks]
  rfl

omit [Fintype ι] in
lemma localActiveWeight_restrict
    (v : ∀ i : A, (Eis⧸⟮P.generator i.val⟯)ˣ) :
    localActiveWeight P.generator P.generator_ne_zero
      (mixedPrimeFunction P.generator P.generator_good j S) A v =
    fullLocalFourierWeight (P.restrict A).generator_ne_zero
      (mixedPrimeFunction (P.restrict A).generator (P.restrict A).generator_good
        (fun i => j i.val) <| activeMarks A S) v := by
  unfold localActiveWeight fullLocalFourierWeight
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  funext x
  exact mixedPrimeFunction_restrict P j A S i x |>.symm

end
open CubicEisenstein CompletedGauss

variable (P : PrimeFamily ι) (hodd : ∀ i, ringChar (Eis⧸P.ideal i)≠2) (j : ι→ℕ) (hj : ∀ i, j i<6)
include hodd hj

omit [Fintype ι] in
lemma mixed_inactive_coefficient (S : Finset ι) (i : ι) :
    finiteAdditiveFourierCoeff (quotientTrace (P.generator i) <| P.generator_ne_zero i)
      (mixedPrimeFunction P.generator P.generator_good j S i) 0 =
    if i∈S then (Ideal.absNorm <| P.ideal i:ℂ)⁻¹
      else if j i=0 then 1-(Ideal.absNorm <| P.ideal i:ℂ)⁻¹ else 0 := by
  change finiteAdditiveFourierCoeff (quotientTrace (P.generator i) <| P.generator_ne_zero i)
    (fun x => if i∈S then zeroMark x else (actualSextic ⟮P.generator i⟯ (P.generator_good i)^j i) x) 0 = _
  by_cases hi : i∈S
  · simp only [hi,ite_true,zeroMark,finiteAdditiveFourierCoeff_zero_delta]
    rw [show Fintype.card (Eis⧸⟮P.generator i⟯)=Ideal.absNorm (P.ideal i) by
      rw [← P.generator_span i,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]]
  · simp only [hi,ite_false]
    rw [prime_zeroFourier_norm_formula (P.generator i) (P.generator_ne_zero i)
      (P.generator_good i) (by
        rw [P.generator_span]
        exact hodd i) (j i) <| hj i,P.generator_span]

lemma mixed_inactive_weight (S A : Finset ι) :
    localInactiveWeight P.generator P.generator_ne_zero
      (mixedPrimeFunction P.generator P.generator_good j S) A =
    ∏ i∈(Finset.univ:Finset ι)\A,
      if i∈S then (Ideal.absNorm <| P.ideal i:ℂ)⁻¹
        else if j i=0 then 1-(Ideal.absNorm <| P.ideal i:ℂ)⁻¹ else 0 := by
  unfold localInactiveWeight
  apply Finset.prod_congr rfl
  intro i hi
  apply mixed_inactive_coefficient <;> assumption

end
open scoped Classical
open CanonicalRowCompletion
variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype σ]

section
variable (e : α⊕β≃γ)

def joinedFiberEquiv : α⊕(β⊕σ)≃γ⊕σ :=
  Equiv.sumAssoc α β σ |>.symm.trans <| Equiv.sumCongr e <| Equiv.refl σ

def markedActiveSet (B : Finset β) (T : Finset σ) : Finset (γ⊕σ) :=
  residualActivePrimes (joinedFiberEquiv (σ:=σ) e) ∪
    (B.disjSum T).image (fun x => joinedFiberEquiv e <| Sum.inr x)

end

lemma inactive_product_disjSum (z : β⊕σ→ℂ) (B : Finset β) (T : Finset σ) :
    (∏ x∈(Finset.univ:Finset (β⊕σ))\B.disjSum T,z x)=
    (∏ b∈(Finset.univ:Finset β)\B,z (Sum.inl b))*
    ∏ t∈(Finset.univ:Finset σ)\T,z (Sum.inr t) := by
  rw [show (Finset.univ:Finset (β⊕σ))\B.disjSum T=
      ((Finset.univ:Finset β)\B).disjSum ((Finset.univ:Finset σ)\T) by
    ext x
    cases x <;> simp,Finset.prod_disjSum]

theorem inactive_weight_three_blocks (e : α⊕β≃γ) (z : γ⊕σ→ℂ)
    (hz : ∀ a, z (Sum.inl <| e <| Sum.inl a)=0) (F : Finset (γ⊕σ)→ℂ) :
    (∑ A : Finset (γ⊕σ), (∏ x∈(Finset.univ:Finset (γ⊕σ))\A,z x)*F A)=
    ∑ B : Finset β, ∑ T : Finset σ,
      ((∏ b∈(Finset.univ:Finset β)\B,z (Sum.inl <| e <| Sum.inr b))*
        ∏ t∈(Finset.univ:Finset σ)\T,z (Sum.inr t))*F (markedActiveSet e B T) := by
  refine Eq.trans ?_ <| Eq.trans (inactive_weight_nonresidual_subsets (joinedFiberEquiv e) z hz F) ?_
  · grind
  · rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
    intro B
    have hB : B=B.toLeft.disjSum B.toRight := (Finset.toLeft_disjSum_toRight).symm
    conv_lhs => rw [hB]
    congr 1
    · refine Eq.trans ?_ <| inactive_product_disjSum (fun x => z <| joinedFiberEquiv e <| Sum.inr x) B.toLeft B.toRight
      apply Finset.prod_congr <| by grind
      intro x hx
      rfl
    · apply congrArg F
      ext x
      simp only [markedActiveSet,Finset.sumEquiv,Equiv.coe_fn_mk,Finset.mem_union,Finset.mem_image]

end OAI.SevenEighths.InverseReflectedPhase
