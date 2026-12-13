module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedTuples
public import OAI.NumberTheory.DirichletL.Reflection.OriginalChoicePhysical

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime (Q*⟮(72:Eis)⟯) <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (L : σ→EisIdeals)
    (hmax : ∀ i,∀ P∈L i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)

theorem actual_marked_slot_split_reflection
    (hS : ∀ p : ∀ i,L i,Pairwise <| Function.onFun IsCoprime (slotChoiceFamily L hmax hgood p).ideal)
    (hSodd : ∀ p : ∀ i,L i,∀ i,ringChar (Eis⧸(slotChoiceFamily L hmax hgood p).ideal i)≠2)
    (Ψ : Eis→*ℂ) (hΨnorm : ∀ n,‖Ψ n‖≤1) (hQ : Q≠0)
    (hΨperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (c : Eis) (hc : c≠0) [Fintype <| Eis⧸⟮c⟯]
    (hcQ : ⟮c⟯≤⟮(9:Eis)⟯*(Q*⟮(72:Eis)⟯))
    (G : ∀ h : Eis⧸⟮c⟯,FixedFourierGeometry c h)
    (N : Eis) (hN : ∀ h,(9:Eis)*(G h).c0∣N)
    (hNp : ∀ p : ∀ i,L i,∀ i,IsCoprime ⟮N⟯ <| (markedRowFamily D (slotChoiceFamily L hmax hgood p) Q).ideal i)
    (C : ∀ p : originalSlotChoices D (Q*⟮(72:Eis)⟯) L,
      ∀ h : Eis⧸⟮c⟯,∀ A : Finset <| FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯,
      ∀ T : Finset σ,ControlledStratumArithmetic
        (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A).reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad) <| (slotChoiceFamily L hmax hgood p.val).restrict T).generator
        N (G h).a0 (G h).c0 (G h).mode)
    (w : ∀ i,L i→ℂ) (W : ℝ→ℂ) (hWcompact : HasCompactSupport W)
    (lo hi : ℝ) (hlo : 0<lo) (hsupp : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X) :
    (∑ p : ∀ i,L i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ m f z) W X
      (fun A => ∏ i,if (slotChoiceFamily L hmax hgood p).ideal i∣A then (1:ℂ) else 0))=
    let physical := fun (h : Eis⧸⟮c⟯)
      (A : Finset (FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯))
      (T : Finset σ) (p : originalSlotChoices D (Q*⟮(72:Eis)⟯) L) =>
      mixedReflectedValue (C p h A T) (G h).shape
            (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A).reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad) <| (slotChoiceFamily L hmax hgood p.val).restrict T).generator_ne_zero
            (G h).denominator_ne_zero
            (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A).reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad) <| (slotChoiceFamily L hmax hgood p.val).restrict T).generator_good
            (reflectedExponent (completedLocalExponent R F ·.val.val))
            (slotIndices A (PrimeIndex <| rowResidualPart I <| ⟮m⟯*F) T) W X
    thetaDerivativeScalar⁻¹*∑ h : Eis⧸⟮c⟯,fixedThetaRowCoeff c hc (D.fixedFactor Ψ Q) h*
      ∑ A : Finset (FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯),
        frozenInactiveWeight R F (⟮m⟯*F) (Q*⟮(72:Eis)⟯) A*
        ∑ T : Finset σ,
          ∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val)
            ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).ideal)
            (rowResidualPart I <| ⟮m⟯*F),
            ((∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i)))*
              ∑ a : supportedSlotChoices (fun i : T => L i.val)
                ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).ideal)
                (rowResidualPart I <| ⟮m⟯*F),
                (∏ i : T,w i.val (a.val i))*physical h A T
                  ((originalSlotSplit D R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T).symm (b,a)) := by
  dsimp only
  rw [actual_marked_tuple_reflection D R I F Q hR hI hF hm hf hz hbad hcop hpow hmask
    (slotChoiceFamily L hmax hgood) hS hSodd Ψ hΨnorm hQ hΨperiod hmLam hm2
    c hc hcQ G N hN hNp C (fun p => ∏ i,w i (p i)) W hWcompact lo hi hlo hsupp hW X hX]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  congr 1
  have hs :=
    (original_supported_slot_sum D R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask
      L hmax hgood T w (fun p => mixedReflectedValue (C p h A T) (G h).shape
            (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A).reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad) <| (slotChoiceFamily L hmax hgood p.val).restrict T).generator_ne_zero
            (G h).denominator_ne_zero
            (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A).reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad) <| (slotChoiceFamily L hmax hgood p.val).restrict T).generator_good
            (reflectedExponent (completedLocalExponent R F ·.val.val))
            (slotIndices A (PrimeIndex <| rowResidualPart I <| ⟮m⟯*F) T) W X))
  convert hs using 1
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  congr 1
  apply Finset.prod_congr <| by ext; simp
  intro t ht
  rfl

end
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime (Q*⟮(72:Eis)⟯) <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (L : σ→EisIdeals)
    (hmax : ∀ i,∀ P∈L i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)
include hR hI hF hm hf hz hbad hcop hpow hmask

theorem actual_marked_active_reflection
    (hS : ∀ p : ∀ i,L i,Pairwise <| Function.onFun IsCoprime (slotChoiceFamily L hmax hgood p).ideal)
    (hSodd : ∀ p : ∀ i,L i,∀ i,ringChar (Eis⧸(slotChoiceFamily L hmax hgood p).ideal i)≠2)
    (Ψ : Eis→*ℂ) (hΨnorm : ∀ n,‖Ψ n‖≤1) (hQ : Q≠0)
    (hΨperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (c : Eis) (hc : c≠0) [Fintype <| Eis⧸⟮c⟯]
    (hcQ : ⟮c⟯≤⟮(9:Eis)⟯*(Q*⟮(72:Eis)⟯))
    (G : ∀ h : Eis⧸⟮c⟯,FixedFourierGeometry c h)
    (N : Eis) (hN : ∀ h,(9:Eis)*(G h).c0∣N)
    (hNp : ∀ p : ∀ i,L i,∀ i,IsCoprime ⟮N⟯ <| (markedRowFamily D (slotChoiceFamily L hmax hgood p) Q).ideal i)
    (C : ∀ h : Eis⧸⟮c⟯,
      ∀ A : Finset <| FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯,
      ∀ T : Finset σ,
      ∀ _b : supportedSlotChoices (fun i : {i // i∉T} => L i.val)
        ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).ideal) <| rowResidualPart I <| ⟮m⟯*F,
      ∀ p : supportedSlotChoices (fun i : T => L i.val)
        ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).ideal) <| rowResidualPart I <| ⟮m⟯*F,
      ControlledStratumArithmetic
        (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A).reflected
          (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
          <| slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator
        N (G h).a0 (G h).c0 (G h).mode)
    (w : ∀ i,L i→ℂ) (W : ℝ→ℂ) (hWcompact : HasCompactSupport W)
    (lo hi : ℝ) (hlo : 0<lo) (hsupp : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X) :
    (∑ p : ∀ i,L i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ m f z) W X
      (fun A => ∏ i,if (slotChoiceFamily L hmax hgood p).ideal i∣A then (1:ℂ) else 0))=
    thetaDerivativeScalar⁻¹*∑ h : Eis⧸⟮c⟯,fixedThetaRowCoeff c hc (D.fixedFactor Ψ Q) h*
      ∑ A : Finset (FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯),
        frozenInactiveWeight R F (⟮m⟯*F) (Q*⟮(72:Eis)⟯) A*
        ∑ T : Finset σ,
          ∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val)
            ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).ideal)
            (rowResidualPart I <| ⟮m⟯*F),
            ((∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i)))*
              ∑ a : supportedSlotChoices (fun i : T => L i.val)
                ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).ideal)
                (rowResidualPart I <| ⟮m⟯*F),
                (∏ i : T,w i.val (a.val i))*
                  originalSplitPhysical R I F (Q*⟮(72:Eis)⟯) hbad L hmax hgood
                    ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A)
                    T (C h A T) (G h).shape (G h).denominator_ne_zero
                    (completedLocalExponent R F ·.val.val) W X (b,a) := by
  let Call := fun (p : originalSlotChoices D (Q*⟮(72:Eis)⟯) L)
    (h : Eis⧸⟮c⟯)
    (A : Finset (FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯)) (T : Finset σ) =>
      originalSplitControlled D R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood
        ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A) T (C h A T) p
  rw [actual_marked_slot_split_reflection D R I F Q hR hI hF hm hf hz hbad hcop hpow hmask
    L hmax hgood hS hSodd Ψ hΨnorm hQ hΨperiod hmLam hm2 c hc hcQ G N hN hNp Call
    w W hWcompact lo hi hlo hsupp hW X hX]
  dsimp only
  apply congrArg (thetaDerivativeScalar⁻¹*·)
  apply Finset.sum_congr rfl
  intro h hh
  apply congrArg (fixedThetaRowCoeff c hc (D.fixedFactor Ψ Q) h*·)
  apply Finset.sum_congr rfl
  intro A hA
  apply congrArg fun z => frozenInactiveWeight R F (⟮m⟯*F) (Q*⟮(72:Eis)⟯) A*z
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr rfl
  intro b hb
  apply congrArg fun z =>
    ((∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i)))*z
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg ((∏ i : T,w i.val (a.val i))*·)
  dsimp only [Call]
  have hv := originalSplitControlled_physical D R I F (Q*⟮(72:Eis)⟯)
    hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood
    ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A) T (C h A T)
    ((originalSlotSplit D R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T).symm (b,a))
    (G h).shape (G h).denominator_ne_zero (completedLocalExponent R F ·.val.val) W X
  exact hv.trans (congrArg
    (originalSplitPhysical R I F (Q*⟮(72:Eis)⟯) hbad L hmax hgood
      ((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict A) T (C h A T)
      (G h).shape (G h).denominator_ne_zero (completedLocalExponent R F ·.val.val) W X)
    <| (originalSlotSplit D R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T).apply_symm_apply (b,a))

end OAI.SevenEighths.InverseReflectedPhase
