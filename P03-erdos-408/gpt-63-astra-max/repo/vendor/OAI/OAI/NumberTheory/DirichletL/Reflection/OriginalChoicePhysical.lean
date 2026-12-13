module

public import OAI.NumberTheory.DirichletL.Reflection.SlotMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (L : σ→EisIdeals)
    (hmax : ∀ i,∀ P∈L i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)

abbrev originalSlotChoices :=
  {p : ∀ i,L i // ∀ P : FreePrimeIndex D.movingIdeal Q₀,∀ i,(p i).val≠P.val.val}

def originalSlotSupportEquiv :
    originalSlotChoices D Q₀ L ≃ supportedSlotChoices L ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) (rowResidualPart I <| ⟮m⟯*F) where
  toFun p := ⟨p.val,(original_slot_mask_iff D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
    (slotChoiceFamily L hmax hgood p.val)).mp p.property⟩
  invFun p := ⟨p.val,(original_slot_mask_iff D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
    (slotChoiceFamily L hmax hgood p.val)).mpr p.property⟩
  left_inv _p := rfl
  right_inv _p := rfl

section
variable (T : Finset σ)

def originalSlotSplit : originalSlotChoices D Q₀ L ≃
    supportedSlotChoices (fun i : {i // i∉T} => L i.val) ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) (rowResidualPart I <| ⟮m⟯*F) ×
      supportedSlotChoices (fun i : T => L i.val) ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) (rowResidualPart I <| ⟮m⟯*F) :=
  (originalSlotSupportEquiv D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood).trans
    <| supportedSlotSplit L T ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) <| rowResidualPart I <| ⟮m⟯*F

lemma originalSlotSplit_symm_val
    (b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) <| rowResidualPart I <| ⟮m⟯*F)
    (a : supportedSlotChoices (fun i : T => L i.val) ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) <| rowResidualPart I <| ⟮m⟯*F) :
    ((originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T).symm (b,a)).val=
      (slotChoiceSplit L T).symm (a.val,b.val) := rfl

theorem original_supported_slot_sum
    (w : ∀ i,L i→ℂ) (H : originalSlotChoices D Q₀ L→ℂ) :
    (∑ p : originalSlotChoices D Q₀ L,
      (∏ i∈(Finset.univ:Finset σ)\T,(Ideal.absNorm (p.val i).val:ℂ)⁻¹)*
        (∏ i,w i (p.val i))*H p)=
    ∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) (rowResidualPart I <| ⟮m⟯*F),
      ((∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i)))*
      ∑ a : supportedSlotChoices (fun i : T => L i.val) ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) (rowResidualPart I <| ⟮m⟯*F),
        (∏ i : T,w i.val (a.val i))*
        H ((originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T).symm (b,a)) := by
  rw [←(originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T).symm.sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [originalSlotSplit_symm_val,slot_choice_inactive_weight,Equiv.apply_symm_apply,slot_coefficient_split]
  ring

end
open CubicEisenstein InverseMoment

lemma originalSplit_active_family (T : Finset σ) (p : originalSlotChoices D Q₀ L) :
    (slotChoiceFamily L hmax hgood p.val).restrict T=
      slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val)
        ((originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T p).2.val) := rfl

variable {τ : Type*} [Fintype τ] (Frozen : PrimeFamily τ) {N a c : Eis} {mode : Bool}
variable (T : Finset σ)
    (C : ∀ _b : supportedSlotChoices (fun i : {i // i∉T} => L i.val)
        ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) <| rowResidualPart I <| ⟮m⟯*F,
      ∀ p : supportedSlotChoices (fun i : T => L i.val)
        ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) <| rowResidualPart I <| ⟮m⟯*F,
      ControlledStratumArithmetic (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F)
        (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator N a c mode)

variable (p : originalSlotChoices D Q₀ L)

def originalSplitControlled :
    ControlledStratumArithmetic (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F)
      (rowResidualPart_admissible I (⟮m⟯*F) hbad)
      <| slotChoiceFamily L hmax hgood p.val |>.restrict T).generator N a c mode :=
  castControlled (congrArg (fun S => Frozen.reflected (rowResidualPart I <| ⟮m⟯*F)
    (rowResidualPart_admissible I (⟮m⟯*F) hbad) S |>.generator)
    (originalSplit_active_family D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T p).symm)
    <| C (originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T p).1
      (originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T p).2

lemma originalSplitControlled_value
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (jF : τ→ℕ) (W : ℝ→ℂ) (X : ℝ) :
    mixedReflectedValue
      (originalSplitControlled D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood Frozen T C p) s
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily L hmax hgood p.val |>.restrict T).generator_ne_zero hc
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily L hmax hgood p.val |>.restrict T).generator_good
      (reflectedExponent jF) (slotIndices τ (PrimeIndex <| rowResidualPart I <| ⟮m⟯*F) T) W X=
    let q := originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T p
    mixedReflectedValue (C q.1 q.2) s
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) q.2.val).generator_ne_zero hc
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) q.2.val).generator_good
      (reflectedExponent jF) (slotIndices τ (PrimeIndex <| rowResidualPart I <| ⟮m⟯*F) T) W X := rfl

end
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (L : σ→EisIdeals)
    (hmax : ∀ i,∀ P∈L i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)
variable {τ : Type*} [Fintype τ] (Frozen : PrimeFamily τ) {N a c : Eis} {mode : Bool}
variable (T : Finset σ)
    (C : ∀ _b : supportedSlotChoices (fun i : {i // i∉T} => L i.val)
        ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) <| rowResidualPart I <| ⟮m⟯*F,
      ∀ p : supportedSlotChoices (fun i : T => L i.val)
        ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) <| rowResidualPart I <| ⟮m⟯*F,
      ControlledStratumArithmetic (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F)
        (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator N a c mode)

variable (p : originalSlotChoices D Q₀ L)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0) (jF : τ→ℕ)
  (W : ℝ→ℂ) (X : ℝ)

def originalSplitPhysical
    (q : supportedSlotChoices (fun i : {i // i∉T} => L i.val)
      ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) (rowResidualPart I <| ⟮m⟯*F) ×
      supportedSlotChoices (fun i : T => L i.val)
      ((poolPrimeFamily R (⟮m⟯*F) Q₀).ideal) (rowResidualPart I <| ⟮m⟯*F)) : ℂ :=
  mixedReflectedValue (C q.1 q.2) s
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) q.2.val).generator_ne_zero hc
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) q.2.val).generator_good
      (reflectedExponent jF) (slotIndices τ (PrimeIndex <| rowResidualPart I <| ⟮m⟯*F) T) W X

lemma originalSplitControlled_physical :
    mixedReflectedValue
      (originalSplitControlled D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood Frozen T C p) s
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily L hmax hgood p.val |>.restrict T).generator_ne_zero hc
      (Frozen.reflected (rowResidualPart I <| ⟮m⟯*F) (rowResidualPart_admissible I (⟮m⟯*F) hbad)
        <| slotChoiceFamily L hmax hgood p.val |>.restrict T).generator_good
      (reflectedExponent jF) (slotIndices τ (PrimeIndex <| rowResidualPart I <| ⟮m⟯*F) T) W X=
    originalSplitPhysical R I F Q₀ hbad L hmax hgood Frozen T C s hc jF W X
      (originalSlotSplit D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask L hmax hgood T p) := rfl

end OAI.SevenEighths.InverseReflectedPhase
