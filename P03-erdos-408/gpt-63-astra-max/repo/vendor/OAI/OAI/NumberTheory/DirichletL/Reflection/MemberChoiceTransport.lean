module

public import OAI.NumberTheory.DirichletL.Reflection.TupleMembers
public import OAI.NumberTheory.DirichletL.Reflection.MarkedTuples
public import OAI.NumberTheory.DirichletL.Reflection.CompletedAggregation
public import OAI.NumberTheory.DirichletL.Reflection.LowWidth

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CanonicalQuadraticSieve
variable {σ φ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]

variable (L : σ→EisIdeals) (w : ∀ i,L i→ℂ)

def fixedTupleCoefficient (p : σ→EisIdeal) : ℂ :=
  if hp:∀ i,p i∈L i then ∏ i,w i ⟨p i,hp i⟩ else 0

omit [DecidableEq σ] in
lemma fixedTupleCoefficient_at (p : ∀ i,L i) :
    fixedTupleCoefficient L w (fun i => p i |>.val)=∏ i,w i (p i) := by
  simp only [fixedTupleCoefficient,dite_eq_left <| show ∀ i,(p i).val∈L i from fun i => p i |>.property]

omit [DecidableEq σ] in
lemma fixedTupleCoefficient_norm
    (hw : ∀ i P,‖w i P‖≤1) (p : σ→EisIdeal) : ‖fixedTupleCoefficient L w p‖≤1 := by
  unfold fixedTupleCoefficient
  split
  · exact slot_coefficient_norm L w hw _
  · simp

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {σ φ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
variable (L : σ→EisIdeals) (F : φ→EisIdeal)
    (hmax : ∀ i,∀ P∈L i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)

abbrev originalTupleMax : ∀ p∈fixedSlotTupleSet L F,∀ i,p i |>.IsMaximal :=
  fun p hp i => hmax i _ <| mem_fixedSlotTupleSet L F p |>.mp hp |>.1 i

abbrev originalTupleGood : ∀ p∈fixedSlotTupleSet L F,∀ i,ConcretePrimeRowBridge.goodLambda∉p i :=
  fun p hp i => hgood i _ <| mem_fixedSlotTupleSet L F p |>.mp hp |>.1 i

variable {N a c : Eis} {mode : Bool} (G : PrimeFamily τ) (K : EisIdeal) (hK : Admissible K)
variable (D : ∀ p : fixedSlotTupleSet L F,IsCoprime K (slotTupleProduct p.val)→
    ControlledStratumArithmetic (G.reflected K hK
      <| memberTupleFamily (fixedSlotTupleSet L F) (originalTupleMax L F hmax) (originalTupleGood L F hgood) p).generator N a c mode)

def memberChoiceControlled (p : supportedSlotChoices L F K) :
    ControlledStratumArithmetic (G.reflected K hK <| slotChoiceFamily L hmax hgood p.val).generator N a c mode :=
  D (supportedSlotTupleEquiv L F K p).val (supportedSlotTupleEquiv L F K p).property

theorem member_source_eq_original_choices
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (jF : τ→ℕ) (W : ℝ→ℂ) (X : ℝ) (r : ℂ) (w : ∀ i,L i→ℂ) :
    (∑ p : fixedSlotTupleSet L F,if hp:IsCoprime K (slotTupleProduct p.val) then
      r*fixedTupleCoefficient L w p.val*mixedReflectedValue (D p hp) s
        (G.reflected K hK <| memberTupleFamily (fixedSlotTupleSet L F)
          (originalTupleMax L F hmax) (originalTupleGood L F hgood) p).generator_ne_zero hc
        (G.reflected K hK <| memberTupleFamily (fixedSlotTupleSet L F)
          (originalTupleMax L F hmax) (originalTupleGood L F hgood) p).generator_good
        (reflectedExponent jF) (slotIndices τ (PrimeIndex K) σ) W X else 0)=
    ∑ p : supportedSlotChoices L F K,r*(∏ i,w i (p.val i))*
      mixedReflectedValue (memberChoiceControlled L F hmax hgood G K hK D p) s
        (G.reflected K hK <| slotChoiceFamily L hmax hgood p.val).generator_ne_zero hc
        (G.reflected K hK <| slotChoiceFamily L hmax hgood p.val).generator_good
        (reflectedExponent jF) (slotIndices τ (PrimeIndex K) σ) W X := by
  let e := supportedSlotTupleEquiv L F K
  have he := sum_subtype_dite_decidable (fun p : fixedSlotTupleSet L F => IsCoprime K <| slotTupleProduct p.val)
    fun p hp => r*fixedTupleCoefficient L w p.val*mixedReflectedValue (D p hp) s
      (G.reflected K hK <| memberTupleFamily (fixedSlotTupleSet L F)
        (originalTupleMax L F hmax) (originalTupleGood L F hgood) p).generator_ne_zero hc
      (G.reflected K hK <| memberTupleFamily (fixedSlotTupleSet L F)
        (originalTupleMax L F hmax) (originalTupleGood L F hgood) p).generator_good
      (reflectedExponent jF) (slotIndices τ (PrimeIndex K) σ) W X
  rw [←he,←e.sum_comp]
  apply Finset.sum_congr rfl
  intro p hp
  change r*fixedTupleCoefficient L w (fun i => p.val i |>.val)*_=_
  rw [fixedTupleCoefficient_at]
  rfl

end
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve

lemma original_residual_norm_bounds (rows : EisIdeals) (J Q : EisIdeal)
    (hbad : ∀ P∈fixedBadPrimes,P∣Q) (U : ℝ)
    (hrows : ∀ I∈rows,I≠0 ∧ 𝒩 I≤U) :
    ∀ K∈originalResidualRows rows J Q,
      1≤𝒩 K ∧ 𝒩 K≤
        U/(𝒩 (rowPowerfulPart J)*𝒩 (rowMaskPart J Q)) := by
  intro K hK
  have hr := originalResidualRows_range rows J Q hbad U hrows K hK
  exact ⟨QuadraticMainBoundary.norm_one_le hr.1.1,hr.2⟩

lemma dyadic_canonical_lower (Z QK : ℝ) (hZ : 1<Z) (hQK : 0<QK)
    (K : EisIdeal) (hK : QK/2≤𝒩 K) :
    Z^Real.logb Z QK/2≤𝒩 K := by
  rw [Real.rpow_logb (lt_trans zero_lt_one hZ) (ne_of_gt hZ) hQK]
  exact hK

lemma residual_level_coprime (K Q₀ : EisIdeal) (hK : Admissible K)
    (c : Eis) (hc : ⟮c⟯=⟮(9:Eis)⟯*Q₀) (hcop : IsCoprime Q₀ K) :
    IsCoprime ⟮(9:Eis)*c⟯ K := by
  rw [←PrimeFamily.residual_product K hK]
  apply IsCoprime.prod_right_iff.mpr
  intro i hi
  exact PrimeFamily.residual K hK |>.level_coprime Q₀ c hc
    (fun i => hcop.of_isCoprime_of_dvd_right <| PrimeFamily.residual_dvd K hK i) i

end OAI.SevenEighths.InverseReflectedPhase
