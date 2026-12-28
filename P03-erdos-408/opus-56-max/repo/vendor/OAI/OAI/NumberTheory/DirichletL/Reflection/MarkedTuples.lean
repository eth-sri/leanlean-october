module

public import OAI.NumberTheory.DirichletL.Reflection.ActualSelected
public import OAI.NumberTheory.DirichletL.Reflection.OriginalWeights
public import OAI.NumberTheory.DirichletL.Reflection.WholePair

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

open scoped Classical ContDiff

noncomputable section

lemma sum_subtype_dite_decidable {α } [Fintype α] (p : α→Prop) [DecidablePred p]
    (f : ∀ x,p x→ℂ) :
    ∑ x : {x // p x},f x.val x.property =∑ x,if h:p x then f x h else 0 := by
  have hh := Fintype.sum_subtype_add_sum_subtype p (fun x => if h:p x then f x h else 0)
  have hz : (∑ x : {x // ¬p x},if h:p x.val then f x.val h else 0)=0 := by
    apply Finset.sum_eq_zero
    grind
  grind

variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)

variable (R I F Q : Ideal Eis) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : Ideal.span {f}=F) (hz : Ideal.span {z}=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣Ideal.span {m}*F)
    (hcop : IsCoprime (Q*Ideal.span {(72:Eis)}) (rowResidualPart I (Ideal.span {m}*F)))
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (Ideal.span {m}*F)=rowMaskPart I (Ideal.span {m}*F))

variable {α : Type*} [Fintype α] (Sp : α→PrimeFamily σ)

local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)

local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad

include hR hI hF hm hf hz hbad hcop hpow hmask

theorem actual_marked_tuple_reflection
    (hS : ∀ p,Pairwise (Function.onFun IsCoprime (Sp p).ideal))
    (hSodd : ∀ p i,ringChar (Eis⧸(Sp p).ideal i)≠2)
    (Ψ) (hΨnorm : ∀ n,‖Ψ n‖≤1) (hQ : Q≠0)
    (hΨperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : 2 ∣m)
    (c) (hc : c≠0) [Fintype (Eis⧸Ideal.span {c})]
    (hcQ : Ideal.span {c}≤Ideal.span { 9 }*(Q*Ideal.span { 72 }))
    (G : ∀ h,FixedFourierGeometry c h)
    (N) (hN : ∀ h, 9 *(G h).c0∣N)
    (hNp : ∀ p i,IsCoprime (Ideal.span {N}) ((markedRowFamily D (Sp p) Q).ideal i))
    (C : ∀ p : {p : α // ∀ P : FreePrimeIndex D.movingIdeal (Q*Ideal.span {(72:Eis)}),∀ i,(Sp p).ideal i≠P.val.val},
      ∀ h : Eis⧸Ideal.span {c},∀ A : Finset (FreeReflection.pool R (Ideal.span {m}*F) (Q*Ideal.span { 72 })),
      ∀ T : Finset σ,ControlledStratumArithmetic
        (((poolPrimeFamily R (Ideal.span {m}*F) (Q*Ideal.span {(72:Eis)})).restrict A).reflected K hK ((Sp p.val).restrict T)).generator
        N (G h).a0 (G h).c0 (G h).mode)
    (w : α→ℂ) (W) (hWcompact : HasCompactSupport W)
    (lo hi) (hlo : 0<lo) (hsupp : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X) (hX : 0<X) :
    ∑ p : α,w p*markedCompletedT (rowTwist Ψ m f z) W X
      (fun A => ∏ i,if (Sp p).ideal i∣A then (1:ℂ) else 0) =
    thetaDerivativeScalar⁻¹*∑ h : Eis⧸Ideal.span {c},fixedThetaRowCoeff c hc (D.fixedFactor Ψ Q) h*
      ∑ A : Finset (FreeReflection.pool R (Ideal.span {m}*F) (Q*Ideal.span {(72:Eis)})),∑ T : Finset σ,
        frozenInactiveWeight R F (Ideal.span {m}*F) (Q*Ideal.span {(72:Eis)}) A*
        ∑ p : {p : α // ∀ P : FreePrimeIndex D.movingIdeal (Q*Ideal.span {(72:Eis)}),∀ i,(Sp p).ideal i≠P.val.val},
          (∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm ((Sp p.val).ideal t):ℂ)⁻¹)*w p.val*
          mixedReflectedValue (C p h A T) (G h).shape
            (((poolPrimeFamily R (Ideal.span {m}*F) (Q*Ideal.span {(72:Eis)})).restrict A).reflected K hK ((Sp p.val).restrict T)).generator_ne_zero
            (G h).denominator_ne_zero
            (((poolPrimeFamily R (Ideal.span {m}*F) (Q*Ideal.span {(72:Eis)})).restrict A).reflected K hK ((Sp p.val).restrict T)).generator_good
            (reflectedExponent (fun b : A => completedLocalExponent R F b.val.val))
            (slotIndices A (PrimeIndex K) T) W X := by
  let good := fun p => ∀ P : FreePrimeIndex D.movingIdeal (Q*Ideal.span {72}),∀ i,(Sp p).ideal i≠P.val.val
  let row := fun p => markedCompletedT (rowTwist Ψ m f z) W X
    (fun A => ∏ i,if (Sp p).ideal i∣A then 1 else 0)
  have hzrow (p : α) (hp : ¬good p) : row p=0 := by
    simp only [good,not_forall,not_not] at hp
    obtain ⟨P,i,he⟩ := hp
    exact show markedCompletedT (rowTwist Ψ m f z) W X (fun A => ∏ i, if (Sp p).ideal i∣A then (1:ℂ) else 0)=0 by
        rw [actual_marked_row_fixed_factor D Ψ Q hmLam hm2]
        exact markedCompletedT_free_overlap_zero D.movingIdeal (Q*Ideal.span {72})
          D.movingSupported (Sp p) P i he (D.fixedFactor Ψ Q) W X
  change ∑ p : α,w p*row p =_
  rw [show ∑ p : α,w p*row p =∑ p : {p // good p},w p.val*row p.val by
      calc
        _ = ∑ p : α,if h:good p then w p*row p else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          by_cases hg : good p
          · rw [dite_eq_left hg]
          · rw [dite_eq_right hg,hzrow p hg,mul_zero]
        _ = _ := (sum_subtype_dite_decidable good _).symm]
  have he (p : {p // good p}) := (actual_marked_row_eq_joined D (Sp p.val) Ψ Q hmLam hm2 W X).trans
      (original_selected_reflected_expansion D R I F (Q*Ideal.span {72}) hR hI hF hm hf hz hbad hcop hpow hmask (Sp p.val)
        (hS p.val) (hSodd p.val) p.property (D.fixedFactor Ψ Q) (D.fixedFactor_norm Ψ Q hΨnorm) (by
            apply mul_ne_zero hQ
            simp)
        (D.fixedFactor_periodic Ψ Q hΨperiod) c hc hcQ G N hN (hNp p.val) (C p) W hWcompact lo hi hlo hsupp hW X hX)
  dsimp only [row]
  simp_rw [he]
  simp only [Finset.mul_sum,frozenInactiveWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr rfl
  intro p hp
  ring
