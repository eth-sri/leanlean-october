module

public import OAI.NumberTheory.DirichletL.Reflection.ActualSelected
public import OAI.NumberTheory.DirichletL.Reflection.GlobalEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CompletedGauss

def frozenInactiveWeight (J F Q Q₀ : EisIdeal) (A : Finset <| FreeReflection.pool J Q Q₀) : ℂ :=
  ∏ b∈(Finset.univ:Finset (FreeReflection.pool J Q Q₀))\A,
    if completedLocalExponent J F b.val=0 then 1-(Ideal.absNorm b.val:ℂ)⁻¹ else 0

lemma one_sub_inverse_norm_le_one (I : Ideal Eis) (hI : I≠0) :
    ‖1-(Ideal.absNorm I:ℂ)⁻¹‖≤1 := by
  have hn : (1:ℝ)≤Ideal.absNorm I := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hi := inv_le_one_of_one_le₀ hn
  rw [show 1-(Ideal.absNorm I:ℂ)⁻¹=((1-(Ideal.absNorm I:ℝ)⁻¹):ℝ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| by linarith]
  simp

lemma frozenInactiveWeight_norm (J F Q Q₀ : EisIdeal) (A : Finset <| FreeReflection.pool J Q Q₀) :
    ‖frozenInactiveWeight J F Q Q₀ A‖≤1 := by
  unfold frozenInactiveWeight
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro b hb
    exact norm_nonneg _
  · intro b hb
    split_ifs
    · exact one_sub_inverse_norm_le_one b.val
        <| NeZero.ne <| poolPrimeFamily J Q Q₀ |>.ideal b
    · simp

open scoped ContDiff
open CubicEisenstein CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

lemma sum_subtype_dite_decidable {α : Type*} [Fintype α] (p : α→Prop) [DecidablePred p]
    (f : ∀ x,p x→ℂ) :
    (∑ x : {x // p x},f x.val x.property)=∑ x,if h:p x then f x h else 0 := by
  have hh := Fintype.sum_subtype_add_sum_subtype p fun x => if h:p x then f x h else 0
  have hz : (∑ x : {x // ¬p x},if h:p x.val then f x.val h else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact dite_eq_right x.property
  grind

variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime (Q*⟮(72:Eis)⟯) <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable {α : Type*} [Fintype α] (Sp : α→PrimeFamily σ)
local notation "E" => D.primeFiberEquiv R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask
local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)
local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad
include hR hI hF hm hf hz hbad hcop hpow hmask

theorem actual_marked_tuple_reflection
    (hS : ∀ p,Pairwise <| Function.onFun IsCoprime (Sp p).ideal)
    (hSodd : ∀ p i,ringChar (Eis⧸(Sp p).ideal i)≠2)
    (Ψ : Eis→*ℂ) (hΨnorm : ∀ n,‖Ψ n‖≤1) (hQ : Q≠0)
    (hΨperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (c : Eis) (hc : c≠0) [Fintype <| Eis⧸⟮c⟯]
    (hcQ : ⟮c⟯≤⟮(9:Eis)⟯*(Q*⟮(72:Eis)⟯))
    (G : ∀ h : Eis⧸⟮c⟯,FixedFourierGeometry c h)
    (N : Eis) (hN : ∀ h,(9:Eis)*(G h).c0∣N)
    (hNp : ∀ p i,IsCoprime ⟮N⟯ <| markedRowFamily D (Sp p) Q |>.ideal i)
    (C : ∀ p : {p : α // ∀ P : FreePrimeIndex D.movingIdeal <| Q*⟮(72:Eis)⟯,∀ i,(Sp p).ideal i≠P.val.val},
      ∀ h : Eis⧸⟮c⟯,∀ A : Finset <| FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯,
      ∀ T : Finset σ,ControlledStratumArithmetic
        (poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯) |>.restrict A |>.reflected K hK <| Sp p.val |>.restrict T).generator
        N (G h).a0 (G h).c0 (G h).mode)
    (w : α→ℂ) (W : ℝ→ℂ) (hWcompact : HasCompactSupport W)
    (lo hi : ℝ) (hlo : 0<lo) (hsupp : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X) :
    (∑ p : α,w p*markedCompletedT (rowTwist Ψ m f z) W X
      (∏ i,if (Sp p).ideal i∣· then (1:ℂ) else 0))=
    thetaDerivativeScalar⁻¹*∑ h : Eis⧸⟮c⟯,fixedThetaRowCoeff c hc (D.fixedFactor Ψ Q) h*
      ∑ A : Finset (FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯),∑ T : Finset σ,
        frozenInactiveWeight R F (⟮m⟯*F) (Q*⟮(72:Eis)⟯) A*
        ∑ p : {p : α // ∀ P : FreePrimeIndex D.movingIdeal <| Q*⟮(72:Eis)⟯,∀ i,(Sp p).ideal i≠P.val.val},
          (∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm <| Sp p.val |>.ideal t:ℂ)⁻¹)*w p.val*
          mixedReflectedValue (C p h A T) (G h).shape
            (poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯) |>.restrict A |>.reflected K hK <| Sp p.val |>.restrict T).generator_ne_zero
            (G h).denominator_ne_zero
            (poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯) |>.restrict A |>.reflected K hK <| Sp p.val |>.restrict T).generator_good
            (reflectedExponent (completedLocalExponent R F ·.val.val))
            (slotIndices A (PrimeIndex K) T) W X := by
  let good := fun p : α => ∀ P : FreePrimeIndex D.movingIdeal <| Q*⟮(72:Eis)⟯,∀ i,(Sp p).ideal i≠P.val.val
  let row := fun p : α => markedCompletedT (rowTwist Ψ m f z) W X
    (∏ i,if (Sp p).ideal i∣· then (1:ℂ) else 0)
  have hzrow (p : α) (hp : ¬good p) : row p=0 := by
    simp only [good,not_forall,not_not] at hp
    obtain ⟨P,i,he⟩ := hp
    exact actual_marked_row_overlap_zero D (Sp p) Ψ Q hmLam hm2 P i he W X
  have hrestrict : (∑ p : α,w p*row p)=∑ p : {p // good p},w p.val*row p.val := Eq.trans (by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hg : good p
        · rw [dite_eq_left hg]
        · simp [*])
      (sum_subtype_dite_decidable good fun p _ => w p*row p).symm
  change (∑ p : α,w p*row p)=_
  rw [hrestrict]
  have he (p : {p // good p}) := actual_marked_selected_reflection D R I F Q hR hI hF hm hf hz hbad hcop hpow hmask
    (Sp p.val) (hS p.val) (hSodd p.val) p.property Ψ hΨnorm hQ hΨperiod hmLam hm2 c hc hcQ G N hN
    (hNp p.val) (C p) W hWcompact lo hi hlo hsupp hW X hX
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

end
open scoped Classical

lemma bounded_row_multiplier_energy {κ : Type*} (rows : Finset κ) (r f : κ→ℂ)
    (hr : ∀ k∈rows,‖r k‖≤1) :
    (∑ k∈rows,‖r k*f k‖^2)≤∑ k∈rows,‖f k‖^2 := by
  apply Finset.sum_le_sum
  intro k hk
  apply pow_le_pow_left₀ <| norm_nonneg _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| hr k hk

end OAI.SevenEighths.InverseReflectedPhase
