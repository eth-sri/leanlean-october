module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedActiveSets
public import OAI.NumberTheory.DirichletL.Reflection.MarkedLevel
public import OAI.NumberTheory.DirichletL.Reflection.ReindexReflection

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CanonicalRowCompletion
variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype σ]

def disjSumIndexEquiv (B : Finset β) (T : Finset σ) : B⊕T≃B.disjSum T where
  toFun x := match x with
    | Sum.inl b => ⟨Sum.inl b.val,by simp⟩
    | Sum.inr t => ⟨Sum.inr t.val,by simp⟩
  invFun x := match x with
    | ⟨Sum.inl b,hb⟩ => Sum.inl ⟨b,by simpa using hb⟩
    | ⟨Sum.inr t,ht⟩ => Sum.inr ⟨t,by simpa using ht⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨x,hx⟩; cases x <;> rfl

variable (e : α⊕β≃γ) (B : Finset β) (T : Finset σ)

omit [Fintype β] [Fintype σ] in
lemma complete_marked_set :
    completeActiveSet (joinedFiberEquiv e) (B.disjSum T)=markedActiveSet e B T := by
  ext x
  simp only [completeActiveSet,markedActiveSet,Finset.mem_union,Finset.mem_image]

def markedActiveEquiv :
    B⊕(α⊕T)≃markedActiveSet e B T :=
  Equiv.sumAssoc B α T |>.symm.trans
    (Equiv.sumCongr (Equiv.sumComm B α) <| Equiv.refl T) |>.trans (Equiv.sumAssoc α B T) |>.trans
    (Equiv.sumCongr (Equiv.refl α) <| disjSumIndexEquiv B T) |>.trans
    (selectedActiveEquiv (joinedFiberEquiv e) <| B.disjSum T) |>.trans
    <| Equiv.subtypeEquivRight fun x => by rw [complete_marked_set e B T]

lemma markedActiveEquiv_frozen (b : B) :
    (markedActiveEquiv e B T <| Sum.inl b).val=Sum.inl (e <| Sum.inr b.val) := rfl

lemma markedActiveEquiv_residual (a : α) :
    (markedActiveEquiv e B T <| Sum.inr <| Sum.inl a).val=Sum.inl (e <| Sum.inl a) := rfl

lemma markedActiveEquiv_slot (t : T) :
    (markedActiveEquiv e B T <| Sum.inr <| Sum.inr t).val=Sum.inr t.val := rfl

end

section
open scoped Classical
open InverseMoment
variable {ι σ : Type*} [Fintype ι] [Fintype σ]

section
variable (P : PrimeFamily ι) (S : PrimeFamily σ)

def joinedInactiveCoefficient (j : ι→ℕ) : ι⊕σ→ℂ :=
  Sum.elim (fun i => if j i=0 then 1-(Ideal.absNorm <| P.ideal i:ℂ)⁻¹ else 0)
    fun i => (Ideal.absNorm <| S.ideal i:ℂ)⁻¹

lemma joined_inactive_weight
    (hP : ∀ i, ringChar (Eis⧸P.ideal i)≠2) (hS : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    (j : ι→ℕ) (hj : ∀ i, j i<6) (A : Finset (ι⊕σ)) :
    localInactiveWeight (P.sum S).generator (P.sum S).generator_ne_zero
      (mixedPrimeFunction (P.sum S).generator (P.sum S).generator_good
        (Sum.elim j fun _ => 0) markedSumSlots) A =
    ∏ i∈(Finset.univ:Finset (ι⊕σ))\A, joinedInactiveCoefficient P S j i := by
  have ho : ∀ i, ringChar (Eis⧸(P.sum S).ideal i)≠2 := by
    intro i
    cases i with
    | inl i => exact hP i
    | inr i => exact hS i
  rw [mixed_inactive_weight (P.sum S) ho _ <| by
    intro i
    cases i with
    | inl i => exact hj i
    | inr i => norm_num]
  apply Finset.prod_congr <| by grind
  intro i hi
  cases i <;> simp [markedSumSlots,joinedInactiveCoefficient,PrimeFamily.sum]
  rfl

end

theorem joined_inactive_three_blocks {α β : Type*} [Fintype α] [Fintype β]
    (P : PrimeFamily ι) (S : PrimeFamily σ)
    (hP : ∀ i, ringChar (Eis⧸P.ideal i)≠2) (hS : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    (j : ι→ℕ) (hj : ∀ i, j i<6) (e : α⊕β≃ι) (he : ∀ a, j (e <| Sum.inl a)=1)
    (F : Finset (ι⊕σ)→ℂ) :
    (∑ A : Finset (ι⊕σ),
      localInactiveWeight (P.sum S).generator (P.sum S).generator_ne_zero
        (mixedPrimeFunction (P.sum S).generator (P.sum S).generator_good
          (Sum.elim j fun _ => 0) markedSumSlots) A * F A)=
    ∑ B : Finset β, ∑ T : Finset σ,
      ((∏ b∈(Finset.univ:Finset β)\B,
        if j (e <| Sum.inr b)=0 then 1-(Ideal.absNorm <| P.ideal <| e <| Sum.inr b:ℂ)⁻¹ else 0)*
        ∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm <| S.ideal t:ℂ)⁻¹)*F (markedActiveSet e B T) := by
  have h := inactive_weight_three_blocks e (joinedInactiveCoefficient P S j) (by
    intro a
    simp [joinedInactiveCoefficient,he a]) F
  refine Eq.trans ?_ h
  apply Finset.sum_congr <| by simp only [Finset.mem_univ]
  intro A hA
  congr 1
  apply joined_inactive_weight <;> assumption

end

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
local notation "E" => D.primeFiberEquiv R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask

theorem original_fiber_inactive_sum (S : PrimeFamily σ)
    (hS : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    (H : Finset (FreePrimeIndex D.movingIdeal Q₀⊕σ)→ℂ) :
    (∑ A : Finset (FreePrimeIndex D.movingIdeal Q₀⊕σ),
      localInactiveWeight ((freePrimeFamily D.movingIdeal Q₀ D.movingSupported).sum S).generator
        ((freePrimeFamily D.movingIdeal Q₀ D.movingSupported).sum S).generator_ne_zero
        (mixedPrimeFunction ((freePrimeFamily D.movingIdeal Q₀ D.movingSupported).sum S).generator
          ((freePrimeFamily D.movingIdeal Q₀ D.movingSupported).sum S).generator_good
          (Sum.elim ((UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count ·.val.val%6)
            fun _ => 0) markedSumSlots) A * H A)=
    ∑ B : Finset (FreeReflection.pool R (⟮m⟯*F) Q₀), ∑ T : Finset σ,
      ((∏ b∈(Finset.univ:Finset (FreeReflection.pool R (⟮m⟯*F) Q₀))\B,
        if completedLocalExponent R F b.val=0 then 1-(Ideal.absNorm b.val:ℂ)⁻¹ else 0)*
        ∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm <| S.ideal t:ℂ)⁻¹)*H (markedActiveSet E B T) := by
  have hodd : ∀ P : FreePrimeIndex D.movingIdeal Q₀,
      ringChar (Eis⧸(freePrimeFamily D.movingIdeal Q₀ D.movingSupported).ideal P)≠2 := fun P => (supported_factors_good D.movingIdeal D.movingSupported P.val.val
      (Multiset.mem_toFinset.mp P.val.property)).2.2
  have he := joined_inactive_three_blocks (freePrimeFamily D.movingIdeal Q₀ D.movingSupported)
    S hodd hS ((UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count ·.val.val%6)
    (fun _ => Nat.mod_lt _ <| by norm_num) E (by
      intro a
      exact D.primeFiberEquiv_exponent R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask <| Sum.inl a) H
  refine he.trans ?_
  apply Finset.sum_congr <| by simp only [Finset.mem_univ]
  intro B hB
  apply Finset.sum_congr <| by simp only [Finset.mem_univ]
  intro T hT
  congr 2
  apply Finset.prod_congr <| by ext b; simp only [Finset.mem_sdiff,Finset.mem_univ]
  intro b hb
  rw [D.primeFiberEquiv_exponent R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask <| Sum.inr b]
  rfl

end
open scoped Classical
open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve
open CanonicalRowCompletion InverseMoment

def poolPrimeFamily (R Q Q₀ : EisIdeal) : PrimeFamily <| FreeReflection.pool R Q Q₀ where
  ideal P := P.val
  maximal P := FreeReflection.pool_maximal R Q Q₀ P
  good P := FreeReflection.pool_good R Q Q₀ P

variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
local notation "E" => D.primeFiberEquiv R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)
local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad

lemma original_active_family_ideal (S : PrimeFamily σ)
    (B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀) (T : Finset σ)
    (x : B⊕(PrimeIndex K⊕T)) :
    (freePrimeFamily D.movingIdeal Q₀ D.movingSupported |>.sum S |>.restrict
      <| markedActiveSet E B T).ideal (markedActiveEquiv E B T x)=
    (poolPrimeFamily R (⟮m⟯*F) Q₀ |>.restrict B |>.reflected K hK <| S.restrict T).ideal x := by
  cases x with
  | inl b =>
    exact D.primeFiberEquiv_val R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask <| Sum.inr b.val
  | inr x => cases x with
    | inl a =>
      exact D.primeFiberEquiv_val R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask <| Sum.inl a
    | inr t => rfl

lemma original_active_family_generator (S : PrimeFamily σ)
    (B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀) (T : Finset σ)
    (x : B⊕(PrimeIndex K⊕T)) :
    (freePrimeFamily D.movingIdeal Q₀ D.movingSupported |>.sum S |>.restrict
      <| markedActiveSet E B T).generator (markedActiveEquiv E B T x)=
    (poolPrimeFamily R (⟮m⟯*F) Q₀ |>.restrict B |>.reflected K hK <| S.restrict T).generator x :=
  congrArg primaryPrime <| original_active_family_ideal D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S B T x

variable (B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀) (T : Finset σ)

lemma original_active_exponent (x : B⊕(PrimeIndex K⊕T)) :
    Sum.elim ((UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count ·.val.val%6) (fun _ : σ => 0)
      (markedActiveEquiv E B T x).val =
    Sum.elim (completedLocalExponent R F ·.val.val)
      (Sum.elim (fun _ : PrimeIndex K => 1) fun _ : T => 0) x := by
  cases x with
  | inl b => apply D.primeFiberEquiv_exponent
  | inr x => cases x with
    | inl a => apply D.primeFiberEquiv_exponent
    | inr t => rfl

lemma original_active_marks :
    reindexMarks (markedActiveEquiv E B T) (activeMarks (markedActiveSet E B T) markedSumSlots)=
    Finset.univ.filter (fun x : B⊕(PrimeIndex K⊕T) => match x with
      | Sum.inr (Sum.inr _) => True | _ => False) := by
  ext x
  simp only [mem_reindexMarks,mem_activeMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  cases x with
  | inl b => simp [markedActiveEquiv_frozen,markedSumSlots]
  | inr x => cases x with
    | inl a => simp [markedActiveEquiv_residual,markedSumSlots]
    | inr t => simp [markedActiveEquiv_slot,markedSumSlots]

end OAI.SevenEighths.InverseReflectedPhase
