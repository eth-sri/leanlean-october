module

public import OAI.NumberTheory.DirichletL.Reflection.SectorAggregation
public import OAI.NumberTheory.DirichletL.Reflection.MarkedChosenDual

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein InverseMoment
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι→Eis} {q : κ→Eis}
    {N a c : Eis} {mode : Bool}

section
variable (e : κ≃ι)

section
variable (h : (fun k => p <| e k)=q)
include h

omit [Fintype ι] [Fintype κ] in
lemma pullback_generator_eq :
    (fun i => q <| e.symm i)=p := by
  grind

def pullbackControlled (D : ControlledStratumArithmetic q N a c mode) :
    ControlledStratumArithmetic p N a c mode :=
  castControlled (pullback_generator_eq e h) <| reindexControlled D e.symm

end

lemma reindexMarks_symm (S : Finset ι) :
    reindexMarks e.symm (reindexMarks e S)=S := by
  ext i
  simp only [mem_reindexMarks,Equiv.apply_symm_apply]

end

theorem mixedReflectedValue_pullback
    [MaximalSpans p] [MaximalSpans q]
    (e : κ≃ι) (h : (fun k => p <| e k)=q)
    (D : ControlledStratumArithmetic q N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (hp : ∀ i, p i≠0) (hq : ∀ k, q k≠0) (hc : c≠0)
    (hgp : ∀ i, λ₀∉⟮p i⟯) (hgq : ∀ k, λ₀∉⟮q k⟯)
    (j : ι→ℕ) (S : Finset ι) (W : ℝ→ℂ) (X : ℝ) :
    mixedReflectedValue (pullbackControlled e h D) s hp hc hgp j S W X=
      mixedReflectedValue D s hq hc hgq (fun k => j <| e k) (reindexMarks e S) W X := by
  unfold pullbackControlled
  rw [mixedReflectedValue_cast _ _ s (fun i => hq <| e.symm i) hp hc
    (fun i => hgq <| e.symm i) hgp]
  have hj : (fun i => j <| e <| e.symm i)=j := by funext i; simp only [Equiv.apply_symm_apply]
  have he := mixedReflectedValue_reindex D e.symm s hq hc hgq
    (fun k => j <| e k) (reindexMarks e S) W X
  rw [hj,reindexMarks_symm] at he
  exact he

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (S : PrimeFamily σ) (B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀) (T : Finset σ)
local notation "E" => D.primeFiberEquiv R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)
local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad
local notation "PS" => PrimeFamily.restrict (PrimeFamily.sum (freePrimeFamily D.movingIdeal Q₀ D.movingSupported) S) (markedActiveSet E B T)
local notation "PF" => PrimeFamily.reflected (PrimeFamily.restrict (poolPrimeFamily R (Ideal.span (Set.singleton m)*F) Q₀) B) K hK (S.restrict T)
local notation "EA" => markedActiveEquiv E B T

def originalChosenControlled {N a c : Eis} {mode : Bool}
    (C : ControlledStratumArithmetic (PF).generator N a c mode) :
    ControlledStratumArithmetic (PS).generator N a c mode :=
  pullbackControlled EA
    (funext <| original_active_family_generator D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S B T) C

theorem original_chosen_reflected_source_eq {N a c : Eis} {mode : Bool}
    (C : ControlledStratumArithmetic (PF).generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (W : ℝ→ℂ) (X : ℝ) :
    mixedReflectedValue (originalChosenControlled D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S B T C)
      s (PS).generator_ne_zero hc (PS).generator_good
      (fun i => Sum.elim ((UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count ·.val.val%6)
        (fun _ : σ => 0) i.val) (activeMarks (markedActiveSet E B T) markedSumSlots) W X =
    mixedReflectedValue C s (PF).generator_ne_zero hc (PF).generator_good
      (reflectedExponent fun b : B => completedLocalExponent R F b.val.val) (slotIndices B (PrimeIndex K) T) W X := by
  unfold originalChosenControlled
  rw [mixedReflectedValue_pullback]
  have hj : (fun x => Sum.elim ((UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count ·.val.val%6)
        (fun _ : σ => 0) (EA x).val)=
      reflectedExponent (completedLocalExponent R F ·.val.val) := by
    funext x
    exact original_active_exponent D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask B T x
  rw [hj,original_active_marks_eq_slots D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask B T]

end

section
open scoped Classical
open CanonicalRowCompletion

section
variable {X Y : Type*} {D : Y→Type*} (f : X→Y) (hinj : Function.Injective f) (C : ∀ x, D <| f x)
  (fallback : ∀ y, D y)

def sourceDependentExtension (y : Y) : D y :=
  if h : ∃ x, f x=y then h.choose_spec ▸ C h.choose else fallback y

include hinj in
lemma sourceDependentExtension_at (x : X) :
    sourceDependentExtension f C fallback (f x)=C x := by
  have h : ∃ z, f z=f x := ⟨x,rfl⟩
  unfold sourceDependentExtension
  grind

end
variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype σ]

variable (e : α⊕β≃γ)

lemma markedActiveSet_injective :
    Function.Injective fun q : Finset β×Finset σ => markedActiveSet e q.1 q.2 := by
  intro x y he
  have hh := congrArg (optionalPrimeActive <| joinedFiberEquiv e) he
  dsimp only at hh
  rw [← complete_marked_set,← complete_marked_set,
    optionalPrimeActive_completeActiveSet,optionalPrimeActive_completeActiveSet] at hh
  apply Prod.ext
  · simpa using (congrArg Finset.toLeft hh)
  · simpa using (congrArg Finset.toRight hh)

theorem exists_marked_source_selection
    (D : Finset (γ⊕σ)→Type*) (fallback : ∀ A, D A)
    (C : ∀ B : Finset β, ∀ T : Finset σ, D <| markedActiveSet e B T) :
    ∃ E : ∀ A, D A, ∀ B T, E (markedActiveSet e B T)=C B T := by
  refine ⟨sourceDependentExtension (fun q : Finset β×Finset σ => markedActiveSet e q.1 q.2)
    (fun q => C q.1 q.2) fallback,?_⟩
  intro B T
  exact sourceDependentExtension_at _ (markedActiveSet_injective e) _ _ (B,T)

end

section
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (S : PrimeFamily σ)
local notation "E" => D.primeFiberEquiv R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)
local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad
local notation "Pall" => PrimeFamily.sum (freePrimeFamily D.movingIdeal Q₀ D.movingSupported) S
local notation "Jall" => Sum.elim (fun P : FreePrimeIndex D.movingIdeal Q₀ =>
  Multiset.count (Subtype.val <| Subtype.val P) (UniqueFactorizationMonoid.normalizedFactors D.movingIdeal)%6) (fun _ : σ => 0)
include hR hI hF hm hf hz hbad hcop hpow hmask

private theorem exists_original_controlled_source
    (c : Eis) [Fintype <| Eis⧸⟮c⟯]
    (G : ∀ h : Eis⧸⟮c⟯, FixedFourierGeometry c h)
    (N : Eis) (hN : ∀ h, (9:Eis)*(G h).c0∣N)
    (hNp : ∀ i, IsCoprime ⟮N⟯ <| (Pall).ideal i)
    (hP : Pairwise <| Function.onFun IsCoprime (Pall).ideal)
    (C : ∀ h : Eis⧸⟮c⟯, ∀ B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀,
      ∀ T : Finset σ, ControlledStratumArithmetic
        (poolPrimeFamily R (⟮m⟯*F) Q₀ |>.restrict B |>.reflected K hK <| S.restrict T).generator
        N (G h).a0 (G h).c0 (G h).mode) :
    ∀ h : Eis⧸⟮c⟯, ∃ CC : ∀ A : Finset (FreePrimeIndex D.movingIdeal Q₀⊕σ),
      ControlledStratumArithmetic (fun i : A => (Pall).generator i.val) N (G h).a0 (G h).c0 (G h).mode,
      ∀ B T, CC (markedActiveSet E B T)=
        originalChosenControlled D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S B T (C h B T) := fun h => exists_marked_source_selection E
    (fun A => ControlledStratumArithmetic (fun i : A => (Pall).generator i.val) N (G h).a0 (G h).c0 (G h).mode)
    ((Pall).activeControlled hP c G N hN hNp h)
    fun B T => originalChosenControlled D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S B T <| C h B T

private theorem original_controlled_source_sum
    (hSodd : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    {N a c : Eis} {mode : Bool}
    (C : ∀ B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀,
      ∀ T : Finset σ, ControlledStratumArithmetic
        (((poolPrimeFamily R (⟮m⟯*F) Q₀).restrict B).reflected K hK <| S.restrict T).generator
        N a c mode)
    (CC : ∀ A : Finset (FreePrimeIndex D.movingIdeal Q₀⊕σ),
      ControlledStratumArithmetic (fun i : A => (Pall).generator i.val) N a c mode)
    (hCC : ∀ B T, CC (markedActiveSet E B T)=
      originalChosenControlled D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S B T (C B T))
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (W : ℝ→ℂ) (X : ℝ) :
    (∑ A : Finset (FreePrimeIndex D.movingIdeal Q₀⊕σ),
      localInactiveWeight (Pall).generator (Pall).generator_ne_zero
        (mixedPrimeFunction (Pall).generator (Pall).generator_good Jall markedSumSlots) A *
        mixedReflectedValue (CC A) s ((Pall).restrict A).generator_ne_zero hc
          ((Pall).restrict A).generator_good (fun i => Jall i.val)
          (activeMarks A markedSumSlots) W X) =
    ∑ B : Finset (FreeReflection.pool R (⟮m⟯*F) Q₀), ∑ T : Finset σ,
      ((∏ b∈(Finset.univ:Finset (FreeReflection.pool R (⟮m⟯*F) Q₀))\B,
        if completedLocalExponent R F b.val=0 then 1-(Ideal.absNorm b.val:ℂ)⁻¹ else 0)*
        ∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm <| S.ideal t:ℂ)⁻¹)*
      mixedReflectedValue (C B T) s
        (((poolPrimeFamily R (⟮m⟯*F) Q₀).restrict B).reflected K hK <| S.restrict T).generator_ne_zero hc
        (((poolPrimeFamily R (⟮m⟯*F) Q₀).restrict B).reflected K hK <| S.restrict T).generator_good
        (reflectedExponent (completedLocalExponent R F ·.val.val))
        (slotIndices B (PrimeIndex K) T) W X := by
  rw [original_fiber_inactive_sum D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S hSodd]
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro T hT
  congr 1
  rw [hCC B T]
  exact original_chosen_reflected_source_eq D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask S B T
    (C B T) s hc W X

theorem original_selected_reflected_expansion
    (hS : Pairwise <| Function.onFun IsCoprime S.ideal)
    (hSodd : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    (hdis : ∀ P : FreePrimeIndex D.movingIdeal Q₀, ∀ i, S.ideal i≠P.val.val)
    (φ : Eis→*ℂ) (hφnorm : ∀ n, ‖φ n‖≤1) (hQ₀ : Q₀≠0)
    (hφperiod : CanonicalCoefficientClass.FactorsModulo Q₀ φ)
    (c : Eis) (hc : c≠0) [Fintype <| Eis⧸⟮c⟯]
    (hcQ : ⟮c⟯≤⟮(9:Eis)⟯*Q₀)
    (G : ∀ h : Eis⧸⟮c⟯, FixedFourierGeometry c h)
    (N : Eis) (hN : ∀ h, (9:Eis)*(G h).c0∣N)
    (hNp : ∀ i, IsCoprime ⟮N⟯ <| (Pall).ideal i)
    (C : ∀ h : Eis⧸⟮c⟯, ∀ B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀,
      ∀ T : Finset σ, ControlledStratumArithmetic
        (((poolPrimeFamily R (⟮m⟯*F) Q₀).restrict B).reflected K hK <| S.restrict T).generator
        N (G h).a0 (G h).c0 (G h).mode)
    (W : ℝ→ℂ) (hWcompact : HasCompactSupport W)
    (lo hi : ℝ) (hlo : 0<lo) (hsupp : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X) :
    markedCompletedT (φ*unmarkedSexticTwist (Pall).generator (Pall).generator_good Jall markedSumSlots) W X
      (∏ i∈markedSumSlots, if ⟮(Pall).generator i⟯∣· then 1 else 0)=
    thetaDerivativeScalar⁻¹*∑ h : Eis⧸⟮c⟯, fixedThetaRowCoeff c hc φ h *
      ∑ B : Finset (FreeReflection.pool R (⟮m⟯*F) Q₀), ∑ T : Finset σ,
        ((∏ b∈(Finset.univ:Finset (FreeReflection.pool R (⟮m⟯*F) Q₀))\B,
          if completedLocalExponent R F b.val=0 then 1-(Ideal.absNorm b.val:ℂ)⁻¹ else 0)*
          ∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm <| S.ideal t:ℂ)⁻¹)*
        mixedReflectedValue (C h B T) (G h).shape
          (((poolPrimeFamily R (⟮m⟯*F) Q₀).restrict B).reflected K hK <| S.restrict T).generator_ne_zero
          (G h).denominator_ne_zero
          (((poolPrimeFamily R (⟮m⟯*F) Q₀).restrict B).reflected K hK <| S.restrict T).generator_good
          (reflectedExponent (completedLocalExponent R F ·.val.val))
          (slotIndices B (PrimeIndex K) T) W X := by
  have hP :=
    joined_free_pairwise D.movingIdeal Q₀ D.movingSupported S hS hdis
  have hodd : ∀ i, ringChar (Eis⧸(Pall).ideal i)≠2 := by
    intro i
    cases i with
    | inl P => exact (supported_factors_good D.movingIdeal D.movingSupported P.val.val
        (Multiset.mem_toFinset.mp P.val.property)).2.2
    | inr t => exact hSodd t
  have hj : ∀ i, Jall i<6 := by
    intro i
    cases i with
    | inl P => exact Nat.mod_lt _ <| by norm_num
    | inr t => norm_num
  choose CC hCC using (exists_original_controlled_source D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
    S c G N hN hNp hP C)
  rw [(Pall).marked_reflected_source_of_controlled hP hodd Jall hj markedSumSlots φ hφnorm Q₀ hQ₀ hφperiod
    c hc hcQ G N hN CC W hWcompact lo hi hlo hsupp hW X hX]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  congr 1
  exact original_controlled_source_sum D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
    S hSodd (C h) (CC h) (hCC h) (G h).shape (G h).denominator_ne_zero W X

end
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime (Q*⟮(72:Eis)⟯) <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (S : PrimeFamily σ)
local notation "E" => D.primeFiberEquiv R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask
local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)
local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad
local notation "Pall" => PrimeFamily.sum (freePrimeFamily D.movingIdeal (Q*⟮(72:Eis)⟯) D.movingSupported) S
local notation "Jall" => Sum.elim (fun P : FreePrimeIndex D.movingIdeal <| Q*⟮(72:Eis)⟯ =>
  Multiset.count (Subtype.val <| Subtype.val P) (UniqueFactorizationMonoid.normalizedFactors D.movingIdeal)%6) (fun _ : σ => 0)
include hR hI hF hm hf hz hbad hcop hpow hmask

theorem actual_marked_selected_reflection
    (hS : Pairwise <| Function.onFun IsCoprime S.ideal)
    (hSodd : ∀ i, ringChar (Eis⧸S.ideal i)≠2)
    (hdis : ∀ P : FreePrimeIndex D.movingIdeal <| Q*⟮(72:Eis)⟯, ∀ i, S.ideal i≠P.val.val)
    (Ψ : Eis→*ℂ) (hΨnorm : ∀ n, ‖Ψ n‖≤1) (hQ : Q≠0)
    (hΨperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (c : Eis) (hc : c≠0) [Fintype <| Eis⧸⟮c⟯]
    (hcQ : ⟮c⟯≤⟮(9:Eis)⟯*(Q*⟮(72:Eis)⟯))
    (G : ∀ h : Eis⧸⟮c⟯, FixedFourierGeometry c h)
    (N : Eis) (hN : ∀ h, (9:Eis)*(G h).c0∣N)
    (hNp : ∀ i, IsCoprime ⟮N⟯ <| (Pall).ideal i)
    (C : ∀ h : Eis⧸⟮c⟯, ∀ B : Finset <| FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯,
      ∀ T : Finset σ, ControlledStratumArithmetic
        (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict B).reflected K hK <| S.restrict T).generator
        N (G h).a0 (G h).c0 (G h).mode)
    (W : ℝ→ℂ) (hWcompact : HasCompactSupport W)
    (lo hi : ℝ) (hlo : 0<lo) (hsupp : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X) :
    markedCompletedT (rowTwist Ψ m f z) W X
      (∏ i, if S.ideal i∣· then (1:ℂ) else 0)=
    thetaDerivativeScalar⁻¹*∑ h : Eis⧸⟮c⟯, fixedThetaRowCoeff c hc (D.fixedFactor Ψ Q) h *
      ∑ B : Finset (FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯), ∑ T : Finset σ,
        ((∏ b∈(Finset.univ:Finset (FreeReflection.pool R (⟮m⟯*F) <| Q*⟮(72:Eis)⟯))\B,
          if completedLocalExponent R F b.val=0 then 1-(Ideal.absNorm b.val:ℂ)⁻¹ else 0)*
          ∏ t∈(Finset.univ:Finset σ)\T,(Ideal.absNorm <| S.ideal t:ℂ)⁻¹)*
        mixedReflectedValue (C h B T) (G h).shape
          (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict B).reflected K hK <| S.restrict T).generator_ne_zero
          (G h).denominator_ne_zero
          (((poolPrimeFamily R (⟮m⟯*F) (Q*⟮(72:Eis)⟯)).restrict B).reflected K hK <| S.restrict T).generator_good
          (reflectedExponent (completedLocalExponent R F ·.val.val))
          (slotIndices B (PrimeIndex K) T) W X := by
  exact (actual_marked_row_eq_joined D S Ψ Q hmLam hm2 W X).trans
    <| original_selected_reflected_expansion D R I F (Q*⟮(72:Eis)⟯) hR hI hF hm hf hz hbad hcop hpow hmask S
      hS hSodd hdis (D.fixedFactor Ψ Q) (D.fixedFactor_norm Ψ Q hΨnorm) (by
        apply mul_ne_zero hQ
        simp only [ne_eq,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
        norm_num)
      (D.fixedFactor_periodic Ψ Q hΨperiod) c hc hcQ G N hN hNp C W hWcompact lo hi hlo hsupp hW X hX

end OAI.SevenEighths.InverseReflectedPhase
