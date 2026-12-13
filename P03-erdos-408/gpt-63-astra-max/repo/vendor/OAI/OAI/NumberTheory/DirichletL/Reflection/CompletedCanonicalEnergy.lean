module

public import OAI.NumberTheory.DirichletL.Reflection.OriginalBranchSum
public import OAI.NumberTheory.DirichletL.Reflection.LowFull
public import OAI.NumberTheory.DirichletL.Reflection.CanonicalParameters
public import OAI.NumberTheory.DirichletL.Reflection.MemberChoiceTransport
public import OAI.NumberTheory.DirichletL.Reflection.DyadCompletionEnergy
public import OAI.NumberTheory.DirichletL.Reflection.DyadBudget
public import OAI.NumberTheory.DirichletL.Reflection.OriginalActiveReflection
public import OAI.NumberTheory.DirichletL.Reflection.PuncturedMarks

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CanonicalQuadraticSieve
variable {σ φ : Type*} [Fintype σ] [DecidableEq σ]

variable (rows : EisIdeals) (L : σ→EisIdeals) (T : Finset σ) (F : φ→EisIdeal)

lemma supported_inactive_sum_eq (K : rows) (w : ∀ i,L i→ℂ)
    (f : supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val→ℂ) :
    (∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val,
      (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i))*f b)=
    ∑ b : ∀ i : {i // i∉T},L i.val,
      (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b i))*
        (if hk:K.val∈inactiveRowSet rows L T F b then f ⟨b,Finset.mem_filter.mp hk |>.2⟩ else 0) := by
  let ok := fun b : ∀ i : {i // i∉T},L i.val =>
    IsCoprime K.val (∏ i : {i // i∉T},(b i).val) ∧ ∀ j i,(b i).val≠F j
  let wt := fun b : ∀ i : {i // i∉T},L i.val =>
    (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b i))
  have he := sum_subtype_dite_decidable ok fun b hb => wt b*f ⟨b,hb⟩
  change (∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val,wt b.val*f b)=_
  exact Eq.trans he (by
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hc : ok b
      · have hk : K.val∈inactiveRowSet rows L T F b := Finset.mem_filter.mpr ⟨K.property,hc⟩
        simp only [dite_eq_left hc,dite_eq_left hk,wt]
      grind)

theorem supported_inactive_source_energy (H : σ→ℝ)
    (hzero : ∀ i,∀ P∈L i,P≠0) (hH : ∀ i,∀ P∈L i,𝒩 P≤H i)
    (w : ∀ i,L i→ℂ) (hw : ∀ i P,‖w i P‖≤1)
    (f : ∀ K : rows,supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val→ℂ)
    (E : ℝ) (hE : 0≤E)
    (hf : ∀ b : ∀ i : {i // i∉T},L i.val,
      (∑ K : inactiveRowSet rows L T F b,
        ‖f ⟨K.val,Finset.mem_filter.mp K.property |>.1⟩ ⟨b,Finset.mem_filter.mp K.property |>.2⟩‖^2)≤E) :
    (∑ K : rows,‖∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val,
      (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i))*f K b‖^2)≤
    (∏ i : {i // i∉T},256*(columnDyadicLength (H i.val)+1:ℝ))^2*E := by
  let g := fun (b : ∀ i : {i // i∉T},L i.val) (K : inactiveRowSet rows L T F b) =>
    f ⟨K.val,Finset.mem_filter.mp K.property |>.1⟩ ⟨b,Finset.mem_filter.mp K.property |>.2⟩
  have he := original_inactive_restricted_energy rows L T F H hzero hH w hw g E hE hf
  have hh : (∑ K : rows,‖∑ b : supportedSlotChoices (fun i : {i // i∉T} => L i.val) F K.val,
      (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i))*f K b‖^2)=
      ∑ K∈rows,‖∑ b : ∀ i : {i // i∉T},L i.val,
        (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b i))*
          (if hk:K∈inactiveRowSet rows L T F b then g b ⟨K,hk⟩ else 0)‖^2 := by
    rw [←Finset.sum_coe_sort rows]
    apply Finset.sum_congr rfl
    intro K hK
    rw [supported_inactive_sum_eq rows L T F K w <| f K]
  exact hh.trans_le he

end

section
open scoped Classical ContDiff
universe v
variable {Nlevel : Eis}

lemma inactiveRows_mem {σ φ : Type*} [Fintype σ] [DecidableEq σ]
    (rows : EisIdeals) (lists : σ→EisIdeals) (T : Finset σ)
    (FF : φ→EisIdeal) (b : ∀ i : {i // i∉T},lists i.val) (K : EisIdeal) :
    K∈inactiveRowSet rows lists T FF b ↔ K∈rows ∧
      IsCoprime K (∏ i : {i // i∉T},(b i).val) ∧ ∀ j i,(b i).val≠FF j := Finset.mem_filter

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {σ φ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
variable {N a c : Eis} {mode : Bool}
variable (G : PrimeFamily τ) (FF : φ→EisIdeal) (rows : EisIdeals) (hrows : ∀ K∈rows,Admissible K)
    (lists : σ→EisIdeals) (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) (T : Finset σ)

abbrev OriginalSplitCompletion :=
    ∀ K : rows,∀ _b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val) FF K.val,
      ∀ p : supportedSlotChoices (fun i : T => lists i.val) FF K.val,
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val K.property)
        <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator N a c mode

def originalInactivePhysical
    (D : OriginalSplitCompletion (N:=N) (a:=a) (c:=c) (mode:=mode) G FF rows hrows lists hmax hgood T)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (jF : τ→ℕ) (W : ℝ→ℂ) (X : ℝ) (w : ∀ i,lists i→ℂ) (K : rows) : ℂ :=
    ∑ b : supportedSlotChoices (fun i : {i // i∉T} => lists i.val) FF K.val,
      (∏ i : {i // i∉T},(Ideal.absNorm (b.val i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b.val i))*
      ∑ p : supportedSlotChoices (fun i : T => lists i.val) FF K.val,
        (∏ i : T,w i.val (p.val i))*mixedReflectedValue (D K b p) s
        (G.reflected K.val (hrows K.val K.property)
          <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_ne_zero hc
        (G.reflected K.val (hrows K.val K.property)
          <| slotChoiceFamily (fun i : T => lists i.val) (fun i => hmax i.val) (fun i => hgood i.val) p.val).generator_good
        (reflectedExponent jF) (slotIndices τ (PrimeIndex K.val) T) W X

end

section
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (parents : EisIdeals) (J F : EisIdeal) (hJ : J≠0) (hF : Squarefree F)
    (m : Eis) (hm : m≠0) (hparents : ∀ I∈parents,I≠0) (v : Eisˣ)
    (hbad : ∀ P∈fixedBadPrimes,P∣⟮m⟯*F)

def residualOriginalData (K : originalResidualRows parents J <| ⟮m⟯*F) :
    GoodMaskRowData m (ConcretePrimeRowBridge.idealGenerator F)
      <| v.val*ConcretePrimeRowBridge.idealGenerator (reconstructFiberRow J (⟮m⟯*F) K.val) :=
  fiberGoodMaskRowData parents J F m hm hF.ne_zero hparents v
    ⟨reconstructFiberRow J (⟮m⟯*F) K.val,
      originalResidualRows_reconstruct parents J (⟮m⟯*F) hparents K.val K.property |>.1⟩

variable (Q : EisIdeal) (hQ : Q≠0) (c : Eis) (hc : c≠0)
    [Fintype <| Eis⧸⟮c⟯]
    (hcQ : ⟮c⟯=⟮(9:Eis)⟯*(Q*⟮(72:Eis)⟯))
    (G : ∀ h : Eis⧸⟮c⟯,FixedFourierGeometry c h)
    (hcop : ∀ K∈originalResidualRows parents J <| ⟮m⟯*F,IsCoprime (Q*⟮(72:Eis)⟯) K)
    (lists : σ→EisIdeals)
    (hmax : ∀ i,∀ P∈lists i,P.IsMaximal)
    (hgood : ∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P)
    (hdis : Pairwise fun i j => Disjoint (lists i) <| lists j)
    (hodd : ∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2)
    (hperiod : ∀ i,∀ P∈lists i,IsCoprime (Q*⟮(72:Eis)⟯) P)

abbrev originalResidualAdmissible : ∀ K∈originalResidualRows parents J <| ⟮m⟯*F,Admissible K := by
  intro K hK
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
  exact rowResidualPart_admissible I _ hbad

variable (D : ∀ h : Eis⧸⟮c⟯,∀ A : Finset <| FreeReflection.pool J (⟮m⟯*F) <| Q*⟮(72:Eis)⟯,
    ∀ T : Finset σ,OriginalSplitCompletion (N:=(9:Eis)*c) (a:=G h |>.a0) (c:=G h |>.c0) (mode:=G h |>.mode)
      (poolPrimeFamily J (⟮m⟯*F) (Q*⟮(72:Eis)⟯) |>.restrict A)
      (poolPrimeFamily J (⟮m⟯*F) <| Q*⟮(72:Eis)⟯).ideal
      (originalResidualRows parents J <| ⟮m⟯*F) (originalResidualAdmissible parents J F m hbad)
      lists hmax hgood T)
include hJ hQ hcQ hcop hdis hodd hperiod

theorem original_completed_residual_source
    (Ψ : Eis→*ℂ) (hΨnorm : ∀ n,‖Ψ n‖≤1) (hΨperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (W : ℝ→ℂ) (hWcompact : HasCompactSupport W) (lo hi : ℝ) (hlo : 0<lo)
    (hsupp : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0<X)
    (w : ∀ i,lists i→ℂ) (K : originalResidualRows parents J <| ⟮m⟯*F) :
    (∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
        <| v.val*ConcretePrimeRowBridge.idealGenerator (reconstructFiberRow J (⟮m⟯*F) K.val)) W X
      (∏ i,if (p i).val∣· then (1:ℂ) else 0))=
    thetaDerivativeScalar⁻¹*∑ h : Eis⧸⟮c⟯,
      fixedThetaRowCoeff c hc (residualOriginalData parents J F hF m hm hparents v K |>.fixedFactor Ψ Q) h*
        ∑ A : Finset (FreeReflection.pool J (⟮m⟯*F) <| Q*⟮(72:Eis)⟯),
          frozenInactiveWeight J F (⟮m⟯*F) (Q*⟮(72:Eis)⟯) A*
          ∑ T : Finset σ,originalInactivePhysical
            (poolPrimeFamily J (⟮m⟯*F) (Q*⟮(72:Eis)⟯) |>.restrict A)
            (poolPrimeFamily J (⟮m⟯*F) <| Q*⟮(72:Eis)⟯).ideal
            (originalResidualRows parents J <| ⟮m⟯*F) (originalResidualAdmissible parents J F m hbad)
            lists hmax hgood T (D h A T) (G h).shape (G h).denominator_ne_zero
            (completedLocalExponent J F ·.val.val) W X w K := by
  rcases K with ⟨K,hK⟩
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
  have hI0 := hparents I (Finset.mem_filter.mp hI).1
  have hrec := reconstructFiberRow_of_original parents J (⟮m⟯*F) I hI hI0
  obtain ⟨hIp,hpow,hmask⟩ := Finset.mem_filter.mp hI
  let K : originalResidualRows parents J <| ⟮m⟯*F :=
    ⟨rowResidualPart I <| ⟮m⟯*F,Finset.mem_image.mpr ⟨I,Finset.mem_filter.mpr ⟨hIp,hpow,hmask⟩,rfl⟩⟩
  let D0 := residualOriginalData parents J F hF m hm hparents v K
  have hz : ⟮v.val*ConcretePrimeRowBridge.idealGenerator (reconstructFiberRow J (⟮m⟯*F) K.val)⟯=I := by
    rw [Ideal.span_singleton_mul_left_unit v.isUnit,ConcretePrimeRowBridge.span_idealGenerator]
    exact hrec
  exact actual_marked_active_reflection D0 J I F Q hJ hI0 hF hm
    (ConcretePrimeRowBridge.span_idealGenerator F) hz hbad
    (hcop K.val K.property) hpow.symm hmask.symm lists hmax hgood (by
      intro p i j hij
      apply Ideal.isCoprime_of_isMaximal
      intro he
      change (p i).val=(p j).val at he
      exact Finset.disjoint_left.mp (hdis hij) (p i).property <| he.symm ▸ (p j).property)
    (fun p i => hodd i _ (p i).property) Ψ hΨnorm hQ hΨperiod hmLam hm2 c hc hcQ.le G ((9:Eis)*c)
    (fun h => mul_dvd_mul_left (9:Eis) (G h).denominator_dvd)
    (fun p => markedRowFamily_period D0 (slotChoiceFamily lists hmax hgood p) Q
      (fun i => hperiod i _ (p i).property) c hcQ)
    (fun h A T b p => D h A T K b p)
    w W hWcompact lo hi hlo hsupp hW X hX

end
open scoped Classical ContDiff
open CompletedGauss
universe v

lemma maximal_prime_level_coprime (P : EisIdeal) (hP : P.IsMaximal)
    (hg : ConcretePrimeRowBridge.goodLambda∉P) (Q₀ : EisIdeal) (c : Eis)
    (hc : ⟮c⟯=⟮(9:Eis)⟯*Q₀) (hQ : IsCoprime Q₀ P) :
    IsCoprime ⟮(9:Eis)*c⟯ P := by
  let S : PrimeFamily Unit := ⟨fun _ => P,fun _ => hP,fun _ => hg⟩
  exact S.level_coprime Q₀ c hc (fun _ => hQ) ()

lemma original_powerful_norm_le (J : EisIdeal) (hJ : J≠0) :
    𝒩 (rowPowerfulPart J)≤𝒩 J := by
  have he := congrArg (fun I => 𝒩 I) <| row_powerful_simple_product J hJ
  simp only [map_mul,Nat.cast_mul] at he
  have hs := QuadraticMainBoundary.norm_one_le <| rowSimplePart_ne_zero J
  nlinarith

end OAI.SevenEighths.InverseReflectedPhase
