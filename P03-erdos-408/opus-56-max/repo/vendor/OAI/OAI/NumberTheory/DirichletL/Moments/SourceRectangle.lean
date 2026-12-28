module

public import OAI.NumberTheory.DirichletL.Moments.SourceProfileMass
public import OAI.NumberTheory.DirichletL.Moments.SourceRow
public import OAI.NumberTheory.DirichletL.Moments.DivisorRowEnergy
public import OAI.NumberTheory.DirichletL.Moments.SourceLiveColumn

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceRectangle

open HeckeFamily CenteredMomentHeckeExpansion CenteredMomentRectangle CenteredMomentSourceMass CenteredMomentAddedZeroUniform CenteredMomentFirstSectors CenteredMomentSourceLiveColumn CenteredMomentCommonProfile

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

section
variable (slots : ι→Finset (Ideal O)) (S₁ S₂ : Finset (Ideal O))

def tuplePools :
    ι⊕Fin 2 →Finset (Ideal O) := Sum.elim slots (fun j=>if j=0 then S₁ else S₂)

def tuplePool : Finset (Tuple ι) :=
  Fintype.piFinset (tuplePools slots S₁ S₂)

end

section
variable (v : ι→Ideal O) (I J : Ideal O)

def pack : Tuple ι :=
  Sum.elim v (fun j=>if j=0 then I else J)

omit [Fintype ι] in
@[simp] theorem pack_slot (i : ι) :
    pack v I J (Sum.inl i)=v i := rfl

omit [Fintype ι] in
@[simp] theorem pack_left :
    pack v I J (Sum.inr 0)=I := by simp [pack]

omit [Fintype ι] in
@[simp] theorem pack_right :
    pack v I J (Sum.inr 1)=J := by simp [pack]

theorem pack_product :
    finiteTupleProduct (pack v I J)=(∏ i,v i)*I*J := by
  simp only [finiteTupleProduct,Fintype.prod_sum_type,pack_slot,Fin.prod_univ_two,
    pack_left,pack_right,mul_assoc]

end

section
variable (slots : ι→Finset (Ideal O)) (S₁ S₂ : Finset (Ideal O))

def tuplePoolEquiv :
    tuplePool slots S₁ S₂ ≃ ((∀ i,slots i)×S₁×S₂) where
  toFun v := ((fun i=>⟨v.val (Sum.inl i),Fintype.mem_piFinset.mp v.property (Sum.inl i)⟩),
    ⟨v.val (Sum.inr 0),by simpa [tuplePools] using Fintype.mem_piFinset.mp v.property (Sum.inr 0)⟩,
    ⟨v.val (Sum.inr 1),by simpa [tuplePools] using Fintype.mem_piFinset.mp v.property (Sum.inr 1)⟩)
  invFun v := ⟨pack (fun i=>v.1 i) v.2.1 v.2.2,by
    apply Fintype.mem_piFinset.mpr
    intro i
    cases i with
    | inl i => exact (v.1 i).property
    | inr j => fin_cases j <;> simp [pack,tuplePools]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr j => fin_cases j <;> rfl
  right_inv v := rfl

theorem sum_tuplePool
    (f : Tuple ι→ℂ) :
    ∑ v∈tuplePool slots S₁ S₂,f v =
      ∑ v : ∀ i,slots i,∑ I : S₁,∑ J : S₂,f (pack (fun i=>v i) I J) := by
  rw [← Finset.sum_coe_sort (tuplePool slots S₁ S₂) f]
  have he := (tuplePoolEquiv slots S₁ S₂).symm.sum_comp (fun v : tuplePool slots S₁ S₂=>f v)
  change ∑ x : (∀ i,slots i)×S₁×S₂,f (pack (fun i=>x.1 i) x.2.1 x.2.2) =
    ∑ v : tuplePool slots S₁ S₂,f v at he
  simpa only [Fintype.sum_prod_type] using he.symm

end

theorem finite_column_regroup (S : Finset (Tuple ι)) (β) (w : Ideal O→ℂ) :
    ∑ I∈finiteColumns S,finiteColumnCoefficient S β I*w I =
      ∑ v∈S,β v*w (finiteTupleProduct v) := by
  simp only [finiteColumnCoefficient,Finset.sum_mul]
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      grind
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun v hv=>Finset.mem_image.mpr ⟨v,hv,rfl⟩) _

def PlainCoverage (S : Finset (Ideal O)) (W : ℝ→ℂ) (B) (X Y)  :=
  ∀ I, W (Ideal.absNorm (B*I) /X)≠0 ∨ W (Ideal.absNorm (B*I) /Y)≠0 → I∈S

theorem rectangle_zero_left (S₁) (W₁ W₂)
    (B₁ B₂) (X₁ X₂ Y₁ Y₂)
    (h : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (I J) (hI : I∉S₁) :
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)=0 := by
  simp only [idealRectangle,show W₁ _=0 by
      by_contra hn
      exact hI (h I (Or.inl hn)),show W₁ _=0 by
      by_contra hn
      exact hI (h I (Or.inr hn)),zero_mul,sub_self]

theorem rectangle_zero_right (S₂) (W₁ W₂)
    (B₁ B₂) (X₁ X₂ Y₁ Y₂)
    (h : PlainCoverage S₂ W₂ B₂ X₂ Y₂) (I J) (hJ : J∉S₂) :
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)=0 := by
  simp only [idealRectangle,show W₂ _=0 by
      by_contra hn
      exact hJ (h J (Or.inl hn)),show W₂ _=0 by
      by_contra hn
      exact hJ (h J (Or.inr hn)),mul_zero,sub_self]

theorem finite_plain_rectangle (S₁ S₂) (W₁ W₂)
    (B₁ B₂) (X₁ X₂ Y₁ Y₂)
    (h₁ : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (h₂ : PlainCoverage S₂ W₂ B₂ X₂ Y₂)
    (f : Ideal O→Ideal O→ℂ) :
    ∑ I : S₁,∑ J : S₂,f I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J) =
      ∑' I : Ideal O,∑' J : Ideal O,f I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J) := by
  symm
  rw [tsum_eq_sum (s := S₁)]
  · rw [← Finset.sum_coe_sort S₁ (fun I=>∑' J : Ideal O,
      f I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J))]
    apply Finset.sum_congr rfl
    intro I hI
    rw [tsum_eq_sum (s := S₂)]
    · exact (Finset.sum_coe_sort S₂ _).symm
    grind [rectangle_zero_right]
  · intro I hI
    simp only [rectangle_zero_left S₁ W₁ W₂ B₁ B₂ X₁ X₂ Y₁ Y₂ h₁ I _ hI,mul_zero,tsum_zero]

def fullMaskedRectangle (η) (m A z) (t)
    (slots : ι→Finset (Ideal O)) (ν Wslot : ι→Ideal O→ℂ)
    (R L) (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂)  :=
  ∑ v : ∀ i,slots i,(∏ i,ν i (v i)*Wslot i (v i))*
    ∑' I : Ideal O,∑' J : Ideal O,
      (if IsCoprime ((∏ i, v i)*I*J) R then 1 else 0)*
      (if L∣(∏ i, v i)*I*J then 1 else 0)*
      rowWeight η m A z t ((∏ i, v i)*I*J)*
      idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)

theorem plainCoverage_residualPool (S) (W)
    (B C) (hC : C≠0) (X Y) (h : PlainCoverage S W B X Y) :
    PlainCoverage (residualPool C hC S) W (B*C) X Y := by
  intro I hi
  apply (mem_residualPool C hC S I).mpr
  apply h (C*I)
  simpa only [mul_assoc] using hi

def plainSupportPool (b X Y)  := idealBall (b*X)∪idealBall (b*Y)

theorem plainSupportPool_coverage (W) (b X Y)
    (hW₀ : W 0=0) (hs : Function.support W⊆Set.Iic b) (hX : 0<X) (hY : 0<Y) :
    PlainCoverage (plainSupportPool b X Y) W 1 X Y := by
  intro I hi
  simp only [one_mul] at hi
  have cover (Q : ℝ) (hQ : 0<Q) (hne : W ((Ideal.absNorm I:ℝ)/Q)≠0) :
      I∈idealBall (b*Q) := by
    apply (mem_idealBall _ _).mpr
    constructor
    · intro hI
      subst I
      apply hne
      simp only [map_zero,Nat.cast_zero,zero_div,hW₀]
    · exact (div_le_iff₀ hQ).mp (hs hne)
  obtain hi|hi := hi
  · exact Finset.mem_union_left _ (cover X hX hi)
  · exact Finset.mem_union_right _ (cover Y hY hi)

theorem liveBox_eq_tuplePool (S) (B : Tuple ι)
    (hB : ∀ i,B i≠0) :
    liveBox S B hB = tuplePool
      (fun i : liveIndices B=>residualPool (B (Sum.inl i.val)) (hB _) (S (Sum.inl i.val)))
      (residualPool (B (Sum.inr 0)) (hB _) (S (Sum.inr 0)))
      (residualPool (B (Sum.inr 1)) (hB _) (S (Sum.inr 1))) := by
  ext v
  simp only [liveBox,tuplePool,Fintype.mem_piFinset]
  constructor <;> intro h i
  all_goals
    cases i with
    | inl i => exact h _
    | inr j =>
      fin_cases j
      · exact h _
      · exact h _
