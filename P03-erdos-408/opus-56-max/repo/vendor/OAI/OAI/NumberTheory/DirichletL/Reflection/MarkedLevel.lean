module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedActualSource

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalRowCompletion

noncomputable section

lemma PrimeFamily.level_coprime {ι } (P : PrimeFamily ι)
    (Q) (c) (hcQ : Ideal.span {c}=Ideal.span { 9 }*Q)
    (hQ : ∀ i, IsCoprime Q (P.ideal i)) (i) :
    IsCoprime (Ideal.span {(9:Eis)*c}) (P.ideal i) := by
  have h9 : IsCoprime (Ideal.span {9}) (P.ideal i) := by
    rw [← P.generator_span i]
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (ShortDraftCRT.primary_coprime_nine _ (P.generator_primary i)).symm
  rw [← Ideal.span_singleton_mul_span_singleton,hcQ]
  exact h9.mul_left (h9.mul_left (hQ i))

lemma markedRowFamily_period {σ : Type*} {m f z : Eis}
    (D : GoodMaskRowData m f z) (S : PrimeFamily σ) (Q : Ideal Eis)
    (hS : ∀ i, IsCoprime (Q*Ideal.span {(72:Eis)}) (S.ideal i))
    (c : Eis) (hcQ : Ideal.span {c}=Ideal.span { 9 }*(Q*Ideal.span { 72 })) :
    ∀ i, IsCoprime (Ideal.span {(9:Eis)*c}) ((markedRowFamily D S Q).ideal i) := by
  apply PrimeFamily.level_coprime _ _ _ hcQ
  intro i
  cases i with
  | inl P => apply Ideal.isCoprime_iff_sup_eq.mpr
             by_contra ht
             exact P.property (le_sup_left.trans ((show P.val.val.IsMaximal from inferInstance).eq_of_le ht le_sup_right).symm.le)
  | inr i => exact hS i
