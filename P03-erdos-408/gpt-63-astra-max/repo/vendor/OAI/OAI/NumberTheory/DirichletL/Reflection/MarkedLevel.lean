module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical ContDiff
open CanonicalRowCompletion InverseMoment

abbrev markedRowFamily {σ : Type*} {m f z : Eis}
    (D : GoodMaskRowData m f z) (S : PrimeFamily σ) (Q : EisIdeal) :=
  freePrimeFamily D.movingIdeal (Q*⟮(72:Eis)⟯) D.movingSupported |>.sum S

theorem actual_marked_row_overlap_zero {σ : Type*} [Fintype σ]
    {m f z : Eis} (D : GoodMaskRowData m f z) (S : PrimeFamily σ)
    (Ψ : Eis→*ℂ) (Q : EisIdeal) (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m)
    (P : FreePrimeIndex D.movingIdeal <| Q*⟮(72:Eis)⟯) (i : σ)
    (hPi : S.ideal i=P.val.val) (W : ℝ→ℂ) (X : ℝ) :
    markedCompletedT (rowTwist Ψ m f z) W X
      (∏ i, if S.ideal i∣· then (1:ℂ) else 0)=0 := by
  rw [actual_marked_row_fixed_factor D Ψ Q hmLam hm2]
  apply markedCompletedT_free_overlap_zero <;> assumption

end
open scoped Classical
open CanonicalRowCompletion

lemma PrimeFamily.level_coprime {ι : Type*} (P : PrimeFamily ι)
    (Q : EisIdeal) (c : Eis) (hcQ : ⟮c⟯=⟮(9:Eis)⟯*Q)
    (hQ : ∀ i, IsCoprime Q <| P.ideal i) (i : ι) :
    IsCoprime ⟮(9:Eis)*c⟯ <| P.ideal i := by
  have h9 : IsCoprime ⟮(9:Eis)⟯ <| P.ideal i := by
    rw [← P.generator_span i]
    apply Ideal.isCoprime_span_singleton_iff _ _ |>.mpr
    exact ShortDraftCRT.primary_coprime_nine _ (P.generator_primary i) |>.symm
  rw [← Ideal.span_singleton_mul_span_singleton,hcQ]
  exact h9.mul_left <| h9.mul_left <| hQ i

lemma markedRowFamily_period {σ : Type*} {m f z : Eis}
    (D : GoodMaskRowData m f z) (S : PrimeFamily σ) (Q : EisIdeal)
    (hS : ∀ i, IsCoprime (Q*⟮(72:Eis)⟯) <| S.ideal i)
    (c : Eis) (hcQ : ⟮c⟯=⟮(9:Eis)⟯*(Q*⟮(72:Eis)⟯)) :
    ∀ i, IsCoprime ⟮(9:Eis)*c⟯ <| markedRowFamily D S Q |>.ideal i := by
  apply PrimeFamily.level_coprime _ _ _ hcQ
  intro i
  cases i with
  | inl P => exact freePrimeIndex_coprime _ _ P
  | inr i => exact hS i

end OAI.SevenEighths.InverseReflectedPhase
