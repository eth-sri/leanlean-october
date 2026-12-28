module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedOverlap

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalRowCompletion InverseMoment

open scoped Classical

noncomputable section

theorem actual_marked_row_eq_joined {σ } [Fintype σ]
    {m f z } (D : GoodMaskRowData m f z) (S : PrimeFamily σ)
    (Ψ) (Q) (hmLam : λ₀∣m) (hm2 : 2 ∣m)
    (W) (X) :
    let Q₀ := Q*Ideal.span {(72:Eis)}
    let G := (freePrimeFamily D.movingIdeal Q₀ D.movingSupported).sum S
    let j := Sum.elim
      (fun P : FreePrimeIndex D.movingIdeal Q₀ =>
        (UniqueFactorizationMonoid.normalizedFactors D.movingIdeal).count P.val.val%6) (fun _ => 0)
    markedCompletedT (rowTwist Ψ m f z) W X (fun A => ∏ i, if S.ideal i∣A then (1:ℂ) else 0)=
      markedCompletedT (D.fixedFactor Ψ Q*unmarkedSexticTwist G.generator G.generator_good j markedSumSlots)
        W X (fun A => ∏ i∈markedSumSlots, if Ideal.span {G.generator i}∣A then (1:ℂ) else 0) := by
  dsimp only
  rw [actual_marked_row_fixed_factor D Ψ Q hmLam hm2,
    free_row_eq_joined_unmarked D.movingIdeal (Q*Ideal.span {72}) D.movingSupported S]
  congr 1
  funext A
  exact (show (∏ i∈(markedSumSlots : Finset (OAI.CanonicalRowCompletion.FreePrimeIndex D.movingIdeal (Q * Ideal.span {72}) ⊕σ)), if Ideal.span {((OAI.SevenEighths.InverseReflectedPhase.freePrimeFamily D.movingIdeal (Q * Ideal.span {72}) ⋯).sum S).generator i}∣A then (1:ℂ) else 0)= ∏ i, if S.ideal i∣A then (1:ℂ) else 0 by
      unfold markedSumSlots
      rw [Finset.prod_filter,Fintype.prod_sum_type]
      simp only [Sum.isRight_inl,Sum.isRight_inr,Bool.false_eq_true,ite_false,ite_true,
        Finset.prod_const_one,one_mul]
      apply Finset.prod_congr rfl
      intro i hi
      rw [((OAI.SevenEighths.InverseReflectedPhase.freePrimeFamily D.movingIdeal (Q * Ideal.span {72}) ⋯).sum S).generator_span]
      rfl).symm
