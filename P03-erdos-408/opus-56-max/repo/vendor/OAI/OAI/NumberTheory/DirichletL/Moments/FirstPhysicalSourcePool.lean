module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSource

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentFirstPhysicalSource

open CenteredMomentSourceRow CenteredMomentFirstSectors

local notation "O"=>ActualEisensteinCubic.O

theorem original_pool_restriction (C D)(hC:C≠0)(hD:D≠0)
    (S)(f:Ideal O→Ideal O→ℂ):
    (∑a∈residualPool C hC (supportedColumns S),∑b∈residualPool D hD (supportedColumns S),
      if IsCoprime C a ∧ IsCoprime C b ∧ IsCoprime a b then f a b else 0)=
    ∑a:columns C C hC S,∑b:columns C D hD S,
      if IsCoprime (a:Ideal O) (b:Ideal O) then f a b else 0 :=by
  rw [Finset.sum_coe_sort (columns C C hC S)
    (fun a=>∑b:columns C D hD S,if IsCoprime a b then f a b else 0)]
  unfold columns
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hca:IsCoprime C a
  · rw [Finset.sum_coe_sort _ (fun b=>if IsCoprime a b then f a b else 0),Finset.sum_filter]
    grind
  · simp [hca]
