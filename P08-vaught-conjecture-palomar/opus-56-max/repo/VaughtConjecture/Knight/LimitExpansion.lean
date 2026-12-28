/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CofinalEnumeration
public import VaughtConjecture.Knight.LimitOfChain
public import VaughtConjecture.Knight.PartialExpansion

/-! # Countable-limit expansion existence

A model that expands, on its own carrier, to every block below a countable limit `l` expands
to block `l` (`exists_model_at_limit_of_forall_lt`): choose a cofinal `ℕ`-sequence of blocks
(countability of `l` supplies the enumeration; the carrier need not be countable), take the
unique partial expansions at those blocks — coherent by expansion uniqueness — and apply the
constructed model-limit theorem.  This is the limit branch of the canonical-stop argument with
the stop rank replaced by an arbitrary countable limit and the lower witnesses supplied as a
hypothesis; `CanonicalStop` and the expansion-domain continuity theorem are its clients.
No stopping rank, termination, or terminal classification is used. -/

@[expose] public section

namespace VaughtConjecture.Knight.KnightRealization

open TypeTower Cardinal

universe w

variable {M : Type w}

/-- **Expansion to a countable limit block** from expansions to every lower block. -/
theorem exists_model_at_limit_of_forall_lt {l} (hlim : Order.IsSuccLimit l)
    (hl : l < (aleph 1).ord) {R : KnightRealization _ M}
    (h : ∀ ξ, ξ < l → ∃ W : KnightRealization _ M,
      W.IsModel ∧ W.reduct (blockStage_zero_le ξ) = R) :
    ∃ W : KnightRealization _ M,
      W.IsModel ∧ W.reduct (blockStage_zero_le l) = R := by
  obtain ⟨g, hg1, hg2⟩ := exists_nat_enum_lt hl hlim.pos
  have hcs_lt := cofSeq_lt hlim.pos hg1
  have hmono := cofSeq_monotone 0 g
  let bases (n ) : PartialExpansion.Domain
      zero_le M :=
    ⟨R, h _ (hcs_lt n)⟩
  let W (n ) := PartialExpansion.value _ (bases n)
  have hWm (n ) := PartialExpansion.isModel _ (bases n)
  have hWr (n ) : (W n).reduct (by grind) = R :=
    by aesop
  have hc : Monotone fun n => blockStage _ := fun i j h =>
    blockStage_mono (hmono h)
  have hchain : IsReductChain hc W := fun i j h => PartialExpansion.coherent zero_le (hmono h) _ _ rfl
  have hδ i : blockStage (cofSeq 0 g i) ≤ blockStage l := blockStage_mono (by grind)
  have hcof γ : γ < (blockStage l).1 →
      ∃ i, γ < (blockStage (cofSeq 0 g i)).1 := exists_lt_blockStage_of_cofinal hlim fun ξ hξ => lt_cofSeq hlim hg2 hξ
  refine ⟨limitOfChain hc W hchain _ hδ,
    by grind [IsModel.limitOfChain], ?_⟩
  calc (limitOfChain hc W hchain _ hδ).reduct _
      = ((limitOfChain hc W hchain _ hδ).reduct
          (hδ 0)).reduct (blockStage_zero_le _) := by
        rw [Realization.reduct_reduct]
    _ = (W 0).reduct _ := by
        rw [reduct_limitOfChain]
    _ = R := hWr 0

end VaughtConjecture.Knight.KnightRealization
