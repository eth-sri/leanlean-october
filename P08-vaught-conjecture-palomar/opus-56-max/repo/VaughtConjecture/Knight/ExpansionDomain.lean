/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.CountableLoss
public import VaughtConjecture.Knight.LimitExpansion
public import VaughtConjecture.Knight.ProlongationNormalization
public import VaughtConjecture.Knight.CountableTerminalFibres
public import VaughtConjecture.Knight.ClassTruth
public import VaughtConjecture.Knight.BlockStages
public import VaughtConjecture.Knight.Model
public import VaughtConjecture.Knight.ModelEmpty
public import VaughtConjecture.Knight.ReductModel
public import VaughtConjecture.Knight.Sentence
public import VaughtConjecture.AmalgamationPlan.Plan
public import InfinitaryLogic.Lomega1omega.Semantics
public import InfinitaryLogic.Util
public import PalomarProof.Infinitary.Semantics
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.SetTheory.Ordinal.Family
public import Mathlib.SetTheory.Cardinal.Regular
public import InfinitaryLogic.Karp.PotentialIso
public import InfinitaryLogic.Scott.AtomicDiagram
public import InfinitaryLogic.Scott.BackAndForth

/-! # Expansion domains: countable fixed-stage exceptions without stopping ranks

`domain ξ` is the set of counted isomorphism classes admitting a model expansion to block
`ξ`.  It is defined by expansion **existence**, not by the stopping rank, and the three facts
below use no stopping rank, no termination theorem, and no canonical stopping expansion:

* **Successor losses are countable** (`loss_countable`): any expansion witnessing membership
  in `domain ξ` of a class outside `domain (ξ + 1)` is terminal, so the loss lies in the image
  of the terminal classes at block `ξ` (`loss_subset_range`), countable by the supplied
  terminal-fibre countability.  No canonical or unique expansion is chosen.
* **No loss at a countable limit** (`iInter_subset_domain`): the countable-limit expansion
  theorem `exists_model_at_limit_of_forall_lt`.
* **Fixed-stage complements are countable** (`compl_countable`): the generic
  `CountableLoss.compl_countable_of_loss`.

With the one-block readback hypothesis, classes in `domain (ω · η)` agree on every sentence of
quantifier rank at most `η` (`realizes_iff_of_mem_domain`), so every sentence has a countable
truth side (`sentence_split_countable`).  Terminal countability and receiving are explicit
hypotheses here; `ExpansionDomainThinness` discharges them.  The existing rank filtration is
untouched: under termination, `domain ξ = {q | ξ ≤ knightNatStopRank q}`, but that
identification is not used. -/

@[expose] public section

namespace VaughtConjecture.Knight.ExpansionDomain

open TypeTower FirstOrder Language KnightRealization Cardinal StoppingRankFiltration

/-- **The expansion domain at block `ξ`**: the counted classes admitting a model expansion
to `blockStage ξ` (up to isomorphism; on the counted carrier by normalization). -/
def domain (ξ : Ordinal.{0}) : Set Classes :=
  {q | Quotient.lift
    (fun R : KnightNatModel => R.atBlockZero.ProlongsToIn IsModelClass (blockStage_zero_le ξ))
    (fun _ _ h => propext (Realization.prolongsToIn_iff_of_iso
      (KnightNatModel.iso_atBlockZero (knightModelSetoid_r_iff.mp h)) _)) q}

/-- Membership normalizes to an actual model on the counted carrier. -/
theorem exists_model_of_mem_domain {ξ R}
    (h : Quotient.mk knightModelSetoid R ∈ domain ξ) :
    ∃ W : KnightRealization _ ℕ,
      W.IsModel ∧ W.reduct (blockStage_zero_le ξ) = R.atBlockZero :=
  (prolongsToIn_isModelClass_iff_on ..).mp h

theorem mem_domain_of_model {ξ R}
    {W : KnightRealization _ ℕ} (hW : W.IsModel)
    (hWr : W.reduct (blockStage_zero_le ξ) = R.atBlockZero) :
    Quotient.mk knightModelSetoid R ∈ domain ξ :=
  Realization.ProlongsToOnIn.prolongsToIn ⟨W, hW, hWr⟩

/-- Every class expands to block `0`. -/
theorem domain_zero : domain 0 = Set.univ := by
  ext q
  refine ⟨by simp, fun _ => ?_⟩
  induction q using Quotient.inductionOn with
  | h R =>
    exact mem_domain_of_model (R.2.reduct blockStage_zero_le_omegaStage)
      (Realization.reduct_refl _)

/-- **Expansion domains decrease**: an expansion to a higher block reduces to a lower one. -/
theorem domain_antitone : Antitone domain := by
  intro ξ η hξη q hq
  induction q using Quotient.inductionOn with
  | h =>
    exact Realization.ProlongsToIn.mono isModelClass_reduct (blockStage_mono hξη) hq

/-! ## Successor losses -/

/-- A class lost at the next block is the class of a terminal model at this block. -/
theorem loss_subset_range (ξ) :
    domain ξ \ domain (ξ + 1) ⊆ Set.range (terminalToClass ξ) := by
  rintro q ⟨hq, hq'⟩
  induction q using Quotient.inductionOn with
  | h R =>
    obtain ⟨W, hWm, hWr⟩ := exists_model_of_mem_domain hq
    refine ⟨Quotient.mk _ ⟨W, hWm, by
      intro hprol
      obtain ⟨V, hVm, hVr⟩ :=
        (W.prolongsToIn_isModelClass_iff_on _).mp hprol
      grind [mem_domain_of_model, Realization.reduct_reduct]⟩, ?_⟩
    change Quotient.mk knightModelSetoid _ =
      Quotient.mk knightModelSetoid R
    congr
    apply Subtype.ext
    change liftBlockZero _ = R.1
    rw [hWr]
    exact liftBlockZero_reduct R.1

/-- **Successor losses are countable**, given countable terminal fibres. -/
theorem loss_countable (hct : CountableTerminalFibres) {ξ}
    (hξ : ξ < (aleph 1).ord) : (domain ξ \ domain (ξ + 1)).Countable :=
  have : Countable (TerminalClass ξ) := Cardinal.mk_le_aleph0_iff.mp (by aesop)
  (Set.countable_range _).mono (loss_subset_range ξ)

/-! ## Limits -/

/-- **No loss at a countable limit**: the countable-limit expansion theorem. -/
theorem iInter_subset_domain {l} (hl : Order.IsSuccLimit l)
    (hlω : l < (aleph 1).ord) : ⋂ ξ < l, domain ξ ⊆ domain l := by
  intro q hq
  induction q using Quotient.inductionOn with
  | h R =>
    obtain ⟨W, hWm, hWr⟩ := exists_model_at_limit_of_forall_lt hl hlω (R := R.atBlockZero)
      (by simp_all [exists_model_of_mem_domain])
    exact mem_domain_of_model hWm hWr

/-- **Fixed-stage complements are countable.** -/
theorem compl_countable (hct : CountableTerminalFibres) {β}
    (hβ : β < (aleph 1).ord) : (domain β)ᶜ.Countable :=
  CountableLoss.compl_countable_of_loss domain domain_zero
    (by grind [loss_countable]) (by grind [iInter_subset_domain]) β hβ

/-! ## Fixed-stage comparison on a domain -/

theorem reduct_omegaStage_eq {ξ} {R : KnightNatModel}
    {W : KnightRealization _ ℕ}
    (hWr : W.reduct (blockStage_zero_le ξ) = R.atBlockZero) :
    W.reduct (omegaStage_le _) = R.1 := by
  rw [← Realization.reduct_reduct omegaStage_le_blockStage_zero (blockStage_zero_le ξ) W, hWr]
  exact liftBlockZero_reduct R.1

end VaughtConjecture.Knight.ExpansionDomain
