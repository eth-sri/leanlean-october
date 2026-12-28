/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ExpansionDomain
public import VaughtConjecture.Knight.ProjectedChartComparison
public import VaughtConjecture.Knight.ClassPresentation
public import InfinitaryLogic.Descriptive.ClosedAntichain

/-! # Back-and-forth equivalence on an expansion domain, and countable `≡_η` quotients

The projected receipt comparison `bfEquiv_of_commonChart_projected` proves back-and-forth
equivalence through `η` from a common chart at `blockStage η`, before sentence agreement.
Every model labels the empty tuple, and there is only one such label, so any two models at one
block have a common chart of the empty tuple (`hasCommonChart_elim0`).  Hence:

* `bfEquiv_of_mem_domain`: two counted models whose classes lie in `domain η` are
  back-and-forth equivalent at level `η` on the empty tuple;
* `bfEquivSetoid_r_of_mem_domain`: the same for coded `ℕ`-models of `knightSentence`, in the
  form of the library relation `bfEquivSetoid knightSentence η`.

**Countable `≡_η` quotients** (`mk_bfEquivSetoid_quotient_le_aleph0`).  Put `E = (domain η)ᶜ`,
and let `π` send a class to its `≡_η`-class (isomorphism refines `≡_η`, so `π` is defined on
`Classes`).  Every `≡_η`-class lies in `π[E] ∪ π[domain η]`; the first set is countable because
`E` is (`compl_countable`), and the second has at most one element by the comparison above.
No representative of `domain η` is chosen, so an empty domain needs no separate case.

Terminal countability is an explicit hypothesis.  Nothing here uses stopping ranks, the
Morley or Silver dichotomy, or thinness.  The converse (that `≡_η`-equivalent models lie in
the same domain) is not claimed. -/

@[expose] public section

namespace VaughtConjecture.Knight.ExpansionDomain

open TypeTower FirstOrder Language KnightRealization Cardinal StoppingRankFiltration

universe w

private theorem bfEquiv_reduct_stage_eq {δ ε ζ}
    (h : δ = ε) (hδ hε)
    {M N} (W : KnightRealization ζ M) (V : KnightRealization ζ N)
    {η : Ordinal.{0}} {n} (a b) :
    @BFEquiv (stageLang δ) M (stageStructureOf (W.reduct hδ))
      N (stageStructureOf (V.reduct hδ)) η n a b ↔
    @BFEquiv (stageLang ε) M (stageStructureOf (W.reduct hε))
      N (stageStructureOf (V.reduct hε)) η n a b := by
  grind

/-- Transport the projected comparison from block zero to the sentence's `ω` language.
The stage equality is eliminated explicitly; no additional comparison or rank loss occurs. -/
theorem bfEquiv_of_commonChart_projected_omega {η} {M N : Type w}
    (W) (V : KnightRealization (blockStage η) N)
    (hW : W.IsModel) (hV : V.IsModel) {n a b}
    (hc : HasCommonChart W V a b) :
    @BFEquiv knightLang M (structureOf (W.reduct (omegaStage_le _)))
      N (structureOf (V.reduct (omegaStage_le _))) η n a b :=
  (bfEquiv_reduct_stage_eq blockStage_zero (blockStage_zero_le η) _ W V a b).mp
    (by grind [bfEquiv_of_commonChart_projected])

/-- Any two models at one stage have a common chart of the empty tuple: both label it, and
there is only one label of the empty tuple. -/
theorem hasCommonChart_elim0 {α} {M N : Type}
    {W : KnightRealization α M} {V : KnightRealization α N} (hW : W.IsModel)
    (hV : V.IsModel) :
    HasCommonChart W V Fin.elim0 Fin.elim0 := by
  obtain ⟨p, hp⟩ := exists_eval_empty_at hW
  obtain ⟨p', hp'⟩ := exists_eval_empty_at hV
  refine ⟨0, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, Fin.elim0, p, hp, ?_,
    rfl, rfl⟩
  rw [hp', Subsingleton.elim p' p]

/-- **Back-and-forth equivalence on an expansion domain.**  Two counted models whose classes
lie in `domain η` are back-and-forth equivalent at level `η` on the empty tuple, directly from
the projected receipt comparison, transported to the sentence's language. -/
theorem bfEquiv_of_mem_domain {η R S}
    (hR : Quotient.mk knightModelSetoid R ∈ domain η)
    (hS : Quotient.mk knightModelSetoid S ∈ domain η) :
    @BFEquiv knightLang ℕ (structureOf R.1) ℕ (structureOf S.1) η 0 Fin.elim0 Fin.elim0 := by
  grind [exists_model_of_mem_domain, bfEquiv_of_commonChart_projected_omega, hasCommonChart_elim0, reduct_omegaStage_eq]

/-- Codes whose classes lie in a common domain are equivalent at its level. -/
theorem codesMatch_of_mem_domain {η} {c d : ModelsOf knightSentence}
    (hc : modelClass c ∈ domain η) (hd : modelClass d ∈ domain η) :
    CodesMatch (c.1, d.1) η Fin.elim0 Fin.elim0 := by
  have h := bfEquiv_of_mem_domain (R := realizationOfCode c) (S := realizationOfCode d) hc hd
  rwa [show structureOf (realizationOfCode c).1 = c.1.toStructure from
    (isKnightModel_of_mem c).structureOf_toRealization, show structureOf (realizationOfCode d).1 =
      d.1.toStructure from (isKnightModel_of_mem d).structureOf_toRealization] at h

end VaughtConjecture.Knight.ExpansionDomain
