/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Correspondence

/-! # Infinitary truth on actual model classes

Satisfaction descends to isomorphism classes through the sentence/model
correspondence alone. No receiving, terminal classification or stopping-rank
theorem enters. The historical namespace is retained for compatibility.
-/

@[expose] public section

namespace VaughtConjecture.Knight.StoppingRankFiltration
open TypeTower FirstOrder Language

/-- These are the isomorphism classes counted by Knight's sentence, via
`isoClassEquiv`; no second equivalence relation is introduced. -/
abbrev Classes := Quotient knightModelSetoid

end VaughtConjecture.Knight.StoppingRankFiltration
