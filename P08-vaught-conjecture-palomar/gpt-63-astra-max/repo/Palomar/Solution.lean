/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Spectrum

/-! # A counterexample for infinitary logic

We use a finite-system variant of the expansion approach. The systems
and projections are defined in `Systems`. `Amalgamation` couples histories,
`Forecast` analyzes one step of expansion, and `Henkin`
constructs models. `Sentence` encodes just the initial stage, and `Stages` builds the hierarchy. `Spectrum`
counts classes and excludes perfect antichains by a common back-and-forth
argument. The protected statement uses ordinary infinitary semantics
and the product topology on *all* relation tables. -/

@[expose] public section
namespace PalomarChallenge
open Palomar

/-- A countable relational infinitary sentence with exact spectrum and CH-independent thinness. -/
theorem independent_challenge :
    ∃ (R : ℕ → Type 1) (_ : Countable (Σ n, R n)) (φ : (language R).Sentenceω),
      Cardinal.mk (IsoClasses R φ) = Cardinal.aleph 1 ∧
      NoFiniteModels R φ ∧ NoPerfectAntichain R φ :=
  ⟨R, inferInstance, sentence, spectrum, infinite, thin⟩

end PalomarChallenge
