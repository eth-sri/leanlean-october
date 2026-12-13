/-
From openai/math (https://github.com/openai/math), commit
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb, lean/OAI/Combinatorics/EuclideanRamsey/Model.lean;
licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt and NOTICE).
Modified: keep only the three definitions used in Theorem D; port to Lean modules.
-/
module

public import Mathlib

@[expose] public noncomputable section

namespace OAI.EuclideanRamsey

abbrev Space d := EuclideanSpace ℝ (Fin d)

def Congruent {s d D} (a : Fin s → Space d) (b : Fin s → Space D) :=
  ∀ i j, dist (b i) (b j) = dist (a i) (a j)

/- The same coloring requirement for both versions of congruence. -/
set_option quotPrecheck false in
scoped notation "CopiesWith " C:max a:max =>
  (∀ r, 2 ≤ r → ∃ D, 1 ≤ D ∧ ∀ c : Space D → Fin r,
    ∃ b, C a b ∧ ∃ k, ∀ i, c (b i) = k)

def Ramsey {s d} (a : Fin s → Space d) := CopiesWith Congruent a
