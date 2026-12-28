module

public import ADR11.Defs

/-! # Forests of gene lineages and test functions -/

@[expose] public section

namespace ADR11

open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- States of the coalescent: sets of clusters of lineages. -/
abbrev St (L : Type*) := Finset (Finset L)

/-- The rate at which `v` changes along the merges of `F`; pairs of roots are counted twice. -/
def flow {R : Type*} [AddCommGroup R] (F : St L) (v : St L → R) : R := ∑ A ∈ roots F, ∑ B ∈ roots F, (v (insert (A ∪ B) F) - v F)

/-- `F` is a binary forest on the set `T` of lineages. -/
def Good (T : Finset L) (F : St L) : Prop :=
  (∀ l ∈ T, {l} ∈ F) ∧ (∀ A ∈ F, A.Nonempty ∧ A ⊆ T ∧ ∀ B ∈ F, ∀ l ∈ A, l ∈ B → A ⊆ B ∨ B ⊆ A) ∧
    ∀ A ∈ F, #A ≤ 1 ∨ ∃ B ∈ F, ∃ C ∈ F, Disjoint B C ∧ A = B ∪ C

/-- The forest of all singletons. -/
abbrev F0 (L : Type*) [Fintype L] [DecidableEq L] : St L := univ.image singleton

/-- The value `c #F` of a forest `F` all of whose nontrivial clusters are in the list `O`. -/
def wt (O : List (Finset L)) (c : ℕ → ℤ) (F : St L) : ℤ := if ∀ C ∈ F, C ∈ F0 L ∨ C ∈ O then c #F else 0

/-- The finite check behind a test function for the unrooted gene tree `U`: it is harmonic for the coalescent of any more than `m`
lineages, up to the constant `κ T` at the forest of singletons, and above the root it is `z` times the indicator of `U`. -/
def Test (m : ℕ) (O : List (Finset L)) (c : ℕ → ℤ) (κ : Finset L → ℤ) (z : ℤ) (U : St L) : Prop :=
  κ univ = 0 ∧ univ ∈ O ∧ (∀ C ∈ U, C ∈ F0 L ∨ C ∈ O) ∧ ∀ T : Finset L, m < #T → ∀ S ∈ (O.filter (· ⊆ T)).sublists,
    (∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) → let F := T.image singleton ∪ S.toFinset; Good T F →
      flow F (fun G => wt O c (G ∪ F0 L)) = (if F = T.image singleton then κ T * (2 * (#T).choose 2) else 0) ∧ (univ ∈ F → wt O c F = if unroot F = U then z else 0)

