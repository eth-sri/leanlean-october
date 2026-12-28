module

public import Erdos821.P4Probe.RowBridge
public import Erdos821.P4Probe.CountingTasks

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

/-- The remaining analytic-free row-symmetry fact: ANOVA component energy is
invariant under independent row permutations when the original vector is
symmetric. The row laws are identical at every coordinate. No positivity or
normalization is needed for this change-of-variables identity. -/
def RowAnovaInvariantTask  :=
  ∀ (s M : ℕ) (α : Fin s → Type) [∀ g, Fintype (α g)]
    (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ),
    (∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x) →
    ∀ (π : Fin s → Equiv.Perm (Fin M)) (S : Finset (RowSite s M)),
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ
          (S.map (rowPermutation s M π).toEmbedding) (fun y => f (flattenRows.symm y))) =
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ S (fun y => f (flattenRows.symm y)))
