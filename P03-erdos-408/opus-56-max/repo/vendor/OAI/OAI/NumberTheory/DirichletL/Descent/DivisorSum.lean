module

public import OAI.NumberTheory.DirichletL.Descent.DivisorExtraction

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open IdealMobiusDivisorSum

noncomputable section

variable (rows : Finset (Ideal Eis))

def hybridDivisorPool : Finset (Ideal Eis) :=
  rows.biUnion idealDivisors

def hybridDivisorPairPool : Finset (Ideal Eis × Ideal Eis) :=
  rows.biUnion fun k => idealDivisors k ×ˢ idealDivisors k

theorem hybridDivisorPool_bounds (K : ℝ)
    (hrows : ∀ k ∈ rows, k ≠ 0 ∧ (Ideal.absNorm k : ℝ) ≤ K)
    (D) (hD : D ∈ hybridDivisorPool rows) :
    D ≠ 0 ∧ (Ideal.absNorm D : ℝ) ≤ K := by
  obtain ⟨k, hk, hDk⟩ := Finset.mem_biUnion.mp hD
  have hdiv := (mem_idealDivisors (hrows k hk).1).mp hDk
  exact ⟨ne_zero_of_dvd_ne_zero (hrows k hk).1 hdiv,
    (QuadraticMainBoundary.norm_le_of_dvd (hrows k hk).1 hdiv).trans (hrows k hk).2⟩

theorem hybridDivisorPairPool_subset :
    hybridDivisorPairPool rows ⊆ hybridDivisorPool rows ×ˢ hybridDivisorPool rows := by
  intro D hD
  obtain ⟨k, hk, hDk⟩ := Finset.mem_biUnion.mp hD
  exact Finset.mem_product.mpr
    ⟨Finset.mem_biUnion.mpr ⟨k, hk, (Finset.mem_product.mp hDk).1⟩,
      Finset.mem_biUnion.mpr ⟨k, hk, (Finset.mem_product.mp hDk).2⟩⟩
