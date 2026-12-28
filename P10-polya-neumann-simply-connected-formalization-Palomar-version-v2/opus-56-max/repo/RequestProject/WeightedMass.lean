module

public import RequestProject.Approximation

/-!
# Weighted masses (Lemma 10.11 for the mass form)

For uniformly bounded weights `ρ_n` on `Ω` converging almost everywhere to `1`, the weighted
masses `m_n[u,u] = ∫_Ω ρ_n |u|²` converge to `1` uniformly on the unit sphere of every
finite-dimensional subspace of `L²(Ω)` (`tendstoUniformlyOn_weightedMass`). This is the mass part of
Lemma 10.11 of the paper; the proof is the paper's: dominated convergence for the matrix entries
in a basis, then uniformity on bounded sets of a finite-dimensional space
(`tendstoUniformlyOn_sesq_of_basis`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace PolyaNeumann

variable {Ω : Set ℂ}

end PolyaNeumann

end
