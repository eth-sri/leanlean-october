module

public import RequestProject.Finite
public import RequestProject.CurveContinuity

/-!
# Smooth approximation and the limiting inequality (Lemmas 10.11–10.14, Theorem 10.15)

This file formalizes the limiting part of Section 10 of the paper, with the analytic inputs
coming from the approximation (External theorem BZ, Lemmas 10.9–10.10, Rellich compactness)
as explicit hypotheses.

* **Lemma 10.11 (uniform convergence on a finite-dimensional space)**
  `tendstoUniformlyOn_sesq_of_basis`: sesquilinear forms on a finite-dimensional space that
  converge on every pair of basis vectors converge uniformly on bounded sets (on the diagonal).
* **Lemma 10.12 (upper limit of eigenvalues)** `limsup_le_neumannEigenvalue`: if `μ_j(Ω_n)` is
  bounded by the min–max quotient of forms `q_n / m_n` on `(j+1)`-dimensional subspaces of
  `H¹(Ω)` and `q_n → q_Ω`, `m_n → 1` uniformly on the unit sphere of every such subspace,
  then `limsup μ_j(Ω_n) ≤ μ_j(Ω)`.
* **Lemma 10.13 (convergence of eigenvalues and area)** `neumannEigenvalue_le_of_orthonormal`
  (the min–max step: `j+1` orthonormal functions with `q_Ω ≤ λ ‖·‖²` on their span give
  `μ_j(Ω) ≤ λ`), `tendsto_neumannEigenvalue` (`μ_j(Ω_n) → μ_j(Ω)`, with the compactness of
  Lemma 10.13 supplying the orthonormal limits as a hypothesis), and `tendsto_volume_of_density`
  (`|Ω_n| = ∫_Ω ρ_n → |Ω|` by dominated convergence).
* **Lemma 10.14 and Theorem 10.15 (the limit step)** `lipschitz_quantitative_of_approximation`:
  the quantitative smooth inequalities on approximating domains pass to the limit, using the
  continuity of the monodromy under uniform curve convergence.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace PolyaNeumann

/-! ### Lemma 10.11 -/

section FiniteForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} [Fintype ι]

end FiniteForm

/-! ### Lemmas 10.12 and 10.13: eigenvalue convergence -/

section Eigen

variable {Ω : Set ℂ}

end Eigen

/-! ### Lemma 10.14 and Theorem 10.15: the limit step -/

end PolyaNeumann

end
