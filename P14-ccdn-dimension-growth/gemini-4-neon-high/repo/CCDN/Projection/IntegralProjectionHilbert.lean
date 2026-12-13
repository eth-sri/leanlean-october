/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import CCDN.Hilbert.PolynomialComparison
import CCDN.Hilbert.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Integral linear projections preserve Hilbert dimension and do not increase multiplicity. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem integral_projection_hilbert_dimension_eq
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime]
    (ψ : MvPolynomial σ K →ₐ[K] (MvPolynomial τ K ⧸ I)) (hint : ψ.IsIntegral) :
    (filteredHilbertPolynomial (RingHom.ker ψ)).natDegree = (filteredHilbertPolynomial I).natDegree := by
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ.toRingHom
  exact integral_embedding_hilbert_dimension_eq (RingHom.ker ψ) I (Ideal.kerLiftAlg ψ)
    (Ideal.kerLiftAlg_injective ψ) hint.kerLift

theorem integral_linear_projection_dimension_degree
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime]
    (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hint : (projectionCoordinateMap I a).IsIntegral) {m d : ℕ}
    (hdimdeg : HasAffineDimensionDegree I m d) :
    ∃ e : ℕ, 0 < e ∧ e ≤ d ∧ HasAffineDimensionDegree (RingHom.ker (projectionCoordinateMap I a)) m e := by
  let J := RingHom.ker (projectionCoordinateMap I a)
  have hdim : (filteredHilbertPolynomial J).natDegree = m :=
    (integral_projection_hilbert_dimension_eq I _ hint).trans hdimdeg.natDegree_eq
  obtain ⟨e, he, _, hlc⟩ := filteredHilbertPolynomial_positive_multiplicity J (RingHom.ker_ne_top _)
  rw [hdim] at hlc
  have hle := filteredHilbertPolynomial_leadingCoeff_le J I (RingHom.ker_ne_top _)
    (Ideal.IsPrime.ne_top ‹I.IsPrime›) (hdim.trans hdimdeg.natDegree_eq.symm)
    (linear_projection_filtered_finrank_le I a ha)
  rw [hlc, hdimdeg.leadingCoeff_eq] at hle
  exact ⟨e, he, by exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < m.factorial)).mp hle,
    hdim, hlc⟩

end
end CCDN
