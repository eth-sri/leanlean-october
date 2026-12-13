/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.PolynomialComparison
import CCDN.Hilbert.PrincipalHilbertPolynomial
import CCDN.Projection.HilbertProjectionKernel

/-! Degree bounds for hypersurface equations of linear projections. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_hypersurface_projection_equation_degree_le
    {K τ : Type*} [Field K] [Fintype τ] [LinearOrder τ] {n : ℕ}
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime]
    (a : Fin (n + 2) → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (d : ℕ) (hdimdeg : HasProjectiveDimensionDegree I n d)
    (b : Fin (n + 1) → MvPolynomial (Fin (n + 2)) K) (hb : ∀ i, (b i).totalDegree ≤ 1)
    (hi : AlgebraicIndependent K (fun i => projectionCoordinateMap I a (b i))) :
    ∃ f : MvPolynomial (Fin (n + 2)) K, Irreducible f ∧
      0 < f.totalDegree ∧ f.totalDegree ≤ d ∧
      RingHom.ker (projectionCoordinateMap I a) = Ideal.span {f} := by
  obtain ⟨f, hf, hker⟩ := exists_hypersurface_projection_equation I a ha (by rw [hdimdeg.natDegree_eq]; omega) b hb hi
  have hfdeg : 0 < f.totalDegree := totalDegree_pos_of_ne_zero_of_not_isUnit hf.ne_zero hf.not_isUnit
  have hh := filteredHilbertPolynomial_leadingCoeff_le (Ideal.span {f}) I (hker ▸ RingHom.ker_ne_top _)
    (Ideal.IsPrime.ne_top ‹I.IsPrime›)
    ((principal_filteredHilbertPolynomial_natDegree f hf.ne_zero hfdeg).trans hdimdeg.natDegree_eq.symm)
    fun N => hker ▸ linear_projection_filtered_finrank_le I a ha N
  rw [principal_filteredHilbertPolynomial_leadingCoeff f hf.ne_zero hfdeg, hdimdeg.leadingCoeff_eq] at hh
  exact ⟨f, hf, hfdeg,
    by exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < (n + 1).factorial)).mp hh, hker⟩

end
end CCDN
