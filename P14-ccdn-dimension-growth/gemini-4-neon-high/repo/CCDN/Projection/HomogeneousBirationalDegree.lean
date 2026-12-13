/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.LinearProjectionFiltration
import CCDN.Algebra.CoordinatePowerGeneration
import CCDN.Hilbert.PolynomialComparison
import CCDN.Projection.HomogeneousFilteredProjection
import Mathlib.LinearAlgebra.FreeModule.PID

/-! A homogeneous linear projection with a nonzero conductor preserves Hilbert multiplicity. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem homogeneous_projection_leadingCoeff_eq
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime] (hI : IsHomogeneousIdeal I)
    (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).IsHomogeneous 1)
    (hd : (filteredHilbertPolynomial (RingHom.ker (projectionCoordinateMap I a))).natDegree =
      (filteredHilbertPolynomial I).natDegree)
    (c : MvPolynomial τ K) (hc : (Ideal.Quotient.mk I) c ≠ 0)
    (hconductor : ∀ x : MvPolynomial τ K ⧸ I, ∃ p : MvPolynomial σ K,
      projectionCoordinateMap I a p = (Ideal.Quotient.mk I) c * x) :
    (filteredHilbertPolynomial (RingHom.ker (projectionCoordinateMap I a))).leadingCoeff =
      (filteredHilbertPolynomial I).leadingCoeff := by
  classical
  have hIproper : I ≠ ⊤ := Ideal.IsPrime.ne_top ‹I.IsPrime›
  let ψ := projectionCoordinateMap I a
  let J := RingHom.ker ψ
  have hJproper : J ≠ ⊤ := RingHom.ker_ne_top _
  refine le_antisymm (filteredHilbertPolynomial_leadingCoeff_le _ _ hJproper hIproper hd
    (linear_projection_filtered_finrank_le I a fun i => (ha i).totalDegree_le)) ?_
  have hshift (N : ℕ) : Module.finrank K (filteredCoordinateSpace I N) ≤
      Module.finrank K (filteredCoordinateSpace J (c.totalDegree + N)) := by
    let V := filteredCoordinateSpace I N
    let W := filteredCoordinateSpace J (c.totalDegree + N)
    let b := Module.finBasis K V
    have hcl : (Ideal.Quotient.mk I) c ∈ filteredCoordinateSpace I c.totalDegree :=
      Submodule.mem_map.mpr ⟨c, (mem_restrictTotalDegree _ _ _).mpr le_rfl, rfl⟩
    have hpre (i : Fin (Module.finrank K V)) : ∃ q : MvPolynomial σ K, q.totalDegree ≤ c.totalDegree + N ∧
        ψ q = (Ideal.Quotient.mk I) c * (b i).1 := by
      obtain ⟨p, hp⟩ := hconductor (b i).1
      obtain ⟨q, hq, he⟩ := homogeneous_projection_filtered_lift I hI a ha p (c.totalDegree + N)
        (hp ▸ filteredCoordinateSpace_mul_mem I hcl (b i).2)
      exact ⟨q, hq, he.trans hp⟩
    choose p hp he using hpre
    let w : Fin (Module.finrank K V) → W := fun i =>
      ⟨(Ideal.Quotient.mk J) (p i), Submodule.mem_map.mpr ⟨p i, (mem_restrictTotalDegree _ _ _).mpr (hp i), rfl⟩⟩
    have hli := b.linearIndependent.map' ((LinearMap.mulLeft K ((Ideal.Quotient.mk I) c)).comp V.subtype)
      (LinearMap.ker_eq_bot.mpr fun _ _ h => Subtype.ext (mul_left_cancel₀ hc h))
    have hwi : LinearIndependent K w :=
      LinearIndependent.of_comp ((Ideal.kerLiftAlg ψ).toLinearMap.comp W.subtype) (by convert hli using 1; exact funext he)
    simpa only [Fintype.card_fin] using hwi.fintype_card_le_finrank
  let Q := (filteredHilbertPolynomial J).comp (Polynomial.X + Polynomial.C (c.totalDegree : ℚ))
  have hQdeg : Q.natDegree = (filteredHilbertPolynomial J).natDegree := by
    simp only [Q, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hQlc : Q.leadingCoeff = (filteredHilbertPolynomial J).leadingCoeff := by
    dsimp only [Q]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  simpa only [hQlc] using polynomial_leadingCoeff_le_of_eventual_nat_eval_le
    (filteredHilbertPolynomial I) Q (filteredHilbertPolynomial_leadingCoeff_pos I hIproper)
    (hQlc ▸ filteredHilbertPolynomial_leadingCoeff_pos J hJproper) (hd.symm.trans hQdeg.symm) <| by
      obtain ⟨M, hM⟩ := filteredHilbertPolynomial_spec I
      obtain ⟨N, hN⟩ := filteredHilbertPolynomial_spec J
      refine ⟨max M N, fun n hn => ?_⟩
      rw [hM n ((le_max_left _ _).trans hn)]
      simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [show (n : ℚ) + c.totalDegree = ((c.totalDegree + n : ℕ) : ℚ) by push_cast; ring, hN (c.totalDegree + n) (by omega)]
      exact_mod_cast hshift n

end
end CCDN
