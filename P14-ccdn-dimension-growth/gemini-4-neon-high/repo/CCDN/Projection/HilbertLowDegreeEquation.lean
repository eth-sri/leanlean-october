/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
import CCDN.Hilbert.CoordinateIndependence
import CCDN.Projection.HilbertProjectionDegree

/-! A positive-codimension prime ideal contains a nonzero equation of degree at most its multiplicity. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_mem_ideal_degree_le_multiplicity
    {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ] {n : ℕ}
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (d : ℕ)
    (hdimdeg : HasProjectiveDimensionDegree I n d) (hcodim : n + 1 < Fintype.card σ) :
    ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f ∈ I ∧ f.totalDegree ≤ d := by
  classical
  obtain ⟨U, hU, hAI⟩ := exists_hilbert_dimension_independent_coordinates I (Ideal.IsPrime.ne_top ‹I.IsPrime›)
  rw [Nat.card_eq_fintype_card, hdimdeg.natDegree_eq] at hU
  let e : Fin (n + 1) ≃ U := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hU.symm)
  obtain ⟨v, hv⟩ : ∃ v : σ, v ∉ U := by
    by_contra! hn
    have : Fintype.card U = Fintype.card σ := by simp [Set.eq_univ_iff_forall.mpr hn]
    omega
  let j : Fin (n + 2) → σ := Fin.lastCases v fun i => (e i).1
  have hj : Function.Injective j := fun i k =>
    Fin.lastCases (Fin.lastCases (fun _ => rfl) (fun k h => (hv ((by simpa [j] using h : v = (e k).1) ▸ (e k).2)).elim) k)
      (fun i => Fin.lastCases (fun h => (hv ((by simpa [j] using h : (e i).1 = v) ▸ (e i).2)).elim)
        (fun k h => congrArg Fin.castSucc (e.injective (Subtype.ext (by simpa [j] using h)))) k) i
  let a : Fin (n + 2) → MvPolynomial σ K := fun i => X (j i)
  have ha : ∀ i, (a i).totalDegree ≤ 1 := fun i => by simp [a]
  have hi : AlgebraicIndependent K (fun i : Fin (n + 1) => projectionCoordinateMap I a (X i.castSucc)) := by
    simpa only [projectionCoordinateMap, AlgHom.comp_apply, aeval_X, a, j, Fin.lastCases_castSucc,
      Function.comp_def, Ideal.Quotient.mkₐ_eq_mk] using hAI.comp e e.injective
  obtain ⟨f, hf, _, hfd, hker⟩ := exists_hypersurface_projection_equation_degree_le
    I a ha d hdimdeg (fun i => X i.castSucc) (fun _ => by simp) hi
  refine ⟨aeval a f, fun hz => hf.ne_zero (rename_injective j hj <| by
      simpa only [rename_eq_aeval, a, Function.comp_def, map_zero] using hz),
    Ideal.Quotient.eq_zero_iff_mem.mp (show f ∈ RingHom.ker (projectionCoordinateMap I a) from hker ▸ Ideal.subset_span rfl),
    (aeval_totalDegree_le a ha f).trans (by simpa using hfd)⟩

end
end CCDN
