/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Statements
import CCDN.Hilbert.PrimeIdealDimensionDrop
import CCDN.Hilbert.PrincipalHilbertPolynomial
import CCDN.Hypersurface.AffineHypersurfaceCount
import CCDN.Hypersurface.NonabsoluteHypersurfaceCount
import CCDN.Projection.HomogeneousProjectionEquation

/-! Projective hypersurface dimension growth in every degree at least five. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem projective_hypersurface_dimension_growth (n : ℕ) :
    ProjectiveHypersurfaceGrowth n (18 + 3 * n) := by
  classical
  obtain ⟨C, hC, hbound⟩ := (affineHypersurfaceGrowth n).rational
  let A : ℝ := (3 * (n + 3) : ℝ) ^ (n + 1)
  refine ⟨C + A, by positivity, fun f hhom hir hd B hB => ?_⟩
  have hcone : projectiveCount (projectiveZeroLocus f) B ≤ count (zeroLocus f) B := by
    let S := projectivePoints (projectiveZeroLocus f) B
    change S.card ≤ _
    rw [← Finset.card_image_of_injective S primitiveProjectiveRep_injective]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hh, hzero⟩ := mem_projectivePoints.mp hx
    exact mem_integralPoints.mpr
      ⟨fun i => (primitiveProjectiveRep_bound x i).trans hh, (mem_projectiveZeroLocus_primitive hhom x).mp hzero⟩
  have hconeR : (projectiveCount (projectiveZeroLocus f) B : ℝ) ≤ count (zeroLocus f) B := by exact_mod_cast hcone
  have hd1 : (1 : ℝ) ≤ f.totalDegree := by exact_mod_cast (show 1 ≤ f.totalDegree by omega)
  by_cases habs : AbsolutelyIrreducibleRat f
  · have htop : HasAbsIrreducibleTopFormRat f := by
      dsimp only [HasAbsIrreducibleTopFormRat, AbsolutelyIrreducibleRat]; rwa [homogeneousComponent_eq_self hhom]
    exact (hconeR.trans (hbound f htop hd B hB)).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · have hh : (count (zeroLocus f) B : ℝ) ≤ A * (f.totalDegree : ℝ) ^ 2 * B ^ (n + 1) := by
      simpa only [A, Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using
        nonabsolute_hypersurface_dimension_growth f hir habs hB
    exact (hconeR.trans hh).trans (by gcongr; linarith; omega)

theorem ProjectiveHypersurfaceGrowth.ideal {n e : ℕ} (h : ProjectiveHypersurfaceGrowth n e) :
    ∃ C : ℝ, 0 < C ∧
      ∀ I : Ideal (MvPolynomial (Fin (n + 3)) ℚ), I.IsPrime → IsHomogeneousIdeal I →
      ∀ d : ℕ, 5 ≤ d → HasProjectiveDimensionDegree I (n + 1) d →
      ∀ B : ℝ, 1 ≤ B →
      (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤ C * (d : ℝ) ^ e * B ^ (n + 1) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun I hprime hI d hd ⟨hdim, hdegree⟩ B hB => ?_⟩
  obtain ⟨p, hp, hpdeg, rfl⟩ := exists_prime_generator_of_hilbert_dimension I hdim
  have hpd : p.totalDegree = d := by
    rw [principal_filteredHilbertPolynomial_leadingCoeff p hp.ne_zero hpdeg] at hdegree
    exact_mod_cast (div_left_inj' (by positivity : ((n + 2).factorial : ℚ) ≠ 0)).mp hdegree
  have hsub : projectiveIdealZeroLocus (Ideal.span {p}) ⊆ projectiveZeroLocus p :=
    fun _ hx => projectiveIdealZeroLocus_rep hx p (Ideal.mem_span_singleton_self p)
  exact (Nat.cast_le.mpr (projectiveCount_mono hsub le_rfl)).trans <| by
    simpa only [hpd] using hbound p (principal_generator_isHomogeneous _ hI p hp.ne_zero rfl) hp.irreducible (by omega) B hB

end
end CCDN
