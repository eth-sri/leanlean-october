/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.AffineTranslation
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
public import CCDN.AuxiliaryPolynomial.Nonmultiple
import CCDN.AuxiliaryPolynomial.AffineTranslationCount

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem hypersurfaceBadPrimeFactor_affineTranslation {n : ℕ}
    (a : Fin (n + 1) → ℤ) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    hypersurfaceBadPrimeFactor (affineTranslation ℤ a f) = hypersurfaceBadPrimeFactor f := by
  classical
  have hir : AbsolutelyIrreducible (affineTranslation ℤ a f) ↔ AbsolutelyIrreducible f := by
    dsimp only [AbsolutelyIrreducible]; rw [affineTranslation_map, affineTranslation_irreducible_iff]
  by_cases hf : AbsolutelyIrreducible f
  · let bad := (finite_fin_hypersurface_bad_primes f hf (absolute_integer_polynomial_totalDegree_pos f hf)).toFinset
    have hbad (p) : p ∈ bad ↔ stepanovThreshold f.totalDegree < p ∧ HypersurfaceBadReduction f p := by
      simp only [bad, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hypersurfaceBadPrimeFactor_eq_exp f hf rfl bad hbad]
    refine hypersurfaceBadPrimeFactor_eq_exp _ (hir.mpr hf) (affineTranslation_totalDegree a f) bad fun p => ?_
    rw [hbad]
    exact and_congr_right fun _ => (exists_congr fun hp => by
      let : Fact p.Prime := ⟨hp⟩
      dsimp only; rw [affineTranslation_map, affineTranslation_totalDegree, affineTranslation_totalDegree, affineTranslation_irreducible_iff]).symm
  · rw [hypersurfaceBadPrimeFactor_eq_zero f hf, hypersurfaceBadPrimeFactor_eq_zero _ fun h => hf (hir.mp h)]

theorem affine_auxiliary_translation_transport {n : ℕ}
    (f g : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) {B D : ℝ}
    (hg : IsBoxAuxiliary (affineTranslation ℤ a f) g (B + D)) (ha : InBox a D) :
    ∃ G, IsBoxAuxiliary f G B ∧ G.totalDegree = g.totalDegree := by
  let G := (affineTranslation ℤ a).symm g
  refine ⟨G, ⟨(affineTranslation ℤ a).symm.injective.ne (by simpa using hg.ne_zero), fun hd => hg.not_dvd (by
    simpa only [G, AlgEquiv.apply_symm_apply] using show affineTranslation ℤ a f ∣ affineTranslation ℤ a G from
      map_dvd (affineTranslation ℤ a).toRingHom hd), fun x hx hxf => ?_⟩, affineTranslation_totalDegree (-a) g⟩
  change eval x (affineTranslation ℤ (-a) g) = 0
  rw [affineTranslation_eval]
  exact hg.vanishes (x - a) (fun j => by
    change |((x j - a j : ℤ) : ℝ)| ≤ _; rw [Int.cast_sub]; exact (abs_sub _ _).trans (add_le_add (hx j) (ha j)))
    (by rw [affineTranslation_eval, sub_add_cancel, hxf])

end
end CCDN
