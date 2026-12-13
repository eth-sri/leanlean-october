/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.SingularPlaneChart
import CCDN.Determinant.SingularTangent

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_origin_multiplicity {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) (hf : f ≠ 0) (hz : eval (0 : σ → K) f = 0) :
    ∃ μ : ℕ, 0 < μ ∧ μ ≤ f.totalDegree ∧
      f ∈ idealOfVars σ K ^ μ ∧ homogeneousComponent μ f ≠ 0 := by
  classical
  have hex : ∃ n, homogeneousComponent n f ≠ 0 := by
    by_contra! h; exact hf (by rw [← sum_homogeneousComponent f]; simp [h])
  let μ := Nat.find hex
  have hμ : homogeneousComponent μ f ≠ 0 := Nat.find_spec hex
  refine ⟨μ, ?_, ?_, ?_, hμ⟩
  · by_contra h
    have hconst : f.coeff 0 = 0 := by simpa only [eval_zero, constantCoeff_eq] using hz
    exact hμ (by rw [show μ = 0 by omega, homogeneousComponent_zero, hconst, map_zero])
  · by_contra h; exact hμ (homogeneousComponent_eq_zero μ f (by omega))
  · rw [← sum_homogeneousComponent f]
    refine Ideal.sum_mem _ fun n _ => ?_
    by_cases hn : n < μ
    · rw [not_not.mp (Nat.find_min hex hn)]; exact Ideal.zero_mem _
    · exact Ideal.pow_le_pow_right (by omega : μ ≤ n) (homogeneous_mem_origin_power (homogeneousComponent_isHomogeneous n f))

theorem linear_eval₂_totalDegree_le {R S σ τ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (g : σ → MvPolynomial τ S) (hg : ∀ j, (g j).totalDegree ≤ 1)
    (f : MvPolynomial σ R) :
    (eval₂Hom (C.comp φ) g f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
  rw [eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e j) (hg j))).trans (le_totalDegree he))

theorem exists_hypersurface_reduction_multiplicity {p : ℕ} [Fact p.Prime] {σ : Type*}
    (f : MvPolynomial σ ℤ) (a : σ → ℤ)
    (hf : map (Int.castRingHom (ZMod p)) f ≠ 0)
    (ha : eval₂ (Int.castRingHom (ZMod p)) (fun j => (a j : ZMod p)) f = 0) :
    ∃ μ : ℕ, 0 < μ ∧ μ ≤ f.totalDegree ∧
      map (Int.castRingHom (ZMod p)) (originShift a f) ∈ idealOfVars σ (ZMod p) ^ μ ∧
      homogeneousComponent μ (map (Int.castRingHom (ZMod p)) (originShift a f)) ≠ 0 := by
  let φ := Int.castRingHom (ZMod p)
  have hshift := originShift_map φ a f
  obtain ⟨μ, hpos, hμdeg, hpow, hμ⟩ := exists_origin_multiplicity _
    (hshift ▸ originShift_ne_zero _ hf) (by rw [hshift, eval_zero_originShift, eval_map]; exact ha)
  refine ⟨μ, hpos, hμdeg.trans ?_, hpow, hμ⟩
  rw [hshift]; unfold originShift; rw [eval₂Hom_map_hom]
  exact linear_eval₂_totalDegree_le _ _ (fun _ => (totalDegree_add _ _).trans
    (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega))) f

end
end CCDN
