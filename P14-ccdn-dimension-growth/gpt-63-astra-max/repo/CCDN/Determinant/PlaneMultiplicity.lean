/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import CCDN.Determinant.Minors
public import CCDN.Algebra.OriginShift
public import CCDN.Determinant.LocalDeterminant
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import CCDN.ForMathlib.MvPolynomial

/-! Positive singular multiplicity is derived from a nonzero equation
vanishing at the origin; it is bounded by the equation's total degree. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The first nonzero homogeneous component realizes the order at the origin. -/
theorem exists_origin_multiplicity {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) (hf : f ≠ 0) (hz : eval (0 : σ → K) f = 0) :
    ∃ μ : ℕ, 0 < μ ∧ μ ≤ f.totalDegree ∧
      f ∈ idealOfVars σ K ^ μ ∧ homogeneousComponent μ f ≠ 0 := by
  classical
  have hex : ∃ n, homogeneousComponent n f ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    rw [← sum_homogeneousComponent f]
    simp_all
  let μ := Nat.find hex
  have hμ : homogeneousComponent μ f ≠ 0 := Nat.find_spec hex
  have hpow : f ∈ idealOfVars σ K ^ μ := by
    rw [mem_pow_idealOfVars_iff']
    intro e he
    have hc := congrArg (fun u : MvPolynomial σ K => u.coeff e) (not_not.mp (Nat.find_min hex he))
    simpa [coeff_homogeneousComponent] using hc
  have hpos : 0 < μ := by
    by_contra h
    have hconst : f.coeff 0 = 0 := by simpa [constantCoeff_eq] using hz
    simp_all
  have hdeg : μ ≤ f.totalDegree := by
    by_contra h
    exact hμ (homogeneousComponent_eq_zero μ f (by omega))
  exact ⟨μ, hpos, hdeg, hpow, hμ⟩

/-- Substituting affine linear polynomials does not increase total degree. -/
theorem linear_eval₂_totalDegree_le {R S σ τ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (g : σ → MvPolynomial τ S) (hg : ∀ j, (g j).totalDegree ≤ 1)
    (f : MvPolynomial σ R) :
    (eval₂Hom (C.comp φ) g f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial, RingHom.comp_apply]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  change (∏ j ∈ e.support, g j ^ e j).totalDegree ≤ f.totalDegree
  calc _ ≤ ∑ j ∈ e.support, (g j ^ e j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ j ∈ e.support, e j := by
      apply Finset.sum_le_sum
      intro j _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e j) (hg j))
    _ ≤ f.totalDegree := le_totalDegree he

/-- A reduced hypersurface point determines a positive, degree-bounded
multiplicity in every ambient dimension. -/
theorem exists_hypersurface_reduction_multiplicity {p : ℕ} [Fact p.Prime] {σ : Type*}
    (f : MvPolynomial σ ℤ) (a : σ → ℤ)
    (hf : map (Int.castRingHom (ZMod p)) f ≠ 0)
    (ha : eval₂ (Int.castRingHom (ZMod p)) (fun j => (a j : ZMod p)) f = 0) :
    ∃ μ : ℕ, 0 < μ ∧ μ ≤ f.totalDegree ∧
      map (Int.castRingHom (ZMod p)) (originShift a f) ∈ idealOfVars σ (ZMod p) ^ μ ∧
      homogeneousComponent μ (map (Int.castRingHom (ZMod p)) (originShift a f)) ≠ 0 := by
  let φ := Int.castRingHom (ZMod p)
  have hshift := originShift_map φ a f
  have hn : map φ (originShift a f) ≠ 0 := by
    rw [hshift]
    exact originShift_ne_zero _ hf
  have hz : eval (0 : σ → ZMod p) (map φ (originShift a f)) = 0 := by
    rw [hshift, eval_zero_originShift, eval_map]
    exact ha
  obtain ⟨μ, hpos, hμdeg, hpow, hμ⟩ := exists_origin_multiplicity _ hn hz
  refine ⟨μ, hpos, hμdeg.trans ((totalDegree_map_le φ _).trans ?_), hpow, hμ⟩
  apply linear_eval₂_totalDegree_le (RingHom.id ℤ) _ _ f
  intro j
  exact (totalDegree_add _ _).trans (by rw [totalDegree_C, totalDegree_X]; decide)

end
end CCDN
