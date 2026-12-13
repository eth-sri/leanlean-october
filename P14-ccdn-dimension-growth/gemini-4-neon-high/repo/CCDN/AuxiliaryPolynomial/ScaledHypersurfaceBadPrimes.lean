/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousSlice
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
import CCDN.Algebra.ScaledHypersurfaceModel
import CCDN.ForMathlib.MvPolynomial

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem hypersurfaceBadPrimeFactor_scaledHomogenize_le {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf : f ≠ 0) {p : ℕ} (hp : p.Prime) :
    hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree (p : ℤ) f) ≤
      Real.exp 1 * hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree 1 f) := by
  classical
  let d := f.totalDegree
  let Fp := scaledHomogenize d (p : ℤ) f
  let F1 := scaledHomogenize d 1 f
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hir_iff {K : Type} [Field K] (φ : ℤ →+* K) (hφp : φ p ≠ 0) :
      Irreducible (map φ Fp) ↔ Irreducible (map φ F1) := by
    rw [show map φ Fp = scaledHomogenize d (φ p) (map φ f) by simp [Fp, scaledHomogenize_map],
      show map φ F1 = scaledHomogenize d 1 (map φ f) by simp [F1, scaledHomogenize_map]]
    have hdeg : (map φ f).totalDegree ≤ d := totalDegree_map_le _ _
    have hsc : firstCoordinateScaleHom K (φ p) (scaledHomogenize d (φ p) (map φ f)) =
        C ((φ p) ^ d) * scaledHomogenize d 1 (map φ f) := by
      refine affineChart_injective_on_homogeneous
        (firstCoordinateScaleHom_homogeneous _ (scaledHomogenize_homogeneous _ _ hdeg))
        ((scaledHomogenize_homogeneous 1 _ hdeg).C_mul _) ?_
      rw [← homogeneousSlice_eq_chart_scale, homogeneousSlice_scaledHomogenize _ _ hdeg,
        map_mul, affineChart_scaledHomogenize_one]; simp [affineChart]
    have he := MulEquiv.irreducible_iff (f := firstCoordinateScale K (φ p) hφp) (x := scaledHomogenize d (φ p) (map φ f))
    change Irreducible (firstCoordinateScaleHom K (φ p) _) ↔ _ at he
    rw [hsc, irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero d hφp)).map C)] at he
    exact he.symm
  by_cases hFp : AbsolutelyIrreducible Fp
  · have hF1 : AbsolutelyIrreducible F1 := (hir_iff (Int.castRingHom (AlgebraicClosure ℚ))
      (by simpa only [Int.coe_castRingHom, Int.cast_natCast] using (show (p : AlgebraicClosure ℚ) ≠ 0 by exact_mod_cast hp.ne_zero))).mp hFp
    have hdEq : Fp.totalDegree = F1.totalDegree := by
      rw [(scaledHomogenize_homogeneous (p : ℤ) f le_rfl).totalDegree (scaledHomogenize_ne_zero d hpZ hf),
        (scaledHomogenize_homogeneous (1 : ℤ) f le_rfl).totalDegree (scaledHomogenize_ne_zero d one_ne_zero hf)]
    let S := (finite_fin_hypersurface_bad_primes Fp hFp (absolute_integer_polynomial_totalDegree_pos Fp hFp)).toFinset
    let T := (finite_fin_hypersurface_bad_primes F1 hF1 (absolute_integer_polynomial_totalDegree_pos F1 hF1)).toFinset
    have hS (q : ℕ) : q ∈ S ↔ stepanovThreshold Fp.totalDegree < q ∧ HypersurfaceBadReduction Fp q := Set.Finite.mem_toFinset _
    have hT (q : ℕ) : q ∈ T ↔ stepanovThreshold F1.totalDegree < q ∧ HypersurfaceBadReduction F1 q := Set.Finite.mem_toFinset _
    have hsub : S ⊆ insert p T := fun q hq => by
      by_cases he : q = p
      · exact Finset.mem_insert.mpr (Or.inl he)
      · refine Finset.mem_insert.mpr (Or.inr ((hT q).mpr ⟨hdEq ▸ ((hS q).mp hq).1, ?_⟩))
        have hbad := ((hS q).mp hq).2
        let : Fact q.Prime := ⟨hbad.1⟩
        have hpK : (p : AlgebraicClosure (ZMod q)) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff _ q]; exact fun h => he ((Nat.prime_dvd_prime_iff_eq hbad.1 hp).mp h)
        rw [homogeneous_hypersurfaceBadReduction_iff _ (scaledHomogenize_homogeneous _ _ le_rfl) (scaledHomogenize_ne_zero d one_ne_zero hf)]
        rw [homogeneous_hypersurfaceBadReduction_iff _ (scaledHomogenize_homogeneous _ _ le_rfl) (scaledHomogenize_ne_zero d hpZ hf)] at hbad
        exact (not_congr (hir_iff _ (by simpa using hpK))).mp hbad
    have hnn (q : ℕ) : 0 ≤ Real.log q / q := by positivity
    have hsum : (∑ q ∈ S, Real.log q / q) ≤ (∑ q ∈ T, Real.log q / q) + 1 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hnn q
      have h2 : (∑ q ∈ insert p T, Real.log q / q) ≤ (∑ q ∈ T, Real.log q / q) + Real.log p / p := by
        by_cases hm : p ∈ T
        · rw [Finset.insert_eq_of_mem hm]; exact le_add_of_nonneg_right (hnn p)
        · rw [Finset.sum_insert hm]; exact (add_comm _ _).le
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have h3 : Real.log p / p ≤ 1 := (div_le_one hpR).mpr (by linarith [Real.log_le_sub_one_of_pos hpR])
      linarith
    rw [hypersurfaceBadPrimeFactor_eq_exp Fp hFp rfl S hS, hypersurfaceBadPrimeFactor_eq_exp F1 hF1 rfl T hT, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [hypersurfaceBadPrimeFactor_eq_zero Fp hFp]
    exact mul_nonneg (Real.exp_pos _).le (hypersurfaceBadPrimeFactor_nonneg F1)

end
end CCDN
