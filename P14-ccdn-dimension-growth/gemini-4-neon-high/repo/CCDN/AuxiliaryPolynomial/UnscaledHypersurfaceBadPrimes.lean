/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
import CCDN.Algebra.HomogeneousChartIrreducible
import CCDN.Algebra.ScaledHypersurfaceModel
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma unscaledHomogenize_absolute_irreducible_iff {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (_hf : f ≠ 0) :
    AbsolutelyIrreducible (scaledHomogenize f.totalDegree 1 f) ↔ AbsolutelyIrreducible f := by
  let φ := Int.castRingHom (AlgebraicClosure ℚ)
  have hd : (map φ f).totalDegree = f.totalDegree := totalDegree_map_of_injective (RingHom.injective_int _) f
  dsimp only [AbsolutelyIrreducible]
  rw [scaledHomogenize_map, map_one]
  change Irreducible (scaledHomogenize f.totalDegree 1 (map φ f)) ↔ Irreducible (map φ f)
  constructor
  · intro hir
    have hhom := scaledHomogenize_homogeneous (1 : AlgebraicClosure ℚ) (map φ f) hd.le
    have hchart : affineChart n (scaledHomogenize f.totalDegree 1 (map φ f)) = map φ f := affineChart_scaledHomogenize_one _ _
    rw [← hchart]
    refine affineChart_irreducible_of_not_variable_dvd _ hhom hir (fun ⟨g, he⟩ => ?_)
    have hg : g ≠ 0 := fun hz => hir.ne_zero (by rw [he, hz, mul_zero])
    have hdeg := totalDegree_mul_of_isDomain (X_ne_zero (0 : Fin (n + 1))) hg
    rw [← he, totalDegree_X] at hdeg
    have hle := affineChart_totalDegree_le g
    rw [show affineChart n g = affineChart n (scaledHomogenize f.totalDegree 1 (map φ f)) by
      rw [he, map_mul, show affineChart n (X 0) = 1 by simp [affineChart], one_mul],
      hchart, hd, ← hhom.totalDegree hir.ne_zero, hdeg] at hle
    omega
  · intro hir; rw [← hd]; exact scaledHomogenize_irreducible _ hir one_ne_zero

theorem hypersurfaceBadPrimeFactor_mono_of_badReduction_imp {n m : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (g : MvPolynomial (Fin (m + 1)) ℤ)
    (hd : f.totalDegree = g.totalDegree)
    (habs : AbsolutelyIrreducible f → AbsolutelyIrreducible g)
    (hbad : ∀ q, HypersurfaceBadReduction f q → HypersurfaceBadReduction g q) :
    hypersurfaceBadPrimeFactor f ≤ hypersurfaceBadPrimeFactor g := by
  classical
  by_cases hf : AbsolutelyIrreducible f
  · have hg := habs hf
    let S := (finite_fin_hypersurface_bad_primes f hf (absolute_integer_polynomial_totalDegree_pos f hf)).toFinset
    let T := (finite_fin_hypersurface_bad_primes g hg (absolute_integer_polynomial_totalDegree_pos g hg)).toFinset
    have hS (q) : q ∈ S ↔ stepanovThreshold f.totalDegree < q ∧ HypersurfaceBadReduction f q := Set.Finite.mem_toFinset _
    have hT (q) : q ∈ T ↔ stepanovThreshold g.totalDegree < q ∧ HypersurfaceBadReduction g q := Set.Finite.mem_toFinset _
    rw [hypersurfaceBadPrimeFactor_eq_exp f hf rfl S hS, hypersurfaceBadPrimeFactor_eq_exp g hg rfl T hT]
    exact Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => (hT q).mpr ⟨hd ▸ ((hS q).mp hq).1, hbad q ((hS q).mp hq).2⟩)
      fun q hq _ => div_nonneg (Real.log_nonneg (by exact_mod_cast ((hT q).mp hq).2.1.one_le)) (Nat.cast_nonneg q))
  · rw [hypersurfaceBadPrimeFactor_eq_zero f hf]; exact hypersurfaceBadPrimeFactor_nonneg g

theorem hypersurfaceBadPrimeFactor_unscaledHomogenize_le {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f ≠ 0) :
    hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree 1 f) ≤
      hypersurfaceBadPrimeFactor f :=
  hypersurfaceBadPrimeFactor_mono_of_badReduction_imp _ _
    ((scaledHomogenize_homogeneous 1 f le_rfl).totalDegree (scaledHomogenize_ne_zero _ one_ne_zero hf))
    (unscaledHomogenize_absolute_irreducible_iff f hf).mp fun p hbad => by
      let : Fact p.Prime := ⟨hbad.1⟩
      have hnot := (homogeneous_hypersurfaceBadReduction_iff _
        (scaledHomogenize_homogeneous 1 f le_rfl) (scaledHomogenize_ne_zero _ one_ne_zero hf) p).mp hbad
      refine ⟨hbad.1, ?_⟩
      by_cases hd : (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f).totalDegree = f.totalDegree
      · exact Or.inr fun hir => hnot (by rw [scaledHomogenize_map, map_one, ← hd]; exact scaledHomogenize_irreducible _ hir one_ne_zero)
      · exact Or.inl hd

end
end CCDN
