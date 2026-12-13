/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hypersurface.GraphHyperplaneRestriction
import CCDN.Algebra.PrimitiveNormalization
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hypersurface.AffineHyperplaneSlice
import CCDN.Surface.TopFormIrreducibility
import Mathlib.Algebra.BigOperators.Field

/-! Integer equations for every parallel level of a constructed good hyperplane. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial
local notation "Qbar" => AlgebraicClosure ℚ

theorem exists_integer_model_absolute_top {n : ℕ} (f : MvPolynomial (Fin n) ℚ)
    (hir : Irreducible (map (algebraMap ℚ Qbar) (homogeneousComponent f.totalDegree f))) :
    ∃ g : MvPolynomial (Fin n) ℤ, g.totalDegree = f.totalDegree ∧
      Irreducible (map (Int.castRingHom Qbar) (homogeneousComponent g.totalDegree g)) ∧
      ∀ x : Fin n → ℤ, eval x g = 0 ↔ eval (fun i => (x i : ℚ)) f = 0 := by
  have hf : f ≠ 0 := fun hz => hir.ne_zero (by simp [hz])
  obtain ⟨g, r, _, hr, he⟩ := exists_primitive_integer_model f hf
  have hdeg := rational_scalar_model_degree hr hf he
  let φ : ℚ →+* Qbar := algebraMap ℚ Qbar
  have hφ : φ.comp (Int.castRingHom ℚ) = Int.castRingHom Qbar := by ext; simp
  have htop : map (Int.castRingHom Qbar) (homogeneousComponent g.totalDegree g) =
      C (φ r) * map φ (homogeneousComponent f.totalDegree f) := by
    rw [map_homogeneousComponent,
      show map (Int.castRingHom Qbar) g = C (φ r) * map φ f by
        simpa only [map_mul, map_C, map_map, hφ] using congrArg (map φ) he,
      homogeneousComponent_C_mul, hdeg, ← map_homogeneousComponent]
  refine ⟨g, hdeg, htop ▸ (irreducible_isUnit_mul
    ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ φ.injective).mpr hr)).map C)).mpr hir, fun x => ?_⟩
  have hh := rational_scalar_model_zero_iff hr he fun i => (x i : ℚ)
  have hq : eval (fun i => (x i : ℚ)) (map (Int.castRingHom ℚ) g) = (eval x g : ℚ) :=
    (map_eval (Int.castRingHom ℚ) x g).symm
  rw [hq, Int.cast_eq_zero] at hh; exact hh

theorem exists_integer_hyperplane_slice_models {n : ℕ}
    (f : MvPolynomial (Option (Fin n)) ℤ) (D : ℤ) (a : Fin n → ℤ) (hD : D ≠ 0)
    (hgood : Irreducible (map (algebraMap ℚ Qbar)
      (graphHyperplaneRestriction (fun i => (a i : ℚ) / D)
        (map (Int.castRingHom ℚ) (homogeneousComponent f.totalDegree f))))) :
    ∃ g : ℤ → MvPolynomial (Fin n) ℤ, ∀ k : ℤ, (g k).totalDegree = f.totalDegree ∧
      Irreducible (map (Int.castRingHom Qbar) (homogeneousComponent (g k).totalDegree (g k))) ∧
      ∀ x : Option (Fin n) → ℤ, D * x none - ∑ i, a i * x (some i) = k →
        eval x f = 0 → eval (fun i => x (some i)) (g k) = 0 := by
  classical
  let p := map (Int.castRingHom ℚ) f
  let α : Fin n → ℚ := fun i => (a i : ℚ) / D
  have hpdeg : p.totalDegree = f.totalDegree := totalDegree_map_of_injective (RingHom.injective_int _) f
  have htopir : Irreducible (map (algebraMap ℚ Qbar) (graphHyperplaneRestriction α (homogeneousComponent p.totalDegree p))) := by
    rwa [hpdeg, ← map_homogeneousComponent]
  have htop : graphHyperplaneRestriction α (homogeneousComponent p.totalDegree p) ≠ 0 :=
    fun hz => htopir.ne_zero (by rw [hz, map_zero])
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hslices (k : ℤ) : ∃ g : MvPolynomial (Fin n) ℤ, g.totalDegree = f.totalDegree ∧
      Irreducible (map (Int.castRingHom Qbar) (homogeneousComponent g.totalDegree g)) ∧
      ∀ x : Option (Fin n) → ℤ, D * x none - ∑ i, a i * x (some i) = k →
        eval x f = 0 → eval (fun i => x (some i)) g = 0 := by
    let q := affineGraphHyperplaneSlice α ((k : ℚ) / D) p
    have hqdeg := affineGraphHyperplaneSlice_degree α ((k : ℚ) / D) p htop
    obtain ⟨g, hgdeg, hgir, hgzero⟩ := exists_integer_model_absolute_top q
      (by rwa [hqdeg, affineGraphHyperplaneSlice_top])
    refine ⟨g, hgdeg.trans (hqdeg.trans hpdeg), hgir, fun x hxlevel hxf => (hgzero _).2 ?_⟩
    rw [affineGraphHyperplaneSlice_eval]
    have hlevel : (D : ℚ) * (x none : ℚ) - ∑ i, (a i : ℚ) * (x (some i) : ℚ) = k := by exact_mod_cast hxlevel
    have hin : (fun i => Option.elim i ((∑ j, α j * (x (some j) : ℚ)) + (k : ℚ) / D)
        (fun j => (x (some j) : ℚ))) = fun i => (x i : ℚ) := by
      funext i; cases i with
      | none =>
        have hsum : ∑ j, (a j : ℚ) / D * (x (some j) : ℚ) = (∑ j, (a j : ℚ) * (x (some j) : ℚ)) / D := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
        change (∑ j, (a j : ℚ) / D * (x (some j) : ℚ)) + (k : ℚ) / D = _
        rw [hsum, ← add_div, div_eq_iff hDq]; linarith
      | some _ => rfl
    rw [hin]; have hh := congrArg (Int.castRingHom ℚ) hxf; rwa [map_eval, map_zero] at hh
  choose g hg using hslices; exact ⟨g, hg⟩

end
end CCDN
