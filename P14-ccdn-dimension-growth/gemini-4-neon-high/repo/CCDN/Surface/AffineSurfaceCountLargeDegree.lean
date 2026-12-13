/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Height.Box
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Surface.DegreeOneCount
import CCDN.Surface.TopFormSurfaceNonlinear

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def topFormSurfaceThreshold : ℕ := 16

theorem affine_surface_count_large_degree :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : MvPolynomial (Fin 3) ℤ,
      HasAbsIrreducibleTopForm f →
      topFormSurfaceThreshold ≤ f.totalDegree → ∀ B : ℝ, 1 ≤ B →
      (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
        C * (f.totalDegree : ℝ) ^ 18 * B := by
  classical
  obtain ⟨A, hA, hnonlinear⟩ := top_form_surface_nonlinear_count
  obtain ⟨C, hC, hlines⟩ := surface_degree_one_component_contribution
  let K := topFormAuxiliaryConstant 1
  have hK : 0 < K := topFormAuxiliaryConstant_pos 1
  refine ⟨A + C + K, by positivity, fun f hir hd B hB => ?_⟩
  unfold topFormSurfaceThreshold at hd
  obtain ⟨S, δ, hcomp, _, hdegree, _, houtside⟩ := hnonlinear f hir hd B hB
  let T := S.filter fun P => δ P = 1
  let L := ⋃ P ∈ T, idealZeroLocus P
  have hlineC : (count L B : ℝ) ≤ C * (f.totalDegree : ℝ) ^ 6 * B + T.card :=
    hlines f hir (by omega) B (by linarith) T
      (fun P hP => by
        obtain ⟨hPS, hone⟩ := Finset.mem_filter.mp hP
        exact ⟨(hcomp P hPS).1.isPrime, (hcomp P hPS).1.height_eq, hone ▸ (hcomp P hPS).1.degree⟩)
      (fun P hP => (hcomp P (Finset.mem_filter.mp hP).1).1.mem)
  have hcard : T.card ≤ ∑ P ∈ S, δ P :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by simpa using Finset.sum_le_sum fun P hP => show 1 ≤ δ P from (hcomp P hP).2)
  have hd1 : (1 : ℝ) ≤ f.totalDegree := by exact_mod_cast (show 1 ≤ f.totalDegree by omega)
  have hBp : B ^ (1 / (f.totalDegree : ℝ) ^ (1 / 2 : ℝ)) ≤ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB
      ((div_le_one (by positivity)).2 (Real.one_le_rpow hd1 (by norm_num)))
  have hdp : (f.totalDegree : ℝ) ^ (9 / 2 : ℝ) ≤ (f.totalDegree : ℝ) ^ 18 := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (9 / 2 : ℝ) ≤ 18)
  have hcardF : (T.card : ℝ) ≤ K * (f.totalDegree : ℝ) ^ 18 * B :=
    ((by exact_mod_cast hcard : (T.card : ℝ) ≤ _).trans hdegree).trans (by gcongr)
  have hd6 : (f.totalDegree : ℝ) ^ 6 ≤ (f.totalDegree : ℝ) ^ 18 := pow_le_pow_right₀ hd1 (by omega)
  have htot : (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
      (count (zeroLocus (map (Int.castRingHom ℚ) f) \ L) B : ℝ) + count L B := by
    exact_mod_cast (count_mono (fun x hx => by by_cases hxL : x ∈ L <;> [exact Or.inr hxL; exact Or.inl ⟨hx, hxL⟩]) le_rfl).trans
      (count_union_le _ _ B)
  have : C * (f.totalDegree : ℝ) ^ 6 * B ≤ C * (f.totalDegree : ℝ) ^ 18 * B := by gcongr
  linarith

end
end CCDN
