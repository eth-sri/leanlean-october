/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Surface.CurveComponents
import CCDN.Analysis.SmallDegreeSurfaceNumerics
import CCDN.Surface.DegreeOneCount
import CCDN.Surface.SmallDegreeSurfaceCurveCount

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

theorem retained_surface_curve_union_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : MvPolynomial (Fin 3) ℤ),
      HasAbsIrreducibleTopForm f →
      5 ≤ f.totalDegree →
      ∀ (S : Finset (Ideal (CoordinatePolynomial 3)))
        (δ : Ideal (CoordinatePolynomial 3) → ℕ) (A D B : ℝ),
      0 ≤ A → 0 ≤ D → 1 ≤ B →
      (∀ I ∈ S, IsSurfaceCurve (map (Int.castRingHom ℚ) f) I (δ I) ∧ 0 < δ I) →
      (∀ I ∈ S, (δ I : ℝ) ≤ D * (Real.log B + 1)) →
      (∑ I ∈ S, (δ I : ℝ)) ≤
        A * B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) * (Real.log B + 1) →
      (count (⋃ I ∈ S, idealZeroLocus I) B : ℝ) ≤
        C * ((f.totalDegree : ℝ) ^ 6 + A * (D ^ 2 * (D + 1) + 1)) * B := by
  obtain ⟨Cline, hCline, hline⟩ := surface_degree_one_component_contribution
  obtain ⟨Ccurve, hCcurve, hcurve⟩ := logarithmic_degree_curve_union_bound 1
  let Ccard := 20 * Real.exp (1 / 20 : ℝ)
  have hCcard : 0 < Ccard := by dsimp only [Ccard]; positivity
  refine ⟨Cline + Ccurve + Ccard, by positivity, fun f hir hd S δ A D B hA hD hB hS hcap hbudget => ?_⟩
  let lines := S.filter fun I => δ I = 1
  let curves := S.filter fun I => 2 ≤ δ I
  have hlineC := hline f hir (by omega) B (by linarith) lines
    (fun I hI => by
      obtain ⟨hIS, hδ⟩ := mem_filter.mp hI
      exact ⟨(hS I hIS).1.isPrime, (hS I hIS).1.height_eq, hδ ▸ (hS I hIS).1.degree⟩)
    (fun I hI => (hS I (mem_filter.mp hI).1).1.mem)
  have hcurveC := hcurve curves δ f.totalDegree hd A D B hA hD hB
    (fun I hI => by
      obtain ⟨hIS, hδ⟩ := mem_filter.mp hI
      exact ⟨(hS I hIS).1.isPrime, hδ, (hS I hIS).1.degree⟩)
    (fun I hI => hcap I (mem_filter.mp hI).1)
    (by rw [pow_one]; exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans hbudget)
  have hcard : (lines.card : ℝ) ≤ A * Ccard * B := by
    have h1 : (lines.card : ℝ) ≤ ∑ I ∈ S, (δ I : ℝ) := calc
      _ ≤ (S.card : ℝ) := by exact_mod_cast card_le_card (filter_subset _ S)
      _ = ∑ _I ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun I hI => by exact_mod_cast (hS I hI).2
    have h2 : B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) * (Real.log B + 1) ≤ Ccard * B := calc
      _ ≤ B ^ (1 / Real.sqrt (f.totalDegree : ℝ) + 1 / 2) * (Real.log B + 1) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by linarith [Real.log_nonneg hB])
      _ ≤ _ := by
          have hh := surface_nonlinear_polylog_weight hd 1 hB
          norm_num only [Nat.factorial, Nat.cast_one, pow_one, div_one] at hh; convert hh using 1
    exact (h1.trans hbudget).trans (by simpa [mul_assoc, Ccard] using mul_le_mul_of_nonneg_left h2 hA)
  have hsub : (⋃ I ∈ S, idealZeroLocus I) ⊆
      (⋃ I ∈ lines, idealZeroLocus I) ∪ ⋃ I ∈ curves, idealZeroLocus I := by
    rintro x hx; obtain ⟨I, hxI⟩ := Set.mem_iUnion.mp hx; obtain ⟨hIS, hxI⟩ := Set.mem_iUnion.mp hxI
    by_cases hδ : δ I = 1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hIS, hδ⟩, hxI⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hIS, by have := (hS I hIS).2; omega⟩, hxI⟩⟩)
  have hcnt : (count (⋃ I ∈ S, idealZeroLocus I) B : ℝ) ≤
      (count (⋃ I ∈ lines, idealZeroLocus I) B : ℝ) + count (⋃ I ∈ curves, idealZeroLocus I) B := by
    exact_mod_cast (count_mono hsub le_rfl).trans (count_union_le _ _ B)
  have : 0 ≤ A * D ^ 2 * (D + 1) * B := by positivity
  nlinarith [show 0 ≤ (f.totalDegree : ℝ) ^ 6 * B by positivity, show 0 ≤ A * B by positivity]

end
end CCDN
