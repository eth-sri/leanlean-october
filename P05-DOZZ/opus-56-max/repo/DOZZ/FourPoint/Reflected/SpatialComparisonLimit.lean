module

public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {q : ℝ} (hq : 0 ≤ q)

include hq

/-- A retained guard controls inverse expectation limits even if the exhausted masses
can be infinite. Only the guard inverse moment must be integrable. -/
theorem reflected_guarded_inverse_expectation_limit (F : ℕ → Ω → ℝ≥0∞) {L : Ω → ℝ≥0∞} (G : Ω → ℝ≥0∞) (hF : ∀ n, Measurable (F n)) (hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (L ω))) (hguard : ∀ n ω, G ω ≤ F n ω) (hfinite : (∫⁻ ω, G ω^(-q) ∂P) ≠ ⊤) :
    Tendsto (fun n => ∫⁻ ω, F n ω^(-q) ∂P) atTop (𝓝 (∫⁻ ω, L ω^(-q) ∂P)) := by
  refine tendsto_lintegral_of_dominated_convergence _
    (fun n => (hF n).pow_const _) ?_ hfinite (ae_of_all P fun ω => ENNReal.continuous_rpow_const.tendsto _ |>.comp (hlim ω))
  · intro n
    exact ae_of_all P fun ω => by
      dsimp only
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (hguard ..) hq)

/-- The same guard passes both comparison directions to full masses on the original and
independent-region models. These are limits of nonnegative expectations, without taking
an unsigned difference of realizations. -/
theorem reflected_two_region_inverse_limit {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {I₀ I₁ : ℕ → A × Ω → ℝ≥0∞} {L₀ L₁ G : A × Ω → ℝ≥0∞} (hI₀ : ∀ n, Measurable (I₀ n)) (hI₁ : ∀ n, Measurable (I₁ n)) (hG : Measurable G) (hl₀ : ∀ p, Tendsto (fun n => I₀ n p) atTop (𝓝 (L₀ p))) (hl₁ : ∀ p, Tendsto (fun n => I₁ n p) atTop (𝓝 (L₁ p))) (hguard : ∀ n p, G p ≤ I₁ n p) (hfinite : (∫⁻ a, ∫⁻ ω, G (a, ω)^(-q) ∂P ∂Q) ≠ ⊤) {m : ℝ≥0∞} (hm : m ≠ ⊤) (hcmp : ∀ n,
      (∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P) ≤
        m*(∫⁻ p , (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q)
          ∂Q.prod (P.prod P)) ∧
      (∫⁻ p , (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q)
          ∂Q.prod (P.prod P)) ≤ m*(∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P)) :
    (∫⁻ p, (L₀ p+L₁ p)^(-q) ∂Q.prod P) ≤
      m*(∫⁻ p , (L₀ (p.1, p.2.1)+L₁ (p.1, p.2.2))^(-q)
        ∂Q.prod (P.prod P)) ∧
    (∫⁻ p , (L₀ (p.1, p.2.1)+L₁ (p.1, p.2.2))^(-q)
        ∂Q.prod (P.prod P)) ≤ m*(∫⁻ p, (L₀ p+L₁ p)^(-q) ∂Q.prod P) := by
  have ht₀ := reflected_guarded_inverse_expectation_limit (Q.prod P) hq (fun n p => I₀ ..+I₁ ..) G (fun n => (hI₀ n).add (hI₁ n)) (fun p => (hl₀ p).add (hl₁ p)) (fun n p => (hguard ..).trans (le_add_left le_rfl)) (by rwa [lintegral_prod _ (by fun_prop)])
  have ht₁ := reflected_guarded_inverse_expectation_limit (Q.prod (P.prod P)) hq (fun n p => I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2)) _ (fun n => ((hI₀ n).comp (by fun_prop)).add (by fun_prop)) (fun p => (hl₀ _).add (hl₁ _)) (fun n p => (hguard ..).trans (le_add_left le_rfl)) (by
      rw [lintegral_prod _
        (by fun_prop)]
      have he a : (∫⁻ p , G (a, p.2)^(-q) ∂P.prod P) =
          ∫⁻ ω, G (a, ω)^(-q) ∂P := by
        rw [lintegral_prod _
          (by fun_prop)]
        simp
      simp_rw [he]
      assumption)
  exact ⟨le_of_tendsto_of_tendsto ht₀ ((ENNReal.continuous_const_mul hm).tendsto _ |>.comp ht₁)
      (Eventually.of_forall fun n => (hcmp n).1),
    le_of_tendsto_of_tendsto ht₁ ((ENNReal.continuous_const_mul hm).tendsto _ |>.comp ht₀)
      (Eventually.of_forall fun n => (hcmp n).2)⟩

end DOZZ.Proofs
