module

public import DOZZ.FourPoint.Reflected.CopiedRadialPlane
import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.FourPoint.Reflected.LateralCompactLimit
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

/-- A compact chart test uses the true unclamped radial factor against the global measure. -/
theorem reflected_global_radial_test_integral {ρ : ℝ} (γ : ℝ) (hρ : 0 < ρ) (a : TwoSidedPath) {f : BoundedContinuousFunction ℂ ℝ} (hfU : tsupport f ⊆ originLateralChart ρ) {μ : Measure ℂ} :
     ∫ x, f x*originRadialReinsertionWeight ρ γ a x ∂μ.restrict (originLateralChart ρ)  =
      ∫ x, f x*reflected_global_reinsertionWeight γ a x ∂μ := by
  have hz (x : ℂ) (hx : x ∉ originLateralChart ρ)  :=
    image_eq_zero_of_notMem_tsupport fun hs => hx (hfU hs)
  rw [show  ∫ x, f x*originRadialReinsertionWeight ..
      ∂μ.restrict _  =
      ∫ x, f x*originRadialReinsertionWeight .. ∂μ by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      grind]
  apply integral_congr_ae
  exact ae_of_all μ fun x => by
    dsimp only
    by_cases hx : x ∈ originLateralChart ρ
    · rw [show reflected_global_reinsertionWeight γ a x = originRadialReinsertionWeight ρ γ a x by
          rw [reflected_global_reinsertionWeight, ite_eq_right (ne_of_gt (lt_trans (by positivity) hx)),
            originRadialReinsertionWeight_chart_eq γ hρ a hx]]
    grind

/-- Both limiting compact comparisons apply to the global carrier, with the unclamped
radial path weights and the exact common-Gaussian factor. -/
theorem reflected_global_compact_chaos_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) {ρ γ : ℝ} (hρ : 0 < ρ) {N : Ω → Measure ℂ} (hN : IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
      (originLateralCircleRegularization Xc ρ) γ (fun ω => (N ω).restrict (originLateralChart ρ))) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ) {A : Set ℂ} (hA : MeasurableSet A) {R r η : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1/2) (hr : 0 < r) (hη : 0 < η) (hinner : ∀ x ∈ K, x ∈ A → ‖x‖ ≤ R*r) (houter : ∀ x ∈ K, x ∉ A → r ≤ ‖x‖) {f₀ f₁ : BoundedContinuousFunction ℂ ℝ} (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₀K : tsupport (f₀ : ℂ → ℝ) ⊆ K) (hf₁K : tsupport (f₁ : ℂ → ℝ) ⊆ K) (hf₀A : tsupport (f₀ : ℂ → ℝ) ⊆ A) (hf₁A : tsupport (f₁ : ℂ → ℝ) ⊆ Aᶜ) {q : ℝ} (hq : 0 < q) :
    let W := reflected_global_reinsertionWeight γ
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    ∀ a : TwoSidedPath,
      (∫⁻ ω, ENNReal.ofReal (∫ x, (f₀ x+f₁ x)*W a x ∂N ω)^(-q) ∂P) ≤
        m*(∫⁻ ω : Ω × Ω, ENNReal.ofReal
          ((∫ x, f₀ x*W a x ∂N ω.1)+(∫ x, f₁ x*W a x ∂N ω.2))^(-q) ∂P.prod P) ∧
      (∫⁻ ω : Ω × Ω, ENNReal.ofReal
          ((∫ x, f₀ x*W a x ∂N ω.1)+(∫ x, f₁ x*W a x ∂N ω.2))^(-q) ∂P.prod P) ≤
        m*(∫⁻ ω, ENNReal.ofReal (∫ x, (f₀ x+f₁ x)*W a x ∂N ω)^(-q) ∂P) := by
  have hfc₀ : HasCompactSupport _ :=
    hK.of_isClosed_subset (isClosed_tsupport _) hf₀K
  have hfc₁ : HasCompactSupport _ :=
    hK.of_isClosed_subset (isClosed_tsupport _) hf₁K
  dsimp only
  intro a
  have hb := reflected_lateral_compact_chaos_comparison hK γ hq hX hc hm hρ hN hKU hA hR0 hR hr hη hinner houter (fun x => mul_nonneg (hf₀ x) (Real.exp_pos _).le) (fun x => mul_nonneg (hf₁ x) (Real.exp_pos _).le) ((tsupport_originRadialWeightedTest_subset γ hρ f₀ hfc₀ a).trans hf₀K) ((tsupport_originRadialWeightedTest_subset γ hρ f₁ hfc₁ a).trans hf₁K) ((tsupport_originRadialWeightedTest_subset γ hρ f₀ hfc₀ a).trans hf₀A) ((tsupport_originRadialWeightedTest_subset γ hρ f₁ hfc₁ a).trans hf₁A)
  simp only [originRadialWeightedTest_apply, BoundedContinuousFunction.add_apply, ← add_mul] at hb
  have hsum (μ : Measure ℂ) :
      (∫ x, (f₀ x+f₁ x)*originRadialReinsertionWeight ρ γ a x
        ∂μ.restrict (originLateralChart ρ)) =
        ∫ x, (f₀ x+f₁ x)*reflected_global_reinsertionWeight γ a x ∂μ := by
    exact reflected_global_radial_test_integral (f := f₀ + f₁) γ hρ a ((tsupport_add (f := (f₀ : ℂ → ℝ)) (g := (f₁ : ℂ → ℝ))).trans
                                                                    ((union_subset hf₀K hf₁K).trans hKU))
  simpa only [hsum, reflected_global_radial_test_integral γ hρ a (hf₀K.trans hKU), reflected_global_radial_test_integral γ hρ a (hf₁K.trans hKU)] using hb

end DOZZ.Proofs
