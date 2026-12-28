module

public import DOZZ.FourPoint.Reflected.GlobalCompactMassComparison
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Reflected.SpatialComparisonLimit
public import DOZZ.FourPoint.Reflected.SpatialCutoffs
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Reflected.WeightedSpatialLimit
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.TwoRootedDomination
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

theorem reflected_full_spatial_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) {γ α₁ α₂ α₃ : ℝ} {z : ℂ} {N : Ω → Measure ℂ} (hNm : Measurable N) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
      (fun ω => (N ω).restrict (originLateralChart ρ))) {Q : Measure TwoSidedPath} [IsProbabilityMeasure Q] {U₀ U₁ : Set ℂ} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hroot₀ : U₀ ⊆ ({0, 1})ᶜ) (hroot₁ : U₁ ⊆ ({0, 1})ᶜ) {A : Set ℂ} (hA : MeasurableSet A) (hU₀A : U₀ ⊆ A) (hU₁A : U₁ ⊆ Aᶜ) {R r η : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1/2) (hr : 0 < r) (hη : 0 < η) (hn₀ : ∀ x ∈ U₀, ‖x‖ ≤ R*r) (hn₁ : ∀ x ∈ U₁, r ≤ ‖x‖) (hD : Metric.closedBall 3 (1/8) ⊆ U₁) {q : ℝ} (hq : 0 < q) (hguard : (∫⁻ a, ∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω)^(-q) ∂P ∂Q) ≠ ⊤) :
    let J := fun U p => ∫⁻ x in U,
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    (∫⁻ p, (J U₀ p+J U₁ p)^(-q) ∂Q.prod P) ≤
      m*(∫⁻ p ,
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ∧
    (∫⁻ p ,
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ≤
      m*(∫⁻ p, (J U₀ p+J U₁ p)^(-q) ∂Q.prod P) := by
  let _  := hX.1
  let k := gammaHalfKernel γ α₁ α₂ α₃ z
  have hk  := gammaHalfKernel_measurable γ z α₁ α₂ α₃
  have hkn  := gammaHalfKernel_nonneg γ α₁ α₂ α₃ z
  let D := Metric.closedBall (3 : ℂ) (1/8)
  obtain ⟨g₀, _, hgc₀, hgU₀, hgn₀, hlim₀⟩ := reflected_open_weighted_mass_approximation    hU₀ ((reflected_spatial_kernel_continuousOn γ α₁ α₂ α₃ z).mono hroot₀) isCompact_empty (empty_subset _) hk hkn
  obtain ⟨g₁, hgD, hgc₁, hgU₁, hgn₁, hlim₁⟩ := reflected_open_weighted_mass_approximation    hU₁ ((reflected_spatial_kernel_continuousOn γ α₁ α₂ α₃ z).mono hroot₁) (isCompact_closedBall ..) hD hk hkn
  let W (p : TwoSidedPath × ℂ) := ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 p.2)
  have hW  := (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal
  have hU₀0 : U₀ ⊆ ({0})ᶜ := fun x hx => by
    grind
  have hU₁0 : U₁ ⊆ ({0})ᶜ := fun x hx => by
    grind
  let I₀ (n : ℕ) (p : TwoSidedPath × Ω) := ∫⁻ x in U₀, ENNReal.ofReal (g₀ n x)*W (p.1, x) ∂N p.2
  let I₁ (n : ℕ) (p : TwoSidedPath × Ω) := ∫⁻ x in U₁, ENNReal.ofReal (g₁ n x)*W (p.1, x) ∂N p.2
  let L₀ (p : TwoSidedPath × Ω) := ∫⁻ x in U₀,
ENNReal.ofReal (k x)*W (p.1, x) ∂N p.2
  let L₁ (p : TwoSidedPath × Ω) := ∫⁻ x in U₁,
ENNReal.ofReal (k x)*W (p.1, x) ∂N p.2
  let G (p : TwoSidedPath × Ω) := ∫⁻ x in D,
ENNReal.ofReal (k x)*W (p.1, x) ∂N p.2
  have hi₀ (n : ℕ)  := reflected_chart_parameter_mass_measurable  (N := N) hU₀ hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₀0)) (((g₀ n).continuous.measurable.ennreal_ofReal.comp measurable_snd).mul hW)
  have hi₁ (n : ℕ) : Measurable (I₁ n) := reflected_chart_parameter_mass_measurable (U := U₁) (N := N) hU₁ hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₁0)) (((g₁ n).continuous.measurable.ennreal_ofReal.comp measurable_snd).mul hW)
  have hl₀ p : Tendsto (fun n => I₀ n p) atTop (𝓝 (L₀ p)) :=
    reflected_global_spatial_mass_limit (U := U₀) (w := k) (g := g₀) γ _ hU₀.measurableSet p.1 hk hgU₀ hlim₀
  have hl₁ p : Tendsto (fun n => I₁ n p) atTop (𝓝 (L₁ p)) :=
    reflected_global_spatial_mass_limit (U := U₁) (w := k) (g := g₁) γ _ hU₁.measurableSet p.1 hk hgU₁ hlim₁
  have hgl n p : G p ≤ I₁ n p := by
    change (∫⁻ x in D, ENNReal.ofReal _*W _ ∂N p.2) ≤
      ∫⁻ x in U₁, ENNReal.ofReal _*W _ ∂N p.2
    rw [show (∫⁻ x in D, ENNReal.ofReal _*W _ ∂N p.2) =
        ∫⁻ x in D, ENNReal.ofReal (g₁ n x)*W (p.1, x) ∂N p.2 by
        apply setLIntegral_congr_fun measurableSet_closedBall
        intro x hx
        grind]
    gcongr
  let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
  have hcmp n :
      (∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P) ≤
        m*(∫⁻ p ,
          (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ∧
      (∫⁻ p ,
          (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ≤
        m*(∫⁻ p, (I₀ n p+I₁ n p)^(-q) ∂Q.prod P) := by
    let K := tsupport (g₀ n : ℂ → ℝ) ∪ tsupport (g₁ n : ℂ → ℝ)
    have hK : IsCompact K := (hgc₀ n).union (hgc₁ n)
    have hK0  := union_subset
      ((hgU₀ n).trans hU₀0) ((hgU₁ n).trans hU₁0)
    have hmono : Monotone _ :=
      fun _ _ h => originLateralChart_antitone _ (originLateralChartRadius_antitone h)
    obtain ⟨j, hKj⟩ := hK.elim_directed_cover
      _
      (fun j => isOpen_originLateralChart _) (by rwa [originLateralChart_exhaustion]) hmono.directed_le
    have hb a := reflected_global_compact_mass_comparison               hX hc hm (originLateralChartRadius_pos j) (hNa _ (originLateralChartRadius_pos j)) hK hKj (fun ω => hfin ω K hK hK0) hA hR0 hR hr hη (by grind) (by grind) (hgn₀ n) (hgn₁ n) subset_union_left subset_union_right ((hgU₀ n).trans hU₀A) ((hgU₁ n).trans hU₁A) hq a
    have he₀ a ω :
        (∫⁻ x in K, ENNReal.ofReal _*W (a, x) ∂N ω) = I₀ n (a, ω) := (reflected_supported_test_lintegral   _ hK.measurableSet subset_union_left).trans
                                                                        (reflected_supported_test_lintegral   _ hU₀.measurableSet (hgU₀ n)).symm
    have he₁ a ω :
        (∫⁻ x in K, ENNReal.ofReal _*W (a, x) ∂N ω) = I₁ n (a, ω) := (reflected_supported_test_lintegral   _ hK.measurableSet subset_union_right).trans
                                                                        (reflected_supported_test_lintegral   _ hU₁.measurableSet (hgU₁ n)).symm
    dsimp only at hb
    dsimp only [W] at he₀ he₁
    simp_rw [he₀, he₁] at hb
    have hO : Measurable (fun p => (I₀ ..+_)^(-q)) := ((hi₀ n).add (hi₁ n)).pow_const _
    have hC : Measurable (fun p : TwoSidedPath × (Ω × Ω) =>
        (I₀ n (p.1, p.2.1)+I₁ n (p.1, p.2.2))^(-q)) :=
      (((hi₀ n).comp (by fun_prop)).add
        (by fun_prop)).pow_const _
    rw [lintegral_prod _ hO.aemeasurable, lintegral_prod _ hC.aemeasurable]
    exact ⟨(lintegral_mono fun a => (hb a).1).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top), (lintegral_mono fun a => (hb a).2).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)⟩
  exact reflected_two_region_inverse_limit         P hq.le hi₀ hi₁ (by
      have he (a : TwoSidedPath) (μ : Measure ℂ) :
          (∫⁻ x in U₁, D.indicator (fun x => ENNReal.ofReal (k x)*W (a, x)) x ∂μ) =
          ∫⁻ x in D, ENNReal.ofReal (k x)*W (a, x) ∂μ := by
        rw [setLIntegral_indicator measurableSet_closedBall, inter_eq_left.mpr hD]
      simpa only [he] using (reflected_chart_parameter_mass_measurable (U := U₁) (N := N) (F := fun p => D.indicator (fun x => ENNReal.ofReal (k x)*W (p.1, x)) p.2) hU₁ hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₁0)) (((hk.ennreal_ofReal.comp measurable_snd).mul hW).indicator
                      (measurableSet_closedBall.preimage measurable_snd)))) hl₀ hl₁ hgl hguard ENNReal.ofReal_ne_top hcmp

end DOZZ.Proofs
