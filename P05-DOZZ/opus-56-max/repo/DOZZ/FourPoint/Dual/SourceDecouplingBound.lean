module

public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Dual.OuterInverseGuard
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.FourPoint.Reflected.GlobalCompactMassComparison
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.FourPoint.Reflected.SpatialComparisonLimit
public import DOZZ.FourPoint.Reflected.SpatialCutoffs
public import DOZZ.FourPoint.Reflected.WeightedSpatialLimit
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Reflected.CopiedRadialPlane
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
import Mathlib.Tactic

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
  (hX : IsEquatorGFF P X) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
  (hc : IsCircleAverage P X Xc) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
  (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (α₁ : ℝ) {U₀ : Set ℂ} {M : Ω → Measure ℂ} {U₁ : Set ℂ}
  (hU₀ : IsOpen U₀) (α₂ : ℝ) (hM : IsGMCOf P X γ M) (hU₁ : IsOpen U₁) (z : ℂ) (hz : ‖z‖ ≤ 1)
  (hroot₀ : U₀ ⊆ ({0, 1} : Set ℂ)ᶜ) (hroot₁ : U₁ ⊆ ({0, 1} : Set ℂ)ᶜ) (α₃ : ℝ) {A : Set ℂ}
  (hA : MeasurableSet A) (hU₀A : U₀ ⊆ A) (hU₁A : U₁ ⊆ Aᶜ) {R r η : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1/2)
  (hr : 0 < r) (hη : 0 < η) (hn₀ : ∀ x ∈ U₀, ‖x‖ ≤ R*r) (hn₁ : ∀ x ∈ U₁, r ≤ ‖x‖) {q : ℝ}
  (hD : Metric.closedBall (3 : ℂ) (1/8) ⊆ U₁) (hq : 0 < q)

/-- The integration-point kernel is continuous away from its two singular roots; its moving
insertion has a nonnegative exponent and does not need to be excluded. -/
theorem dual_kernel_continuousOn :
    ContinuousOn (dualFusionKernel γ α₁ α₂ α₃ z)  {0, 1} ᶜ := by
  intro x hx
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hx (by grind)
  have h1 : 0 < ‖x-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx (by grind))
  exact (((((continuous_id.sub continuous_const).norm.continuousAt).rpow_const
             (by simp)).mul ((show Continuous normPlus by unfold normPlus; fun_prop).continuousAt.rpow_const (Or.inl (show 0 < normPlus x by unfold normPlus; positivity).ne'))).div
    ((continuous_norm.continuousAt.rpow_const (Or.inl h0.ne')).mul (((continuous_id.sub continuous_const).norm.continuousAt).rpow_const (Or.inl h1.ne'))) (mul_ne_zero (by positivity)
      (by positivity))).continuousWithinAt

include hX hγ hγ₂ hM in
/-- The compact guard inverse moment is finite for every nonnegative order, uniformly for
moving roots in the unit disk, directly from the ball moment bound. -/
theorem dual_spatial_guard_inverse_uniform (hq : 0 ≤ q) : ∃ C , 0 < C ∧ ∀ z , ‖z‖ ≤ 1 →
     ∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P  ≤ ENNReal.ofReal C := by
  let w  := (2 : ℝ)^(-∑ i : Fin 3, |γ* ![-2/γ, α₁, α₂]  i|)*
    (4 : ℝ)^(-|γ*α₃|)
  obtain ⟨C, hC, hb⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
  refine ⟨w^(-q)*(C*(1/8)^(γ*Q γ* -q -γ^2*(-q)^2/2)), by positivity, ?_⟩
  intro z hz
  have hpoint ω :
      (∫⁻ x in Metric.closedBall (3 : ℂ) (1/8),
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
      ENNReal.ofReal (w^(-q))*M ω (Metric.ball (3 : ℂ) (1/8))^(-q) := by
    have hl : ENNReal.ofReal ((2 : ℝ)^(-∑ i : Fin 3, |γ* ![-2/γ, α₁, α₂]  i|)* (4 : ℝ)^(-|γ*α₃|))*(M ω) (Metric.ball (3 : ℂ) (1/8)) ≤ ∫⁻ x in Metric.closedBall (3 : ℂ) (1/8), ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂ M ω  := by
        let D := Metric.closedBall (3 : ℂ) (1/8)
        have hn y (hy : ‖y‖ ≤ 1) : y ∉ D := by
          intro hd
          have hh := norm_sub_norm_le (3 : ℂ) y
          rw [show ‖(3 : ℂ)‖ = 3 by norm_num, norm_sub_rev] at hh
          grind [Metric.mem_closedBall, dist_eq_norm]
        have ha y (hy : ‖y‖ ≤ 1) : ((M ω).restrict D) {y} = 0 := by
          simp_all
        have hl := coulombMass_fixed_disk_lower γ ((M ω).restrict D) α₃ ![-2/γ, α₁, α₂] ![z, 0, 1] (by
            intro i
            fin_cases i
            · assumption
            · simp
            simp)
        rw [Measure.restrict_apply measurableSet_ball,
          inter_eq_left.mpr Metric.ball_subset_closedBall, ← dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ.ne' z (ha 0 (by simp)) (ha 1 (by simp)) (ha z hz)] at hl
        assumption
    have hanti : (∫⁻ x in Metric.closedBall (3 : ℂ) (1/8),
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
        (ENNReal.ofReal w*M ω (Metric.ball (3 : ℂ) (1/8)))^(-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
        let _ := hM.1 ω
        simp),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
  exact ((lintegral_mono hpoint).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)

include hX hm hc hU₀ hU₁ hroot₀ hroot₁ hA hU₀A hU₁A hR0 hR hr hη hn₀ hn₁ hD hq

theorem dual_full_spatial_comparison {N : Ω → Measure ℂ} (hNm : Measurable N) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
      (fun ω => (N ω).restrict (originLateralChart ρ))) {Q : Measure TwoSidedPath} [IsProbabilityMeasure Q] (hguard : (∫⁻ a, ∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω)^(-q) ∂P ∂Q) ≠ ⊤) :
    let J := fun U p => ∫⁻ x in U,
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    (∫⁻ p, (J U₀ p+J U₁ p)^(-q) ∂Q.prod P) ≤
      m*(∫⁻ p ,
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ∧
    (∫⁻ p ,
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂Q.prod (P.prod P)) ≤
      m*(∫⁻ p, (J U₀ p+J U₁ p)^(-q) ∂Q.prod P) := by
  let _  := hX.1
  let k := dualFusionKernel γ α₁ α₂ α₃ z
  have hk  := dual_kernel_measurable γ α₁ α₂ α₃ z
  have hkn  := dual_kernel_nonneg γ α₁ α₂ α₃ z
  let D := Metric.closedBall (3 : ℂ) (1/8)
  obtain ⟨g₀, _, hgc₀, hgU₀, hgn₀, hlim₀⟩ := reflected_open_weighted_mass_approximation    hU₀ ((dual_kernel_continuousOn γ α₁ α₂ z α₃).mono hroot₀) isCompact_empty (empty_subset _) hk hkn
  obtain ⟨g₁, hgD, hgc₁, hgU₁, hgn₁, hlim₁⟩ := reflected_open_weighted_mass_approximation    hU₁ ((dual_kernel_continuousOn γ α₁ α₂ z α₃).mono hroot₁) (isCompact_closedBall ..) hD hk hkn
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
  have hi₀ (n : ℕ)  := reflected_chart_parameter_mass_measurable   hU₀ hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₀0)) (((g₀ n).continuous.measurable.ennreal_ofReal.comp measurable_snd).mul hW)
  have hi₁ (n : ℕ) : Measurable (I₁ n) := reflected_chart_parameter_mass_measurable   hU₁ hNm (fun ω K hK hKU => hfin ω K hK (hKU.trans hU₁0)) (((g₁ n).continuous.measurable.ennreal_ofReal.comp measurable_snd).mul hW)
  have hl₀ p : Tendsto (fun n => I₀ n p) atTop (𝓝 (L₀ p)) :=
    reflected_global_spatial_mass_limit  (w := k) (g := g₀) γ _ hU₀.measurableSet p.1 hk hgU₀ hlim₀
  have hl₁ p : Tendsto (fun n => I₁ n p) atTop (𝓝 (L₁ p)) :=
    reflected_global_spatial_mass_limit (U := U₁) (w := k) (g := g₁) γ _ hU₁.measurableSet p.1 hk hgU₁ hlim₁
  have hgl n p : G p ≤ I₁ n p := by
    change (∫⁻ x in D, _ ∂_) ≤
      ∫⁻ x in U₁, _ ∂_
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
    have hb a := reflected_global_compact_mass_comparison            hX hc hm (originLateralChartRadius_pos j) (hNa _ (originLateralChartRadius_pos j)) hK hKj (fun ω => hfin ω K hK hK0) hA hR0 hR hr hη (by grind) (by grind) (hgn₀ n) (hgn₁ n) subset_union_left subset_union_right ((hgU₀ n).trans hU₀A) ((hgU₁ n).trans hU₁A) hq a
    have he₀ a ω :
        (∫⁻ x in K, _*W (a, x) ∂N ω) = I₀ n (a, ω) := (reflected_supported_test_lintegral  _ hK.measurableSet subset_union_left).trans
                                                                        (reflected_supported_test_lintegral  _ hU₀.measurableSet (hgU₀ n)).symm
    have he₁ a ω :
        (∫⁻ x in K, _*W (a, x) ∂N ω) = I₁ n (a, ω) := (reflected_supported_test_lintegral (U := K) _ hK.measurableSet subset_union_right).trans
                                                                        (reflected_supported_test_lintegral (U := U₁) _ hU₁.measurableSet (hgU₁ n)).symm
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

include hγ hγ₂ hM hcont hz

/-- Conditional comparison on the full inner and outer regions for the supplied GMC.
The global carrier, its actual radial removal identity, and its independence are constructed;
the guard inverse bound follows from the source ball moments. -/
theorem dual_source_full_lateral_comparison :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity
        (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      let J := fun U p => ∫⁻ x in U,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
      let original := ∫⁻ ω,
        ( ∫⁻ x in U₀, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω +
          ∫⁻ x in U₁, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω )^(-q) ∂P
      let copied := ∫⁻ p ,
        (J U₀ (p.1, p.2.1)+J U₁ (p.1, p.2.2))^(-q) ∂(P.map (originRadialPath Xc)).prod (P.prod P)
      let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
      original ≤ m*copied ∧ copied ≤ m*original := by
  let _  := hX.1
  let Ar := originRadialPath Xc
  let Qr := P.map Ar
  let _ : IsProbabilityMeasure Qr := inferInstance
  obtain ⟨N, hN, hi, hfin, heq, hNa, hwhole⟩ := reflected_copied_radial_plane_observable  (X := X) (Xc := Xc) (γ := γ)  hX hc hm hcont hγ hγ₂ hM
  have hb := dual_full_spatial_comparison       (U₁ := U₁) (A := A) (R := R) (r := r) (η := η) (q := q) hX hm hc γ α₁ hU₀ α₂ hU₁ z hroot₀ hroot₁ α₃ hA hU₀A hU₁A hR0 hR hr hη hn₀ hn₁ hD hq hN hfin hNa (show  ∫⁻ a, ∫⁻ ω, (∫⁻ x in Metric.closedBall _ _, ENNReal.ofReal _* ENNReal.ofReal _ ∂N ω)^(-q) ∂P ∂P.map _  < ⊤ by
      let _  := hX.1
      let D := Metric.closedBall (3 : ℂ) (1/8)
      let k (x : ℂ) := ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
      have hk  := (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
      have hD0 : D ⊆ ({0})ᶜ := by
        intro x hx hx0
        subst x
        norm_num [D] at hx
      have he (μ : Measure ℂ) :  ∫⁻ x in ({0})ᶜ, D.indicator k x ∂μ  =
          ∫⁻ x in D, k x ∂μ := by
        rw [setLIntegral_indicator measurableSet_closedBall, inter_eq_left.mpr hD0]
      have hw (a : TwoSidedPath) (μ : Measure ℂ) :
           ∫⁻ x in ({0})ᶜ, D.indicator k x*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ  =
          ∫⁻ x in D, k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
        rw [show (fun x => D.indicator ..*ENNReal.ofReal _) =
            D.indicator  fun x => k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)  by
            funext x
            by_cases hx : x ∈ D <;> simp [hx], setLIntegral_indicator measurableSet_closedBall, inter_eq_left.mpr hD0]
      have hL := hwhole (D.indicator k) (hk.indicator measurableSet_closedBall)
        _ (measurable_snd.pow_const (-q))
      have hI := reflected_global_mass_iterated (P := P) (N := N) (f := D.indicator k) γ (originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont) (-q) hN hfin (hk.indicator measurableSet_closedBall)
      simp only [he, hw] at hL hI
      rw [← hI, ← hL]
      obtain ⟨C, _, hb⟩ := dual_spatial_guard_inverse_uniform (P := P) (X := X) (M := M) (q := q) hX γ hγ hγ₂ α₁ α₂ hM α₃ hq.le
      exact (hb z hz).trans_lt ENNReal.ofReal_lt_top).ne
  let k (x : ℂ) := ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
  have hk : Measurable k := (dual_kernel_measurable ..).ennreal_ofReal
  let U := U₀ ∪ U₁
  have hU : MeasurableSet U := hU₀.measurableSet.union hU₁.measurableSet
  have hU0 : U ⊆ ({0} : Set ℂ)ᶜ := by
    grind
  have hdis : Disjoint U₀ U₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ =>
    hU₁A hx₁ (hU₀A hx₀)
  have hsource (μ : Measure ℂ) :  ∫⁻ x in ({0} : Set ℂ)ᶜ, U.indicator k x ∂μ  =
       ∫⁻ x in U₀, k x ∂μ + ∫⁻ x in U₁, k x ∂μ  := by
    rw [setLIntegral_indicator hU, inter_eq_left.mpr hU0]
    exact lintegral_union hU₁.measurableSet hdis
  let W (p : TwoSidedPath × ℂ) := ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 p.2)
  have hcopied (a : TwoSidedPath) (μ : Measure ℂ) :
       ∫⁻ x in ({0} : Set ℂ)ᶜ, U.indicator k x*W (a, x) ∂μ  =
       ∫⁻ x in U₀, k x*W (a, x) ∂μ + ∫⁻ x in U₁, k x*W (a, x) ∂μ  := by
    rw [show (fun x => U.indicator ..*W _) = U.indicator  fun x => k x*W (a, x)  by
        funext x
        by_cases hx : x ∈ U <;> simp [hx], setLIntegral_indicator hU, inter_eq_left.mpr hU0]
    exact lintegral_union hU₁.measurableSet hdis
  have hlaw := hwhole _ (hk.indicator hU)
    _ (measurable_snd.pow_const (-q))
  have hit := reflected_global_mass_iterated (P := P) (A := Ar) (N := N) γ (originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont) (-q) hN hfin (hk.indicator hU)
  dsimp only [W] at hcopied
  simp only [hsource, hcopied] at hlaw hit
  have hprod := lintegral_prod
    _
    (show Measurable  fun p : TwoSidedPath × Ω =>
      ( ∫⁻ x in U₀, k x*W (p.1, x) ∂N p.2 + ∫⁻ x in U₁, k x*W (p.1, x) ∂N p.2 )^(-q)  by simpa only [W, hcopied] using (reflected_chart_parameter_mass_measurable (N := N) (F := fun p => U.indicator k p.2*W p) (by simp) hN hfin (((hk.indicator hU).comp measurable_snd).mul (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)).pow_const _).aemeasurable (μ := Qr) (ν := P)
  grind

omit hU₀ hU₁ hroot₀ hroot₁ hA hU₀A hU₁A hR0 hR hη hn₀ hn₁ hD

/-- The full source comparison on the literal separated disk and exterior has an explicit
factor tending to one with their relative radius. -/
theorem dual_source_separated_regions_comparison {s : ℝ} (hs : 0 < s) (hr1 : r ≤ 1) (hsep : s/r ≤ 1/2) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity
        (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      let J := fun U p => ∫⁻ x in U,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
      let original := ∫⁻ ω,
        ( ∫⁻ x in reflected_innerRegion s, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω +
          ∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω )^(-q) ∂P
      let copied := ∫⁻ p ,
        (J (reflected_innerRegion s) (p.1, p.2.1)+J (reflected_outerRegion r) (p.1, p.2.2))^(-q) ∂(P.map (originRadialPath Xc)).prod (P.prod P)
      let m := ENNReal.ofReal (Real.exp (γ^2*(3*(s/r))/2*(q^2+q)))
      original ≤ m*copied ∧ copied ≤ m*original := by
  obtain ⟨hU₀, hU₁, hroot₀, hroot₁, hpart₀, hpart₁, hn₀, hn₁, hD⟩ :=
    reflected_separated_region_geometry s hs hr hr1 hsep
  have hb := dual_source_full_lateral_comparison hX hm hc hcont γ hγ hγ₂ α₁ hU₀ α₂ hM hU₁ z hz hroot₀ hroot₁ α₃ Metric.isOpen_ball.measurableSet hpart₀ hpart₁ (by positivity) hsep hr (div_pos hs hr) hn₀ hn₁ hD hq
  grind

omit hX hγ hγ₂ hM hm hc hr hq hcont hz

/-- Two multiplicative comparisons, with one bounded expectation, give a signed real error
linear in their small Gaussian correction exponent. Both expectations are proved finite. -/
theorem dual_lateral_comparison_real_bound {a b : ℝ≥0∞} {t C : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hC : 0 ≤ C) (ha : a ≤ ENNReal.ofReal C) (hab : a ≤ ENNReal.ofReal (Real.exp t)*b) (hba : b ≤ ENNReal.ofReal (Real.exp t)*a) :
    |a.toReal-b.toReal| ≤  2*Real.exp 1*C *t := by
  have haFin  := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hbFin  := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top haFin) hba
  have hxy : a.toReal ≤ Real.exp t*b.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbFin) hab
  have hyx : b.toReal ≤ Real.exp t*a.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top haFin) hba
  have hxC : a.toReal ≤ C := by
    grind [ENNReal.toReal_ofReal, ENNReal.toReal_mono, ENNReal.ofReal_ne_top]
  have hm1  := Real.one_le_exp_iff.mpr ht
  have hm  := Real.exp_le_exp.mpr ht1
  have hd : Real.exp t-1 ≤ 2*t := by
    have hb := Real.abs_exp_sub_one_le (x := t) (by grind)
    grind
  have hyC  := hyx.trans (mul_le_mul_of_nonneg_left hxC (by positivity))
  have hleft : a.toReal-b.toReal ≤ (Real.exp t-1)*(Real.exp t*C) := by
    nlinarith
  have hright : b.toReal-a.toReal ≤ (Real.exp t-1)*(Real.exp t*C) := by
    nlinarith
  have hbd : _ ≤  2*Real.exp 1*C *t := (mul_le_mul hd (mul_le_mul_of_nonneg_right hm hC) (by positivity) (by positivity)).trans_eq (by ring)
  grind

/-- The supplied dual mass on the two separated regions, averaged at inverse order `q`. -/
def dualSeparatedInverseMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ q : ℝ) (z : ℂ) (s r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ((∫⁻ x in reflected_innerRegion s,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)+
    (∫⁻ x in reflected_outerRegion r,
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω))^(-q) ∂P

/-- The same separated observable with independent inner and outer lateral copies. -/
def dualCopiedSeparatedInverseMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (N : Ω → Measure ℂ)
    (γ α₁ α₂ α₃ q : ℝ) (z : ℂ) (s r : ℝ) : ℝ≥0∞ :=
  let J := fun U (a : TwoSidedPath) ω => ∫⁻ x in U,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
  ∫⁻ v : TwoSidedPath × (Ω × Ω),
    (J (reflected_innerRegion s) v.1 v.2.1+
      J (reflected_outerRegion r) v.1 v.2.2)^(-q)
      ∂(P.map (originRadialPath Xc)).prod (P.prod P)

include hX hγ hγ₂ hM hc hq

/-- The actual signed decoupling error is uniformly at most a constant times the relative
radius. Finiteness of both expectations follows from the supplied GMC's fixed disk moments. -/
theorem dual_source_decoupling_bound (hm : Measurable  fun v : Ω ×  ℂ × ℝ  => Xc v.1 v.2.1 v.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun v : ℂ × ℝ => Xc ω v.1 v.2 ) :
    ∃ C , 0 < C ∧ ∀ z , ‖z‖ ≤ 1 → ∀ s r ,
      0 < s → 0 < r → r ≤ 1 → s/r ≤ 1/2 →
       3*γ^2/2*(q^2+q) *(s/r) ≤ 1 →
      ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
        (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
        N =ᵐ[P] (fun ω => (M ω).withDensity
          (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
        |(dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z s r).toReal-
          (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z s r).toReal| ≤ C*(s/r) := by
  obtain ⟨C₀, hC₀, hguard⟩ := dual_spatial_guard_inverse_uniform     hX γ hγ hγ₂ α₁ α₂ hM α₃ hq.le
  let d := 3*γ^2/2*(q^2+q)
  refine ⟨ 2*Real.exp 1*C₀ *d, by positivity, ?_⟩
  intro z hz s r hs hr hr1 hsep ht1
  obtain ⟨N, hN, hi, hfin, heq, hcmp⟩ := dual_source_separated_regions_comparison  (X := X) (Xc := Xc) (M := M) (s := s) (r := r) (q := q) hX hm hc hcont γ hγ hγ₂ α₁ α₂ hM z hz α₃ hr hq hs hr1 hsep
  refine ⟨N, hN, hi, hfin, heq, ?_⟩
  rw [show γ^2*(3*(s/r))/2*(q^2+q) = d*(s/r) by ring] at hcmp
  have hb := dual_lateral_comparison_real_bound (a := dualSeparatedInverseMoment ..) (b := dualCopiedSeparatedInverseMoment ..) (t := d*(s/r)) (C := C₀) (by positivity) ht1 hC₀.le (by
      apply le_trans (lintegral_mono ?_) (hguard z hz)
      intro ω
      have hb :  ∫⁻ x in _,
          _ ∂M ω  ≤
           ∫⁻ x in reflected_innerRegion s,
            ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω +
           ∫⁻ x in _,
            ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂_  :=
        (lintegral_mono_set (reflected_separated_region_geometry (r := r) s hs hr hr1 hsep).2.2.2.2.2.2.2.2).trans (le_add_left le_rfl)
      dsimp only
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr) hcmp.1 hcmp.2
  linarith

end DOZZ.Proofs
