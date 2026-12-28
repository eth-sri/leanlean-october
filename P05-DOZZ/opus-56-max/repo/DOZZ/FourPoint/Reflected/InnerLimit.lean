module

public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
import Mathlib.Tactic
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.ReflectedOuter.DeletedDisk
public import DOZZ.FourPoint.ReflectedOuter.MassPerturbation
public import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
public import DOZZ.FourPoint.Reflected.DecorrelationError
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Reflected.ChargeShift
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.SourceWilliamsKernelSqueeze
public import DOZZ.FourPoint.Reflected.SourceWilliamsLimit
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.FourPoint.Reflected.LeadingRadialMoment
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.FourPoint.Reflected.Normalization
import DOZZ.Statements.FourPoint.FourPointSExp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.FourPoint.Reflected.CopiedRadialPlane
public import DOZZ.Statements.Brownian.IsSourceLateralProjection

public section

open MeasureTheory Set Filter Topology ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xc : Ω → ℂ → ℝ → ℝ} {X : Ω → Distr}
  (hc : IsCircleAverage P X Xc) (γ : ℝ) {M : Ω → Measure ℂ} {s α₁ : ℝ} (hγ : 0 < γ) {α₂ : ℝ}
  {N : Ω → Measure ℂ} (hγ₂ : γ < 2) (hN : Measurable N) {α₃ R ξ : ℝ} (h : ℝ)
  (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ (fun ω => (N ω).restrict (originLateralChart ρ)))
  {p : ℝ} (hX : IsEquatorGFF P X) (hp : 0 < p) (hα₁ : α₁ < Q γ) {z : ℂ} (hα₂ : α₂ < Q γ)
  (hα₃ : α₃ < Q γ) (hM : IsGMCOf P X γ M) (hreflect : Q γ-α₁ < γ/2) (hs : 2*Q γ+γ/2 < α₁+α₂+α₃)
  (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hnear : γ*(Q γ-α₁) < ξ) (hξ1 : ξ < 1)
  (hfreeze : γ*(Q γ-α₁) < (1-ξ)*(γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2)) (hh : 0 ≤ h)

/-- The buffer permits a fixed, arbitrarily large ratio of root distance to integration
radius; its kernel bound depends only on that ratio. -/
theorem reflected_buffer_kernel_upper {x : ℂ} (hx : 0 < ‖x‖) (hz : ‖z‖ ≤ R*‖x‖) :
    gammaHalfKernel γ α₁ α₂ α₃ z x ≤
      (1+R)^(γ^2/2)*gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  have hr : ‖x-z‖/‖x‖ ≤ 1+R := by
    apply (div_le_iff₀ hx).mpr
    grind [norm_sub_le]
  have hpow := Real.rpow_le_rpow (by positivity) hr
    (by positivity : 0 ≤ γ^2/2)
  rw [reflected_kernel_distance_ratio γ α₁ α₂ α₃ z hx]
  apply mul_le_mul_of_nonneg_right hpow
  unfold gammaHalfKernel normPlus
  positivity

include hγ hγ₂ hX hα₁ hM hreflect hs

/-- For a fixed buffer ratio, the actual buffer first-order expectation has the deleted-disk
freezing rate. All random estimates are supplied by the source GMC. -/
theorem reflected_buffer_weight_bound (hR : 0 ≤ R) :
    ∃ C ε₀ , 0 < C ∧ 0 < ε₀ ∧ ∀ z ξ U,
      MeasurableSet U → U ⊆ Metric.ball 0 (‖z‖^(1-ξ)) →
      (∀ x ∈ U, 0 < ‖x‖ ∧ ‖z‖ ≤ R*‖x‖) →
      0 < ‖z‖^(1-ξ) → ‖z‖^(1-ξ) < ε₀ → ‖z‖ ≤ ‖z‖^(1-ξ)/2 →
       ∫⁻ ω, (∫⁻ x in U, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
          (-((α₁+α₂+α₃-γ/2-2*Q γ)/γ+1)) ∂P  ≤
      ENNReal.ofReal (C*(‖z‖^(1-ξ))^
        (γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2)) := by
  let c  := (1+R)^(γ^2/2)*(1/4)^(-((α₁+α₂+α₃-γ/2-2*Q γ)/γ+1))
  obtain ⟨C, ε₀, hC, hε₀, hb⟩ := reflected_deleted_disk_weight_bound α₁ hγ α₂ hγ₂ α₃ hX hα₁ hM hreflect hs
  refine ⟨c*C, ε₀, by positivity, hε₀, ?_⟩
  intro z ξ U hU hball hsep hr hr₀ hz
  let r  := ‖z‖^(1-ξ)
  calc
    _ ≤ ENNReal.ofReal c*ENNReal.ofReal (C*r^(γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2)) := (lintegral_mono_ae (by
      filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω h0 h1
      have ht := ennreal_rpow_antitone_of_nonpos
        (reflected_outerMass_relative_comparison γ hγ α₁ hγ₂ α₂ α₃ z hr hz h0 h1).1
          (neg_nonpos.mpr (reflected_freezing_margins hγ hα₁ hreflect hs).2.1.le)
      rw [ennreal_mul_rpow_of_ne_zero_ne_top (by positivity) ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos (by positivity)] at ht
      exact (mul_le_mul' (by
          calc
            _ ≤ ∫⁻ x in U, ENNReal.ofReal ((1+R)^(γ^2/2))*
                ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂ M ω  := by
              apply setLIntegral_mono' hU
              intro x hx
              rw [← ENNReal.ofReal_mul (by positivity)]
              grind [ENNReal.ofReal_le_ofReal, reflected_buffer_kernel_upper]
            _ ≤ _ := (lintegral_mono' (Measure.restrict_mono hball le_rfl) fun _ => le_rfl).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) ht).trans_eq (by
              rw [ENNReal.ofReal_mul (by positivity)]
              ring))).trans ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl (hb r hr hr₀)))
    _ = _ := by rw [← ENNReal.ofReal_mul (show 0 < c by positivity).le]; grind

include hξ hξ₁

include hnear hfreeze in
/-- For every fixed inner-buffer depth, the literal intermediate annulus has first-order
expectation little-o of the reflected power, under exactly the freezing slack. -/
theorem reflected_spatial_buffer_first_order_littleO :
    IsComplexLittleOAtZero (γ*(Q γ-α₁))  fun z  =>
      (∫⁻ ω, (∫⁻ x in {x  | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
          (-((α₁+α₂+α₃-γ/2-2*Q γ)/γ+1)) ∂P).toReal  := by
  obtain ⟨C, ε₀, hC, hε₀, hb⟩ := reflected_buffer_weight_bound γ hγ hγ₂ hX hα₁ hM hreflect hs (Real.exp_pos h).le
  apply reflected_outer_rate_littleO _ 0 C hnear hfreeze
  filter_upwards [reflected_outer_cutoff_geometry hξ hξ₁ hε₀,
    self_mem_nhdsWithin] with z hz hz0
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hz.1.le _)), zero_mul, zero_add] using  ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb z ξ  {x | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}  ((measurableSet_le measurable_const measurable_norm).inter
                                                                                                                                                                                  (measurableSet_lt measurable_norm measurable_const)) (by
                                                                                                                                                                                        intro x hx
                                                                                                                                                                                        simpa using hx.2) (by
                                                                                                                                                                                        intro x hx
                                                                                                                                                                                        refine ⟨(mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz0)).trans_le hx.1, ?_⟩
                                                                                                                                                                                        have hh := mul_le_mul_of_nonneg_left hx.1 (Real.exp_pos h).le
                                                                                                                                                                                        have he : Real.exp h*Real.exp (-h) = 1 := by simp [← Real.exp_add]
                                                                                                                                                                                        nlinarith) hz.1 hz.2.2.2.2 hz.2.2.2.1)

theorem reflected_spatial_buffer_first_order_eventually_finite :
    ∀ᶠ z  in 𝓝[≠] 0,
       ∫⁻ ω, (∫⁻ x in {x  | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
          (-((α₁+α₂+α₃-γ/2-2*Q γ)/γ+1)) ∂P  < ⊤ := by
  obtain ⟨C, ε₀, _, hε₀, hb⟩ := reflected_buffer_weight_bound γ hγ hγ₂ hX hα₁ hM hreflect hs (Real.exp_pos h).le
  filter_upwards [reflected_outer_cutoff_geometry hξ hξ₁ hε₀,
    self_mem_nhdsWithin] with z hz hz0
  let U : Set ℂ := {x | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}
  have hU : MeasurableSet U := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hball : U ⊆ Metric.ball 0 (‖z‖^(1-ξ)) := by
    grind [Metric.mem_ball, dist_zero_right]
  have hsep : ∀ x ∈ U, 0 < ‖x‖ ∧ ‖z‖ ≤ Real.exp h*‖x‖ := by
    intro x hx
    refine ⟨(mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz0)).trans_le hx.1, ?_⟩
    have hh := mul_le_mul_of_nonneg_left hx.1 (Real.exp_pos h).le
    have he : Real.exp h*Real.exp (-h) = 1 := by simp [← Real.exp_add]
    nlinarith
  grind [ENNReal.ofReal_lt_top]

omit hγ hγ₂ hX hα₁ hM hreflect hs hξ hξ₁

/-- The multiplicative Kahane error has a linear bound when its exponent is at most one. -/
theorem reflected_comparison_exponential_error_bound {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.exp t-1)*Real.exp t ≤ 2*Real.exp 1*t := by
  have hh := mul_le_mul ((le_abs_self _).trans (by
               simpa only [abs_of_nonneg ht] using Real.abs_exp_sub_one_le
                 (show |t| ≤ 1 by grind))) (Real.exp_monotone ht1)
    (Real.exp_nonneg t) (by positivity)
  linarith

include hγ hγ₂ hX hM hξ hc hN hNa hξ1 in
/-- The signed error between the source and copied moments has rate `|z|^ξ`, uniformly over
nonnegative buffer depths, for one specified actual global carrier. Copied and original moments
are both finite. The only analytic hypotheses on this carrier are its proved full source law and
admissible circle-chart realizations; no decorrelation or limiting bound is assumed. -/
theorem reflected_source_decorrelation_error_on_carrier (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) (hwhole : ∀ f, Measurable f →
      ∀ G , Measurable G →
       ∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0})ᶜ, f x ∂M ω) ∂P  =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P) {q κ : ℝ} (hq : 0 < q) (hslack : κ < ξ) :
    ∃ C , 0 < C ∧ ∀ h , 0 ≤ h →
      (∀ᶠ z  in nhdsWithin 0 {z | z ≠ 0},
        let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
        let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
        original ≠ ⊤ ∧ copied ≠ ⊤ ∧
          |original.toReal-copied.toReal| ≤ C*‖z‖^ξ) ∧
      IsComplexLittleOAtZero κ  fun z  =>
         (reflected_source_separatedMoment P M γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q).toReal -
         (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q).toReal   := by
  obtain ⟨C₀,hC₀,hbound⟩ := reflected_source_separated_moment_error hX hc hm hcont hγ hγ₂ hN hfin hwhole hNa α₃ hq hM α₁ α₂
  let A  := γ^2*3/2*(q^2+q)
  have hA : 0 < A := by positivity
  let C  := 2*Real.exp 1*A*C₀
  have hn : Tendsto (fun z : ℂ => ‖z‖^ξ)
      (nhdsWithin (0 : ℂ) {z | z ≠ 0}) (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,Real.zero_rpow hξ.ne'] using
      (((Real.continuous_rpow_const hξ.le).comp continuous_norm).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  refine ⟨C,by positivity,?_⟩
  intro h hh
  have herr : ∀ᶠ z  in nhdsWithin (0 : ℂ) {z | z ≠ 0},
      let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z
        (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
      let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
        (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
      original ≠ ⊤ ∧ copied ≠ ⊤ ∧ |original.toReal-copied.toReal| ≤ C*‖z‖^ξ := by
    filter_upwards [reflected_outer_cutoff_geometry hξ hξ1 zero_lt_one,
      hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),  by
        have ht := hn.const_mul A
        rw [mul_zero] at ht
        exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hz => hz.le ,
      self_mem_nhdsWithin] with z hz hp hsmallz hz0
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let r  := ‖z‖^(1-ξ)
    let s  := Real.exp (-h)*‖z‖
    have hs : 0 < s := mul_pos (Real.exp_pos _) hnz
    have hratio : s/r ≤ ‖z‖^ξ := by
      rw [show s/r = Real.exp (-h)*‖z‖^ξ by
          apply (div_eq_iff hz.1.ne').mpr
          have hpow : ‖z‖^ξ*‖z‖^(1-ξ) = ‖z‖ := by
            simp [← Real.rpow_add hnz]
          grind]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hnz.le _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))
    obtain ⟨ho,hc,herr⟩ := hbound z ξ s hz.2.2.1 (by linarith only [hz.1,hz.2.2.2.1]) hz.1 hz.2.1 hs (hratio.trans hp.le)
    let t  := A*(s/r)
    have ht  := mul_le_mul_of_nonneg_left hratio hA.le
    rw [show γ^2*(3*(s/‖z‖^(1-ξ)))/2*(q^2+q) = t by ring] at herr
    refine ⟨ho,hc,herr.trans ?_⟩
    exact (mul_le_mul_of_nonneg_right (reflected_comparison_exponential_error_bound (by positivity) (ht.trans hsmallz)) hC₀.le).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) hC₀.le).trans_eq (by ring))
  refine ⟨herr,isComplexLittleOAtZero_of_norm_le_power (C := C) hslack ?_⟩
  simp_all [← Complex.ofReal_sub]

theorem reflected_kernel_coefficient_spatial_limits (α : ℝ) :
    Tendsto (fun z : ℂ => max 1 ((1+Real.exp (-h))^(γ^2/2)*
      (1-Real.exp (-h)*‖z‖)⁻¹^|γ*α|)) (𝓝 0) (𝓝 (max 1 ((1+Real.exp (-h))^(γ^2/2)))) ∧
    Tendsto (fun z : ℂ => min 1 ((1-Real.exp (-h))^(γ^2/2)*
      (1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α|))) (𝓝 0) (𝓝 (min 1 ((1-Real.exp (-h))^(γ^2/2)))) := by
  constructor
  · simpa using (tendsto_const_nhds ).max ((reflected_inner_root_factor_limit (Real.exp (-h)) |γ*α|).const_mul
                                  ((1+Real.exp (-h))^(γ^2/2)))
  · simpa using (tendsto_const_nhds ).min ((reflected_inner_root_factor_limit (Real.exp (-h)) (-|γ*α|)).const_mul
                                  ((1-Real.exp (-h))^(γ^2/2)))

theorem reflected_three_region_kernel_partition {μ : Measure ℂ} {r : ℝ} (_hs : 0 < s) (hsr : s ≤ r) (h0 : μ {0} = 0) (h1 : μ {1} = 0) (hr : μ (Metric.sphere 0 r) = 0) {K : ℂ → ℝ≥0∞} (hK : Measurable K) :
     ∫⁻ x, K x ∂μ  =  ∫⁻ x in reflected_innerRegion s, K x ∂μ +
       ∫⁻ x in {x  | s ≤ ‖x‖ ∧ ‖x‖ < r}, K x ∂μ +
      ∫⁻ x in reflected_outerRegion r, K x ∂μ := by
  let U := reflected_innerRegion s
  let V := {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < r}
  let W := reflected_outerRegion r
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hV : MeasurableSet V := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hW : MeasurableSet W := (measurableSet_lt measurable_const measurable_norm).inter
    (by measurability)
  have he : K =ᵐ[μ]  fun x => U.indicator K x+V.indicator K x+W.indicator K x  := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0,measure_eq_zero_iff_ae_notMem.mp h1,
      measure_eq_zero_iff_ae_notMem.mp hr] with x hx0 hx1 hxr
    have hn  := norm_pos_iff.mpr (by assumption)
    have hxne : ‖x‖ ≠ r := by simp_all
    by_cases hxs : ‖x‖ < s
    · have hUx : x ∈ U := ⟨hn,hxs⟩
      have hVx : x ∉ V := fun hx => (not_le.mpr hxs) hx.1
      have hWx : x ∉ W := fun hx => (not_lt.mpr (hxs.le.trans hsr)) hx.1
      simp_all
    · have hUx : x ∉ U := fun hx => hxs hx.2
      by_cases hxr' : ‖x‖ < r
      · have hVx : x ∈ V := ⟨le_of_not_gt hxs,hxr'⟩
        have hWx : x ∉ W := fun hx => (not_lt.mpr hxr'.le) hx.1
        simp_all
      · have hrx  := lt_of_le_of_ne (le_of_not_gt hxr') hxne.symm
        have hVx : x ∉ V := fun hx => hxr' hx.2
        have hWx : x ∈ W := ⟨hrx,by grind⟩
        simp_all
  have hab : Measurable  fun x => _+V.indicator K x  :=
    (hK.indicator hU).add (hK.indicator hV)
  rw [lintegral_congr_ae he,lintegral_add_left hab,
    lintegral_add_left (hK.indicator hU),lintegral_indicator hU,lintegral_indicator hV,
    lintegral_indicator hW]

include hp

theorem reflected_three_mass_inverse_error {F : Ω → ℝ≥0∞} (I : Ω → ℝ≥0∞) {B O : Ω → ℝ≥0∞} (hF : AEMeasurable F P) (hI : AEMeasurable I P) (hO : AEMeasurable O P) (heq : ∀ᵐ ω ∂P, F ω =  I ω+O ω +B ω) (hOf : ∀ᵐ ω ∂P, 0 < O ω) (hFf : ∀ᵐ ω ∂P, F ω ≠ ⊤) (hInv :  ∫⁻ ω, O ω^(-p) ∂P  < ⊤) (hBuffer :  ∫⁻ ω, B ω*O ω^(-(p+1)) ∂P  < ⊤) :
    |(∫⁻ ω, F ω^(-p) ∂P).toReal-(∫⁻ ω, (I ω+O ω)^(-p) ∂P).toReal| ≤
      p*(∫⁻ ω, B ω*O ω^(-(p+1)) ∂P).toReal := by
  let R ω := ENNReal.ofReal p*(B ω*O ω^(-(p+1)))
  have hR :  ∫⁻ ω, R ω ∂P  = _ :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h := reflected_lintegral_toReal_difference_bound (hF.pow_const (-p)) ((hI.add hO).pow_const _) (ne_top_of_le_ne_top hInv.ne
                             (lintegral_mono_ae (heq.mono fun ω hω => by
                               rw [hω]
                               exact ennreal_rpow_antitone_of_nonpos
                                 ((le_add_left le_rfl).trans le_self_add) (neg_nonpos.mpr hp.le)))) (ne_top_of_le_ne_top hInv.ne
                                   (lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos
                                     (le_add_left le_rfl) (neg_nonpos.mpr hp.le))) (hR ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBuffer.ne) (by
      filter_upwards [heq] with ω hω
      rw [hω]
      exact (ennreal_rpow_antitone_of_nonpos le_self_add (neg_nonpos.mpr hp.le)).trans
        le_self_add) (by
      filter_upwards [heq,hOf,hFf] with ω he ho hf
      have hb := reflected_ennreal_inverse_add_bound hp (ne_zero_of_lt (ho.trans_le (le_add_left le_rfl))) (ne_top_of_le_ne_top hf (he ▸ le_self_add)) (ne_top_of_le_ne_top hf (he ▸ le_add_left le_rfl))
      rw [← he] at hb
      apply hb.trans
      apply add_le_add_right
      grind [mul_assoc, mul_le_mul_right, ennreal_rpow_antitone_of_nonpos, le_add_left])
  rw [hR,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le] at h
  assumption

include hγ hγ₂ hX hα₁ hM hα₂ hα₃

theorem reflected_source_buffer_inverse_error (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn : ‖z‖ ≤ 1) (hr1 : ‖z‖^(1-ξ) ≤ 1) (hz : ‖z‖ < ‖z‖^(1-ξ)) (hs : 0 < s) (hsr : s ≤ ‖z‖^(1-ξ)) (hBuffer :  ∫⁻ ω, (∫⁻ x in {x  | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-(p+1)) ∂P  < ⊤) :
    |gammaHalfMoment P M γ α₁ α₂ α₃ p z-
      (reflected_source_separatedMoment P M γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) p).toReal| ≤
    p*(∫⁻ ω, (∫⁻ x in {x  | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-(p+1)) ∂P).toReal := by
  let K x := ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  let F ω := coulombMass γ (M ω) ![-γ/2,α₁,α₂] ![z,0,1] α₃
  let I ω := ∫⁻ x in reflected_innerRegion s, K x ∂M ω
  let B ω := ∫⁻ x in {x  | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}, K x ∂M ω
  let O ω := gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  have hU : MeasurableSet (reflected_innerRegion s) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have houter := reflected_source_outerMass_eq_comparison_region       hX hγ hγ₂ hM α₁ α₂ α₃ hz
  change  ∀ᵐ ω ∂P, O ω = ∫⁻ x in reflected_outerRegion _, K x ∂_  at houter
  obtain ⟨C,_,hC⟩ := reflected_outerMass_inverse_moment_uniform (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM p hp.le α₁ α₂ α₃
  have he := reflected_three_mass_inverse_error (P := P) (F := F) (B := B) (O := O) (p := p) hp I (gmc_coulombMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM _ _ α₃) (by
      simpa only [lintegral_indicator hU] using gmc_lintegral_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM ((gammaHalfKernel_measurable γ z α₁ α₂ α₃).ennreal_ofReal.indicator hU)) ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
                                                                   (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)) (by
      filter_upwards [ show ∀ᵐ ω ∂P, coulombMass .. =  ∫⁻ x in reflected_innerRegion s, ENNReal.ofReal _ ∂M ω +  ∫⁻ x in {x  | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}, ENNReal.ofReal _ ∂M ω + ∫⁻ x in reflected_outerRegion _, ENNReal.ofReal _ ∂M ω by
          filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
            gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1,
            reflected_gmc_sphere_null (P := P) (X := X) (γ := γ) (M := M) hX hγ _ hγ₂ hM 0,
            gammaHalfMass_eq_coulombMass_ae (P := P) (X := X) (M := M) γ α₁ α₂ α₃ z hX hγ hγ₂ hM] with ω h0 h1 hr he
          rw [← he]
          exact reflected_three_region_kernel_partition (s := s) hs hsr h0 h1 hr (gammaHalfKernel_measurable ..).ennreal_ofReal ,houter] with ω he ho
      change F ω = I ω+B ω+ ∫⁻ x in reflected_outerRegion _, K x ∂M ω  at he
      rw [← ho] at he
      grind) ((reflected_source_outerMass_positive_finite_ae (P := P) (X := X) (γ := γ) (M := M) hX hγ α₁ hM α₂ α₃ hα₂ z hα₃ hγ₂ ξ hα₁ hz0 hz1 hzn hr1).mono fun _ hω => hω.1) ((reflected_coulombMass_ae_finite (P := P) (X := X) (M := M) (αinf := α₃) γ hX hγ hγ₂ hM _ (by
                                                                                                                                                   intro i j hij
                                                                                                                                                   fin_cases i <;> fin_cases j <;> simp_all) _ (by
                                                                                                                                                   intro i
                                                                                                                                                   fin_cases i
                                                                                                                                                   · change _/2 < _
                                                                                                                                                     have hQ : 0 < Q γ := by unfold Q; positivity
                                                                                                                                                     linarith
                                                                                                                                                   · assumption
                                                                                                                                                   assumption) hα₃).mono fun _ hω => hω.ne) (lt_of_le_of_lt (hC z ξ hzn hr1) ENNReal.ofReal_lt_top) hBuffer
  rw [show reflected_source_separatedMoment .. =
      ∫⁻ ω, (I ω+O ω)^(-p) ∂P by
      apply lintegral_congr_ae
      filter_upwards [houter] with ω hω
      grind]
  assumption

omit hp

include hreflect hs hξ hξ₁ hnear hfreeze hh

theorem reflected_source_buffer_inverse_littleO :
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    IsComplexLittleOAtZero (γ*(Q γ-α₁))  fun z  =>
      (gammaHalfMoment P M γ α₁ α₂ α₃ p z-
        (reflected_source_separatedMoment P M γ α₁ α₂ α₃ z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal : ℝ)  := by
  have hE := reflected_spatial_buffer_first_order_littleO γ hγ hγ₂ h hX hα₁ hM hreflect hs hξ hξ₁ hnear hfreeze
  unfold IsComplexLittleOAtZero at hE ⊢
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] at hE
  simp only [Complex.norm_real,Real.norm_eq_abs]
  apply squeeze_zero' (Filter.Eventually.of_forall fun z =>
    div_nonneg (abs_nonneg _) (by positivity))
  · filter_upwards [ by
        filter_upwards [reflected_outer_cutoff_geometry hξ hξ₁ zero_lt_one, reflected_spatial_buffer_first_order_eventually_finite γ hγ hγ₂ h hX hα₁ hM hreflect hs hξ hξ₁ ,self_mem_nhdsWithin]
          with z hz hfin hz0
        have hzr : ‖z‖ < ‖z‖^(1-ξ) := by linarith
        have hzn  := hzr.trans_le hz.2.2.2.2.le
        exact reflected_source_buffer_inverse_error γ hγ hγ₂ hX (div_pos (by linarith) hγ) hα₁ hα₂ hα₃ hM hz0 (by intro he; simp [he] at hzn) hzn.le hz.2.2.2.2.le hzr (by positivity) ((mul_le_of_le_one_left (norm_nonneg z) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))).trans hzr.le) hfin ] with z hz
    exact div_le_div_of_nonneg_right hz (by positivity)
  · simpa only [mul_div_assoc, mul_zero] using hE.const_mul ((α₁+α₂+α₃-γ/2-2*Q γ)/γ)

omit hξ₁

include hc hN hNa hξ1

theorem reflected_source_full_copied_littleO (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) (hwhole : ∀ f, Measurable f →
      ∀ G , Measurable G →
       ∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0})ᶜ, f x ∂M ω) ∂P  =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P) :
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    IsComplexLittleOAtZero (γ*(Q γ-α₁))  fun z  =>
      (gammaHalfMoment P M γ α₁ α₂ α₃ p z-
        (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal : ℝ)  := by
  obtain ⟨_,_,herror⟩ := reflected_source_decorrelation_error_on_carrier (P := P) (X := X) (Xc := Xc) (M := M) (N := N) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (q := (α₁+α₂+α₃-γ/2-2*Q γ)/γ) (ξ := ξ) hc γ hγ hγ₂ hN hNa hX hM hξ hξ1 hm hcont hfin hwhole (div_pos (by linarith) hγ) hnear
  convert  DOZZ.Proofs.IsComplexLittleOAtZero.add (reflected_source_buffer_inverse_littleO (P := P) (X := X) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (ξ := ξ) γ hγ hγ₂ h hX hα₁ hα₂ hα₃ hM hreflect hs hξ hξ1 hnear hfreeze hh) (herror h hh).2  using 1
  funext z
  simp only [Complex.ofReal_sub]
  ring

omit hh

theorem reflected_source_inner_increment_tendsto (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (hi : IndepFun (originRadialPath Xc) N P) (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω)))) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) (hwhole : ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω) ∂P) =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0} : Set ℂ)ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P) {B : Ω → BrownianPath × BrownianPath} (hL : IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω))) (hData : IsReflectionData P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω))) {B₀ : Measure BrownianPath} [SFinite B₀] (hB₀ : IsBrownianReal (fun t p => p t) B₀) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    Tendsto (fun z  =>
      (gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^(γ*ν))
      (𝓝[≠] 0) (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal*
          reflectionBarR P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))) := by
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let κ := γ*ν
  let Z ω := lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
  let L :=  a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
    (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal*reflectionBarR P γ α₁ B Z
  let W h z := ∫ v ,
((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
reflected_radial_scale γ ν h Xc z v.1*Real.exp (γ*v.2.1)*
 (twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal)^(-p)-
(gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
 ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
  let E h z := gammaHalfMoment P M γ α₁ α₂ α₃ p z-
(reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
(Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal
  let Chi (h : ℝ) (z : ℂ) := max 1 ((1+Real.exp (-h))^(γ^2/2)*
(1-Real.exp (-h)*‖z‖)⁻¹^|γ*α₂|)
  let Clo (h : ℝ) (z : ℂ) := min 1 ((1-Real.exp (-h))^(γ^2/2)*
(1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α₂|))
  let f z := (gammaHalfMoment P M γ α₁ α₂ α₃ p z-
gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^κ
  let g h z := Chi h z*(W h z/‖z‖^κ)+E h z/‖z‖^κ
  let k h z := Clo h z*(W h z/‖z‖^κ)+E h z/‖z‖^κ
  let Llo h := max 1 ((1+Real.exp (-h))^(γ^2/2))*L
  let Lhi h := min 1 ((1-Real.exp (-h))^(γ^2/2))*L
  have hW (h : ℝ) (hh : 0 < h)  :=
    reflected_source_williams_increment_tendsto              hX hγ hγ₂ hM hc hα₁ hreflect hα₂ hα₃ hh.le hξ1 hξ hs hData hB₀
  have hE (h : ℝ) (hh : 0 < h)  :=
    (isComplexLittleOAtZero_ofReal_iff  _).mp
      (reflected_source_full_copied_littleO          hc γ hγ hγ₂ hN h hNa hX hα₁ hα₂ hα₃ hM hreflect hs hξ hnear hξ1 hfreeze hh.le hm hcont hfin hwhole)
  have hg h (hh : 0 < h) : Tendsto (g h) (𝓝[≠] 0) (𝓝 (Llo h)) := by
    simpa only [add_zero] using (((reflected_kernel_coefficient_spatial_limits γ h α₂).1.mono_left (nhdsWithin_le_nhds )).mul (hW h hh)).add (hE h hh)
  have hk h (hh : 0 < h) : Tendsto (k h) (𝓝[≠] 0) (𝓝 (Lhi h)) := by
    simpa only [add_zero] using (((reflected_kernel_coefficient_spatial_limits γ h α₂).2.mono_left (nhdsWithin_le_nhds )).mul (hW h hh)).add (hE h hh)
  have hdepth : Tendsto (fun h  => (max 1 ((1+Real.exp (-h))^(γ^2/2)), min 1 ((1-Real.exp (-h))^(γ^2/2)))) atTop (𝓝 (1,1)) := by
      have h : Tendsto (fun h  => ((1 - Real.exp (-h)) ^ (γ ^ 2 / 2), (1 + Real.exp (-h)) ^ (γ ^ 2 / 2))) atTop (𝓝 (1, 1)) := by
          simpa using ((show Tendsto (fun h  => 1 - Real.exp (-h)) atTop (𝓝 1) by simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero).rpow_const  (by simp)).prodMk_nhds
                        ((show Tendsto (fun h  => 1 + Real.exp (-h)) atTop (𝓝 1) by simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero).rpow_const  (by simp))
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).max h.snd_nhds).prodMk_nhds
                    ((tendsto_const_nhds (x := (1 : ℝ))).min h.fst_nhds)
  have hbound h (hh : 0 < h) : ∀ᶠ z  in 𝓝[≠] 0, g h z ≤ f z ∧ f z ≤ k h z := by
    filter_upwards [ reflected_source_williams_kernel_squeeze        (B := B) (p := p) hX hc hcont γ hγ hγ₂ hM α₁ hN α₂ hi α₃ heq hα₁ (div_pos (by linarith) hγ) hL hData hα₂ hα₃ hData.1.1.2 hm hfin hξ hξ1 hh ] with z hz
    exact ⟨by simpa only [add_div, mul_div_assoc] using  div_le_div_of_nonneg_right hz.1 (by positivity) ,
      by simpa only [add_div, mul_div_assoc] using  div_le_div_of_nonneg_right hz.2 (by positivity) ⟩
  have hLlo := (by simpa using hdepth.fst_nhds.mul_const L)
  have hLhi := (by simpa using hdepth.snd_nhds.mul_const L)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨H,hHa,hH⟩ := ((hLlo.eventually (lt_mem_nhds ha)).and
      (eventually_gt_atTop (0 : ℝ))).exists
    filter_upwards [(hg H hH).eventually (lt_mem_nhds hHa),hbound H hH] with i hi hb
    exact hi.trans_le hb.1
  · intro b hb
    obtain ⟨H,hHb,hH⟩ := ((hLhi.eventually (gt_mem_nhds hb)).and
      (eventually_gt_atTop (0 : ℝ))).exists
    filter_upwards [(hk H hH).eventually (gt_mem_nhds hHb),hbound H hH] with i hi hu
    exact hu.2.trans_lt hi

omit hreflect hs hnear hfreeze hc hN hNa hξ1

theorem gammaHalf_reflected_inner_limit {μ : ℝ} (hμ : 0 < μ) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hξ₂ : ξ < 1) (hreflect : Q γ - α₁ < γ / 2) (hnear : γ * (Q γ - α₁) < min 1 ξ) (hfreeze : γ * (Q γ - α₁) <
      (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
        let κ := γ * (Q γ - α₁)
        ∃ r ,
          (∀ z,
            (( gammaHalfMoment P M γ α₁ α₂ α₃ p z -
                gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ  : ℝ) : ℂ) =
                (1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ *
                  reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ : ℝ) *
                (‖z‖ ^ κ : ℝ)  + r z ) ∧
            IsComplexLittleOAtZero κ r := by
  let _  := hX.1
  obtain ⟨Xc,B,hc,hm,hcont,hSource,hL,hB⟩ := reflected_regular_source_reflection_family hX hγ hM hγ₂
  let Z ω := lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
  have hData : IsReflectionData P γ α₁ _ Z := hB α₁ hα₁
  obtain ⟨N,hN,hi,hfin,heq,hNa,hwhole⟩ := reflected_copied_radial_plane_observable hX hc hm hcont hγ hγ₂ hM
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*(Q γ-α₁)
  let a := 2*(Q γ-α₁)/γ
  let C := 1/2*μ^p*γ*(Real.Gamma p)⁻¹*reflectionR P γ μ α₁ (B α₁) Z*
    structureConstant P M γ μ (2*Q γ-α₁-γ/2) α₂ α₃
  have ht := reflected_source_inner_increment_tendsto hc γ hγ hγ₂ hN hNa hX hα₁ hα₂ hα₃ hM hreflect hs hξ (hnear.trans_le (min_le_right 1 ξ)) hξ₂ hfreeze hm hcont hi heq hfin hwhole hL hData (radialPositiveHalf_map_isBrownian (originRadialPath_aemeasurable hc hcont) (originRadialPath_isBrownian hX hc hcont).1)
  have hcoef :  a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
      (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal*
        reflectionBarR P γ α₁ (B α₁) Z = C := by
    calc
      _ =  a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        reflectionBarR P γ α₁ (B α₁) Z*
          (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal := by ring
      _ = C :=  by
        let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
        let a := reflectionExponent γ α₁
        change  a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p  *
          reflectionBarR .. *
          (∫⁻ ω, rho .. ^ (-(p + a)) ∂P).toReal =
          1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ * reflectionR .. *
            structureConstant ..
        unfold reflectionR structureConstant
        rw [show sExp γ _ α₂ α₃ = p + a by show ( 2 * Q γ - α₁ - γ / 2  + α₂ + α₃ - 2 * Q γ) / γ = (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 2 * (Q γ - α₁) / γ
                                           ring]
        have hpow : μ ^ p * μ ^ a * μ ^ (-(p + a)) = 1 := by
          simp [← Real.rpow_add hμ]
        grind 
  have hLimit : Tendsto (fun z  =>
      (gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^κ)
      (𝓝[≠] 0) (𝓝 C) := by
    grind
  let rReal z := gammaHalfMoment P M γ α₁ α₂ α₃ p z-
gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ-C*‖z‖^κ
  refine ⟨B,Z,hSource,hData,fun z => (rReal z : ℂ),?_,(isComplexLittleOAtZero_ofReal_iff (κ := κ) rReal).mpr (by
                                                    have hs := hLimit.sub (tendsto_const_nhds (x := C))
                                                    apply (show Tendsto (fun z : ℂ =>
                                                        (gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^κ-C)
                                                        (𝓝[≠] 0) _ by grind).congr'
                                                    filter_upwards [self_mem_nhdsWithin] with z hz
                                                    have hn : ‖z‖^κ ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) κ).ne'
                                                    grind)⟩
  grind [Complex.ofReal_sub, Complex.ofReal_mul]

end DOZZ.Proofs
