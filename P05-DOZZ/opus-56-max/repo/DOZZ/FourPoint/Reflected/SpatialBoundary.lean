module

public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.GMC.Annulus.PositiveRoot
import DOZZ.FourPoint.TaylorExterior
import DOZZ.FourPoint.RetainedAnnuliGeometry
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.OuterMassLimit
import Mathlib.Tactic
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import DOZZ.GMC.Construction.GMCIntensityAdapter
public import DOZZ.GMC.Moments.ExactScaleBallMass

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (μ : Measure ℂ) {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (r : ℝ) (hγ2 hγ₂ : γ < 2) {M : Ω → Measure ℂ}
  (hM : IsGMCOf P X γ M) {f : ℂ → ℝ≥0∞} {z : ℂ} (q : ℝ) (hq : 0 ≤ q)

include hX hγ hγ2 hM hq

/-- A uniform inverse bound for any mass dominating one fixed positive multiple of the disk.
This adapter does not assume the compared random mass itself is a GMC. -/
theorem inverse_fixed_disk_uniform (w : ℝ) (hw : 0 < w) :
    ∃ C , 0 < C ∧ ∀ I : Ω → ℝ≥0∞,
      (∀ ω, ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8)) ≤ I ω) →
         ∫⁻ ω, I ω ^ (-q) ∂P  ≤ ENNReal.ofReal C := by
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ2 hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
  refine ⟨w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ *  -q  - γ ^ 2 * (-q) ^ 2 / 2)), by positivity, ?_⟩
  intro I hI
  have hpoint ω : I ω ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball (3 : ℂ) (1 / 8)) ^ (-q) := by
    have hanti : I ω ^ (-q) ≤ (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (hI ω) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by let _ := hM.1 ω; simp), ENNReal.ofReal_rpow_of_pos hw] at hanti
  exact ((lintegral_mono hpoint).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)

omit hq

/-- The weighted one-root identity, with a measurable functional of the supplied measure. -/
theorem rooted_weight_identity (hf : Measurable f) (hft : ∀ x, f x ≠ ⊤) {G : Measure ℂ → ℝ≥0∞} (hG : Measurable G) :
     ∫⁻ ω, (∫⁻ x, f x ∂M ω) * G (M ω) ∂P  =
      ∫⁻ x, f x *  ∫⁻ ω, G (gmcRootedMeasure γ x (M ω)) ∂P  ∂gmcReferenceMeasure := (Eq.trans (by
                                                                                 apply lintegral_congr
                                                                                 intro ω
                                                                                 exact (lintegral_mul_const _ hf).symm) (equatorGFF_rooted_GMC_identity    (H := fun x _ μ => f x * G μ) hX γ hγ hγ2 hM (by fun_prop))).trans (by
                                                                                      grind [lintegral_const_mul'])

/-- Every measurable half-unit region obeys the one-root annular upper bound. -/
theorem twoRooted_annular_spatial_bound (α₁ α₂ α₃ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C , 0 < C ∧ ∀ z , ‖z‖ ≤ 1 / 4 →
      ∀ B , MeasurableSet B → (∀ x ∈ B, ‖x‖ ≤ 1 / 2) →
        gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z B ≤
          ENNReal.ofReal C * ∫⁻ x in B,
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ :=  show ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → ∀ y : Fin _ → ℂ, (∀ i, ‖y i‖ ≤ 1) →  ∫⁻ ω,  coulombMass γ _ _ y α₃  ^ (-(p + 1)) ∂P  ≤ ENNReal.ofReal C by
      obtain ⟨C, hC, hbound⟩ := inverse_fixed_disk_uniform hX hγ hγ2 hM (p + 1) (by positivity) ( (2 : ℝ) ^ (-∑ i, |γ *  ![-γ / 2, α₁, α₂]  i|) * (4 : ℝ) ^ (-|γ * α₃|)  * (5 : ℝ) ^ (- γ ^ 2 )) (by positivity)
      refine ⟨C, hC, ?_⟩
      intro u hu y hy
      apply hbound
      intro ω
      exact Eq.trans_le (by
              rw [ENNReal.ofReal_mul (by positivity)]
              ring) ((mul_le_mul' le_rfl (show ENNReal.ofReal ((5 : ℝ) ^ (- γ ^ 2 )) * ( M ω  : Measure ℂ) _ ≤ gmcRootedMeasure γ u ( M ω  : Measure ℂ) _ by
          have hw x (hx : x ∈ Metric.ball (3 : ℂ) (1 / 8)) :
              (5 : ℝ) ^ (- γ ^ 2 ) ≤ Real.exp (γ ^ 2 * gffKernel u x) := by
            have hdist : ‖x - 3‖ < 1 / 8 := by grind [Metric.mem_ball, dist_eq_norm]
            have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
            have hupp : ‖x‖ ≤ 4 := by
              grind [norm_sub_norm_le]
            have hdx5 : ‖u - x‖ ≤ 5 := by
              grind [norm_sub_le]
            have hlog := Real.log_le_log (by
                grind [norm_sub_norm_le, norm_sub_rev]) hdx5
            have hlogu : 0 ≤ Real.log (normPlus u) := Real.log_nonneg (le_max_left ..)
            have hlogx : 0 ≤ Real.log (normPlus x) := Real.log_nonneg (le_max_left ..)
            have hker : -Real.log 5 ≤ gffKernel u x := by unfold gffKernel; linarith
            rw [Real.rpow_def_of_pos (by positivity)]
            apply Real.exp_le_exp.mpr
            nlinarith
          unfold gmcRootedMeasure
          rw [withDensity_apply _ measurableSet_ball]
          exact Eq.trans_le (by simp) (setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal (hw x hx)))).trans (coulombMass_fixed_disk_lower γ _ α₃ _ y hy)) 
  refine ⟨C, hC, ?_⟩
  intro z hz B hB hunit
  let f  := B.indicator fun x => ENNReal.ofReal
   (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2)
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    ((gammaHalfKernel_measurable ..).div
      (by fun_prop))).indicator hB
  let G (μ : Measure ℂ) := coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃  ^ (-p - 1)
  exact (((show gammaHalfTwoRootedMajorantOn .. ≤ ∫⁻ ω, (∫⁻ x in B, ENNReal.ofReal _ ∂M ω) *  coulombMass ..  ^ (-p - 1) ∂P by
 apply lintegral_mono_ae
 filter_upwards [gammaHalfMass_eq_coulombMass_ae γ α₁ α₂ α₃ z hX hγ hγ2 hM]
   with ω hmass
 exact jensen_inverse_square_bound hp (gammaHalf_annular_jensen_bound ..) (by
     grind [setLIntegral_le_lintegral])).trans_eq (by
simp only [← lintegral_indicator hB]
exact rooted_weight_identity hX hγ hγ2 hM hf (fun x => by
dsimp only [f]
by_cases hx : x ∈ B
· simp_all
simp_all) ((fusion_measurable_coulombMass γ α₃).pow_const _))).trans (by
     apply lintegral_mono
     intro x
     by_cases hx : x ∈ B
     · apply mul_le_mul' le_rfl
       simpa only [show -p - 1 = -(p + 1) by ring] using hbound x (hunit x hx) _ (by
           intro i
           fin_cases i
           · change ‖z‖ ≤ 1
             linarith
           · norm_num
           norm_num)
     simp [f, Set.indicator_of_notMem hx])).trans_eq (by
          rw [lintegral_mul_const _ hf, mul_comm, lintegral_indicator hB,
            gmcReferenceMeasure_restrict_unit_chart hB fun x hx => (hunit x hx).trans (by norm_num)])

omit hX hγ hγ2 hM

/-- The same positive disk weight works for every moving root and every retained radius at most one. -/
theorem reflected_outerMass_fixed_disk_lower (α₁ α₂ α₃ : ℝ) {ξ : ℝ} (hz : ‖z‖ ≤ 1) (hr : ‖z‖ ^ (1 - ξ) ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i : Fin 3, |γ * (![-γ / 2, α₁, α₂] : Fin 3 → ℝ) i|) *
      4 ^ (-|γ * α₃|)) * μ (Metric.ball 3 (1 / 8)) ≤
        gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ := by
  have h := coulombMass_fixed_disk_lower γ (μ.restrict  {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖} ) α₃ ![-γ / 2, α₁, α₂] ![z, 0, 1] (by
      intro i
      fin_cases i
      · assumption
      · simp
      simp)
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (by
      intro x hx
      have hdist : ‖x - 3‖ < 1 / 8 := by
        grind [Metric.mem_ball, dist_eq_norm]
      have hh := norm_sub_norm_le (3 : ℂ) x
      rw [show ‖(3 : ℂ)‖ = 3 by norm_num, norm_sub_rev] at hh
      grind)] at h
  assumption

include hX hγ hM hq hγ₂

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem reflected_outerMass_inverse_moment_uniform (α₁ α₂ α₃ : ℝ) :
    ∃ C , 0 < C ∧ ∀ z ξ, ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →
       ∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P  ≤
        ENNReal.ofReal C := by
  let w  := (2 : ℝ) ^ (-∑ i : Fin 3, |γ *  ![-γ / 2, α₁, α₂]  i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
  refine ⟨w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ *  -q  - γ ^ 2 * (-q) ^ 2 / 2)), by positivity, ?_⟩
  intro z ξ hz hr
  have hb ω : gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball (3 : ℂ) (1 / 8)) ^ (-q) := by
    have hlow := reflected_outerMass_fixed_disk_lower (γ := γ) (M ω) α₁ α₂ α₃ hz hr
    have hanti : gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
        let _ := hM.1 ω
        simp),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
  exact ((lintegral_mono hb).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)

omit hq

/-- Every fixed circle has zero mass for the supplied equator chaos almost surely. -/
theorem reflected_gmc_sphere_null (c : ℂ) :
    ∀ᵐ ω ∂P, M ω (Metric.sphere c r) = 0 := by
  have hint := equatorGFF_GMC_intensity (P := P) (X := X) (γ := γ) (M := M) (A := Metric.sphere c r) hX hγ hγ₂ Metric.isClosed_sphere.measurableSet hM
  rw [show gmcReferenceMeasure _ = 0 by exact withDensity_absolutelyContinuous _ _ (MeasureTheory.Measure.addHaar_sphere ..)] at hint
  exact (lintegral_eq_zero_iff'
    (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ₂ M hM
      _ Metric.isClosed_sphere.measurableSet)).mp hint

omit hX hγ hM hγ₂

/-- Closed and open exteriors agree for every nonnegative weight when the circle is null. -/
theorem reflected_exterior_integral_open (hcircle : μ (Metric.sphere 0 r) = 0) :
     ∫⁻ x in {x  | r ≤ ‖x‖}, f x ∂μ  =
      ∫⁻ x in {x  | r < ‖x‖}, f x ∂μ := by
  have he :  {x  | r ≤ ‖x‖}  =ᵐ[μ] {x  | r < ‖x‖} := by
    have hn  := measure_eq_zero_iff_ae_notMem.mp hcircle
    filter_upwards [hn] with x hx
    have hne : ‖x‖ ≠ r := by simp_all
    grind
  rw [Measure.restrict_congr_set he]

/-- Removing the fixed root at one gives the open region used by lateral comparison. -/
theorem reflected_open_exterior_remove_roots (hr : 0 < r) (h1 : μ {1} = 0) :
     ∫⁻ x in {x  | r < ‖x‖}, f x ∂μ  =
      ∫⁻ x in {x  | r < ‖x‖} ∩ ({0, 1})ᶜ, f x ∂μ := by
  have hn  := measure_eq_zero_iff_ae_notMem.mp h1
  have he :  {x  | r < ‖x‖}  =ᵐ[μ]
      {x  | r < ‖x‖} ∩ ({0, 1})ᶜ := by
    filter_upwards [hn] with x hx
    apply propext
    constructor
    · grind [norm_zero]
    grind
  rw [Measure.restrict_congr_set he]

include hX hγ hM hγ₂

/-- The supplied ordinary GMC has precisely the open retained mass almost surely. -/
theorem reflected_source_outerMass_eq_comparison_region (α₁ α₂ α₃ : ℝ) {ξ : ℝ} (hz : ‖z‖ < ‖z‖ ^ (1 - ξ)) :
    ∀ᵐ ω ∂P, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ =
      ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) < ‖x‖} ∩ ({0, 1})ᶜ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω := by
  filter_upwards [reflected_gmc_sphere_null hX hγ 0 hγ₂ hM 0,
    reflected_gmc_sphere_null hX hγ 0 hγ₂ hM 1,
    reflected_gmc_sphere_null hX hγ (‖z‖ ^ (1 - ξ)) hγ₂ hM 0]
      with ω h0 h1 hs
  simp at h0 h1
  rw [show gammaHalfOuterMass .. = ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) < ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂( M ω  : Measure ℂ) by
      grind [reflected_outerMass_eq_kernel_integral, reflected_exterior_integral_open]]
  exact reflected_open_exterior_remove_roots _ _ ((norm_nonneg z).trans_lt hz) h1

end DOZZ.Proofs
