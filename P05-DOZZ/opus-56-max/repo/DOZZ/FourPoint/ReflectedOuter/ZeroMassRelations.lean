module

public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Fusion.KRVRestrictedFusion
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.FourPoint.Reflected.Normalization
import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
public import DOZZ.FourPoint.Dual.OuterInverseGuard
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.ReflectedOuter.ZeroMass
public import DOZZ.FourPoint.Reflected.AnnularLower
public import DOZZ.FourPoint.Dual.LeadingRadialMoment
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.DecorrelationError
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.FourPoint.GammaHalfMoment

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Distr} (γ : ℝ) {P : Measure Ω}
  (hX : IsEquatorGFF P X) {p : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) (α₁ : ℝ) {Xc : Ω → ℂ → ℝ → ℝ}
  {M : Ω → Measure ℂ} (ν : ℝ) (hp : 0 < p) (hM : IsGMCOf P X γ M) (α₂ : ℝ) {κ : ℝ} (h α₃ : ℝ)
  {ξ : ℝ} (r : ℝ) (μ : Measure ℂ) (z : ℂ) (hz0 : z ≠ 0) (hh : 0 ≤ h) (h0 : μ {0} = 0) (q : ℝ)
  (hξ : 0 < ξ) (hr : r ≤ 1) (T : ℝ≥0) (hα₂ : α₂ < Q γ) (h1 : μ {1} = 0) (hα₃ : α₃ < Q γ)
  (hq : 0 ≤ q)

/-- The parameter `c` at `χ = γ/2` is `1 - κ/2` with `κ = γ(Q - α₁)`. -/
theorem bpz_gaussParameterC_half :
    2 * (1 - gaussParameterC γ (γ / 2) α₁) = γ * (Q γ - α₁) := by
  unfold gaussParameterC
  ring

include hγ in
/-- `0 < c < 1` at `χ = γ/2` on the unreflected interval. -/
theorem bpz_gaussParameterC_half_mem (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) :
    0 < gaussParameterC γ (γ / 2) α₁ ∧ gaussParameterC γ (γ / 2) α₁ < 1 := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  unfold gaussParameterC
  rw [hQ]
  have h1 : γ / 2 * (2 / γ + γ / 2 - α₁) = 1 + γ / 2 * (γ / 2 - α₁) := by
    grind
  constructor
  · nlinarith
  nlinarith

/-- A real number `> 0` is not a nonpositive integer, as a complex number. -/
theorem bpz_ne_neg_nat_of_pos {c : ℝ} (hc : 0 < c) : ∀ n : ℕ, (c : ℂ) ≠ -(n : ℂ) := DOZZ.Proofs.ne_neg_nat_of_re_pos (by simpa using hc)

/-- **Reduction.** The diagonal formula at `χ = γ/2` and the shift relation give the unreflected
formula. -/
theorem bpz_unreflected_of_shift {H : ℂ → ℂ → ℂ → ℂ → ℂ} {μ : ℝ} (hdiag : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
            ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2)) (hshift : gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃) :
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            ‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
           -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
              ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
                (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 := by
  grind

/-- `(φ(t) - φ(0))/t^κ → 0` as `t ↓ 0` for `φ` differentiable at `0` and `κ < 1`. -/
theorem bpz_tendsto_sub_div_rpow {φ : ℝ → ℝ} (hκ : κ < 1) (hφ : DifferentiableAt ℝ φ 0) :
    Tendsto (fun t => (φ t - φ 0) / t ^ κ) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => t ^ (1 - κ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto _ (𝓝[>] (0 : ℝ)) _ := nhdsWithin_le_nhds
    exact h0.rpow_const_nhds_zero (by linarith)
  have hprod := (show Tendsto (fun t => (φ t - φ 0) / t) _ (𝓝 (deriv φ 0)) by simpa [div_eq_inv_mul] using hφ.hasDerivAt.tendsto_slope_zero_right).mul hpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hk : t ^ (1 - κ) * t ^ κ = t := by
    simp [← Real.rpow_add ht]
  grind

/-- The zero-channel first coefficient is the exact l-ratio times the
one-channel second coefficient. -/
theorem crossing_diagonal_coefficient_extraction (a b c d₀ d₁ E : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hc1 : c < 1)
    (hδ : 0 < c - a - b) (hδ1 : c - a - b < 1)
    (hcn : ∀ n : ℤ, c ≠ n)
    (hδn : ∀ n : ℤ, c - a - b ≠ n)
    (hcross :
      let u := Real.Gamma c * Real.Gamma (c - a - b) *
        (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
      let v := Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
      let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
        (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
      let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
        (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
      d₀ * u * v + d₁ * w * x = 0)
    (hE : E =
      d₀ * (Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) ^ 2 +
      d₁ * (Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
        (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹) ^ 2) :
    d₀ =  lR a * lR b / (lR c * lR (a + b - c))  * E := by
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  have hΓneg : Real.Gamma (a + b - c) ≠ 0 := Real.Gamma_ne_zero
    (real_ne_neg_nat_of_frac (k := -1) (by grind)
      (by grind))
  have hv : v ≠ 0 := by
    positivity
  have hdet  :=
    crossing_connection_det_real c b hcn hδn
  have hdet0 : u * x - v * w ≠ 0 := by
    grind
  have hex : d₀ =  -w / (v * (u * x - v * w))  * (d₀ * v ^ 2 + d₁ * x ^ 2) := by
      have hw : w ≠ 0 :=  mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' (by positivity)) (by positivity)) (by positivity) 
      rw [show d₀ * v ^ 2 + d₁ * x ^ 2 = -d₀ * v * (u * x - v * w) / w by
          grind]
      have hd : u * x - w * v ≠ 0 := by grind
      field_simp
  rw [← hE, hdet] at hex
  have hratio : -(Real.Gamma (2 - c) * Real.Gamma (c - a - b) * (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹) / ( Real.Gamma c * Real.Gamma (a + b - c) * (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹  * ((c - 1) / (c - a - b))) = lR a * lR b / (lR c * lR (a + b - c)) := by
      let δ := c - a - b
      have hΓδ : Real.Gamma (-δ) ≠ 0 := Real.Gamma_ne_zero
        (real_ne_neg_nat_of_frac (k := -1) (by push_cast; dsimp [δ]; linarith only [hδ1])
          (by push_cast; dsimp [δ]; linarith only [hδ]))
      rw [show a + b - c = -δ by dsimp [δ]; ring]
      calc
        _ =  -δ / (c - 1)  * (Real.Gamma (2 - c) / Real.Gamma c) *
            (Real.Gamma δ / Real.Gamma (-δ)) * lR a * lR b := by
          unfold lR
          change -(Real.Gamma _ * Real.Gamma δ *
              (Real.Gamma _)⁻¹ * (Real.Gamma _)⁻¹) /
            ( Real.Gamma c * Real.Gamma _ * (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹  *
              ((c - 1) / δ)) = _
          field_simp
        _ = _ := dual_connection_first_multiplier c b hc hc1 hδ hδ1 a
  grind

/-- The literal dual mass at zero, retaining points outside a supplied radius. -/
def dualRetainedZeroMass (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  coulombMass γ (μ.restrict {x : ℂ | r ≤ ‖x‖}) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃

/-- The retained zero mass is a measurable functional of the supplied measure. -/
theorem dual_retainedZero_measure_measurable :
    Measurable (dualRetainedZeroMass γ α₁ α₂ α₃ r) := by
  have hD : MeasurableSet {x : ℂ | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  convert Measure.measurable_lintegral ((measurable_coulombWeight ![-2 / γ, α₁, α₂] γ ![0, 0, 1] α₃).indicator hD) using 1
  funext μ
  rw [lintegral_indicator hD]
  rfl

include hr in
/-- A fixed disk is retained at every radius at most one. -/
theorem dual_retainedZero_fixed_disk_lower :
    ENNReal.ofReal (2 ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂] : Fin 3 → ℝ) i|) *
      4 ^ (-|γ * α₃|)) * μ (Metric.ball 3 (1 / 8)) ≤
      dualRetainedZeroMass γ α₁ α₂ α₃ r μ := by
  have h := coulombMass_fixed_disk_lower γ (μ.restrict  {x | r ≤ ‖x‖} ) α₃  ![-2 / γ, α₁, α₂]  ![0, 0, 1] (by
      intro i
      fin_cases i <;> simp)
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (by
      intro x hx
      have hdist : ‖x - 3‖ < 1 / 8 := by
        grind [Metric.mem_ball, dist_eq_norm]
      have hh := norm_sub_norm_le (3 : ℂ) x
      rw [show ‖(3 : ℂ)‖ = 3 by norm_num, norm_sub_rev] at hh
      grind)] at h
  assumption

include hγ hX hγ₂ hM hq

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem dual_retainedZero_inverse_moment_uniform :
    ∃ C , 0 < C ∧ ∀ r , r ≤ 1 →
       ∫⁻ ω, dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ∂P  ≤
        ENNReal.ofReal C := by
  let w  := (2 : ℝ) ^ (-∑ i : Fin 3, |γ *  ![-2 / γ, α₁, α₂]  i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
  refine ⟨w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ *  -q  - γ ^ 2 * (-q) ^ 2 / 2)), by positivity, ?_⟩
  intro r hr
  have hb ω : dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball (3 : ℂ) (1 / 8)) ^ (-q) := by
    have hlow := dual_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r (M ω) hr
    have hanti : dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
        let _ := hM.1 ω
        simp),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
  exact ((lintegral_mono hb).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)

include hh hξ

/-- The actual first-order radial error vanishes after division by the dual power,
whenever its explicit radial exponent has the strict source margin. -/
theorem dual_radial_first_order_littleO (hXc : IsCircleAverage P X Xc) (hξ₁ : ξ < 1) (hslack : κ < 2 + γ * (Q γ - α₁) - γ ^ 2 / 2) :
    Tendsto (fun z  =>
      (∫⁻ ω, ENNReal.ofReal (‖z‖ ^ (2 : ℝ) * Real.exp
        (γ * (Xc ω 0 (-Real.log ‖z‖ + h) -
          (Q γ - α₁) * (-Real.log ‖z‖ + h)))) *
          dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P).toReal / ‖z‖ ^ κ)
      (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0) := by
  obtain ⟨C, hC, hb⟩ :=  show ∃ C , 0 < C ∧ ∀ᶠ z  in nhdsWithin 0 {z  | z ≠ 0},  ∫⁻ ω, ENNReal.ofReal (‖z‖ ^ (2 : ℝ) * Real.exp (γ * (Xc ω 0 (-Real.log ‖z‖ + h) - (Q γ - α₁) * (-Real.log ‖z‖ + h)))) * dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P  ≤ ENNReal.ofReal (C * ‖z‖ ^ (2 + γ * (Q γ - α₁) - γ ^ 2 / 2)) by
      obtain ⟨C₀, hC₀, hb⟩ := dual_outerMass_inverse_moment_uniform hX hγ hγ₂ hM _ α₂ α₃ hq
      let D := Real.exp ((γ ^ 2 / 2 - γ * (Q γ - α₁)) * h)
      refine ⟨D * C₀, mul_pos (Real.exp_pos _) hC₀, ?_⟩
      filter_upwards [(show Tendsto .. by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have he ω : ‖z‖ ^ (2 : ℝ) * Real.exp
          (γ * (Xc ω 0 (-Real.log ‖z‖ + h) - (Q γ - α₁) * (-Real.log ‖z‖ + h))) =
           D * ‖z‖ ^ (2 + γ * (Q γ - α₁) - γ ^ 2 / 2)  *
            Real.exp (γ * Xc ω 0 (-Real.log ‖z‖ + h) -
              (-Real.log ‖z‖ + h) * γ ^ 2 / 2) := by
        dsimp only [D]
        rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp]
        simp only [← Real.exp_add]
        ring_nf
      have hs : 0 ≤ D * ‖z‖ ^ (2 + γ * (Q γ - α₁) - γ ^ 2 / 2) := by
        positivity
      simp_rw [he, ENNReal.ofReal_mul hs, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dual_outerMass_circle_tilt hX hγ hγ₂ hM hXc γ _ α₁ α₂ α₃ q (by
    grind [Real.log_nonpos]) (Real.rpow_pos_of_pos hp _) (by
    apply le_trans _ (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hz.le
          (by linarith : 1 - ξ ≤ 1))
    have he : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
    simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr he)]
      exact (mul_le_mul' le_rfl (hb z ξ hz.le
              (by simpa using Real.rpow_le_rpow (norm_nonneg z) hz.le (sub_nonneg.mpr hξ₁.le)))).trans_eq (by
              rw [← ENNReal.ofReal_mul hs]
              ring_nf) 
  exact (isComplexLittleOAtZero_ofReal_iff  _).mp
    (isComplexLittleOAtZero_of_norm_le_power hslack (by
      filter_upwards [hb] with z hz
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq
        (ENNReal.toReal_ofReal (by positivity))))

omit hq

include hp hz0 hα₂ hα₃ in
/-- The source retained mass and actual restart scale supply both integrable Pareto weights;
positive finite mass is proved from source moments rather than assumed. -/
theorem dual_source_pareto_weights_integrable (hc : IsCircleAverage P X Xc) (hν : 0 < ν) (hξ1 : ξ < 1) (hα₁ : α₁ < Q γ) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ ν h Xc z
    let a := 2*ν/γ
    (∀ᵐ ω ∂P, 0 < A ω) ∧
      Integrable (fun ω =>  A ω ^(-p)*(b ω/A ω)^a) P ∧
      Integrable (fun ω =>  A ω ^(-p)*(b ω/A ω)) P := by
  let b := dual_radial_scale γ ν h Xc z
  let a := 2*ν/γ
  have hpos  :=
    (dual_source_outerMass_positive_finite_ae γ α₁ z hX hγ hγ₂ hM ξ hα₁ hα₂ hα₃ hz0 hz1 hz (by simpa using Real.rpow_le_rpow (norm_nonneg z) hz (sub_nonneg.mpr hξ1.le))).mono
        fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne
  have hβ ω : 0 ≤ b ω := by
    dsimp only [b,dual_radial_scale]
    positivity
  have h0 := (dual_radial_scale_real_expectation ν hX hγ hγ₂ hM hc a α₁ α₂ α₃ (p+a) hh hξ hξ1 (by positivity) hz0 hz).1
  have h1 := (dual_radial_scale_real_expectation ν hX hγ hγ₂ hM hc 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz).1
  simp only [show -(p+a) = -p-a by ring] at h0
  simp only [show -(p+1) = -p-1 by ring,Real.rpow_one] at h1
  refine ⟨hpos, h0.congr ?_, h1.congr ?_⟩
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a hω (hβ ω)).1.symm
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a hω (hβ ω)).2.symm

omit hγ hX hγ₂ hM hh hξ

include hp in
/-- The quarter-mass bound and relative mass perturbation pass to two additive inverse-power
bounds. This lemma is applied only where the supplied masses are finite and positive. -/
theorem reflected_ennreal_inverse_relative_comparison {d : ℝ} (hd : 0 ≤ d) {S T : ℝ≥0∞} (hS : S ≠ 0) (hSt : S ≠ ⊤) (hl : ENNReal.ofReal (1 / 4) * S ≤ T) (hu : T ≤ S + ENNReal.ofReal d * S) (hv : S ≤ T + ENNReal.ofReal d * S) :
    T ^ (-p) ≤ S ^ (-p) +
      ENNReal.ofReal (p * (1 / 4) ^ (-(p + 1)) * d) * S ^ (-p) ∧
    S ^ (-p) ≤ T ^ (-p) +
      ENNReal.ofReal (p * (1 / 4) ^ (-(p + 1)) * d) * S ^ (-p) := by
  have hTt : T ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hSt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt⟩) hu
  have hh : |T.toReal ^ (-p) - S.toReal ^ (-p)| ≤  p * (1 / 4 : ℝ) ^ (-(p + 1)) * d  * S.toReal ^ (-p) := by
      have hS : 0 < S.toReal :=  ENNReal.toReal_pos hS hSt 
      have he : (S.toReal / 4) ^ (-p - 1) * S.toReal = (1 / 4) ^ (-(p + 1)) * S.toReal ^ (-p) := by
        rw [show S.toReal / 4 =  1 / 4  * S.toReal by ring,
          Real.mul_rpow (by positivity) hS.le]
        have hpw : S.toReal ^ (-p - 1) * S.toReal = S.toReal ^ (-p) := by
          calc
            _ = S.toReal ^ (-p - 1 + 1) := Eq.trans (by simp) (Real.rpow_add hS _ _).symm
            _ = _ := by simp
        grind
      exact ((dual_negative_power_lipschitz S.toReal hp (by positivity) ( by
                              have hh := ENNReal.toReal_mono hTt hl
                              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
                              linarith  : S.toReal / 4 ≤ T.toReal) (by linarith)).trans (mul_le_mul_of_nonneg_left ( by
                                                                           have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
                                                                             ⟨hSt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt⟩) hu
                                                                           have hs' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
                                                                             ⟨hTt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt⟩) hv
                                                                           grind [ENNReal.toReal_add, ENNReal.mul_ne_top, ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal]  : |T.toReal - S.toReal| ≤ d * S.toReal) (by positivity))).trans_eq (by grind)
  have hSp := ENNReal.rpow_ne_top_of_ne_zero hS hSt (y := -p)
  have hTp := ENNReal.rpow_ne_top_of_ne_zero (ne_zero_of_lt ((ENNReal.mul_pos
                             (by positivity) hS).trans_le hl)) hTt (y := -p)
  have hRp : ENNReal.ofReal (p * (1 / 4 : ℝ) ^ (-(p + 1)) * d) * _ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSp
  refine ⟨?_, ?_⟩
  · apply (ENNReal.toReal_le_toReal hTp (ENNReal.add_ne_top.mpr ⟨hSp, hRp⟩)).mp
    rw [ENNReal.toReal_add hSp hRp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    grind
  · apply (ENNReal.toReal_le_toReal hSp (ENNReal.add_ne_top.mpr ⟨hTp, hRp⟩)).mp
    rw [ENNReal.toReal_add hTp hRp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    grind

/-- The restart scale as a measurable function of the complete signed radial path. -/
def dualPathRadialScale (γ ν h : ℝ) (z : ℂ) (A : TwoSidedPath) : ℝ :=
  Real.exp (γ*A (-Real.log ‖z‖+h)-γ*ν*(-Real.log ‖z‖+h)-2*(-Real.log ‖z‖))

/-- Fixed-time radial evaluation gives a measurable path likelihood. -/
theorem dual_path_radial_scale_measurable :
    Measurable (dualPathRadialScale γ ν h z) :=
  (((ContinuousMap.measurable_eval _).const_mul γ).sub measurable_const).sub measurable_const |>.exp

/-- The actual circle-average likelihood agrees almost surely with its radial-path version. -/
theorem dual_source_radial_scale_eq_path_ae (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) :
    dual_radial_scale γ ν h Xc z =ᵐ[P]
       fun ω => dualPathRadialScale γ ν h z (originRadialPath Xc ω)  := by
  filter_upwards [originRadialPath_eval_ae hcont] with ω hω
  unfold dual_radial_scale dualPathRadialScale
  grind

include hz0 in
/-- At the actual restart time, the path likelihood is exactly the stopped-past terminal
likelihood used in the Williams joint law. -/
theorem dual_path_radial_scale_eq_past {A : TwoSidedPath} (hT : T = -Real.log ‖z‖+h) :
    dualPathRadialScale γ ν h z A = dualPastRestartWeight γ ν T z
      (stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A) := by
  have he := dual_radial_scale_eq_restart γ ν (fun _ _ => A) h hz0 ()
  change dualPathRadialScale γ ν h .. =
    ‖z‖^(2 : ℝ)*Real.exp _ at he
  rw [he]
  unfold dualPastRestartWeight
  simp only [stopBrownianPath, ContinuousMap.coe_mk, min_self,
    radialPositiveHalf, ContinuousMap.comp_apply]
  change ‖z‖^(2 : ℝ)*Real.exp _ =
    _^(2 : ℝ)*Real.exp (γ*(A (T : ℝ)-_))
  grind

/-- The translated restarted polar mass is measurable, including extended values. -/
theorem dual_translated_polar_mass_aemeasurable {D : Ω → BrownianPath} (hD : AEMeasurable D P) {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) (hDZ : IndepFun D Z P) :
    AEMeasurable (fun ω  => ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0)
        ∂(Z ω.2).map (fun s => s-(T : ℝ))) (P.prod P) := by
  let _  := hZ.2.2.1
  let ZT ω := (Z ω).map fun s => s-(T : ℝ)
  have hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, ZT ω (Icc a b) < ⊤ := by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    change (Z ω).map _ _ < ⊤
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc, show (fun s : ℝ => s-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) by simp]
    grind
  apply ((reflected_measurable_inwardPolarMassCode γ ν).comp_aemeasurable (hD.comp_fst.prodMk (show AEMeasurable ZT P by
  exact (lateralGMC_random_translation γ hZ hD hDZ _ measurable_const).1).comp_snd)).congr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω
  exact reflected_inwardPolarMassCode_eq γ ν hω

/-- A measurable signed expectation is transported by the joint law, with both source
and reference observables explicitly measurable. -/
theorem dual_copied_joint_law_integral {Λ ζ : Type*} [MeasurableSpace Λ] [MeasurableSpace ζ] {R : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {Y : Ω → ζ} (hY : AEMeasurable Y P) {V : Ω × Ω → ℝ≥0∞} (hV : AEMeasurable V (P.prod P)) {J : Λ → ℝ≥0∞} (hJ : AEMeasurable J R) (hLaw : (P.prod P).map (fun ω => (Y ω.1,V ω)) = (P.map Y).prod (R.map J)) (G : ζ × ℝ≥0∞ → ℝ) (hG : Measurable G) :
     ∫ ω , G (Y ω.1,V ω) ∂P.prod P  =
      ∫ ω , G (Y ω.1,J ω.2) ∂P.prod R := by
  rw [← dual_independent_copy_map_law hY hJ] at hLaw
  rw [← integral_map (hY.comp_fst.prodMk hV) hG.aestronglyMeasurable,
    ← integral_map (hY.comp_fst.prodMk hJ.comp_snd) hG.aestronglyMeasurable, hLaw]

include h0 h1 in
/-- The retained zero mass equals its real-kernel integral when the fixed roots have no atoms. -/
theorem reflected_retainedZero_kernel_integral :
    reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ =
      ∫⁻ x in {x  | r ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  have h0r : (μ.restrict  {x | r ≤ ‖x‖} ) {0} = 0 := by
    apply le_zero_iff.mp
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact (measure_mono inter_subset_left).trans_eq h0
  exact (gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 h0r h0r (by
      apply le_zero_iff.mp
      rw [Measure.restrict_apply (measurableSet_singleton 1)]
      exact (measure_mono inter_subset_left).trans_eq h1)).symm

/-- The retained zero mass is bounded by the full zero mass without any atom hypothesis. -/
theorem reflected_retainedZero_le_full :
    reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ ≤
      coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ :=
  lintegral_mono' Measure.restrict_le_self fun _ => le_rfl

include h0 h1 in
/-- The full zero mass splits into the retained mass and exactly the deleted open disk. -/
theorem reflected_retainedZero_split :
    coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ =
      reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ +
        ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  rw [← gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 h0 h0 h1,
    reflected_retainedZero_kernel_integral γ α₁ α₂ α₃ r μ h0 h1]
  exact (lintegral_add_compl _ (isClosed_le continuous_const continuous_norm).measurableSet).symm.trans (by rw [show ({x  | r ≤ ‖x‖})ᶜ = Metric.ball (0 : ℂ) r by
                                                                                                                ext x
                                                                                                                simp])

include hγ hr hX hγ₂ hM hα₂ hα₃

/-- The retained zero mass of a supplied GMC is almost surely strictly positive and finite. -/
theorem reflected_retainedZero_ae_positive_finite (hα₁ : α₁ - γ / 2 < Q γ) :
    ∀ᵐ ω ∂P, 0 < reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ∧
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ < ⊤ := by
  filter_upwards [gmc_ball_mass_pos_ae hX hγ hγ₂ hM 3 (1 / 8) (by norm_num),
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1,
    reflected_rho_ae_finite γ hX hγ hγ₂ hM hα₁ hα₂ hα₃]
      with ω hb h0 h1 hf
  refine ⟨(ENNReal.mul_pos (by positivity) hb.ne').trans_le (reflected_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r _ hr), ?_⟩
  rw [← gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 h0 h0 h1,
    reflected_zero_kernel_integral_eq_rho γ α₁ α₂ α₃ h0 h1]
  assumption

end DOZZ.Proofs
