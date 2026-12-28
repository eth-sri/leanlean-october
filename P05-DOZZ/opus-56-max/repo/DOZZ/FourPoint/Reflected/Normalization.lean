module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
public import DOZZ.FourPoint.Fusion.DifferenceKernel
public import DOZZ.FourPoint.Fusion.ScaledTimeConvergence
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Fusion.ScaledLocalMixedRooting
public import DOZZ.FourPoint.Fusion.RootOnlyConvergence
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Fusion.MixedSpatialSplit
public import DOZZ.FourPoint.Fusion.LocalSpatialBound
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Fusion.RootOnlyMass
import DOZZ.GMC.Construction.RootedMeasureKernel
import Mathlib.Analysis.Complex.Basic
public import DOZZ.Hypergeom.ODE.PathLift
public import Mathlib.Basic.Real.Basic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Hypergeom.PhysicalRange
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
import Mathlib.Analysis.InnerProductSpace.Calculus
public import DOZZ.FourPoint.Dual.OuterInverseGuard
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {κ γ p a : ℝ} (α ν c : ℝ) {δ : ℝ} (B b ε α₁ : ℝ) {t : ℝ} (hc : 0 < c) (α' α₂ : ℝ)
  (hγ₂ : γ < 2) (hc₁ : c < 1) {ξ : ℝ} (α₃ : ℝ) {z : ℂ} (hγ : γ ≠ 0) (hp : 0 < p) (hδ : 0 < δ)
  (h : ℝ) (hδ₁ : δ < 1) (hz : ‖z‖ < ‖z‖ ^ (1 - ξ))

include hp in
/-- The inverse power is Lipschitz above any strictly positive lower mass. -/
theorem dual_negative_power_lipschitz {l : ℝ} (hl : 0 < l) (ha : l ≤ a) (hb : l ≤ b) :
    |a ^ (-p) - b ^ (-p)| ≤ p * l ^ (-p - 1) * |a - b| := by
  have hd : ∀ x ∈ Ici l,
      HasDerivAt (fun y  => y ^ (-p)) ( -p  * x ^ (-p - 1)) x := by
    intro x hx
    apply Real.hasDerivAt_rpow_const <;> grind
  have hbound : ∀ x ∈ Ici l, ‖deriv (fun y  => y ^ (-p)) x‖ ≤ p * l ^ (-p - 1) := by
    intro x hx
    rw [(hd x hx).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
      abs_of_nonneg (Real.rpow_nonneg (hl.trans_le hx).le _)]
    grind [mul_le_mul_of_nonneg_left, Real.rpow_le_rpow_of_nonpos]
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hbound (convex_Ici l)
     hb   ha 
  assumption

def fusionLocalR1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *
    (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in Metric.ball (0 : ℂ) (1 / 2),
          (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (x - t * z) ^ 2 ∂M ω) ∂P))

def fusionLocalR2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
    (∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in Metric.ball (0 : ℂ) (1 / 2),
          (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (‖x - t * z‖ ^ 2 : ℝ) ∂M ω) ∂P))

/-- The mixed phase is the norm squared, leaving the same real time weight. -/
theorem fusion_mixed_time_scaling_factor (e : ℝ) (ht : 0 < t) (hz : z ≠ 0) :
    z * star z * (‖t * z‖ ^ e : ℝ) =
      (‖z‖ ^ (e + 2) : ℝ) * (t ^ e : ℝ) := by
  rw [show z * star z = (‖z‖ ^ (2 : ℕ) : ℝ) by simpa only [starRingEnd_apply, Complex.normSq_eq_norm_sq] using Complex.mul_conj z, show ‖t * z‖ = t * ‖z‖ by simp [Real.norm_of_nonneg ht.le], Real.mul_rpow ht.le (norm_nonneg _), show ‖z‖ ^ (e + 2) = ‖z‖ ^ (2 : ℕ) * ‖z‖ ^ e by
      rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
      ring_nf]
  push_cast
  ring

/-- The norm little-o convention also gives convergence of the signed complex quotient. -/
theorem fusion_normalized_tendsto_of_littleO {F : ℂ → ℂ} (h : IsComplexLittleOAtZero κ F) :
    Tendsto (fun z => F z / (‖z‖ ^ κ : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  unfold IsComplexLittleOAtZero at h
  rw [show  {z : ℂ | z ≠ 0}  = {0}ᶜ by rfl] at h
  simpa only [norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using h

/-- The complex connection determinant `gauss_connection_det` specializes to real Gamma entries. -/
theorem crossing_connection_det_real (hc : ∀ n : ℤ, c ≠ n) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
     Real.Gamma c * Real.Gamma (c - a - b) *
        (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹  *
      (Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
        (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹) -
       Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹  *
      (Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
        (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹) =
    (c - 1) / (c - a - b) := by
  have hd := gauss_connection_det a b c (by
      intro n hn
      apply hc n
      exact_mod_cast hn) (by
      intro n hn
      apply hδ n
      exact_mod_cast hn)
  rw [show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by simp, show c - a =  c - a  by simp, show c - b = ((c - b : ℝ) : ℂ) by simp, show (a : ℂ) + (b : ℂ) - (c : ℂ) = ((a + b - c : ℝ) : ℂ) by simp, show (2 : ℂ) - c = (2 - c : ℝ) by simp, show (1 : ℂ) - a = (1 - a : ℝ) by simp, show (1 : ℂ) - b = (1 - b : ℝ) by simp, show (a : ℂ) - (c : ℂ) + 1 = ((a - c + 1 : ℝ) : ℂ) by simp, show (b : ℂ) - (c : ℂ) + 1 = ((b - c + 1 : ℝ) : ℂ) by simp, show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by simp] at hd
  grind [Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_injective]

include hγ in
/-- The second-channel parameter satisfies C₁ = 1 − (C₀ − A − B). -/
theorem dual_seed_channel_parameter :
    gaussParameterC γ (2 / γ) ε =
      1 - (gaussParameterC γ (2 / γ) α -
        gaussParameterA γ (2 / γ) α ε α' - gaussParameterB γ (2 / γ) α ε α') := by
  unfold gaussParameterC gaussParameterA gaussParameterB Q
  grind

include hγ₂ in
/-- All arguments in the two crossing multipliers lie in their strict Gamma intervals. -/
theorem dual_seed_parameter_intervals (hγ : 0 < γ) (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ) (hs : 2 * Q γ + 2 / γ < α + ε + α') :
    let A := gaussParameterA γ (2 / γ) α ε α'
    let B := gaussParameterB γ (2 / γ) α ε α'
    let C₀ := gaussParameterC γ (2 / γ) α
    let C₁ := gaussParameterC γ (2 / γ) ε
    0 < A ∧ A < 1 / 2 ∧
      0 < B ∧ B < 1 ∧ 0 < C₀ ∧ C₀ < 1 ∧ 0 < C₁ ∧ C₁ < 1 ∧
      -1 < A + B - C₀ ∧ A + B - C₀ < 0 ∧
      -1 < C₁ - 1 ∧ C₁ - 1 < 0 ∧
      1 < C₁ - A - B + 1 ∧ C₁ - A - B + 1 < 2 ∧
      0 < C₁ - A ∧ C₁ - A < 1 ∧ 0 < C₁ - B ∧ C₁ - B < 1 ∧
      0 < gaussK₂ A B C₀ := by
  obtain ⟨hA, hAB, hBC, hC, hδ, hδ₁, _, hK₂⟩ :=
    gauss_physical_parameter_range hγ hγ₂ (Or.inr rfl) hs hα hε hα'
  have hC₁ := dual_seed_channel_parameter α ε α' hγ.ne'
  have hAhalf : gaussParameterA γ (2 / γ) α ε α' < 1 / 2 := by
    linarith
  grind

include hc hc₁ hδ hδ₁

/-- The first connection ratio is precisely the literal l-function multiplier. -/
theorem dual_connection_first_multiplier (A : ℝ) :
     -δ / (c - 1)  * (Real.Gamma (2 - c) / Real.Gamma c) *
      (Real.Gamma δ / Real.Gamma (-δ)) * lR A * lR B =
        lR A * lR B / (lR c * lR (-δ)) := by
  have hrecC : Real.Gamma (2 - c) = (1 - c) * Real.Gamma (1 - c) := by
    rw [show 2 - c =  1 - c  + 1 by ring]
    apply Real.Gamma_add_one <;> grind
  have hrecδ : Real.Gamma (1 - -δ) = δ * Real.Gamma δ := by
    rw [show 1 - -δ = δ + 1 by ring]
    exact Real.Gamma_add_one hδ.ne'
  unfold lR
  grind

/-- The second connection ratio has its own Gamma recurrence simplification. -/
theorem dual_connection_second_multiplier_base :
     (c - 1) / δ  * (Real.Gamma (2 - c) / Real.Gamma c) *
      (Real.Gamma (-δ) / Real.Gamma δ) = lR (-δ) * lR (2 - c) := by
  have hrecC : Real.Gamma c = (c - 1) * Real.Gamma (c - 1) := by
    have hr := Real.Gamma_add_one (by grind : c - 1 ≠ 0)
    grind
  have hrecδ : Real.Gamma (1 - -δ) = δ * Real.Gamma δ := by
    rw [show 1 - -δ = δ + 1 by ring]
    exact Real.Gamma_add_one hδ.ne'
  unfold lR
  grind

omit hc hc₁ hδ hδ₁

/-- Reciprocal l-ratios agree even with the totalized convention. -/
theorem dual_lR_one_sub_eq_inv : lR (1 - t) = (lR t)⁻¹ := by
  unfold lR
  simp

/-- The dual density is nonnegative, including its prescribed root values. -/
theorem dual_kernel_nonneg (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) :
    0 ≤ dualFusionKernel γ α₁ α₂ α₃ z x := div_nonneg
                                       (mul_nonneg (by positivity)
                                         (Real.rpow_nonneg (by unfold normPlus; positivity) _))
                                       (by positivity)

include hγ hz in
/-- The retained mass `dualOuterMass` is exactly the full open region required by comparison. -/
theorem dual_outerMass_eq_comparison_region {μ : Measure ℂ} (h0 : μ {0} = 0) (h1 : μ {1} = 0) (hs : μ (Metric.sphere 0 (‖z‖ ^ (1 - ξ))) = 0) :
    dualOuterMass γ α₁ α₂ α₃ μ z ξ =
      ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) < ‖x‖} ∩ ({0, 1})ᶜ,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ := by
  rw [show dualOuterMass .. = ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) < ‖x‖}, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ by
      grind [dual_outerMass_eq_kernel_integral, reflected_exterior_integral_open]]
  exact reflected_open_exterior_remove_roots μ _ ((norm_nonneg z).trans_lt hz) h1

include hγ₂ hz in
/-- The supplied ordinary GMC has precisely the open retained mass almost surely. -/
theorem dual_source_outerMass_eq_comparison_region {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) :
    ∀ᵐ ω ∂P, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ =
      ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) < ‖x‖} ∩ ({0, 1})ᶜ,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω := by
  filter_upwards [reflected_gmc_sphere_null hX hγ 0 hγ₂ hM 0,
    reflected_gmc_sphere_null hX hγ 0 hγ₂ hM 1,
    reflected_gmc_sphere_null hX hγ (‖z‖ ^ (1 - ξ)) hγ₂ hM 0]
      with ω h0 h1 hs
  simp at h0 h1
  apply dual_outerMass_eq_comparison_region <;> grind

include hγ in
/-- The leading reflection power is exactly a Cameron–Martin likelihood at shift `2ν`. -/
theorem reflected_radial_tilt_identity :
    Real.exp (γ * B - γ * ν * (t + h) - γ ^ 2 / 2 * t) ^ (2 * ν / γ) =
      Real.exp (-(γ * ν) * t) * Real.exp (2 * ν * B - 2 * ν ^ 2 * (t + h)) := by
  rw [← Real.exp_mul, ← Real.exp_add]
  grind

/-- The first-order error is exactly the `γ` likelihood times a deterministic scale. -/
theorem reflected_radial_first_order_tilt_identity :
    Real.exp (γ * B - γ * ν * (t + h) - γ ^ 2 / 2 * t) =
      Real.exp (-γ * ν * (t + h) + γ ^ 2 / 2 * h) *
        Real.exp (γ * B - γ ^ 2 / 2 * (t + h)) := by
  rw [← Real.exp_add]
  ring_nf

/-- The scale `exp(-κt)` is the literal norm power when `t=-log r`. -/
theorem reflected_log_radius_power {r : ℝ} (hr : 0 < r) :
    Real.exp (-κ *  -Real.log r ) = r ^ κ := by
  rw [Real.rpow_def_of_pos hr]
  ring_nf

/-- The half-charge four-point zero-mode exponent. -/
theorem fourPointSExp_gammaHalf :
    fourPointSExp γ (-γ / 2) α₁ α₂ α₃ =
      (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ := by
  unfold fourPointSExp
  ring

include hp

/-- The exact prefactor cancels the inner reflected coefficient, without a finiteness premise. -/
theorem reflected_prefactor_cancel {μ : ℝ} (R C : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) :
     2 * μ ^ (-p) / γ * Real.Gamma p  *
      (1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ * R * C) = R * C := by
  have hpow : μ ^ (-p) * μ ^ p = 1 := by
    simp [← Real.rpow_add hμ]
  have hΓ  := (Real.Gamma_pos_of_pos hp).ne'
  grind

end DOZZ.Proofs
