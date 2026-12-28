module

public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Fusion.MovingMassConvergence
import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.TaylorTimeIntegration
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.FourPoint.Reflected.OuterKernelLimit
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.Statements.FourPoint.DualCrossingL
import Mathlib.Tactic

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {F : ℂ → ℂ} [MeasurableSpace Ω] (γ : ℝ) {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (α₁ : ℝ) (hγ : 0 < γ) (α₂ : ℝ) (hγ2 : γ < 2) {M : Ω → Measure ℂ}
  (α₃ : ℝ) (hM : IsGMCOf P X γ M) {z : ℂ} {μ : Measure ℂ} (hz : ‖z‖ ≤ 1 / 4) (h0 : μ {0} = 0)
  (h1 : μ {1} = 0)

include hz

/-- Outside the half-unit disk, the denominator costs at most sixteen. -/
theorem fusion_exteriorSecondKernel_bound (x : ℂ) (hx : 1 / 2 ≤ ‖x‖) :
    ‖ gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2‖ ≤
      16 * gammaHalfKernel γ α₁ α₂ α₃ z x := by
  have hl :  1 / 4  ≤ ‖x - z‖ := by
    grind [norm_sub_norm_le]
  have hk : 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := div_nonneg (mul_nonneg (by positivity)
                                              (Real.rpow_nonneg (by unfold normPlus; positivity) _))
                                              (by positivity)
  rw [fusion_secondKernel_norm, div_le_iff₀ (by positivity)]
  have hs : 1 ≤ 16 * ‖x - z‖ ^ 2 := by nlinarith
  nlinarith

/-- Finiteness of the mass makes the exterior absolute integral finite, sample by sample. -/
theorem fusion_exteriorSecondKernel_integrable (hkernel :  ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ  < ⊤) :
    IntegrableOn (fun x  =>  gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2)
      (Metric.ball 0 (1 / 2))ᶜ μ := by
  refine ⟨((Complex.measurable_ofReal.comp ((fusion_measurable_gammaHalfKernel ..).comp
             (measurable_const.prodMk measurable_id))).div ((measurable_id.sub_const z).pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact (LE.le.trans (by
     apply lintegral_mono_ae
     filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
     exact ENNReal.ofReal_le_ofReal (fusion_exteriorSecondKernel_bound γ α₁ α₂ α₃ hz x (by simp_all))) (Eq.trans_le (by
simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top) (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)))).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hkernel)

omit hz

include hX hγ hγ2 hM

theorem fusion_gammaHalfMass_pos_finite_ae (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ 0 ∧
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ ⊤ := by
  have hz1 : z ≠ 1 := by
    grind [norm_one]
  have hzinj : Function.Injective  ![z, 0, 1]  := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have ha (j : Fin 3) :  ![-γ / 2, α₁, α₂]  j < Q γ := by
    fin_cases j
    · change _ / 2 < _
      unfold Q
      have : 0 < 2 / γ := by positivity
      linarith
    · change α₁ < _
      unfold Q
      linarith
    assumption
  apply coulomb_mass_pos_finite_ae <;> assumption

/-- All inverse orders are uniformly bounded, including a larger order for Vitali. -/
theorem fusionMovingMass_inverse_moment_uniform (s : ℝ) (hs : s ≤ 0) :
    ∃ C , C < ⊤ ∧ ∀ y z , ‖z‖ ≤ 1 →
       ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y z (M ω) ^ s ∂P  ≤ C := by
  obtain ⟨C, hC, hbound⟩ := fusion_rootedMass_inverse_moment_uniform hX hγ hγ2 hM ![-γ / 2, α₁, α₂] α₃ hs
  refine ⟨C, hC, ?_⟩
  intro y z hz
  rw [show  ∫⁻ ω, fusionMovingMass .. ^ s ∂P  =
      ∫⁻ ω, coulombMass γ (gmcRootedMeasure γ (y * z) (M ω))
        ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P by
      apply lintegral_congr_ae
      filter_upwards [fusionMovingMass_eq_rooted_ae hX hγ hγ2 hM α₁ α₂ α₃ y z]
        with ω hω
      grind]
  apply hbound
  intro j
  fin_cases j
  · assumption
  · norm_num
  simp

omit hX hγ hγ2 hM

/-- A measurable spatial expectation with a power bound gives an integrable Taylor time
integrand. The value at time zero is irrelevant. -/
theorem fusion_time_integrable_of_power_bound (hFm : Measurable F) (C e : ℝ) {r : ℝ} (he : -1 < e) (hF : ∀ w , w ≠ 0 → ‖w‖ ≤ r → ‖F w‖ ≤ C * ‖w‖ ^ e) (hz : z ≠ 0) (hzr : ‖z‖ ≤ r) :
    IntegrableOn (fun t  => (1 - t : ℝ) * F (t * z)) (Icc 0 1) volume := by
  have hmeas : Measurable  fun t : ℝ => (1 - t : ℝ) * F _  :=
    (Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
      (hFm.comp (Complex.measurable_ofReal.mul_const z))
  apply ((time_rpow_integral e he).1.const_mul (C * ‖z‖ ^ e)).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
  have htz : ‖t * z‖ = t * ‖z‖ := by
    simp_all
  have htr : ‖t * z‖ ≤ r := by
    rw [htz]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzr
  have hfn := hF _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) htr
  rw [htz, Real.mul_rpow ht.1 (norm_nonneg _)] at hfn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by grind)).trans (by linarith)

/-- Integrable local and exterior expectations can be split inside the time integral. -/
theorem fusion_time_split {L E : ℂ → ℂ} (hL : IntegrableOn (fun t  => (1 - t : ℝ) * L (t * z)) (Icc 0 1) volume) (hE : IntegrableOn (fun t  => (1 - t : ℝ) * E (t * z)) (Icc 0 1) volume) (h : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), F (t * z) = L (t * z) + E (t * z)) :
    (∫ t in Icc 0 1, (1 - t : ℝ) * F (t * z)) =
      (∫ t in Icc 0 1, (1 - t : ℝ) * L (t * z)) +
      (∫ t in Icc 0 1, (1 - t : ℝ) * E (t * z)) := Eq.trans (by
                                                                 apply integral_congr_ae
                                                                 filter_upwards [h] with t ht
                                                                 grind) (integral_add hL hE)

/-- Fundamental theorem of calculus for an inverse power along the positive mass segment. -/
theorem fusion_inverse_interpolation {a b : ℝ} (p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b ^ (-p) - a ^ (-p) = -p * (b - a) *
       ∫ t in Icc 0 1, (t * b + (1 - t) * a) ^ (-p - 1)  := by
  let f t := t * b + (1 - t) * a
  have hfpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t := by
    intro t ht
    have h1  := mul_nonneg ht.1 hb.le
    have h2  := mul_nonneg (sub_nonneg.mpr ht.2) ha.le
    nlinarith
  have hfc : Continuous f := by fun_prop
  have hi : IntervalIntegrable (fun t => -p * (b - a) * f t ^ (-p - 1)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    exact hfc.continuousOn.rpow_const fun t ht => Or.inl (hfpos t (by simp_all)).ne'
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => f u ^ (-p))
      (-p * (b - a) * f t ^ (-p - 1)) t := by
    intro t ht
    have hf : HasDerivAt f (b - a) t := by
      convert (hasDerivAt_id t).mul_const b |>.add
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a) using 1 <;> simp [f, Pi.add_def, sub_eq_add_neg]
    convert hf.rpow_const  (Or.inl (hfpos t (by simp_all)).ne') using 1; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  grind [intervalIntegral.integral_of_le, integral_Icc_eq_integral_Ioc, integral_const_mul]

include h0 h1

/-- The zero-kernel integral is the literal rho with effective charge `α₁-γ/2`. -/
theorem reflected_zero_kernel_integral_eq_rho :
     ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ  =
      rho γ μ (α₁ - γ / 2) α₂ α₃ := by
  have ha0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simp_all
  have ha1 : ∀ᵐ x ∂μ, x ≠ 1 := by
    rw [ae_iff]; simp_all
  apply lintegral_congr_ae
  filter_upwards [ha0, ha1] with x hx0 hx1
  exact congrArg ENNReal.ofReal (reflected_zero_kernel_weight γ α₁ α₂ α₃ hx0 hx1)

/-- The moving root is absent from the retained region, so no atom assumption at `z` is needed. -/
theorem reflected_outerMass_eq_kernel_integral (ξ : ℝ) (hz : ‖z‖ < ‖z‖ ^ (1 - ξ)) :
    gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ =
      ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := (gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z (by simp_all) (by
                                                            apply le_zero_iff.mp
                                                            rw [Measure.restrict_apply (measurableSet_singleton 0)]
                                                            exact (measure_mono inter_subset_left).trans_eq h0) (by
                                                            apply le_zero_iff.mp
                                                            rw [Measure.restrict_apply (measurableSet_singleton 1)]
                                                            exact (measure_mono inter_subset_left).trans_eq h1)).symm

end DOZZ.Proofs
