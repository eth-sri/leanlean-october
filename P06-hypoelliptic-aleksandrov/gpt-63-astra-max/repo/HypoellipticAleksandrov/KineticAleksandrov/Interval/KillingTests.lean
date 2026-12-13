module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusAssembly
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlock
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.Field

/-! # The bounded-interval source setting and its supplied evolution

Bounded intervals are already admissible in the terminal evolution theorem.
This specialization retains the shared kernel, composition, covariance and marginal witnesses.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay

section
variable {a c : ℝ} (hac : a < c)
include hac

/-- Every nonempty bounded open interval is an admissible evolution domain. -/
theorem interval_admissible :
    IsAdmissibleEvolutionDomain (PDE.oneDimensionalAxisBox a c) :=
  Or.inr (Or.inr ⟨rfl, a, c, hac, rfl⟩)

end

open HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-! # Kinetic scaling on bounded intervals

The interval is the literal affine preimage under `v = v₀ + r Y`.
Transport and ellipticity constants are unchanged; position scales by `r³`.
-/

/-- The affine preimage of an interval, with no fallback outside that domain. -/
theorem scaledDomain_interval a c v₀ r :
    scaledDomain (PDE.oneDimensionalAxisBox a c) v₀ r =
      PDE.oneDimensionalAxisBox ((a - v₀ 0) / r.1) ((c - v₀ 0) / r.1) := by
  ext Y
  simp only [scaledDomain, mem_ofPred_eq, PDE.mem_oneDimensionalAxisBox_iff,
    PDE.vecOneCoordinate, mem_Ioo, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_lt_iff₀ r.2, lt_div_iff₀ r.2]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

section
variable {a c : ℝ} (hac : a < c) (v₀ : PDE.Vec 1) (r : {r : ℝ // 0 < r})
include hac

/-- Rescaled endpoints remain strictly ordered. -/
theorem scaled_interval_endpoints :
    (a - v₀ 0) / r.1 < (c - v₀ 0) / r.1 :=
  (div_lt_div_iff_of_pos_right r.2).2 (sub_lt_sub_right hac _)

/-- Admissibility of the rescaled interval. -/
theorem scaled_interval_admissible :
    IsAdmissibleEvolutionDomain (scaledDomain (PDE.oneDimensionalAxisBox a c) v₀ r) := by
  rw [scaledDomain_interval]
  exact interval_admissible (scaled_interval_endpoints hac v₀ r)

end

/-- The source kinetic affine map carries the rescaled stationary interval to the original. -/
theorem mapsDomain_interval a c σ₀ v₀ z₀
    b r :
    (KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r).MapsDomain
      (PDE.oneDimensionalAxisBox a c) stationary
      (scaledDomain (PDE.oneDimensionalAxisBox a c) v₀ r) stationary := by
  intro τ
  ext Y
  simp only [movingDomain, stationary, PDE.mem_translateSet_iff_sub_mem,
    sub_zero, mem_preimage, scaledDomain, mem_ofPred_eq]
  rfl

/-- Fourier affine image and exact total-variation equality on the rescaled interval. -/
theorem realizes_ofRadius_interval_fourier_tv a c σ₀ hac
    v₀ z₀ b r
    {B}
    {S}
    {K}
    (hreal : RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary
      (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
      (zIndependentCoefficient B) b S K)
    {S'}
    {K'}
    (hreal' : RealizesTerminalEvolution (scaledDomain (PDE.oneDimensionalAxisBox a c) v₀ r)
      stationary (measurableSet_of_isAdmissibleEvolutionDomain
        (scaled_interval_admissible hac v₀ r))
      (zIndependentCoefficient (scaledCoefficient B σ₀ v₀ r)) (scaledDrift b v₀ r) S' K')
    q'
    ξ ν ν'
    (hν : IsFourierProjection K (KineticAffineScaling.queryMap
      (mapsDomain_interval a c σ₀ v₀ z₀ b r) q') ξ ν)
    (hν' : IsFourierProjection K' q' (r.1 ^ 3 • ξ) ν') :
    (∀ E, MeasurableSet E →
      ν E = Complex.exp (-Complex.I *
        ((r.1 ^ 2 * (q'.1.2.1 - q'.1.1) * PDE.vecDot ξ (b v₀) : ℝ))) *
        ν' ((fun Y => v₀ + r.1 • Y) ⁻¹' E)) ∧
      totalVariationNorm ν = totalVariationNorm ν' :=
        KineticAffineScaling.realizes_fourier_tv _ (interval_admissible hac)
          (zeroCurve_piecewiseC1 1) (scaled_interval_admissible hac v₀ r)
          hreal (by
            rw [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift]
            exact hreal') q' ξ ν ν' hν hν'

/-! # Structural clauses for a supplied interval evolution

The existence theorem produces a second evolution. Uniqueness identifies its kernel with the
supplied realizing kernel, transferring all structural clauses without new premises.
-/

/-- The clauses hold for every kernel realizing the same interval problem. -/
theorem interval_evolution_clauses
    {lam Lam m Lb a c} (hac : a < c)
    B b
    (hs : SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b)
    hJ
    S
    K
    (hr : RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K) :
    IsDomainMonotoneEvolution (PDE.oneDimensionalAxisBox a c) stationary
      (zIndependentCoefficient B) b K ∧
    HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K ∧
    IsTranslationCovariantEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ K := by
  obtain ⟨S₀, K₀, hr₀, hm, hp, hc⟩ :=
    exists_unitBlock_evolution exists_terminalEvolution_of_classical
      (by norm_num) lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b hs (PDE.oneDimensionalAxisBox a c) stationary (interval_admissible hac) (zeroCurve_piecewiseC1 1)
  have hK := (terminalEvolution_unique (PDE.oneDimensionalAxisBox a c) stationary
    (interval_admissible hac) (zIndependentCoefficient B) b S S₀ K K₀ hr hr₀).2
  subst K₀
  exact ⟨hm, hp, hc⟩

end HypoellipticAleksandrov.KineticAleksandrov.Interval

/-! # Fourier kernels on the actual interval velocity fiber

Starting velocities belong to the interval. The ambient extension is literally zero
outside the interval, as required for killed-kernel composition.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open Set MeasureTheory HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay

variable {a c : ℝ}

/-- The displacement Fourier measure, with initial position zero and velocity in `J`. -/
def intervalFourierKernel
    (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : PDE.Vec 1)
    (v : PDE.oneDimensionalAxisBox a c) : ComplexMeasure (PDE.Vec 1) :=
  fourierProjection K (movingQuery σ τ hστ v.1 0
    (by simpa only [movingDomain_stationary] using v.2)) ξ

/-- Characterization by the same ambient master measure and Fourier phase. -/
theorem intervalFourierKernel_spec
    K
    σ τ hστ ξ
    (v : PDE.oneDimensionalAxisBox a c) :
    IsFourierProjection K (movingQuery σ τ hστ v.1 0
      (by simpa only [movingDomain_stationary] using v.2)) ξ
      (intervalFourierKernel K σ τ hστ ξ v) :=
  fourierProjection_spec K _ ξ

/-- Extend the killed interval Fourier kernel by the zero measure outside the interval. -/
def intervalFourierKernelZero
    (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : PDE.Vec 1) :
    PDE.Vec 1 → ComplexMeasure (PDE.Vec 1) :=
  Function.extend Subtype.val (intervalFourierKernel K σ τ hστ ξ) (fun _ => 0)

section
variable (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary) (σ τ : ℝ)

/-- The zero extension agrees with the actual kernel at every interval velocity. -/
theorem intervalFourierKernelZero_coe hστ ξ
    (v : PDE.oneDimensionalAxisBox a c) :
    intervalFourierKernelZero K σ τ hστ ξ v.1 =
      intervalFourierKernel K σ τ hστ ξ v :=
  Subtype.val_injective.extend_apply _ _ v

/-- Outside the interval the extension is the zero measure. -/
theorem intervalFourierKernelZero_of_notMem hστ ξ v
    (hv : v ∉ PDE.oneDimensionalAxisBox a c) :
    intervalFourierKernelZero K σ τ hστ ξ v = 0 := Function.extend_apply' _ _ v (by
    rintro ⟨w, rfl⟩
    exact hv w.2)

/-- The killed Fourier kernel is a contraction. -/
theorem intervalFourierKernel_totalVariation_le_one hστ ξ
    (v : PDE.oneDimensionalAxisBox a c) :
    totalVariationNorm (intervalFourierKernel K σ τ hστ ξ v) ≤ 1 :=
  fourierProjection_totalVariation_le_one K _ ξ _
    (intervalFourierKernel_spec K σ τ hστ ξ v)

end

end HypoellipticAleksandrov.KineticAleksandrov.Interval

/-! # Composition of interval Fourier kernels with their zero extension -/

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open MeasureTheory Set HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay
variable {a c : ℝ}

section
variable (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary)

/-- Evaluations of the killed zero extension are measurable on ambient velocity space. -/
theorem measurable_intervalFourierKernelZero_apply
    (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c))
    σ τ hστ ξ
    E (hE : MeasurableSet E) :
    Measurable (fun v => intervalFourierKernelZero K σ τ hστ ξ v E) := by
  have hm := (MeasurableEmbedding.subtype_coe hJ).measurable_extend
    (show Measurable (fun v => intervalFourierKernel K σ τ hστ ξ v E) from (measurable_fourierProjection_apply K ξ E hE).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_subtype_coe.prodMk measurable_const))).subtype_mk)
    (measurable_const (a := (0 : ℂ)))
  convert hm using 1
  funext v
  by_cases hv : v ∈ PDE.oneDimensionalAxisBox a c
  · exact (congrArg (· E)
      (intervalFourierKernelZero_coe K σ τ hστ ξ ⟨v, hv⟩)).trans (Subtype.val_injective.extend_apply
        (intervalFourierKernel K σ τ hστ ξ · E) (fun _ => 0) ⟨v, hv⟩).symm
  · rw [intervalFourierKernelZero_of_notMem K σ τ hστ ξ v hv]
    exact (Function.extend_apply'
      (f := Subtype.val)
      (intervalFourierKernel K σ τ hστ ξ · E) (fun _ => (0 : ℂ)) v
      (by grind)).symm

/-- Chapman--Kolmogorov on an interval, integrating the killed zero extension. -/
theorem intervalFourierKernel_composition
    hJ
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ K)
    σ r τ hσr hrτ ξ
    v E (hE : MeasurableSet E) :
    intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v E =
      ∫ᵛ v', intervalFourierKernelZero K r τ hrτ ξ v' E
        ∂[ContinuousLinearMap.mul ℝ ℂ; intervalFourierKernel K σ r hσr ξ v] := by
  let p : EvolutionState (PDE.oneDimensionalAxisBox a c) stationary σ :=
    ⟨(v.1, 0), ⟨by simp, mem_univ _⟩⟩
  let f := fun v' => intervalFourierKernelZero K r τ hrτ ξ v' E
  let g := (E ×ˢ univ).indicator (fourierPhase ξ 0)
  have hf := measurable_intervalFourierKernelZero_apply K hJ r τ hrτ ξ E hE
  have hgb : ∃ C, ∀ w, ‖g w‖ ≤ C := by
    refine ⟨1, fun w => ?_⟩
    by_cases hw : w ∈ E ×ˢ univ
    · simpa [g, indicator_of_mem hw] using (norm_fourierPhase ξ 0 w).le
    · simp [g, indicator_of_notMem hw, norm_zero, zero_le_one]
  rw [fourierProjection_integral_complex K _ ξ _
    (intervalFourierKernel_spec K σ r hσr ξ v) f hf
      ⟨1, fun v' => (show ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ ≤ 1 from by
          by_cases hv : v' ∈ PDE.oneDimensionalAxisBox a c
          · exact intervalFourierKernelZero_coe K r τ hrτ ξ ⟨v', hv⟩ ▸
              by
                have he :=
                  (measure_mono (subset_univ E)).trans
                    (intervalFourierKernel_totalVariation_le_one K r τ hrτ ξ ⟨v', hv⟩)
                exact (VectorMeasure.norm_measure_le_variation (ne_of_lt (he.trans_lt ENNReal.one_lt_top))).trans (ENNReal.toReal_mono ENNReal.one_ne_top he)
          · rw [intervalFourierKernelZero_of_notMem K r τ hrτ ξ v' hv]
            simp)⟩]
  change _ = ∫ w, f w.1 * fourierPhase ξ 0 w
    ∂K.master (evolutionQueryOfState (PDE.oneDimensionalAxisBox a c)
      stationary σ r hσr p)
  rw [intervalFourierKernel_spec K σ τ (hσr.trans hrτ) ξ v E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  change (∫ w, g w ∂K.master
    (evolutionQueryOfState (PDE.oneDimensionalAxisBox a c)
      stationary σ τ (hσr.trans hrτ) p)) = _
  rw [master_integral_composition K hJ hcomp σ r τ hσr hrτ p g
    ((continuous_fourierPhase ξ 0).measurable.indicator
      (hE.prod MeasurableSet.univ)) hgb,
    master_integral_eq_fiber K hJ σ r hσr p
      (fun w => f w.1 * fourierPhase ξ 0 w)
      ((hf.comp measurable_fst).mul (continuous_fourierPhase ξ 0).measurable)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  let wv : PDE.oneDimensionalAxisBox a c :=
    ⟨w.1.1, by simpa using w.2.1⟩
  change (∫ w', g w' ∂K.master
    (movingQuery r τ hrτ wv.1 w.1.2
      (by simpa only [movingDomain_stationary] using wv.2))) =
    intervalFourierKernelZero K r τ hrτ ξ wv.1 E * fourierPhase ξ 0 w.1
  rw [intervalFourierKernelZero_coe K r τ hrτ ξ wv, ← show fourierProjection K (movingQuery r τ hrτ wv.1 w.1.2 (by simpa only [movingDomain_stationary] using wv.2)) ξ = intervalFourierKernel K r τ hrτ ξ wv from by
      let p : EvolutionState (PDE.oneDimensionalAxisBox a c) stationary r :=
        ⟨(wv.1, 0), ⟨by simp, mem_univ _⟩⟩
      have hq : evolutionQueryOfState (PDE.oneDimensionalAxisBox a c) stationary r τ hrτ
          (evolutionStateShift (PDE.oneDimensionalAxisBox a c) stationary r w.1.2 p) =
          movingQuery r τ hrτ wv.1 w.1.2
            (by simp) := by
        apply Subtype.ext
        simp [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift, movingQuery, p]
      have ht := fourierProjection_translation hJ K hcov r τ hrτ p w.1.2 ξ
      rw [hq] at ht
      exact ht,
    fourierProjection_spec K _ ξ E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ), ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w'
  by_cases hw' : w'.1 ∈ E
  · simp only [g, indicator_of_mem (show w' ∈ E ×ˢ univ from ⟨hw', mem_univ _⟩)]
    rw [fourierPhase_factor ξ 0 w.1 w', mul_comm]
    rfl
  · simp [g, indicator_of_notMem
      (show w' ∉ E ×ˢ univ from fun hw => hw' hw.1), zero_mul]

end

end HypoellipticAleksandrov.KineticAleksandrov.Interval

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay
open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

/-! # Total-variation product bound for Fourier kernel composition -/

/-- Temporal Fourier composition contracts total variation by the largest terminal norm. -/
theorem intervalFourierKernel_totalVariation_composition {a c}
    K
    hJ
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ K)
    σ r τ hσr hrτ ξ v :
    totalVariationNorm (intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤
      totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) *
        ⨆ v' : PDE.oneDimensionalAxisBox a c,
          totalVariationNorm (intervalFourierKernel K r τ hrτ ξ v') := by
  classical
  let ν := intervalFourierKernel K σ r hσr ξ v
  let ν' := intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v
  let C := ⨆ v' : PDE.oneDimensionalAxisBox a c,
    totalVariationNorm (intervalFourierKernel K r τ hrτ ξ v')
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by simp
  by_contra hn
  obtain ⟨P, _, hPd, hPm, hPgt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation ν' MeasurableSet.univ (lt_of_not_ge hn)
  have hsum : ∑ E ∈ P, ‖ν' E‖ₑ ≤ totalVariationNorm ν * C := by
    calc
      _ ≤ ∑ E ∈ P, ∫⁻ v', ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        apply Finset.sum_le_sum
        intro E hEP
        rw [intervalFourierKernel_composition K hJ hcomp hcov σ r τ hσr hrτ ξ v E (hPm E hEP)]
        exact (VectorMeasure.enorm_integral_le_lintegral_enorm).trans
          (by
            simpa only [one_mul] using
              mul_le_mul' hB (le_refl
                (∫⁻ v', ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation)))
      _ = ∫⁻ v', ∑ E ∈ P, ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        rw [lintegral_finsetSum P (fun E hEP =>
          (measurable_intervalFourierKernelZero_apply K hJ r τ hrτ ξ E (hPm E hEP)).enorm)]
      _ ≤ ∫⁻ v', C ∂ν.variation := by
        apply lintegral_mono
        intro v'
        change (∑ E ∈ P, ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ) ≤ C
        by_cases hv' : v' ∈ PDE.oneDimensionalAxisBox a c
        · rw [intervalFourierKernelZero_coe K r τ hrτ ξ ⟨v', hv'⟩]
          exact (VectorMeasure.le_variation (intervalFourierKernel K r τ hrτ ξ ⟨v', hv'⟩)
            MeasurableSet.univ (fun E _ => subset_univ E) hPd).trans
            (le_iSup (fun x => totalVariationNorm (intervalFourierKernel K r τ hrτ ξ x))
              ⟨v', hv'⟩)
        · simp [intervalFourierKernelZero_of_notMem K r τ hrτ ξ v' hv', zero_apply, enorm_zero,
            Finset.sum_const_zero, zero_le]
      _ = totalVariationNorm ν * C := by
        rw [lintegral_const, mul_comm]
  exact (not_lt_of_ge hsum) hPgt

/-! # The literal error-function heat barrier

The half-line barrier in Lemma 3.8 is defined by its source integral.
For positive time and ellipticity its heat equation and concavity give the supersolution.
-/

/-- The source error function, using the oriented integral also for negative arguments. -/
def intervalErf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in 0..x, Real.exp (-t ^ 2)

/-- The half-line heat barrier; derivative statements require positive ellipticity and time. -/
def intervalHeat (lam θ x : ℝ) : ℝ :=
  intervalErf (x / (2 * Real.sqrt (lam * θ)))

/-- The derivative of the literal error-function integral. -/
theorem hasDerivAt_intervalErf x :
    HasDerivAt intervalErf ((2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)) x := by
  have hc : Continuous (fun t => Real.exp (-t ^ 2)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _

/-- The error function vanishes at the origin. -/
@[simp] theorem intervalErf_zero : intervalErf 0 = 0 := by
  simp only [intervalErf, intervalIntegral.integral_same, mul_zero]

/-- The error function is smooth, with the source C-infinity order. -/
theorem contDiff_intervalErf : ContDiff ℝ (⊤ : ℕ∞) intervalErf := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun x => (hasDerivAt_intervalErf x).differentiableAt, ?_⟩
  have heq := by
    funext x
    exact (hasDerivAt_intervalErf x).deriv
  rw [heq]
  fun_prop

/-- Strict increase of the literal error function. -/
theorem strictMono_intervalErf : StrictMono intervalErf := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_intervalErf x).deriv]
  exact mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos)) (Real.exp_pos _)

section
variable {x : ℝ} (hx : 0 ≤ x)
include hx

/-- Nonnegativity of the error function on the nonnegative half-line. -/
theorem intervalErf_nonneg : 0 ≤ intervalErf x := by
  simpa using strictMono_intervalErf.monotone hx

/-- Every finite nonnegative argument leaves a strictly positive Gaussian tail. -/
theorem intervalErf_lt_one : intervalErf x < 1 := by
  have hi := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have : NeZero (volume.restrict (Ioi x)) := ⟨by simp⟩
  have htail : 0 < ∫ t in Ioi x, Real.exp (-t ^ 2) :=
    integral_exp_pos hi.integrableOn
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
    (hi.integrableOn) hx
  have hfull := by
    simpa using integral_gaussian_Ioi 1
  rw [hfull] at hsplit
  have hlt : (∫ t in 0..x, Real.exp (-t ^ 2)) < Real.sqrt Real.pi / 2 := by linarith
  have hk : 0 < 2 / Real.sqrt Real.pi := div_pos (by norm_num)
    (Real.sqrt_pos.2 Real.pi_pos)
  have hnorm : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp
  simpa [intervalErf, hnorm] using mul_lt_mul_of_pos_left hlt hk

end

/-- Gaussian normalization gives the error-function limit at positive infinity. -/
theorem tendsto_intervalErf_atTop :
    Filter.Tendsto intervalErf Filter.atTop (nhds 1) := by
  have hi := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
    Filter.tendsto_id).const_mul (2 / Real.sqrt Real.pi)
  have hfull := by
    simpa using integral_gaussian_Ioi 1
  rw [hfull] at ht
  have hnorm : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp
  rw [hnorm] at ht
  exact ht

/-- Spatial derivative of the heat barrier. -/
theorem hasDerivAt_intervalHeat_space lam θ
    x :
    HasDerivAt (intervalHeat lam θ)
      ((2 / Real.sqrt Real.pi) * Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2) /
        (2 * Real.sqrt (lam * θ))) x := by
  unfold intervalHeat
  simpa only [Function.comp_def, id_eq, mul_one_div] using
    (hasDerivAt_intervalErf (x / (2 * Real.sqrt (lam * θ)))).comp x
      ((hasDerivAt_id x).div_const (2 * Real.sqrt (lam * θ)))

/-- Spatial derivative written as an equality of functions. -/
theorem deriv_intervalHeat_space lam θ :
    deriv (intervalHeat lam θ) = fun x =>
      (2 / Real.sqrt Real.pi) * Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2) /
        (2 * Real.sqrt (lam * θ)) := by
  funext x
  exact (hasDerivAt_intervalHeat_space lam θ x).deriv

section
variable {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
include hlam hθ

/-- Second spatial derivative of the barrier. -/
theorem deriv2_intervalHeat_space
    x :
    deriv (deriv (intervalHeat lam θ)) x =
      -(2 * x * (2 / Real.sqrt Real.pi) *
        Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2)) /
        (2 * Real.sqrt (lam * θ)) ^ 3 := by
  rw [deriv_intervalHeat_space]
  have h := ((((hasDerivAt_id x).div_const (2 * Real.sqrt (lam * θ))).pow 2).neg.exp
    |>.const_mul (2 / Real.sqrt Real.pi)).div_const (2 * Real.sqrt (lam * θ))
  dsimp only [id_eq, Pi.neg_apply, Pi.pow_apply] at h
  rw [h.deriv]
  ring

/-- Time derivative of the barrier. -/
theorem hasDerivAt_intervalHeat_time
    x :
    HasDerivAt (fun t => intervalHeat lam t x)
      (-(2 * x * lam * (2 / Real.sqrt Real.pi) *
        Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2)) /
        (2 * Real.sqrt (lam * θ)) ^ 3) θ := by
  have h := (hasDerivAt_intervalErf (x / (2 * Real.sqrt (lam * θ)))).comp θ
    ((hasDerivAt_const θ x).div
      ((((hasDerivAt_id θ).const_mul lam).sqrt (mul_pos hlam hθ).ne').const_mul 2) (mul_ne_zero (by norm_num)
      (Real.sqrt_pos.2 (mul_pos hlam hθ)).ne'))
  dsimp only [id_eq, Function.comp_def, Pi.div_apply] at h
  convert h using 1
  · rfl
  · field_simp
    ring

end

/-- The source supersolution inequality for any coefficient at least `lam`. -/
theorem intervalHeat_supersolution {lam θ x A}
    (hlam : 0 < lam) (hθ : 0 < θ) (hx : 0 ≤ x) (hA : lam ≤ A) :
    deriv (fun t => intervalHeat lam t x) θ =
        lam * deriv (deriv (intervalHeat lam θ)) x ∧
      deriv (deriv (intervalHeat lam θ)) x ≤ 0 ∧
      0 ≤ deriv (fun t => intervalHeat lam t x) θ -
        A * deriv (deriv (intervalHeat lam θ)) x := by
  have heq :
    deriv (intervalHeat lam · x) θ =
    lam * deriv (deriv (intervalHeat lam θ)) x := by
    rw [(hasDerivAt_intervalHeat_time hlam hθ x).deriv,
      deriv2_intervalHeat_space hlam hθ]
    ring
  have hneg : deriv (deriv (intervalHeat lam θ)) x ≤ 0 := by
    rw [deriv2_intervalHeat_space hlam hθ]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact neg_nonpos.2 (by positivity)
    · positivity
  refine ⟨heq, hneg, ?_⟩
  rw [heq, ← sub_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hA) hneg

open Filter Topology

/-! # Positive-time regularity and terminal limit of the half-line killing barrier -/

/-- The heat barrier is jointly smooth wherever its time parameter is positive. -/
theorem contDiffAt_intervalHeat {lam} (hlam : 0 < lam)
    p (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => intervalHeat lam q.1 q.2) p :=
      contDiff_intervalErf.contDiffAt.comp p
        (contDiffAt_snd.div (contDiffAt_const.mul
          ((contDiffAt_const.mul contDiffAt_fst).sqrt (mul_pos hlam hp).ne'))
          (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (mul_pos hlam hp)).ne'))

/-- Positive distance has terminal heat-barrier limit one as time decreases to zero. -/
theorem tendsto_intervalHeat_time_zero {lam x} (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto (fun θ => intervalHeat lam θ x) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have hsg : Tendsto (fun θ => 2 * Real.sqrt (lam * θ))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by
      have ht : Tendsto (fun θ : ℝ => θ) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hm : Tendsto (lam * ·) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul ht
      simpa using
        (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hm)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hlam hθ))
  exact tendsto_intervalErf_atTop.comp (hsg.inv_tendsto_nhdsGT_zero.const_mul_atTop hx)

/-- Fixed positive-time heat barriers are increasing with spatial distance. -/
theorem intervalHeat_mono_distance {lam θ} (hlam : 0 < lam) (hθ : 0 < θ) :
    Monotone (intervalHeat lam θ) :=
      fun x y hxy => strictMono_intervalErf.monotone
        ((div_le_div_iff_of_pos_right (mul_pos (by norm_num)
          (Real.sqrt_pos.2 (mul_pos hlam hθ)))).mpr hxy)

open HypoellipticAleksandrov.Parabolic

/-! # Scalar jets of the affine endpoint heat barrier -/

/-- The one-dimensional native Hessian is the iterated scalar derivative. -/
theorem scalarSpatialHessian_one u (p : TimeVelocity 1) :
    scalarSpatialHessian u p 0 0 =
      deriv (deriv (fun v => u (p.1, fun _ => v))) (p.2 0) := by
  let g :=
    fun v => scalarSpatialGradient u (p.1, v)
  have hg : (fun t => g (fun _ => t) 0) =
      deriv (fun v => u (p.1, fun _ => v)) := by
    funext t
    exact (HypoellipticAleksandrov.KineticAleksandrov.Autonomous.scalar_deriv_eq_native (fun v => u (p.1, v)) (fun _ => t)).symm
  have he := HypoellipticAleksandrov.KineticAleksandrov.Autonomous.scalar_deriv_eq_native (g · 0) p.2
  rw [hg] at he
  have hi : (fderiv ℝ (g · 0) p.2) (PDE.basisVec 0) =
      (fderiv ℝ g p.2 (PDE.basisVec 0)) 0 := by
    let E := PDE.scalarToVecOneContinuousLinearEquiv.symm
    change (fderiv ℝ (E ∘ g) p.2) (PDE.basisVec 0) = _
    rw [E.comp_fderiv]
    rfl
  exact hi.symm.trans he.symm

/-- Affine pullback of the scalar heat barrier has its expected first derivative. -/
theorem deriv_intervalHeat_affine lam θ s e :
    deriv (fun y => intervalHeat lam θ (s * (y - e))) =
      fun y => s * deriv (intervalHeat lam θ) (s * (y - e)) := by
  funext y
  have h := (hasDerivAt_intervalHeat_space lam θ (s * (y - e))).comp y
    (((hasDerivAt_id y).sub_const e).const_mul s)
  dsimp only [Function.comp_def, id_eq] at h
  rw [h.deriv, (hasDerivAt_intervalHeat_space lam θ (s * (y - e))).deriv]
  ring

/-- Affine pullback of the scalar heat barrier has its expected second derivative. -/
theorem deriv2_intervalHeat_affine {lam θ} (_hlam : 0 < lam) (_hθ : 0 < θ)
    s e y :
    deriv (deriv (fun z => intervalHeat lam θ (s * (z - e)))) y =
      s ^ 2 * deriv (deriv (intervalHeat lam θ)) (s * (y - e)) := by
  have hd : DifferentiableAt ℝ (deriv (intervalHeat lam θ)) (s * (y - e)) := by
    rw [deriv_intervalHeat_space]
    fun_prop
  have h := (hd.hasDerivAt.comp y (((hasDerivAt_id y).sub_const e).const_mul s)).const_mul s
  dsimp only [Function.comp_def, id_eq] at h
  rw [deriv_intervalHeat_affine, h.deriv]
  ring

/-- The regularized terminal barrier based at an endpoint, with inward orientation `s`. -/
def endpointHeat (lam τ ε s e : ℝ) (p : TimeVelocity 1) : ℝ :=
  intervalHeat lam (τ - p.1 + ε) (s * (p.2 0 - e))

section
variable {lam τ ε s e : ℝ} (hlam : 0 < lam)
include hlam

section
variable (p : TimeVelocity 1) (hp : 0 < τ - p.1 + ε)
include hp

/-- Joint regularity of the regularized endpoint barrier. -/
theorem contDiffAt_endpointHeat :
    ContDiffAt ℝ (⊤ : ℕ∞) (endpointHeat lam τ ε s e) p :=
      (contDiffAt_intervalHeat hlam (τ - p.1 + ε, s * (p.2 0 - e)) hp).comp p
        (f := fun q => (τ - q.1 + ε, s * (q.2 0 - e)))
          (((contDiffAt_const.sub contDiffAt_fst).add contDiffAt_const).prodMk
            (contDiffAt_const.mul
              (((contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffAt.comp p contDiffAt_snd).sub
                contDiffAt_const)))

/-- The time derivative reverses the forward half-line time. -/
theorem scalarTimeDerivative_endpointHeat :
    scalarTimeDerivative (endpointHeat lam τ ε s e) p =
      -deriv (fun θ => intervalHeat lam θ (s * (p.2 0 - e))) (τ - p.1 + ε) := by
  have h := (hasDerivAt_intervalHeat_time hlam hp (s * (p.2 0 - e))).comp p.1
    (((hasDerivAt_const p.1 τ).sub (hasDerivAt_id p.1)).add_const ε)
  dsimp only [Function.comp_def, id_eq, Pi.sub_apply] at h
  change deriv (fun r => intervalHeat lam (τ - r + ε) (s * (p.2 0 - e))) p.1 = _
  rw [h.deriv, (hasDerivAt_intervalHeat_time hlam hp (s * (p.2 0 - e))).deriv]
  ring

end

/-- The endpoint barrier is a backward supersolution under the source ellipticity bound. -/
theorem endpointHeat_operator_nonpos (hs : s ^ 2 = 1) B p
    (hp : 0 < τ - p.1 + ε) (hx : 0 ≤ s * (p.2 0 - e))
    (hB : lam ≤ B p.1 p.2 0 0) :
    scalarParabolicOperator B 0 (endpointHeat lam τ ε s e) p ≤ 0 := by
  rw [scalarParabolicOperator_apply, scalarTimeDerivative_endpointHeat hlam p hp]
  simp only [matrixContraction, Fin.sum_univ_one, Pi.zero_apply, PDE.vecDot,
    zero_mul, add_zero]
  rw [show scalarSpatialHessian (endpointHeat lam τ ε s e) p 0 0 = deriv (deriv (intervalHeat lam (τ - p.1 + ε))) (s * (p.2 0 - e)) from by
      rw [scalarSpatialHessian_one]
      change deriv (deriv (fun v => intervalHeat lam (τ - p.1 + ε) (s * (v - e))))
        (p.2 0) = _
      rw [deriv2_intervalHeat_affine hlam hp, hs, one_mul]]
  have h := (intervalHeat_supersolution hlam hp hx hB).2.2
  linarith

end

/-! # Terminal comparison on a bounded interval

The comparison lemma is an internal maximum-principle tool. Its supersolution data
will be discharged by the positive-time error-function barrier.
-/

/-- A smooth supersolution dominates the supplied scalar terminal solution on an interval. -/
theorem interval_terminal_comparison {a c lam Lam σ τ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam)
    B (hB : IsSectionTwoCoefficient lam Lam B)
    F V U
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution (PDE.oneDimensionalAxisBox a c)
      stationary (zIndependentCoefficient B) τ F V)
    (hUc : ContinuousOn U (scalarParabolicClosedCylinder σ τ
      (PDE.oneDimensionalAxisBox a c)))
    (hUj : ∀ p ∈ scalarParabolicOpenCylinder σ τ (PDE.oneDimensionalAxisBox a c),
      ContDiffAt ℝ 2 U p)
    (hUs : ∀ p ∈ scalarParabolicOpenCylinder σ τ (PDE.oneDimensionalAxisBox a c),
      scalarParabolicOperator B 0 U p ≤ 0)
    (hterm : ∀ v ∈ closure (PDE.oneDimensionalAxisBox a c), F v ≤ U (τ, v))
    (hlat : ∀ p ∈ scalarParabolicLateralFace σ τ (PDE.oneDimensionalAxisBox a c),
      0 ≤ U p) :
    ∀ v ∈ closure (PDE.oneDimensionalAxisBox a c), V (σ, v) ≤ U (σ, v) := by
  let J := PDE.oneDimensionalAxisBox a c
  let W : KineticPoint 1 → ℝ := fun p => V (p.time, p.position) - U (p.time, p.position)
  let r := ![σ, τ]
  have hr : StrictMono r := (Fin.strictMono_iff_lt_succ).mpr (by
    intro i
    have hi := Fin.eq_zero i
    subst i
    exact hστ)
  have hopen : IsOpen (ParabolicProbe.scalarPastOpenCylinder J stationary τ) := by
    have he : ParabolicProbe.scalarPastOpenCylinder J stationary τ = Iio τ ×ˢ J := by
      ext p
      simp
    rw [he]
    exact isOpen_Iio.prod (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac))
  have hVj : ∀ p ∈ scalarParabolicOpenCylinder σ τ J, ContDiffAt ℝ 2 V p := by
    intro p hp
    have hm : p ∈ ParabolicProbe.scalarPastOpenCylinder J stationary τ :=
      ⟨hp.1.2, by simpa using hp.2⟩
    exact ((hV.2.2.1 p hm).contDiffAt (hopen.mem_nhds hm)).of_le (by norm_num)
  have hmax : ∀ p ∈ maximumClosedTube J stationary σ τ, W p ≤ 0 := by
    apply movingDomain_maximumPrinciple (B := zIndependentCoefficient B)
      (drift := fun _ => 0) (Or.inr ⟨rfl, a, c, hac, rfl⟩) 0 r hr
    · exact continuous_const.continuousOn
    · exact ((hV.2.1).comp (continuous_time.prodMk continuous_position).continuousOn
        (fun p
          hp => ⟨hp.1.2, hp.2⟩)).sub (hUc.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun p
          hp =>
          ⟨hp.1, by simpa using hp.2⟩))
    · exact Or.inl (fun p _ z => rfl)
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      exact ⟨(hv.differentiableAt (by norm_num)).comp p.time (by fun_prop) |>.sub
        ((hu.differentiableAt (by norm_num)).comp p.time (by fun_prop)),
        (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id)).sub
          (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id)),
        differentiableAt_const (V (p.time, p.position) - U (p.time, p.position))⟩
    · intro i p hp
      exact (posDef_of_loewner_lower hlam (hB.2.2.2.2.1 p.time p.position)).posSemidef
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      rw [HypoellipticAleksandrov.KineticAleksandrov.Decay.lifted_operator_of_continuous B (fun _ => 0) (fun q => V q - U q) p,
        HypoellipticAleksandrov.KineticAleksandrov.Decay.scalar_difference_operator_of_continuous B V U (p.time, p.position)
        ((hv.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        ((hu.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id))
        (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id))]
      have hsol := hV.2.2.2.1 (p.time, p.position)
        ⟨hp.1.2, hp.2⟩
      change scalarParabolicOperator B 0 V (p.time, p.position) = 0 at hsol
      rw [hsol, zero_sub]
      exact neg_nonneg.mpr (hUs _ hm)
    · intro p hp hpt
      change V (p.time, p.position) - U (p.time, p.position) ≤ 0
      rw [hV.2.2.2.2.1 (p.time, p.position)
        ⟨hpt, hp.2⟩]
      apply sub_nonpos.mpr
      rw [show p.time = τ from hpt]
      exact hterm _ (by simpa using hp.2)
    · intro p hp hfront
      change V (p.time, p.position) - U (p.time, p.position) ≤ 0
      rw [hV.2.2.2.2.2 (p.time, p.position) ⟨hp.1.2, hfront⟩, zero_sub]
      exact neg_nonpos.mpr (hlat _ ⟨hp.1, by
        simpa using hfront⟩)
  intro v hv
  exact sub_nonpos.mp (hmax ⟨σ, v, 0⟩ ⟨⟨le_rfl, hστ.le⟩, by
    simpa using hv⟩)

open scoped MatrixOrder

/-! # Regularized endpoint comparison and its terminal limit

Smooth compact tests are scaled strictly below one. Compactness of their supports
makes the positive endpoint distance uniform, permitting the terminal epsilon limit.
-/

/-- Coordinates of the closure of an interval satisfy the closed endpoint bounds. -/
theorem interval_coordinate_closure {a c} {v}
    (hv : v ∈ closure (PDE.oneDimensionalAxisBox a c)) : a ≤ v 0 ∧ v 0 ≤ c := by
  refine closure_minimal ?_ ((isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) continuous_const)) hv
  intro w hw
  have hh := PDE.mem_oneDimensionalAxisBox_iff.mp hw
  exact ⟨hh.1.le, hh.2.le⟩

/-- Smooth tests on the interval satisfy the endpoint killing estimate.
The endpoint geometry premises are discharged for both endpoints in `Killing`. -/
theorem interval_endpoint_test_bound {a c lam Lam σ τ s e : ℝ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam) (hs : s ^ 2 = 1)
    B (hB : IsSectionTwoCoefficient lam Lam B)
    hJ
    K
    (hpar : HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (hdpos : ∀ v ∈ PDE.oneDimensionalAxisBox a c, 0 < s * (v 0 - e))
    (hdnonneg : ∀ v ∈ closure (PDE.oneDimensionalAxisBox a c), 0 ≤ s * (v 0 - e))
    v hv
    φ (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφJ : tsupport φ ⊆ PDE.oneDimensionalAxisBox a c)
    (hφ : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1) :
    (∫ w, φ w ∂P K hJ (scalarQuery σ τ hστ.le v hv)) ≤
      intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
  let μ := P K hJ (scalarQuery σ τ hστ.le v hv)
  obtain ⟨Q, _hfirst, _hid, _hpos, _hsub, _hcomp, hrepr,
    _hmeas, _hend, _hkc, hsolve⟩ := hpar (fun _ _ _ _ => rfl)
  have hscaled : ∀ κ : ℝ, 0 ≤ κ → κ < 1 →
      κ * (∫ w, φ w ∂μ) ≤ intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
    intro κ hκ0 hκ1
    let F : BoundedBorel (PDE.Vec 1) :=
      ⟨fun w => κ * φ w, measurable_const.mul hφs.continuous.measurable,
        ⟨1, zero_le_one, fun w => by
          rw [abs_of_nonneg (mul_nonneg hκ0 (hφ w).1)]
          exact (mul_le_of_le_one_right hκ0 (hφ w).2).trans hκ1.le⟩⟩
    obtain ⟨V, hV, heval, _hunique⟩ := hsolve τ F
      ⟨contDiff_const.mul hφs, hφc.mul_left, by
        simpa using (tsupport_mul_subset_right.trans hφJ)⟩
    have hεbound : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        V (σ, v) ≤ intervalHeat lam (τ - σ + ε) (s * (v 0 - e)) := by
      have endpointHeat_terminal_domination :
        ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        ∀ v ∈ tsupport φ, κ * φ v ≤ intervalHeat lam ε (s * (v 0 - e)) := by
        by_cases hempty : (tsupport φ).Nonempty
        · have hc : Continuous (fun v : PDE.Vec 1 => s * (v 0 - e)) := by fun_prop
          obtain ⟨v₀, hv₀, hmin⟩ := hφc.exists_isMinOn hempty hc.continuousOn
          filter_upwards [((tendsto_intervalHeat_time_zero hlam ((fun w hw => hdpos w (hφJ hw)) v₀ hv₀)).eventually (eventually_gt_nhds hκ1)), self_mem_nhdsWithin] with ε hε hεpos v hv
          calc κ * φ v ≤ κ := mul_le_of_le_one_right hκ0 (hφ v).2
            _ ≤ intervalHeat lam ε (s * (v₀ 0 - e)) := hε.le
            _ ≤ intervalHeat lam ε (s * (v 0 - e)) :=
              intervalHeat_mono_distance hlam hεpos (hmin hv)
        · exact Eventually.of_forall fun _ v hv => (hempty ⟨v, hv⟩).elim
      filter_upwards [(endpointHeat_terminal_domination), self_mem_nhdsWithin] with ε hdomε hε
      have hε0 : 0 < ε := hε
      apply interval_terminal_comparison hac hστ hlam B hB F V
        (endpointHeat lam τ ε s e) hV
      · intro p hp
        exact (contDiffAt_endpointHeat hlam p (by linarith only [hp.1.2, hε0])).continuousAt
          |>.continuousWithinAt
      · intro p hp
        exact (contDiffAt_endpointHeat hlam p (by linarith only [hp.1.2, hε0])).of_le (by simp)
      · intro p hp
        exact endpointHeat_operator_nonpos hlam hs B p (by linarith only [hp.1.2, hε0])
          (hdpos _ hp.2).le (by
              simpa using ((hB.2.2.2.2.1 p.1 p.2).diag_nonneg (i := 0)))
      · intro w hw
        change κ * φ w ≤ intervalHeat lam (τ - τ + ε) (s * (w 0 - e))
        rw [sub_self, zero_add]
        by_cases hwφ : w ∈ tsupport φ
        · exact hdomε w hwφ
        · rw [image_eq_zero_of_notMem_tsupport hwφ, mul_zero]
          exact intervalErf_nonneg (div_nonneg (hdnonneg w hw) (by positivity))
      · intro p hp
        exact intervalErf_nonneg (div_nonneg (hdnonneg _ (frontier_subset_closure hp.2))
          (by positivity))
      · exact subset_closure
          (show v ∈ PDE.oneDimensionalAxisBox a c from
            by simpa using hv)
    have hbound := ge_of_tendsto (by
      have hc := (contDiffAt_intervalHeat hlam (τ - σ, s * (v 0 - e))
        (sub_pos.mpr hστ)).continuousAt
      have ht0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have ht1 := by simpa using ht0.const_add (τ - σ)
      exact hc.tendsto.comp
        (f := fun ε : ℝ => (τ - σ + ε, s * (v 0 - e)))
          (ht1.prodMk_nhds (tendsto_const_nhds (x := s * (v 0 - e))))) hεbound
    have he := heval σ hστ.le ⟨v, hv⟩
    rw [hrepr] at he
    have hi : (∫ w, φ w ∂μ) =
        ∫ w : EvolutionPosition (PDE.oneDimensionalAxisBox a c) stationary τ, φ w.1
          ∂parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩ :=
            integral_map measurable_subtype_coe.aemeasurable
              hφs.continuous.measurable.aestronglyMeasurable
    rw [hi, ← integral_const_mul]
    exact he ▸ hbound
  apply le_of_tendsto (by
    have hκ : Tendsto (fun κ : ℝ => κ) (nhdsWithin 1 (Iio 1)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hκ.mul_const (∫ w, φ w ∂μ))
  filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with κ hκ0 hκ1
  exact hscaled κ hκ0.le hκ1

end HypoellipticAleksandrov.KineticAleksandrov.Interval
