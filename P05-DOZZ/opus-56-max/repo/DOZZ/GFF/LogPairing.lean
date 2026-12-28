module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Function.L2Space
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GFF.Potential

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace DOZZ

variable (R : ℝ) {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The square of the planar logarithmic singularity is integrable on every ball.

Near zero, `|log r| r^(1/4)` is bounded, so the square is dominated by a constant times
`r^(-1/2)`, which is locally integrable in dimension two. Away from zero the same domination
follows from the elementary logarithm-versus-power bound. -/
theorem integrable_log_norm_sq_on_ball :
    IntegrableOn (fun z : ℂ =>  Real.log ‖z‖  ^ 2) (ball 0 R) := by
  have hα : (1 / 2 : ℝ) < Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  have hdecay : ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball (0 : ℂ) R),
      ‖ Real.log ‖z‖  ^ 2‖ ≤ 16 * max R 1 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mem_ball_zero_iff] at hz
    have hz0 : ‖z‖ ≤ max R 1 := hz.le.trans (by simp)
    by_cases hzsmall : ‖z‖ ≤ 1
    · by_cases hzzero : ‖z‖ = 0
      · simp [hzzero]
      · have hzNe : z ≠ 0 := by
          simp_all
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzNe
        have hrootpos : 0 < ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
        have hb := Real.abs_log_mul_self_rpow_lt _ _ hpos hzsmall
          (by norm_num : (0 : ℝ) < 1 / 4)
        have hmulAbs : |Real.log ‖z‖| * ‖z‖ ^ (1 / 4 : ℝ) ≤ 4 := by
          have hb' := hb.le
          simp_all [abs_of_pos (Real.rpow_pos_of_pos hpos _)]
        have hpow : (‖z‖ ^ (1 / 4 : ℝ)) ^ 2 = ‖z‖ ^ (1 / 2 : ℝ) := by
          rw [pow_two, ← Real.rpow_add hpos]
          ring_nf
        have hmul :  Real.log ‖z‖  ^ 2 * ‖z‖ ^ (1 / 2 : ℝ) ≤ 16 := by
          have hs := (sq_le_sq₀
            (by positivity)
            (by norm_num : (0 : ℝ) ≤ 4)).2 hmulAbs
          grind [sq_abs]
        have hsmall :  _ ≤ 16 * ‖z‖ ^ (-(_ : ℝ)) := ((le_div_iff₀ hrootpos).2 hmul).trans_eq (by rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg z)])
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsmall.trans (mul_le_mul_of_nonneg_right
          (by simp)
          (by positivity))
    · have hpos : 0 < ‖z‖ :=
        (by norm_num : (0 : ℝ) < 1).trans (lt_of_not_ge hzsmall)
      have hlog : 0 ≤ Real.log _ := Real.log_nonneg (le_of_not_ge hzsmall)
      have hl : Real.log ‖z‖ ≤ 4 * ‖z‖ ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div (norm_nonneg z)
          (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      have hpowmul : (‖z‖ ^ (1 / 4 : ℝ)) ^ 2 = ‖z‖ ^ (1 / 2 : ℝ) := by
        rw [pow_two, ← Real.rpow_add hpos]
        ring_nf
      have hsq :  Real.log ‖z‖  ^ 2 ≤ 16 * ‖z‖ ^ (1 / 2 : ℝ) := by
        nlinarith
      have hrootmul : ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) = ‖z‖ := by
        calc
          _ = ‖z‖ ^ (1 / 2 + 1 / 2 : ℝ) := by rw [← Real.rpow_add hpos]
          _ = _ := by norm_num
      have hpow : ‖z‖ ^ (1 / 2 : ℝ) ≤ max R 1 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
        calc
          _ =
              ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) / ‖z‖ ^ (1 / 2 : ℝ) := by
            field_simp
          _ ≤ max R 1 / ‖z‖ ^ (1 / 2 : ℝ) := by
            bound
          _ = _ := by
            grind [Real.rpow_neg]
      grind [Real.norm_eq_abs]
  exact integrableOn_ball_of_norm_le_rpow (by simp) hα hdecay ((Real.measurable_log.comp measurable_norm).pow_const 2 |>.aestronglyMeasurable)

/-- A square-integrable real function belongs to `L²`. -/
theorem memLp_two_of_integrable_norm_sq {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hsq : Integrable (fun x => ‖f x‖ ^ 2) μ) : MemLp f 2 μ := (integrable_norm_rpow_iff hf (by norm_num) (by simp)).mp (by simpa using hsq)

/-- The logarithmic kernel is integrable against pairs of continuous compactly supported densities. -/
theorem integrable_logKernelPair {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) (huc : HasCompactSupport u)
    (hvc : HasCompactSupport v) :
    Integrable (fun q : ℂ × ℂ => u q.1 * v q.2 * -Real.log ‖q.1 - q.2‖) (volume.prod volume) := by
  obtain ⟨R, hR⟩ := (huc.isCompact.isBounded.union hvc.isCompact.isBounded).subset_ball 0
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball 0 (R + R))) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h1 : Integrable ((ball (0 : ℂ) (R + R)).indicator fun z => Real.log ‖z‖) :=
    (integrable_indicator_iff measurableSet_ball).2 (((memLp_two_iff_integrable_sq (by fun_prop : Measurable _).aestronglyMeasurable).2
      (integrable_log_norm_sq_on_ball (R + R))).integrable one_le_two)
  obtain ⟨C, hC⟩ := huc.exists_bound_of_continuous hu
  refine (((hv.integrable_of_hasCompactSupport hvc).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h1).bdd_mul (c := C)
    (hu.comp continuous_fst).neg.aestronglyMeasurable (ae_of_all _ fun p => (norm_neg _).trans_le (hC p.1))).congr (ae_of_all _ fun p => ?_)
  by_cases h : u p.1 = 0 ∨ v p.2 = 0
  · rcases h with h | h <;> simp [h]
  · push Not at h
    have h2 : p.1 - p.2 ∈ ball (0 : ℂ) (R + R) := by
      have h3 := mem_ball_zero_iff.1 (hR (Or.inl (subset_tsupport _ h.1)))
      have h4 := mem_ball_zero_iff.1 (hR (Or.inr (subset_tsupport _ h.2)))
      exact mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt (add_lt_add h3 h4))
    simp [h2]
    ring

/-- The total mass of a test density. -/
def testMass (f : TestFn) : ℝ := ∫ z, f z

/-- The planar logarithmic pairing of two test densities. -/
def testFnLogPairing (f g : TestFn) : ℝ := ∫ q : ℂ × ℂ, f q.1 * g q.2 * -Real.log ‖q.1 - q.2‖

/-- The pinning moment of a test density. -/
def testFnPotential (f : TestFn) : ℝ := ∫ z, f z * Real.log (max 1 ‖z‖)

/-- The covariance is a product integral, and splits into its logarithmic and pinning terms. -/
theorem gffCov_eq_integral_gffKernel (f g : TestFn) :
    gffCov f g = ∫ p : ℂ × ℂ, f p.1 * gffKernel p.1 p.2 * g p.2 ∧
      gffCov f g = testFnLogPairing f g + testFnPotential f * testMass g + testMass f * testFnPotential g := by
  have hc (f : TestFn) : Continuous fun z => f z * Real.log (max 1 ‖z‖) := f.contDiff.continuous.mul
    ((continuous_const.max continuous_norm).log fun z => (zero_lt_one.trans_le (le_max_left _ _)).ne')
  have hp (f : TestFn) : Integrable fun z => f z * Real.log (max 1 ‖z‖) := (hc f).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hi (f : TestFn) : Integrable f := f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have h1 := integrable_logKernelPair f.contDiff.continuous g.contDiff.continuous f.hasCompactSupport g.hasCompactSupport
  have h2 := (hp f).mul_prod (hi g)
  have h3 := (hi f).mul_prod (hp g)
  have he : (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2 * g p.2) = fun p => f p.1 * g p.2 * -Real.log ‖p.1 - p.2‖ +
      f p.1 * Real.log (max 1 ‖p.1‖) * g p.2 + f p.1 * (g p.2 * Real.log (max 1 ‖p.2‖)) := by
    ext p
    simp only [gffKernel, normPlus]
    ring
  have h4 : gffCov f g = ∫ p : ℂ × ℂ, f p.1 * gffKernel p.1 p.2 * g p.2 :=
    (integral_prod _ (he ▸ (h1.add h2).add h3 : Integrable (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2 * g p.2) (volume.prod volume))).symm
  refine ⟨h4, h4.trans ?_⟩
  rw [he, Measure.volume_eq_prod]
  exact (integral_add (h1.add h2) h3).trans (congrArg₂ (· + ·) ((integral_add h1 h2).trans (congrArg₂ (· + ·) rfl
    (integral_prod_mul (fun z => f z * Real.log (max 1 ‖z‖)) g))) (integral_prod_mul f fun z => g z * Real.log (max 1 ‖z‖)))

end DOZZ
