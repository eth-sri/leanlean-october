module

public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
import DOZZ.Hypergeom.ODE.CutPlanePathIndependence
import DOZZ.FourPoint.BPZ.DegenerateFourPointBPZ
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT

public section

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- In the half-unit disk, a fixed softened kernel dominates the unsoftened
negative insertion. Its reference point is separated from both fixed roots. -/
theorem diagonal_bpz_weight_bound {γ χ : ℝ} (a b c : ℝ) (hγχ : 0 ≤ γ * χ) {z : ℂ} (x : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ENNReal.ofReal (bpzSoftWeight γ χ a b c 0 z x) ≤
      ENNReal.ofReal (4 ^ |γ * χ / 2|) *
        ENNReal.ofReal (bpzSoftWeight γ χ a b c 1 (1 / 2) x) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((show bpzSoftWeight .. ≤ bpzSoftWeight γ χ a b c 1 z x by
      unfold bpzSoftWeight
      grind [mul_le_mul_of_nonneg_right, bpzBaseWeight_nonneg, Real.rpow_le_rpow, Complex.normSq_nonneg]).trans (by
      unfold bpzSoftWeight
      have hh := mul_le_mul_of_nonneg_right (bpzSoft_rpow_le_of_norm_le_one (a := γ * χ / 2) (ε := 1) (by norm_num) x _ (by
                                    have h := norm_sub_le (1 / 2 : ℂ) z
                                    norm_num at h
                                    linarith)) (bpzBaseWeight_nonneg (γ := γ)
        (χ := χ) (α₁ := a) (α₂ := b) (α₃ := c) x)
      linarith))

theorem degenerateFourPoint_diagonal_classification {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {γ μ χ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ) (hχ : χ = γ / 2 ∨ χ = 2 / γ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + χ < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    let a := gaussParameterA γ χ α₁ α₂ α₃
    let b := gaussParameterB γ χ α₁ α₂ α₃
    let c := gaussParameterC γ χ α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
          (‖gaussFMinus H a b c z‖ ^ 2 +
            gaussCoefficientRatio a b c *
              ‖gaussFPlus H a b c z‖ ^ 2) := by
  have hχpos : 0 < χ := by
    bound
  have hcont : ContinuousAt (fourPointT P M γ μ (-χ) α₁ α₂ α₃) 0 := by
      let s := fourPointSExp γ (-χ) α₁ α₂ α₃
      have hsp : 0 < s := by
        apply div_pos _ hγ
        linarith
      have hmass : ∀ᵐ ω ∂P,
          ContinuousAt (fun z : ℂ => bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z) 0 := by
        filter_upwards [bpzMass_lt_top_ae (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
          P X hX hγ hγ₂ M hM hχpos hα₁ hα₂ hα₃ 1 (1 / 2) (by norm_num) (by norm_num)] with ω hω
        let bound (x : ℂ) := ENNReal.ofReal (4 ^ |γ * χ / 2|) *
ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 1 (1 / 2) x)
        have hfin : ∫⁻ x, bound x ∂((M ω) : Measure ℂ) ≠ ⊤ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.ne
        apply tendsto_lintegral_filter_of_dominated_convergence bound
        · exact Eventually.of_forall fun z => ENNReal.measurable_ofReal.comp
            (measurable_bpzSoftWeight 0 z)
        · filter_upwards [ by
              filter_upwards [Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)]
                with z hz
              exact (show ‖z‖ < 1 / 2 by simp_all).le ] with z hz
          exact ae_of_all _ fun x => diagonal_bpz_weight_bound α₁ α₂ α₃ (mul_pos hγ hχpos).le x hz
        · assumption
        · apply ae_of_all
          intro x
          exact (ENNReal.continuous_ofReal.comp (((show Continuous _ by fun_prop).rpow_const fun _ => Or.inr (by positivity)).mul
                                             continuous_const)).continuousAt.tendsto
      have hm z : AEMeasurable (fun ω => bpzMass γ χ α₁ α₂ α₃ 0 _ z) P :=
        gmc_lintegral_aemeasurable hX hγ hγ₂ hM (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z))
      obtain ⟨k, hk, hlower⟩ := bpzMass_ge_farBall   
          1 zero_le_one
      let bound (ω : Ω) := ENNReal.ofReal (k ^ (-s)) *
ENNReal.rpow (M ω (bpzFarBall 1)) (-s)
      have hboundfin : ∫⁻ ω, bound ω ∂P < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (bpz_farBall_negMoment_lt_top P X hX hγ hγ₂ M hM 1 s hsp.le)
      have hbnd z (hz : ‖z‖ ≤ 1) ω :
          ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z) (-s) ≤ bound ω := by
        have hfinite : M ω (bpzFarBall 1) ≠ ⊤ := by
          have _ := hM.1 ω
          simp
        exact bpz_rpow_neg_le_of_le hk hfinite
          (hlower z hz 0 le_rfl zero_le_one _) s hsp.le
      have hmoment : Tendsto (fun z  => ∫⁻ ω,
          ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z) (-s) ∂P) (𝓝 0)
          (𝓝 (∫⁻ ω, ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) 0) (-s) ∂P)) := by
        apply tendsto_lintegral_filter_of_dominated_convergence' bound
        · exact Eventually.of_forall fun z => (hm z).pow_const (-s)
        · filter_upwards [Metric.ball_mem_nhds _ zero_lt_one] with z hz
          have hz'  := (show ‖z‖ < 1 by
            simp_all).le
          simp_all
        · grind
        · filter_upwards [hmass] with ω hω
          exact (ENNReal.continuous_rpow_const).continuousAt.tendsto.comp hω.tendsto
      have hzeroFin  :=
        lt_of_le_of_lt (lintegral_mono (hbnd 0 (by simp))) hboundfin
      have hreal := (ENNReal.tendsto_toReal hzeroFin.ne).comp hmoment
      apply (continuousAt_const.mul hreal).congr_of_eventuallyEq
      exact Eventually.of_forall (fourPointT_eq_bpzMass P X hX hγ hγ₂ M hM μ)
  grind [real_gauss_solution_physical_normalization, degenerateFourPoint_BPZ, fourPointT_zero_eq_structureConstant]

end DOZZ.Proofs
