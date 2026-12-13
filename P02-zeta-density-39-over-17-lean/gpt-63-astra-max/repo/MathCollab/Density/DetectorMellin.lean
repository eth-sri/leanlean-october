module
/-
The termwise Mellin proof is adapted from McColm TypeIICoverage at
2ace9e7c09a69fdcd1edae1ab6deb7cb3b4df1be, MIT. The cutoff X and smoothing
variable x are independent real parameters. No upstream project imports.
-/
public import MathCollab.Density.MollifierDirichlet
public import MathCollab.Density.GammaMellin
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped ArithmeticFunction.Moebius BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density

theorem integrable_tsum_of_summable_integral_norm
    {α : Type*} [MeasurableSpace α] {measure : Measure α}
    {F : ℕ → α → ℂ}
    (hFint : ∀ n, MeasureTheory.Integrable (F n) measure)
    (hFsum : Summable (fun n => ∫ x, ‖F n x‖ ∂measure)) :
    MeasureTheory.Integrable (fun x => ∑' n, F n x) measure := by
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) measure := (hFint n).1
  have hNormMeas (n : ℕ) : AEMeasurable (fun x => ‖F n x‖ₑ) measure :=
    (hMeas n).enorm
  have hLIntegral : ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂measure ≠ ⊤ := by
    have hEach (n : ℕ) : ∫⁻ x, ‖F n x‖ₑ ∂measure = ‖∫ x, ‖F n x‖ ∂measure‖₊ := by
      dsimp [enorm]
      rw [lintegral_coe_eq_integral _ (hFint n).norm, ENNReal.coe_nnreal_eq,
        coe_nnnorm, Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (F n x))]
      simp only [coe_nnnorm]
    rw [funext hEach]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <|
      NNReal.summable_coe.1 hFsum.abs
  have hPointwise : ∀ᵐ x ∂measure, Summable (fun n => (‖F n x‖₊ : ℝ)) := by
    rw [← lintegral_tsum hNormMeas] at hLIntegral
    refine (ae_lt_top' (AEMeasurable.tsum hNormMeas) hLIntegral).mono ?_
    intro x hx
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hx.ne
  have hBoundInt : Integrable (fun x => ∑' n, ‖F n x‖) measure := by
    refine ⟨AEStronglyMeasurable.tsum (fun n => (hFint n).norm.1), ?_⟩
    dsimp [HasFiniteIntegral]
    have hFinite : ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂measure < ⊤ := by
      rw [lintegral_tsum hNormMeas, lt_top_iff_ne_top]
      exact hLIntegral
    convert hFinite using 1
    apply lintegral_congr_ae
    simp_rw [← coe_nnnorm, ← NNReal.coe_tsum, enorm_eq_nnnorm, NNReal.nnnorm_eq]
    filter_upwards [hPointwise] with x hx
    exact ENNReal.coe_tsum (NNReal.summable_coe.mp hx)
  refine hBoundInt.mono' (AEStronglyMeasurable.tsum hMeas) ?_
  filter_upwards [hPointwise] with x hx
  exact norm_tsum_le_tsum_norm hx

def smoothedDetector (ρ : ℂ) (X x : ℝ) : ℂ :=
  ∑' n : ℕ, LSeries.term (mollifierDirichletCoeff X) ρ n *
    Complex.exp (-((n : ℝ) * x))

theorem norm_mollifier_LSeries_term_le_cutoff {ρ : ℂ} (X : ℝ) (n : ℕ)
    (hρ : 0 ≤ ρ.re) :
    ‖LSeries.term (mollifierDirichletCoeff X) ρ n‖ ≤
      (⌊X⌋₊ : ℝ) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · positivity
  · have hnOneNat : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hnOneNat
    have hPow : 1 ≤ (n : ℝ) ^ ρ.re := Real.one_le_rpow hnOne hρ
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hPow)).2
      ((norm_mollifierDirichletCoeff_le_cutoff X n).trans
        (by nlinarith [show (0 : ℝ) ≤ ⌊X⌋₊ by positivity]))

/-- Absolute convergence of the smoothed detector at every positive smoothing
parameter, uniformly for `Re ρ ≥ 0`. -/
theorem summable_smoothedDetector {ρ : ℂ} {X x : ℝ}
    (hx : 0 < x) (hρ : 0 ≤ ρ.re) :
    Summable (fun n : ℕ =>
      LSeries.term (mollifierDirichletCoeff X) ρ n *
        Complex.exp (-((n : ℝ) * x))) := by
  have hGeom : Summable (fun n : ℕ => Real.exp (-(n : ℝ) * x)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.summable_exp_nat_mul_iff.mpr (show -x < 0 by linarith))
  apply Summable.of_norm
  refine (hGeom.mul_left (⌊X⌋₊ : ℝ)).of_nonneg_of_le
    (fun n => norm_nonneg _) ?_
  intro n
  rw [norm_mul, Complex.norm_exp]
  have hRe : (-(((n : ℝ) : ℂ) * (x : ℂ))).re = -((n : ℝ) * x) := by
    norm_num
  rw [hRe]
  have hExpEq : Real.exp (-((n : ℝ) * x)) = Real.exp (-(n : ℝ) * x) := by
    congr 1
    ring
  rw [← hExpEq]
  apply mul_le_mul_of_nonneg_right
    (norm_mollifier_LSeries_term_le_cutoff X n hρ)
  exact (Real.exp_pos (-((n : ℝ) * x))).le

theorem Gamma_mul_term_div_cpow_eq_add (f : ℕ → ℂ) (ρ s : ℂ) (n : ℕ) :
    Complex.Gamma s * LSeries.term f ρ n / (n : ℝ) ^ s =
      Complex.Gamma s * LSeries.term f (ρ + s) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    rw [Complex.ofReal_natCast, Complex.cpow_add _ _ hnC]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)]

/-- The literal Gamma-zeta-mollifier contour kernel, with independent X and Y. -/
def detectorKernel (ρ : ℂ) (X Y : ℝ) (s : ℂ) : ℂ :=
  (Y : ℂ)^s * Complex.Gamma s * zetaMollifier X (ρ+s) * riemannZeta (ρ+s)

end MathCollab.Density
