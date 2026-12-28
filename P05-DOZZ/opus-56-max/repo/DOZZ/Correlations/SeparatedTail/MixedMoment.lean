module

public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory Metric
open scoped ENNReal BoundedContinuousFunction NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {α : ℝ} (c : ℂ) (hγ : 0 < γ)
  (hα : γ / 2 < α) (hαQ : α < Q γ)

/-- Finite sums commute with the uncentered second moment for square-integrable coordinates. -/
theorem gaussianCovariance_finset_sum_right {I : Type*} {Y : Ω → ℝ} (L : I → Ω → ℝ) (S : Finset I) (hY : MemLp Y 2 P) (hL : ∀ i ∈ S, MemLp (L i) 2 P) :
    gaussianCovariance P Y (fun ω => ∑ i ∈ S, L i ω) =
      ∑ i ∈ S, gaussianCovariance P Y (L i) := by
  unfold gaussianCovariance
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  intro i hi
  exact hY.integrable_mul (hL i hi)

/-- Mixed-radius vertices supply the global bounded continuous covariance potential required by
GMC tilt, with the exact averaged Green kernel as its value. -/
theorem mixed_circle_covariance_uniform {N : ℕ} {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (α : Fin N → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ) :
    ∃ c : BoundedContinuousFunction ℂ ℝ,
      (∀ x, c x = ∑ i, α i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i)) ∧
      TendstoUniformly (fun s x => gaussianCovariance P (fun ω => Xc ω x s)
        (fun ω => ∑ i, α i * Xc ω (z i) (r i))) c atTop := by
  classical
  have hsingle (i : Fin N) : ∃ c : BoundedContinuousFunction ℂ ℝ,
      (∀ x, c x = α i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i)) ∧
      TendstoUniformly (fun s x => gaussianCovariance P (fun ω => Xc ω x s)
        fun ω => α i * Xc ω (z i) (r i)) c atTop := by
    simpa using circleAverage_sum_covariance_uniform (fun _ : Fin 1 => α i) (fun _ : Fin 1 => z i) _ hX hXc
  choose c hc hconv using hsingle
  let C  := ∑ i, c i
  have hC (x : ℂ) : C x = ∑ i, c i x := by simp [C]
  have hcov (s : ℝ) (x : ℂ)  :=
    gaussianCovariance_finset_sum_right _ Finset.univ (hXc.2.1 x s) fun i _ => (hXc.2.1 (z i) (r i)).const_mul (α i)
  refine ⟨C, fun x => ?_, ?_⟩
  · grind
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(eventually_all.mpr fun i => (Metric.tendstoUniformly_iff.mp (hconv i)) _ (div_pos hε (by positivity) : 0 < ε / (N + 1 : ℝ)))] with s hs x
    rw [hC, hcov, Real.dist_eq, ← Finset.sum_sub_distrib]
    have hN : N * (ε / (N + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => (hs ..).le).trans_eq (by simp)) |>.trans_lt hN

include hγ hα hαQ

/-- The critical order is strictly below the bulk threshold, including on the branch (erratum K30,
see docs/ERRATA-AND-DEVIATIONS.md) where the smaller charge need not exceed gamma/2. -/
theorem residue_critical_order_bounds :
    0 < reflectionExponent γ α ∧ reflectionExponent γ α < 4 / γ ^ 2 := by
  have hp : 0 < reflectionExponent γ α := by unfold reflectionExponent; positivity
  have he : 4 / γ ^ 2 - reflectionExponent γ α = 2 * (α - γ / 2) / γ := by
    unfold reflectionExponent Q
    ring
  have hg : 0 < 2 * (α - γ / 2) / γ := by positivity
  grind

/-- A one-root tail always has a positive admissible error on the physical charge interval. -/
theorem residue_oneInsertionErrorCeiling_pos : 0 < oneInsertionErrorCeiling γ α := by
  obtain ⟨hp, hpbulk⟩ := residue_critical_order_bounds hγ hα hαQ
  have hceil : reflectionExponent γ α < oneInsertionMomentCeiling γ α := by
    unfold oneInsertionMomentCeiling
    grind
  unfold oneInsertionErrorCeiling
  bound

/-- The two-root equal-charge tail has a strict error above the common critical order. -/
theorem residue_equal_twoInsertionTailCeiling_gt :
    reflectionExponent γ α < twoInsertionTailCeiling γ α α := by
  have he := residue_oneInsertionErrorCeiling_pos hγ hα hαQ
  have hl : 0 < twoInsertionPointLoss γ α α := by
    unfold twoInsertionPointLoss
    positivity
  unfold twoInsertionTailCeiling
  grind

omit hα hαQ

/-- The smaller-charge singularity is strictly above the critical order whenever unequal,
without adding the printed alpha2>gamma/2 restriction. -/
theorem residue_unequal_threshold_gap {α2 α3 : ℝ} (hα2 : 0 < α2) (hα23 : α2 < α3) (hα3 : γ / 2 < α3) :
    0 < min (2 * (α3 - γ / 2) / γ)
      (min (2 * α2 / γ) (2 * (α3 - α2) / γ)) := by
  positivity

end DOZZ.Proofs
