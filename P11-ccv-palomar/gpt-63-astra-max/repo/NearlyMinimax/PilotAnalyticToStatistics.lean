module

public import NearlyMinimax.IncrementPilotCoordinates
public import NearlyMinimax.PairPilotMean
public import NearlyMinimax.PaperGoals

@[expose] public section

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace NearlyMinimax

section
/-! Genuine physical feature-row factors for the sharp pair pilot. -/

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d ℓ : ℕ} {j J : ℕ} (hj : j ≤ J) (x z : Covariate d) (hx : x ∈ unitCube d)
  (hz : z ∈ unitCube d) (hc : z ∈ dyadicPilotCell j x)
include hj

theorem dyadicPilotCell_subset_coarser :
    dyadicPilotCell J x ⊆ dyadicPilotCell j x := by
  induction J with
  | zero =>
    grind
  | succ J ih =>
    by_cases he : j = J + 1
    · subst j
      order
    · intro z hz
      apply ih (by omega)
      simpa using dyadicPilotCell_subset_parent hz

omit hj
include hx hz hc

variable (j)

def dyadicPilotRow : Fin (anchoredDimension d ℓ) → ℝ :=
  fun i => dyadicAnchoredFeature j x z (anchoredFinIndex i)

variable {x z}

theorem dyadicPilotRow_sum_abs_le_distance :
    (∑ i, |dyadicPilotRow (ℓ := ℓ) j x z i|) ≤
      (anchoredDimension d ℓ : ℝ) * (2 : ℝ) ^ j * euclideanNorm (z - x) := by
  apply (Finset.sum_le_sum (fun i _ => show |dyadicAnchoredFeature j x z (anchoredFinIndex i)| ≤ (2 : ℝ) ^ j * euclideanNorm (z - x) by
    have hv (i : Fin d) : |((2 : ℝ) ^ j • (z - x)) i| ≤ 1 := by
      have hr := regular_grid_same_cell_radius hz hx hc i
      have he : (((2 : ℕ) ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by simp
      rw [he] at hr
      change |(2 : ℝ) ^ j * (z i - x i)| ≤ 1
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by field_simp)
    have h := anchoredMonomial_abs_le_euclideanNorm (anchoredFinIndex i) hv
    rw [euclideanNorm_smul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)] at h
    exact h)).trans_eq
  simp [mul_assoc]

omit hc
include hj

/-- Every feature row for a coarser pilot satisfies its genuine `h 2^j`
factor on the actual finest dyadic same-cell pair support. -/
theorem dyadicPilotRow_sum_abs_le_fine_cell
    (hc : z ∈ dyadicPilotCell J x) :
    (∑ i, |dyadicPilotRow (ℓ := ℓ) j x z i|) ≤
      (anchoredDimension d ℓ : ℝ) * (2 : ℝ) ^ j * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ J)⁻¹ := by
  apply (dyadicPilotRow_sum_abs_le_distance j hx hz
    (dyadicPilotCell_subset_coarser hj x hc)).trans
  apply (mul_le_mul_of_nonneg_left
    (euclideanNorm_le_coordinate_radius
      (by positivity) (regular_grid_same_cell_radius hz hx hc)) (by positivity)).trans_eq
  simp [mul_assoc]
end

section
/-! Actual universal-test covariance for the dyadic polynomial pilot under
the paper's original weighted same-cell pair measure. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

theorem dyadicPilotRow_field_measurable {d ℓ : ℕ} (j : ℕ) :
    Measurable (fun w : Covariate d × Covariate d => dyadicPilotRow (ℓ := ℓ) j w.1 w.2) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((anchoredMonomial_continuous (anchoredFinIndex i)).comp
    (continuous_pi (fun t => continuous_const.mul
      (((continuous_apply t).comp continuous_snd).sub
        ((continuous_apply t).comp continuous_fst))))).measurable

theorem regularPairDesignMeasure_same_cell_ae {d : ℕ} (θ : RegressionParameter d)
    {k : ℕ} (hk : 0 < k) :
    ∀ᵐ w ∂regularPairDesignMeasure θ k hk, regularGridCell hk w.1 = regularGridCell hk w.2 := by
  unfold regularPairDesignMeasure
  apply Measure.ae_smul_measure
  exact ae_restrict_mem (measurableSet_eq_fun
    ((regular_grid_cell_measurable hk).comp measurable_fst)
    ((regular_grid_cell_measurable hk).comp measurable_snd))

section
variable (d ℓ j J : ℕ)

def dyadicPilotRowCap : ℝ :=
  (anchoredDimension d ℓ : ℝ) * (2 : ℝ) ^ j * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ J)⁻¹

theorem dyadicPilotRowCap_nonneg : 0 ≤ dyadicPilotRowCap d ℓ j J := by
  unfold dyadicPilotRowCap
  positivity

end

variable {d ℓ : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) {n : ℕ}
  (hθ : Admissible C θ) (j : ℕ)
include hθ in
theorem dyadicPilotRow_pair_cap (J : ℕ) (hj : j ≤ J) :
    ∀ᵐ w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity),
      (∑ i, |dyadicPilotRow (ℓ := ℓ) j w.1 w.2 i|) ≤ dyadicPilotRowCap d ℓ j J := by
  filter_upwards [regularPairDesignMeasure_cube_ae hθ (by positivity),
    regularPairDesignMeasure_same_cell_ae θ (by positivity)] with w hw hc
  exact dyadicPilotRow_sum_abs_le_fine_cell j hj hw.1 hw.2 hc.symm

def dyadicPilotErrorField
    (y : ℝ) (m : ℕ) (z : Fin n → Observation d) (w : Covariate d × Covariate d) : ℝ :=
  dyadicPolynomialPilot C n j w.1 y m (dyadicPilotRow j w.1 w.2) z -
    incrementFinScalar C.densityLower C.densityUpper
      (anchoredFinTransport d C.order) y m (dyadicPilotRow j w.1 w.2)
        (dyadicIncrementRawMean θ j w.1)

/-- Every L² test of the actual centered pilot error is truly L² and has
mean zero under the original sample law. -/
theorem dyadicPilotErrorField_test_moment_facts
    [Nonempty (AnchoredIndex d C.order)] {θ : RegressionParameter d} (hθ : Admissible C θ)
    {n j J : ℕ} (hj : j ≤ J) {y : ℝ} (hy : |y| ≤ C.holderBound) {m : ℕ}
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n)
    {ν : Covariate d × Covariate d → ℝ}
    (hν : MemLp ν 2 (regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity))) :
    MemLp (fun z => ∫ w, ν w * dyadicPilotErrorField C θ j y m z w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity)) 2 (sampleLaw θ n) ∧
    (∫ z, ∫ w, ν w * dyadicPilotErrorField C θ j y m z w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity) ∂sampleLaw θ n) = 0 := by
  let := sampleLaw_isProbability C θ hθ n
  let M := regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity)
  let := @regularPairDesignMeasure_isFinite _ C θ hθ ((2 : ℕ) ^ J) (by positivity)
  let R := m + anchoredDimension d C.order + 1
  let H (w : Covariate d × Covariate d) (r : Fin R) :=
    dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (r.val + 1)
  have hH (r : Fin R) :=
    dyadicIncrementKernel_weighted_integrable C θ hθ j y hy m (r.val + 1) _
      (dyadicPilotRow_field_measurable j) M
      (dyadicPilotRowCap_nonneg _ _ _ _)
        ((regularPairDesignMeasure_cube_ae hθ (by positivity)).mono (fun w hw => hw.1)) (dyadicPilotRow_pair_cap (ℓ := C.order) C θ hθ j J hj) ν hν
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := incrementGlobalVector_sample_facts (ℓ := C.order) θ hθ j
  have h := FieldLiftCovariance.integrated_centered_lift_moment_facts hH
    (fun i (z : Fin n → Observation d) => incrementGlobalVector j (z i)) hind hmeas hid hL2 hmean
  have heq : (fun z : Fin n → Observation d => ∫ w, ν w *
      LiftL2.centeredKernelExpansion 0 (H w)
        (fun i z => incrementGlobalVector j (z i) - incrementGlobalMean θ j) z ∂M) =
      (fun z => ∫ w, ν w * dyadicPilotErrorField C θ j y m z w ∂M) := by
    funext z
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => congrArg (fun a => ν w * a)
      (dyadicPolynomialPilot_centered_global C θ hθ n j y m hdegree)
  rwa [heq] at h
end

/-! Finite multilevel L² aggregation with geometric weights. These facts
allow all levels to use the same observations. -/

section
variable {d : ℕ} (C : ModelConstants d) (A Λ : ℝ) (hΛ : 0 ≤ Λ) (J : ℕ) (m : ℕ → ℕ)
  {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

theorem secondMoment_sum_le_weighted
    {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {B : ℝ}
    (hE : ∀ i, (∫ z, X i z ^ 2 ∂μ) ≤ B * w i ^ 2) :
    (∫ z, (∑ i, X i z) ^ 2 ∂μ) ≤ B * (∑ i, w i) ^ 2 := by
  classical
  have hi (i) : Integrable (fun z => X i z ^ 2 / w i) μ :=
    (hX i).integrable_sq.div_const _
  have hpoint (z) : (∑ i, X i z) ^ 2 ≤ (∑ i, w i) * ∑ i, X i z ^ 2 / w i := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => (hw i).le) (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)
    intro i _
    exact le_of_eq (by grind)
  have hm := integral_mono (memLp_finsetSum _ (fun i _ => hX i)).integrable_sq
    ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul (∑ i, w i)) hpoint
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hi i)] at hm
  have hterms : (∑ i, ∫ z, X i z ^ 2 / w i ∂μ) ≤ B * ∑ i, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_div]
    apply (div_le_div_of_nonneg_right (hE i) (hw i).le).trans_eq
    field_simp
  apply LE.le.trans_eq (hm.trans
    (mul_le_mul_of_nonneg_left hterms (Finset.sum_nonneg (fun i _ => (hw i).le))))
  ring

theorem secondMoment_dyadic_sum_le
    {J : ℕ} (X : Fin (J + 1) → Ω → ℝ)
    (hX : ∀ j, MemLp (X j) 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ j, (∫ z, X j z ^ 2 ∂μ) ≤ B * ((2 : ℝ) ^ j.val) ^ 2) :
    (∫ z, (∑ j, X j z) ^ 2 ∂μ) ≤ 4 * B * ((2 : ℝ) ^ J) ^ 2 := by
  have h := secondMoment_sum_le_weighted hX
    (fun _ => by positivity) hE
  have hs : (∑ j : Fin (J + 1), (2 : ℝ) ^ j.val) ≤ 2 * (2 : ℝ) ^ J := by
    rw [Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (J + 1)
    norm_num only [sub_self, add_zero, sub_zero, mul_one] at h
    rw [h, pow_succ]
    linarith
  apply h.trans
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hB]

/-! The actual finite factorial series and its maximum envelope. -/

def dyadicPilotSeries (j m : ℕ) : ℝ :=
  ∑ k : Fin (m + anchoredDimension d C.order + 1),
    ((k.val + 1).factorial : ℝ) *
      (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
        preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (k.val + 1)

include hΛ in
theorem dyadicPilotSeries_nonneg
    {j m : ℕ} : 0 ≤ dyadicPilotSeries C A Λ j m := by
  unfold dyadicPilotSeries
  have hp := preconditionedPilotMomentConstant_pos C C.order
  have hk := dyadicPilotScale_pos d j
  positivity

def dyadicSeriesEnvelope : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (J + 1) =>
    dyadicPilotSeries C A Λ j.val (m j.val) * max 1 (Λ / dyadicPilotScale d j.val))

theorem dyadicSeriesEnvelope_level_le
    (j : Fin (J + 1)) :
    dyadicPilotSeries C A Λ j.val (m j.val) * max 1 (Λ / dyadicPilotScale d j.val) ≤
      dyadicSeriesEnvelope C A Λ J m :=
  Finset.le_sup' (fun j : Fin (J + 1) =>
    dyadicPilotSeries C A Λ j.val (m j.val) * max 1 (Λ / dyadicPilotScale d j.val)) (Finset.mem_univ j)

include hΛ

variable {Λ}

theorem dyadicSeriesEnvelope_nonneg : 0 ≤ dyadicSeriesEnvelope C A Λ J m := by
  apply le_trans _ (dyadicSeriesEnvelope_level_le C A Λ J m ⟨0, by omega⟩)
  exact mul_nonneg (dyadicPilotSeries_nonneg C A Λ hΛ) (zero_le_one.trans (le_max_left _ _))

omit hΛ

theorem dyadicPilotSeries_div_scale_le_envelope
    (hΛ : 0 < Λ) {J : ℕ} {m : ℕ → ℕ} {j : Fin (J + 1)} :
    dyadicPilotSeries C A Λ j.val (m j.val) / dyadicPilotScale d j.val ≤
      dyadicSeriesEnvelope C A Λ J m / Λ := by
  have h := (mul_le_mul_of_nonneg_left (le_max_right 1 (Λ / dyadicPilotScale d j.val))
    (dyadicPilotSeries_nonneg C A Λ hΛ.le)).trans
    (dyadicSeriesEnvelope_level_le C A Λ J m j)
  apply (le_div_iff₀ hΛ).mpr
  grind

theorem dyadicPilotScale_parent_ratio_le {j : ℕ} :
    dyadicPilotScale d j ≤ (2 : ℝ) ^ d * dyadicPilotScale d (j - 1) := by
  cases j with
  | zero => simpa [dyadicPilotScale] using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  | succ j => simp only [Nat.add_sub_cancel, dyadicPilotScale, pow_succ, mul_pow]; linarith

end

section
/-! Joint Borel measurability of the actual centered polynomial pilot,
obtained from its exact finite factorial-kernel expansion. -/

set_option backward.isDefEq.respectTransparency false

theorem centeredKernelExpansion_field_measurable {Ω W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W] {n p R : ℕ}
    {H : W → (r : Fin R) → ContinuousMultilinearMap ℝ
      (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ}
    (hH : ∀ r, Measurable (fun w => H w r))
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun t : Ω × W => LiftL2.centeredKernelExpansion 0 (H t.2) X t.1) := by
  classical
  unfold LiftL2.centeredKernelExpansion LiftL2.kernelStatistic LiftL2.kernelSum
  simp only [zero_add]
  apply Finset.measurable_sum
  intro r _
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro e _
  exact continuous_eval.measurable.comp (((hH r).comp measurable_snd).prodMk
    (measurable_pi_iff.mpr (fun i => (hX (e i)).comp measurable_fst)))

end

section
/-! Actual multilevel pilot errors, their mean and pointwise energy, and
their universal covariance under the original pair design measure. -/

set_option backward.isDefEq.respectTransparency false

section
variable (H : ℝ) {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (n J : ℕ)

def dyadicMultilevelErrorField
    (y : ℝ) (m : ℕ → ℕ) (z : Fin n → Observation d)
    (w : Covariate d × Covariate d) : ℝ :=
  ∑ j : Fin (J + 1), dyadicPilotErrorField C θ j.val y (m j.val) z w

def dyadicMultilevelBudget (L : ℕ) : ℝ :=
  (((2 : ℝ) ^ L)⁻¹) ^ 2 * ((2 : ℝ) ^ J) ^ 2 * H

theorem dyadicPilotRowCap_square (d ℓ j L : ℕ) (D : ℝ) :
    (dyadicPilotRowCap d ℓ j L * D) ^ 2 =
      ((anchoredDimension d ℓ : ℝ) * D) ^ 2 * (d : ℝ) *
        (((2 : ℝ) ^ L)⁻¹) ^ 2 * ((2 : ℝ) ^ j) ^ 2 := by
  simp only [dyadicPilotRowCap, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  ring

theorem dyadicPilotErrorField_point_moment_facts
    [Nonempty (AnchoredIndex d C.order)] {θ : RegressionParameter d} (hθ : Admissible C θ)
    (n j : ℕ) {x : Covariate d} (hx : x ∈ unitCube d) (z : Covariate d)
    (y : ℝ) {m : ℕ} (hdegree : m + anchoredDimension d C.order + 1 ≤ n) :
    MemLp (fun t => dyadicPilotErrorField C θ j y m t (x, z)) 2 (sampleLaw θ n) ∧
      (∫ t, dyadicPilotErrorField C θ j y m t (x, z) ∂sampleLaw θ n) = 0 := by
  let := sampleLaw_isProbability C θ hθ n
  obtain ⟨hL2, hmean⟩ := dyadicPolynomialPilot_moment_facts C hθ n j hx y
    (dyadicPilotRow j x z) hdegree
  refine ⟨hL2.sub (memLp_const _), ?_⟩
  unfold dyadicPilotErrorField
  rw [integral_sub (hL2.integrable (by norm_num)) (integrable_const _), hmean]
  simp

end

variable {d : ℕ} {C : ModelConstants d} [Nonempty (AnchoredIndex d C.order)]
  {θ : RegressionParameter d} (hθ : Admissible C θ) {n J L : ℕ} (hJL : J ≤ L)
  (x : Covariate d) (hx : x ∈ unitCube d) (z : Covariate d) {y : ℝ}
  (hy : |y| ≤ C.holderBound) {m : ℕ → ℕ}
  (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n)
  {ν : Covariate d × Covariate d → ℝ}
  (hν : MemLp ν 2 (regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)))
include hθ hx hdegree

omit hx hdegree

theorem dyadicPilotErrorField_weighted_integrable {j L : ℕ} (hj : j ≤ L) {y : ℝ} (hy : |y| ≤ C.holderBound) {m : ℕ}
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n)
    {ν : Covariate d × Covariate d → ℝ}
    (hν : MemLp ν 2 (regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)))
    (t : Fin n → Observation d) :
    Integrable (fun w => ν w * dyadicPilotErrorField C θ j y m t w)
      (regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) := by
  let M := regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)
  let := @regularPairDesignMeasure_isFinite _ C θ hθ ((2 : ℕ) ^ L) (by positivity)
  let R := m + anchoredDimension d C.order + 1
  let H (w : Covariate d × Covariate d) (r : Fin R) :=
    dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (r.val + 1)
  let X (i : Fin n) (z : Fin n → Observation d) :=
    incrementGlobalVector (ℓ := C.order) j (z i) - incrementGlobalMean θ j
  have hc :=
    (regularPairDesignMeasure_cube_ae hθ (k := (2 : ℕ) ^ L) (by positivity)).mono (fun w hw => hw.1)
  have hrow := dyadicPilotRow_pair_cap (ℓ := C.order) C θ hθ j L hj
  have hi := integrable_finsetSum Finset.univ (fun r _ =>
    FieldLiftCovariance.weighted_kernel_statistic_integrable (X := X) (H := fun w => H w r)
      (dyadicIncrementKernel_weighted_integrable C θ hθ j y hy m (r.val + 1) _
        (dyadicPilotRow_field_measurable j) M
        (dyadicPilotRowCap_nonneg _ _ _ _) hc hrow ν hν) t)
  have heq : (fun w => ν w * dyadicPilotErrorField C θ j y m t w) =
      (fun w => ∑ r : Fin R, ν w * LiftL2.kernelStatistic (H w r) X t) := by
    funext w
    unfold dyadicPilotErrorField
    rw [← dyadicPolynomialPilot_centered_global C θ hθ n j y m hdegree]
    simp only [LiftL2.centeredKernelExpansion, zero_add, Finset.mul_sum]
    rfl
  rwa [heq]

include hJL hy hdegree hν

theorem dyadicMultilevelErrorField_test_integral_sum
    (t : Fin n → Observation d) :
    (∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) =
    ∑ j : Fin (J + 1), ∫ w, ν w * dyadicPilotErrorField C θ j.val y (m j.val) t w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity) := by
  unfold dyadicMultilevelErrorField
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum Finset.univ (fun j _ =>
    dyadicPilotErrorField_weighted_integrable hθ
      ((Nat.le_of_lt_succ j.isLt).trans hJL) hy (hdegree j) hν t)

theorem dyadicMultilevelErrorField_test_moment_facts :
    MemLp (fun t => ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) 2 (sampleLaw θ n) ∧
    (∫ t, ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity) ∂sampleLaw θ n) = 0 := by
  let := sampleLaw_isProbability C θ hθ n
  have hf (j : Fin (J + 1)) := dyadicPilotErrorField_test_moment_facts C hθ
    ((Nat.le_of_lt_succ j.isLt).trans hJL) hy (hdegree j) hν
  simp_rw [dyadicMultilevelErrorField_test_integral_sum hθ hJL hy hdegree hν]
  refine ⟨memLp_finsetSum _ (fun j _ => (hf j).1), ?_⟩
  rw [integral_finsetSum Finset.univ (fun j _ => (hf j).1.integrable (by norm_num))]
  simp [*]

omit hJL hy hν

theorem dyadicMultilevelErrorField_joint_measurable :
    Measurable (fun t : (Fin n → Observation d) × (Covariate d × Covariate d) =>
      dyadicMultilevelErrorField C θ n J y m t.1 t.2) := by
  have hm := Finset.measurable_sum Finset.univ (fun (j : Fin (J + 1)) _ =>
    by
      let m := m j.val
      let row : Covariate d × Covariate d → Fin (anchoredDimension d C.order) → ℝ := fun w => dyadicPilotRow j.val
        w.1 w.2
      let R := m + anchoredDimension d C.order + 1
      let H (w : Covariate d × Covariate d) (r : Fin R) :=
        dyadicIncrementKernel C θ j.val w.1 y m (row w) (r.val + 1)
      have hH (r : Fin R) :=
        dyadicIncrementKernel_field_measurable C θ hθ j.val y m (r.val + 1) row
          (dyadicPilotRow_field_measurable j.val)
      have hX (i : Fin n) : Measurable (fun z : Fin n → Observation d =>
          incrementGlobalVector (ℓ := C.order) j.val (z i) - incrementGlobalMean θ j.val) :=
        ((incrementGlobalVector_measurable j.val).comp (measurable_pi_apply i)).sub measurable_const
      have h := centeredKernelExpansion_field_measurable hH hX
      have heq : (fun t : (Fin n → Observation d) × (Covariate d × Covariate d) =>
          LiftL2.centeredKernelExpansion 0 (H t.2)
            (fun i z => incrementGlobalVector j.val (z i) - incrementGlobalMean θ j.val) t.1) =
          (fun t => dyadicPolynomialPilot C n j.val t.2.1 y m (row t.2) t.1 -
            incrementFinScalar C.densityLower C.densityUpper
              (anchoredFinTransport d C.order) y m (row t.2)
                (dyadicIncrementRawMean θ j.val t.2.1)) := by
        funext t
        exact dyadicPolynomialPilot_centered_global C θ hθ n j.val y m (hdegree j)
      rwa [heq] at h)
  convert hm using 1
  rfl
end

/-! A harmless fixed envelope permits both scalar evaluations 0 and 1
when representing the response slope by an exact polynomial difference. -/

section
variable {d : ℕ} (C : ModelConstants d)

def pilotModelConstants : ModelConstants d :=
  { C with
    holderBound := max C.holderBound 1
    holderBound_pos := C.holderBound_pos.trans_le (le_max_left _ _) }

variable {C}

theorem admissible_pilotModelConstants
    {θ : RegressionParameter d} (hθ : Admissible C θ) :
    Admissible (pilotModelConstants C) θ := by
  obtain ⟨hpd, hpf, hpb, hpone, ⟨F, hFeq, hFdiff, hFnorm⟩, hVlo, hVhi, herr⟩ := hθ
  refine ⟨hpd, hpf, hpb, hpone, ⟨F, hFeq, hFdiff, ?_⟩, hVlo, hVhi, herr⟩
  exact hFnorm.trans (ENNReal.ofReal_mono (le_max_left _ _))

end

section
/-! One genuine model envelope and one factorial series simultaneously
control both scalar coefficient families of the actual estimator. -/

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {C : ModelConstants d} [Nonempty (AnchoredIndex d C.order)]
  {θ : RegressionParameter d} (hθ : Admissible C θ) {n J L : ℕ} (hJL : J ≤ L) {y : ℝ}
  (hy : |y| ≤ max C.holderBound 1) {m : ℕ → ℕ}
  (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n)
  (ν : Covariate d × Covariate d → ℝ)
  (hν : MemLp ν 2 (regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)))
include hθ hJL hy hdegree hν

theorem dyadicMultilevelErrorField_envelope_test_moment_facts :
    MemLp (fun t => ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) 2 (sampleLaw θ n) ∧
    (∫ t, ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity) ∂sampleLaw θ n) = 0 := by
  letI : Nonempty (AnchoredIndex d (pilotModelConstants C).order) :=
    inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  exact dyadicMultilevelErrorField_test_moment_facts
    (admissible_pilotModelConstants hθ) hJL hy hdegree hν

theorem dyadicMultilevelErrorField_envelope_weighted_integrable
    (t : Fin n → Observation d) :
    Integrable (fun w => ν w * dyadicMultilevelErrorField C θ n J y m t w)
      (regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) := by
  letI : Nonempty (AnchoredIndex d (pilotModelConstants C).order) :=
    inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  have hsum := integrable_finsetSum Finset.univ (fun j _ => dyadicPilotErrorField_weighted_integrable
      (admissible_pilotModelConstants hθ) ((Nat.le_of_lt_succ j.isLt).trans hJL) hy (hdegree j) hν t)
  convert hsum using 1
  funext w
  simp only [dyadicMultilevelErrorField, Finset.mul_sum]
  rfl
end

section
/-! Actual statistical consequences of a genuine population derivative bound.
The endpoint below will discharge its analytic input uniformly over domains. -/

open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {C : ModelConstants d} [Nonempty (AnchoredIndex d C.order)]
  {θ : RegressionParameter d} (hθ : Admissible C θ) {D A : ℝ} (hD : 0 < D) (hA : 0 < A)
  (hder : ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m k : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ,
        ‖iteratedFDeriv ℝ k (incrementFinScalar
          C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row)
          (dyadicIncrementRawMean θ j x)‖ ≤ (∑ i, |row i|) * D * (k.factorial : ℝ) * A ^ k)
include hθ hD hA hder

theorem dyadicIncrementKernel_raw_budget_of_derivative :
    ∀ n j : ℕ,
      ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m k : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ, ∀ hk : k ≤ n,
      ∀ Λ : ℝ, 0 < Λ →
        (((k.factorial : ℝ) * Λ ^ k)⁻¹) *
          (∫ z : Fin n → Observation d,
            dyadicIncrementKernel C θ j x y m row k
              (fun i => incrementGlobalVector j (z (Fin.castLEEmb hk i))) ^ 2 ∂sampleLaw θ n) ≤
          ((∑ i, |row i|) * D) ^ 2 * (k.factorial : ℝ) *
            (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
              preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ k := by
  intro n j x hx y hy m k row hk Λ hΛ
  let := sampleLaw_isProbability C θ hθ n
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := dyadicIncrementRawVector_sample_facts hθ j x hx
  let X (i : Fin n) (z : Fin n → Observation d) := dyadicIncrementRawVector (ℓ := C.order) j x (z i)
  let e := Fin.castLEEmb hk
  let E := (Fintype.card (incrementVariables (anchoredDimension d C.order)) : ℝ) *
    preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j
  have hb := KernelMomentBounds.factorial_kernel_budget (hind.precomp e.injective) (fun i => hmeas (e i))
    (fun i a => hL2 (e i) a)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)
          (dyadicPilotScale_pos _ _).le)
      (mul_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hD.le) hA.le hΛ
    (fun i => dyadicIncrementRawVector_sample_second_le hθ j x hx)
    (hder j x hx y hy m k row)
  have heq : (fun z : Fin n → Observation d =>
      dyadicIncrementKernel C θ j x y m row k
        (fun i => incrementGlobalVector j (z (Fin.castLEEmb hk i))) ^ 2) =
      (fun z => iteratedFDeriv ℝ k (incrementFinScalar
        C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row) (dyadicIncrementRawMean θ j x)
        (fun i => X (e i) z) ^ 2) := by
    funext z
    rw [dyadicIncrementKernel_raw]
  grind

theorem dyadicPolynomialPilot_variance_of_derivative :
    ∀ n j : ℕ,
      ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ,
      m + anchoredDimension d C.order + 1 ≤ n →
      ∀ Λ : ℝ, 0 < Λ → Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
        variance (dyadicPolynomialPilot C n j x y m row) (sampleLaw θ n) ≤
          ((∑ i, |row i|) * D) ^ 2 *
            ∑ t : Fin (m + anchoredDimension d C.order + 1),
              ((t.val + 1).factorial : ℝ) *
                (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
                  preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (t.val + 1) := by
  intro n j x hx y hy m row hdegree Λ hΛ hΛn
  let := sampleLaw_isProbability C θ hθ n
  let F := rowIncrementPolynomial C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m row
  let X (i : Fin n) (z : Fin n → Observation d) := dyadicIncrementRawVector (ℓ := C.order) j x (z i)
  let E := (Fintype.card (incrementVariables (anchoredDimension d C.order)) : ℝ) *
    preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := dyadicIncrementRawVector_sample_facts hθ j x hx
  apply
    (LiftL2.polynomialLift_variance_le_raw_power_l2
      (rowIncrementPolynomial_degree) hdegree hind hmeas hid hL2 hmean hΛ
      (by simpa only [Nat.cast_add, Nat.cast_one] using hΛn)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  let e := Fin.castLEEmb ((Nat.succ_le_of_lt t.isLt).trans hdegree)
  have hFeval : (fun z => eval z F) = incrementFinScalar
      C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row := by
    funext z
    exact rowIncrementPolynomial_eval _ _ _ _ _ _
  have hb := KernelMomentBounds.factorial_kernel_budget
    (H := iteratedFDeriv ℝ (t.val + 1) (fun z => eval z F) (dyadicIncrementRawMean θ j x)) (hind.precomp e.injective) (fun i => hmeas (e i))
    (fun i a => hL2 (e i) a)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)
          (dyadicPilotScale_pos _ _).le)
      (mul_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hD.le) hA.le hΛ
    (fun i => dyadicIncrementRawVector_sample_second_le hθ j x hx) (by
      rw [hFeval]
      exact hder j x hx y hy m (t.val + 1) row)
  linarith

omit hder

theorem dyadicPilotErrorField_test_variance_of_raw_budget
    (hraw : ∀ n j : ℕ,
      ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m k : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ, ∀ hk : k ≤ n,
      ∀ Λ : ℝ, 0 < Λ →
        (((k.factorial : ℝ) * Λ ^ k)⁻¹) *
          (∫ z : Fin n → Observation d,
            dyadicIncrementKernel C θ j x y m row k
              (fun i => incrementGlobalVector j (z (Fin.castLEEmb hk i))) ^ 2 ∂sampleLaw θ n) ≤
          ((∑ i, |row i|) * D) ^ 2 * (k.factorial : ℝ) *
            (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
              preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ k) :
    ∀ n j J : ℕ, j ≤ J →
      ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m : ℕ,
      m + anchoredDimension d C.order + 1 ≤ n →
      ∀ Λ : ℝ, 0 < Λ → Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
      ∀ ν : Covariate d × Covariate d → ℝ,
      MemLp ν 2 (regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity)) →
      variance (fun z => ∫ w, ν w * @dyadicPilotErrorField _ C θ n j y m z w
        ∂regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity)) (sampleLaw θ n) ≤
      (C.densityUpper ^ 2 / dyadicPilotScale d (j - 1)) *
        ((dyadicPilotRowCap d C.order j J * D) ^ 2 *
          ∑ r : Fin (m + anchoredDimension d C.order + 1),
            ((r.val + 1).factorial : ℝ) *
              (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
                preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (r.val + 1)) *
        (∫ w, ν w ^ 2 ∂regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity)) := by
  intro n j J hj y hy m hdegree Λ hΛ hΛn ν hν
  let := sampleLaw_isProbability C θ hθ n
  let M := regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity)
  let := @regularPairDesignMeasure_isFinite _ C θ hθ ((2 : ℕ) ^ J) (by positivity)
  let R := m + anchoredDimension d C.order + 1
  let X (i : Fin n) (z : Fin n → Observation d) := incrementGlobalVector (ℓ := C.order) j (z i)
  let H (w : Covariate d × Covariate d) (r : Fin R) :=
    dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (r.val + 1)
  let rowcap := dyadicPilotRowCap d C.order j J
  have hrowcap : 0 ≤ rowcap := dyadicPilotRowCap_nonneg _ _ _ _
  have hcube : ∀ᵐ w ∂M, w.1 ∈ unitCube d :=
    (@regularPairDesignMeasure_cube_ae _ C θ hθ ((2 : ℕ) ^ J) (by positivity)).mono (fun w hw => hw.1)
  have hrow := dyadicPilotRow_pair_cap (ℓ := C.order) C θ hθ j J hj
  have hHmeas (r : Fin R) : AEStronglyMeasurable (fun w => H w r) M :=
    (dyadicIncrementKernel_field_measurable C θ hθ j y m (r.val + 1) _
      (dyadicPilotRow_field_measurable j)).aestronglyMeasurable
  have hH (r : Fin R) : Integrable (fun w => ν w • H w r) M :=
    @dyadicIncrementKernel_weighted_integrable _ C _ θ hθ j y hy m (r.val + 1) _
      (dyadicPilotRow_field_measurable j) M _ rowcap hrowcap hcube hrow ν hν
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := incrementGlobalVector_sample_facts (ℓ := C.order) (C := C) θ hθ j
  let e (r : Fin R) := Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hdegree)
  let Op (r : Fin R) := FieldLiftCovariance.rawKernelOperator (e r) (X := X) hind hmeas hL2
  have hcaps (r : Fin R) : ∃ B : ℝ, 0 < B ∧ ∀ᵐ w ∂M, ‖H w r‖ ≤ B :=
    dyadicIncrementKernel_field_norm_bound C θ hθ j y hy m (r.val + 1) _ M rowcap hrowcap hcube hrow
  let B (r : Fin R) := Classical.choose (hcaps r)
  have hBpos (r : Fin R) : 0 < B r := (Classical.choose_spec (hcaps r)).1
  have hBcap (r : Fin R) : ∀ᵐ w ∂M, ‖H w r‖ ≤ B r := (Classical.choose_spec (hcaps r)).2
  have hopcap (r : Fin R) : ∀ᵐ w ∂M, ‖Op r (H w r)‖ ≤ ‖Op r‖ * B r := by
    filter_upwards [hBcap r] with w hw
    exact ((Op r).le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hblock (c : Fin (Fintype.card (DyadicPilotLabelIndex d (j - 1)))) :
      M.real {w | dyadicPilotLabel (j - 1) w.1 = c} ≤ C.densityUpper ^ 2 / dyadicPilotScale d (j - 1) := by
    have hs : {w : Covariate d × Covariate d | dyadicPilotLabel (j - 1) w.1 = c} =
        {w | @regularGridCell _ ((2 : ℕ) ^ (j - 1)) (by positivity) w.1 =
          (Fintype.equivFin (DyadicPilotLabelIndex d (j - 1))).symm c} := by
      ext w
      exact (Fintype.equivFin (DyadicPilotLabelIndex d (j - 1))).apply_eq_iff_eq_symm_apply
    rw [hs]
    exact regularPairDesignMeasure_parent_block_mass C θ hθ ((2 : ℕ) ^ J) (by positivity) j _
  have hu := FieldLiftCovariance.integrated_centered_lift_variance_localized
    (μ := sampleLaw θ n) (M := M) (n := n)
    (p := Fintype.card (IncrementGlobalIndex d C.order j)) (R := R)
    (q := Fintype.card (DyadicPilotLabelIndex d (j - 1))) H ν hν hH hHmeas
    (fun w r σ v => dyadicIncrementKernel_symmetric C θ j w.1 y m (dyadicPilotRow j w.1 w.2) _ σ v)
    X (incrementGlobalMean θ j) hdegree hind hmeas hid hL2 hmean Λ hΛ
    (by simpa only [R, Nat.cast_add, Nat.cast_one] using hΛn)
    (fun w => dyadicPilotLabel (j - 1) w.1) ((dyadicPilotLabel_measurable _).comp measurable_fst)
    (fun r => ‖Op r‖ * B r) (fun r => mul_nonneg (norm_nonneg (Op r)) (hBpos r).le) hopcap
    (fun r w v hv => Filter.Eventually.of_forall (fun z =>
      dyadicIncrementKernel_disjoint C θ j (r.val + 1) (by omega) w.1 v.1 hv y y m m
        (dyadicPilotRow j w.1 w.2) (dyadicPilotRow j v.1 v.2) (fun i => z (e r i))))
    (C.densityUpper ^ 2 / dyadicPilotScale d (j - 1)) hblock
  let δ (r : Fin R) := (((r.val + 1).factorial : ℝ) * Λ ^ (r.val + 1))⁻¹
  let S (w : Covariate d × Covariate d) := ∑ r : Fin R, δ r * ‖Op r (H w r)‖ ^ 2
  let P := (rowcap * D) ^ 2 * ∑ r : Fin R, ((r.val + 1).factorial : ℝ) *
    (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
      preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (r.val + 1)
  have hSmeas : AEStronglyMeasurable S M := by
    have hm : AEStronglyMeasurable (∑ r : Fin R, fun w => δ r * ‖Op r (H w r)‖ ^ 2) M :=
      Finset.aestronglyMeasurable_sum Finset.univ (fun r _ =>
        ((Op r).continuous.comp_aestronglyMeasurable (hHmeas r)).norm.pow 2 |>.const_mul (δ r))
    convert hm using 1
    funext w
    simp only [S, Finset.sum_apply]
  have hSnon (w) : 0 ≤ S w := Finset.sum_nonneg (fun r _ => mul_nonneg (by dsimp [δ]; positivity) (sq_nonneg _))
  have hSbound : ∀ᵐ w ∂M, S w ≤ P := by
    filter_upwards [hcube, hrow] with w hw hr
    unfold S P
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have hb := hraw n j w.1 hw y hy m (r.val + 1) (dyadicPilotRow j w.1 w.2)
      ((Nat.succ_le_of_lt r.isLt).trans hdegree) Λ hΛ
    have he : ‖Op r (H w r)‖ ^ 2 = ∫ z : Fin n → Observation d,
        H w r (fun i => X (e r i) z) ^ 2 ∂sampleLaw θ n :=
      FieldLiftCovariance.raw_kernel_operator_norm_sq (e r) (X := X) hind hmeas hL2 (H := H w r)
    rw [he]
    apply hb.trans
    have hprod : 0 ≤ A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
        preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ := by
      have hc := preconditionedPilotMomentConstant_pos C C.order
      have hk := dyadicPilotScale_pos d j
      positivity
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hprod _))
    apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hD.le)
    exact mul_le_mul_of_nonneg_right hr hD.le
  have hStop : MemLp S ∞ M := memLp_top_of_bound hSmeas P (hSbound.mono (fun w hw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hSnon w)]
    exact hw))
  have hi : Integrable (fun w => ν w ^ 2 * S w) M := by
    convert hν.integrable_sq.mul_of_top_right hStop using 1
    funext w
    simp only [Pi.mul_apply]
    exact mul_comm _ _
  have hile := integral_mono_ae hi (hν.integrable_sq.const_mul P)
    (hSbound.mono (fun w hw => (mul_le_mul_of_nonneg_left hw (sq_nonneg (ν w))).trans_eq (mul_comm _ _)))
  rw [integral_const_mul] at hile
  have hrhs : (∫ w, ν w ^ 2 * ∑ r : Fin R, δ r *
      ∫ z : Fin n → Observation d, H w r (fun i => X (e r i) z) ^ 2 ∂sampleLaw θ n ∂M) =
      ∫ w, ν w ^ 2 * S w ∂M := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by
      apply congrArg (fun a => ν w ^ 2 * a)
      apply Finset.sum_congr rfl
      intro r _
      rw [← FieldLiftCovariance.raw_kernel_operator_norm_sq (e r) (X := X) hind hmeas hL2 (H := H w r)]
  have herr : (fun z : Fin n → Observation d => ∫ w, ν w *
      LiftL2.centeredKernelExpansion 0 (H w) (fun i z => X i z - incrementGlobalMean θ j) z ∂M) =
      (fun z => ∫ w, ν w * @dyadicPilotErrorField _ C θ n j y m z w ∂M) := by
    funext z
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => congrArg (fun a => ν w * a)
      (@dyadicPolynomialPilot_centered_global _ C _ θ hθ n j w.1 y m (dyadicPilotRow j w.1 w.2) hdegree z)
  rw [herr, hrhs] at hu
  exact hu.trans (by
    have hL : 0 ≤ C.densityUpper ^ 2 / dyadicPilotScale d (j - 1) := by
      exact div_nonneg (sq_nonneg _) (dyadicPilotScale_pos _ _).le
    simpa only [P, R, rowcap, mul_assoc] using mul_le_mul_of_nonneg_left hile hL)
end

/-! The paper's numerical constants and conditional analytic corollaries.
The results involving minimax rates explicitly assume `MainBracketClaim`.
-/

section
variable {d : ℕ} (C : ModelConstants d)

theorem paperTau_pos : 0 < paperTau C := by
  have hs :=
    Real.sqrt_lt_sqrt C.densityLower_pos.le (C.densityLower_lt_one.trans C.one_lt_densityUpper)
  have hl := Real.sqrt_pos.mpr C.densityLower_pos
  apply Real.log_pos
  bound

theorem paper_stretchConstant_pos
    (hreg : highSmoothnessRegime C) :
    0 < stretchConstant C.smoothness d (paperTau C) :=
  stretchConstant_pos hreg.1 hreg.2 (paperTau_pos C)

end

section
/-! The true finite multiscale population residual in original U8. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) {ℓ : ℕ} (j : ℕ)
  (x y : Covariate d) (u v : AnchoredIndex d ℓ → ℝ)

theorem dyadicPilotRow_dot_coefficients :
    dyadicPilotRow j x y ⬝ᵥ anchoredFinVector v = dyadicAnchoredFeature j x y ⬝ᵥ v :=
  by
    simp only [dotProduct, anchoredFinVector, anchoredFinIndex]
    exact (Fintype.equivFin (AnchoredIndex d ℓ)).symm.sum_comp
      (fun γ : AnchoredIndex d ℓ => (dyadicAnchoredFeature j x y) γ * v γ)

theorem finite_row_abs_dot_le_euclidean_norm {ι : Type*} [Fintype ι]
    {row v : ι → ℝ} :
    |row ⬝ᵥ v| ≤ (∑ i, |row i|) * ‖(EuclideanSpace.equiv ι ℝ).symm v‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  trans ∑ i, |row i| * ‖(EuclideanSpace.equiv ι ℝ).symm v‖
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [EuclideanSpace.equiv, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℝ).symm v) i
  rw [Finset.sum_mul]

def dyadicPopulationPolynomial
    (y : ℝ) (m : ℕ) : Fin (anchoredDimension d C.order) → ℝ :=
  incrementFinVector (anchoredDimension d C.order) C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m (dyadicIncrementRawMean θ j x)

def dyadicPopulationBiasBudget (J : ℕ) (m : ℕ → ℕ) : ℝ :=
  (((2 : ℝ) ^ J)⁻¹) ^ (C.smoothness - 1) +
    ∑ j ∈ Finset.range (J + 1), (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) *
      ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C)

def dyadicPopulationResidual
    (J : ℕ) (m : ℕ → ℕ) (x y : Covariate d) : ℝ :=
  θ.regression y - θ.regression x - ∑ j ∈ Finset.range (J + 1),
    dyadicPilotRow j x y ⬝ᵥ dyadicPopulationPolynomial C θ j x (θ.regression x) (m j)
end

section
/-! Actual uniformly bounded multiscale population coefficient fields. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {d ℓ : ℕ} {C : ModelConstants d} (θ : RegressionParameter d)
  (hθ : Admissible C θ) (j : ℕ) (x : Covariate d) (y : ℝ) (t : Bool) (m : ℕ)
include hθ in
theorem dyadicIncrementRawMean_eq_with_virtual_parent
    (hx : x ∈ unitCube d) :
    dyadicIncrementRawMean (ℓ := ℓ) θ j x = fun a =>
      incrementValuation
        (anchoredFinNormalizedGram (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x))
        (anchoredFinNormalizedGram (dyadicNormalizedAnchor (j - 1) x)
          (if j = 0 then (fun _ => 1) else dyadicNormalizedDensity θ (j - 1) x))
        (dyadicFinPilotMoments θ j x) (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x)
        ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a) := by
  rw [dyadicIncrementRawMean_eq_population hθ j x hx]
  unfold dyadicIncrementPopulation
  rw [dyadicFinPilotGram_eq_normalized hθ j x]
  by_cases hj : j = 0
  · simp [hj, anchoredFinNormalizedGram_one]
  · simp only [hj, ite_false]
    rw [dyadicFinPilotGram_eq_normalized hθ (j - 1) x]

variable (C)

def dyadicPopulationRawPolynomial : Fin (anchoredDimension d C.order) → ℝ :=
  incrementFinRawVector C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) t m (dyadicIncrementRawMean θ j x)

theorem dyadicPopulationPolynomial_affine :
    dyadicPopulationPolynomial C θ j x y m = dyadicPopulationRawPolynomial C θ j x false m -
      y • dyadicPopulationRawPolynomial C θ j x true m := congrFun (incrementFinVector_affine _ _ _ m) (dyadicIncrementRawMean θ j x)
end

section
/-! Original multiscale mean coefficient vector, its uniform cap, Borel
measurability, and exact residual identity. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {d ℓ : ℕ} (C : ModelConstants d) (θ : RegressionParameter d)
  (hθ : Admissible C θ) (J : ℕ) (m : ℕ → ℕ) (t : Bool) (w : Covariate d × Covariate d)

def dyadicPopulationPilotSum : ℝ :=
  ∑ j ∈ Finset.range (J + 1),
    dyadicPilotRow j w.1 w.2 ⬝ᵥ dyadicPopulationRawPolynomial C θ j w.1 t (m j)

def dyadicPopulationCoefficients : PairVector :=
  WithLp.toLp 2 ![1, -1 + dyadicPopulationPilotSum C θ J m true w,
    -dyadicPopulationPilotSum C θ J m false w]

theorem finite_row_abs_dot_le_pi_norm {ι : Type*} [Fintype ι] {row v : ι → ℝ} :
    |row ⬝ᵥ v| ≤ (∑ i, |row i|) * ‖v‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  trans ∑ i, |row i| * ‖v‖
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
      (abs_nonneg _)
  rw [Finset.sum_mul]

theorem dyadic_geometric_sum_le :
    (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (J + 1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ _ (J + 1)]
    linarith

theorem dyadicPopulationCoefficients_residual
    (x y : Covariate d) :
    ⟪dyadicPopulationCoefficients C θ J m (x, y), pairResponseVector (θ.regression x) (θ.regression y)⟫ =
      dyadicPopulationResidual C θ J m x y := by
  have hsum : (∑ j ∈ Finset.range (J + 1),
      dyadicPilotRow j x y ⬝ᵥ dyadicPopulationPolynomial C θ j x (θ.regression x) (m j)) =
      dyadicPopulationPilotSum C θ J m false (x, y) -
        θ.regression x * dyadicPopulationPilotSum C θ J m true (x, y) := by
    simp only [dyadicPopulationPolynomial_affine, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Finset.sum_sub_distrib, dyadicPopulationPilotSum]
    rw [Finset.mul_sum]
  rw [pairResponseVector_inner]
  change 1 * θ.regression y + (-1 + dyadicPopulationPilotSum C θ J m true (x, y)) * θ.regression x +
    (-dyadicPopulationPilotSum C θ J m false (x, y)) = dyadicPopulationResidual C θ J m x y
  unfold dyadicPopulationResidual
  linarith

include hθ

variable {C}

theorem dyadicPopulationPilotSum_measurable :
    Measurable (dyadicPopulationPilotSum C θ J m t) := by
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  let m' := m j
  have dyadicPopulationRawPolynomial_measurable :
      Measurable (fun x => dyadicPopulationRawPolynomial C θ j x t m') := by
    apply measurable_pi_iff.mpr
    intro i
    exact (MvPolynomial.continuous_eval (MvPolynomial.rename
      (Fintype.equivFin (incrementVariables (anchoredDimension d C.order)))
        (rawIncrementEntryPolynomial C.densityLower C.densityUpper
          (anchoredFinTransport d C.order) t m' i))).measurable.comp
        (dyadicIncrementRawMean_measurable hθ j)
  exact (dyadicAnchoredFeature_joint_measurable j (anchoredFinIndex i)).mul
    ((dyadicPopulationRawPolynomial_measurable.eval (a := i)).comp measurable_fst)

theorem dyadicPopulationCoefficients_measurable :
    Measurable (dyadicPopulationCoefficients C θ J m) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact measurable_const
  · exact measurable_const.add (dyadicPopulationPilotSum_measurable θ hθ J m true)
  · exact (dyadicPopulationPilotSum_measurable θ hθ J m false).neg
end

section
/-! The actual coefficient estimator is Borel and independent of the
unknown regression, density, and variance. Its exact population-plus-noise
decomposition is proved by polynomial algebra. -/

open Matrix

set_option backward.isDefEq.respectTransparency false

def polynomialLiftLinearMap {Ω : Type*} {n p : ℕ}
    (X : Fin n → Ω → Fin p → ℝ) (z : Ω) : MvPolynomial (Fin p) ℝ →ₗ[ℝ] ℝ where
  toFun P := Finsupp.linearCombination ℝ (fun α =>
    RoughRegime.Upper.monomialLift (RoughRegime.Upper.exponentCoordinates α) X z) P.coeff
  map_add' P Q := by simp only [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' a P := by simp only [AddMonoidAlgebra.coeff_smul, map_smul, RingHom.id_apply]

section
variable {Ω : Type*} {n : ℕ}

theorem polynomialLiftLinearMap_apply {p : ℕ}
    (X : Fin n → Ω → Fin p → ℝ) (z : Ω) (P : MvPolynomial (Fin p) ℝ) :
    polynomialLiftLinearMap X z P = RoughRegime.Upper.polynomialLift P X z := rfl

theorem polynomialLift_joint_measurable [MeasurableSpace Ω] {n p : ℕ}
    {P : MvPolynomial (Fin p) ℝ} {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) :
    Measurable (RoughRegime.Upper.polynomialLift P X) := by
  classical
  unfold RoughRegime.Upper.polynomialLift RoughRegime.Upper.monomialLift
  fun_prop

theorem rowIncrementPolynomial_lift {r : ℕ}
    (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ)
    (row : Fin r → ℝ)
    (X : Fin n → Ω → Fin (Fintype.card (incrementVariables r)) → ℝ) (z : Ω) :
    RoughRegime.Upper.polynomialLift (rowIncrementPolynomial a b T y m row) X z =
      ∑ i, row i * RoughRegime.Upper.polynomialLift (incrementFinPolynomial a b T y m i) X z := by
  simp only [← polynomialLiftLinearMap_apply, rowIncrementPolynomial, ← MvPolynomial.smul_eq_C_mul,
    map_sum, map_smul, smul_eq_mul]

end

attribute [local irreducible] dyadicIncrementRawVector

variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (n J : ℕ) (m : ℕ → ℕ)
  (y : ℝ) (z : Fin n → Observation d) (w : Covariate d × Covariate d)

def dyadicRawPilotSum : ℝ :=
  ∑ j : Fin (J + 1), dyadicPolynomialPilot C n j.val w.1 y (m j.val)
    (dyadicPilotRow j.val w.1 w.2) z

def dyadicRawCoefficients : PairVector :=
  WithLp.toLp 2 ![1, -1 + (dyadicRawPilotSum C n J m 0 z w - dyadicRawPilotSum C n J m 1 z w),
    -dyadicRawPilotSum C n J m 0 z w]

def dyadicNoiseCoefficients : PairVector :=
  twoScalarPilotVector (dyadicMultilevelErrorField C θ n J 0 m z w)
    (dyadicMultilevelErrorField C θ n J 1 m z w)

theorem dyadicRawPilotSum_joint_measurable :
    Measurable (fun t : (Fin n → Observation d) × (Covariate d × Covariate d) =>
      dyadicRawPilotSum C n J m y t.1 t.2) :=
  Finset.measurable_sum Finset.univ (fun j _ =>
    by
      have hX (i : Fin n) : Measurable (fun t : (Fin n → Observation d) × (Covariate d × Covariate d) =>
          dyadicIncrementRawVector (d := d) (ℓ := C.order) j.val t.2.1 (t.1 i)) := by
        exact (dyadicIncrementRawVector_joint_measurable (d := d) (ℓ := C.order) j.val).comp
          ((measurable_fst.comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst))
      let X : Fin n → (Fin n → Observation d) × (Covariate d × Covariate d) →
          Fin (Fintype.card (incrementVariables (anchoredDimension d C.order))) → ℝ :=
        fun i t => dyadicIncrementRawVector (d := d) (ℓ := C.order) j.val t.2.1 (t.1 i)
      have heq : (fun t : (Fin n → Observation d) × (Covariate d × Covariate d) =>
          dyadicPolynomialPilot C n j.val t.2.1 y (m j.val) ((fun w => dyadicPilotRow j.val w.1 w.2) t.2) t.1) =
          (fun t => ∑ i, (fun w => dyadicPilotRow j.val w.1 w.2) t.2 i * RoughRegime.Upper.polynomialLift
            (incrementFinPolynomial C.densityLower C.densityUpper
              (anchoredFinTransport d C.order) y (m j.val) i) X t) := by
        funext t
        simp only [dyadicPolynomialPilot, rowIncrementPolynomial_lift]
        rfl
      rw [heq]
      apply Finset.measurable_sum
      intro i _
      exact (((dyadicPilotRow_field_measurable j.val).eval (a := i)).comp measurable_snd).mul
        (polynomialLift_joint_measurable (n := n)
          (p := Fintype.card (incrementVariables (anchoredDimension d C.order))) hX))

theorem dyadicMultilevelErrorField_eq_raw_sub_population :
    dyadicMultilevelErrorField C θ n J y m z w = dyadicRawPilotSum C n J m y z w -
      (dyadicPopulationPilotSum C θ J m false w - y * dyadicPopulationPilotSum C θ J m true w) := by
  unfold dyadicMultilevelErrorField dyadicPilotErrorField dyadicRawPilotSum
  rw [Finset.sum_sub_distrib]
  congr 1
  unfold dyadicPopulationPilotSum
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [incrementFinScalar, incrementFinVector_affine]
  simp only [rowFunctional, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dyadicPopulationRawPolynomial, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  grind

end

end NearlyMinimax
