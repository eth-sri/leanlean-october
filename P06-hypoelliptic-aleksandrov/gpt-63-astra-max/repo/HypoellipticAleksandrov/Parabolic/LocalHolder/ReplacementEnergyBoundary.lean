module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonGrowth
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.LocalizedKrylov
public import HypoellipticAleksandrov.Parabolic.Interior.Existence
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Signed source corrections with zero parabolic boundary

One stationary supersolution suffices: combine it with the affine time
barrier to apply the weighted transposition theorem on a slightly longer
cylinder. The minimum of the two bounds controls both boundary traces. -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.LocalHolder
open Filter MeasureTheory Set Interior
open scoped ENNReal Topology MatrixOrder Matrix.Norms.Elementwise
open Matrix KineticAleksandrov

/-! # Quadratic barriers on the actual Euclidean spatial ball

The trace of the lower ellipticity bound gives the normalized source-one barrier.
-/

section
variable {d : ℕ}

/-- The source-M quadratic barrier in the native Euclidean geometry. -/
def sourceBallBarrier (v₀ : PDE.Vec d) (r lam M : ℝ) (y : PDE.Vec d) : ℝ :=
  M * (r ^ 2 - PDE.vecNormSq (y - v₀)) / (2 * (d : ℝ) * lam)

section
variable (v₀ : PDE.Vec d) (r lam M : ℝ)

/-- The polynomial source barrier is smooth. -/
theorem contDiff_sourceBallBarrier :
    ContDiff ℝ (⊤ : ℕ∞) (sourceBallBarrier v₀ r lam M) :=
  (contDiff_const.mul (contDiff_const.sub
    (PDE.contDiff_vecNormSq.comp (contDiff_id.sub contDiff_const)))).div_const _

/-- The source barrier is nonnegative on the closed Euclidean ball. -/
theorem sourceBallBarrier_nonneg
    (hlam : 0 < lam) (hM : 0 ≤ M) {y}
    (hy : y ∈ closure (PDE.euclideanBall v₀ r)) :
    0 ≤ sourceBallBarrier v₀ r lam M y := by
  have hs : closure (PDE.euclideanBall v₀ r) ⊆
      {y | PDE.vecNormSq (y - v₀) ≤ r ^ 2} := by
    apply closure_minimal
    · intro y hy
      exact (show PDE.vecNormSq (y - v₀) < r ^ 2 from hy).le
    · exact isClosed_le (contDiff_vecNormSq_sub v₀).continuous continuous_const
  exact div_nonneg (mul_nonneg hM (sub_nonneg.mpr (hs hy)))
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hlam.le)

/-- The source barrier has zero trace on the Euclidean ball frontier. -/
theorem sourceBallBarrier_zero_frontier
    {y} (hy : y ∈ frontier (PDE.euclideanBall v₀ r)) :
    sourceBallBarrier v₀ r lam M y = 0 := by
  rw [(PDE.isOpen_euclideanBall v₀ r).frontier_eq] at hy
  have hs : closure (PDE.euclideanBall v₀ r) ⊆
      {y | PDE.vecNormSq (y - v₀) ≤ r ^ 2} := by
    apply closure_minimal
    · intro y hy
      exact (show PDE.vecNormSq (y - v₀) < r ^ 2 from hy).le
    · exact isClosed_le (contDiff_vecNormSq_sub v₀).continuous continuous_const
  have heq : PDE.vecNormSq (y - v₀) = r ^ 2 :=
    le_antisymm (hs hy.1) (le_of_not_gt hy.2)
  simp [sourceBallBarrier, heq]

/-- The stationary quadratic has the literal negative trace forcing. -/
theorem scalarOperator_sourceBallBarrier
    A (z : TimeVelocity d) :
    scalarParabolicZeroOrderOperator A (fun _ _ => 0) (fun _ _ => 0)
      (fun z => sourceBallBarrier v₀ r lam M z.2) z =
      -(2 * M * (A z.1 z.2).trace) / (2 * d * lam) := by
  let Ψ := fun s => M * (r ^ 2 - s) / (2 * (d : ℝ) * lam)
  have hΨ : ContDiff ℝ 2 Ψ :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _
  have hd s : deriv Ψ s = -M / (2 * (d : ℝ) * lam) := by
    simpa only [zero_sub, mul_neg, neg_div, mul_one, Pi.sub_def, id_eq] using
      (((hasDerivAt_const s (r ^ 2)).sub (hasDerivAt_id s)).const_mul M
        |>.div_const (2 * (d : ℝ) * lam)).deriv
  have hdd s : deriv (deriv Ψ) s = 0 := by
    rw [show deriv Ψ = fun _ => -M / (2 * (d : ℝ) * lam) from funext hd]
    simp
  have ht : scalarTimeDerivative (sourceBallBarrier v₀ r lam M ·.2) z = 0 := by
    change deriv (fun _ => sourceBallBarrier v₀ r lam M z.2) z.1 = 0
    simp
  rw [scalarParabolicZeroOrderOperator_apply, ht]
  simp [Pi.zero_apply, PDE.vecDot, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  change matrixContraction _ (sliceHessian (fun y => Ψ (PDE.vecNormSq (y - v₀))) _) = _
  rw [matrixContraction_sliceHessian_comp_vecNormSq_sub hΨ.contDiffAt, hd, hdd]
  ring

end

/-- Lower ellipticity gives the source-M supersolution inequality. -/
theorem scalarOperator_sourceBallBarrier_le (hd : 0 < d)
    v₀ r lam M (hlam : 0 < lam) (hM : 0 ≤ M)
    A (hlo : HasLowerEllipticity lam A) (z : TimeVelocity d) :
    scalarParabolicZeroOrderOperator A (fun _ _ => 0) (fun _ _ => 0)
      (fun z => sourceBallBarrier v₀ r lam M z.2) z ≤ -M := by
  rw [scalarOperator_sourceBallBarrier]
  have htr := (Matrix.le_iff.mp (hlo z.1 z.2)).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at htr
  simp only [Fintype.card_fin, smul_eq_mul] at htr
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) hlam)).2
  nlinarith [mul_nonneg hM (show 0 ≤ (A z.1 z.2).trace - d * lam by linarith)]

end

open TimeVelocityMultiIndex
open scoped Matrix.Norms.Elementwise

/-! # Smooth forcing of smooth ambient boundary extensions

The first time and second spatial derivatives retain infinite differentiability.
-/

section
variable {d : ℕ} (w : TimeVelocity d → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
include hw

/-- The classical time derivative of a smooth ambient extension is smooth. -/
theorem contDiff_scalarTimeDerivative_infty :
    ContDiff ℝ (⊤ : ℕ∞) (scalarTimeDerivative w) := by
  rw [funext (scalarTimeDerivative_eq_coordinateIteratedFDeriv_of_contDiff_two
    (hw.of_le (by simp)))]
  exact HypoellipticAleksandrov.Parabolic.coordinateIteratedFDeriv_contDiff_infty (Pi.single (timeCoord d) 1) w hw

/-- Every Hessian entry of a smooth ambient extension is smooth. -/
theorem contDiff_scalarSpatialHessian_entry_infty (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => scalarSpatialHessian w z i j) := by
  rw [funext (fun z => scalarSpatialHessian_apply_eq_coordinateIteratedFDeriv_of_contDiff_two
    (hw.of_le (by simp)) z i j)]
  exact HypoellipticAleksandrov.Parabolic.coordinateIteratedFDeriv_contDiff_infty
    (Pi.single (velocityCoord j) 1 + Pi.single (velocityCoord i) 1) w hw

end

/-- The signed backward residual of a smooth ambient extension is an actual smooth source. -/
theorem contDiff_smooth_backward_residual {d} (A : CoefficientField d)
    (hA : IsSmoothCoefficient A) w
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => scalarTimeDerivative w z +
      matrixContraction (coefficientAt A z) (scalarSpatialHessian w z)) := by
  apply (contDiff_scalarTimeDerivative_infty w hw).add
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply ℝ ℝ j).comp
    ((contDiff_apply ℝ (Fin d → ℝ) i).comp hA)).mul
      (contDiff_scalarSpatialHessian_entry_infty w hw i j)

/-- A stationary lift remains smooth under the full operator with drift. -/
theorem contDiff_stationary_operator {d}
    A b
    φ (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      scalarParabolicZeroOrderOperator A b (fun _ _ => 0) (fun p => φ p.2) z) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => φ z.2) :=
    hφ.comp contDiff_snd
  have hg j : ContDiff ℝ (⊤ : ℕ∞)
      (fun z => scalarSpatialGradient (φ ·.2) z j) := by
    rw [funext (fun z => scalarSpatialGradient_apply_eq_coordinateIteratedFDeriv_of_contDiff_two
      (hw.of_le (by simp)) z j)]
    exact HypoellipticAleksandrov.Parabolic.coordinateIteratedFDeriv_contDiff_infty _ _ hw
  have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      PDE.vecDot (b z.1 z.2) (scalarSpatialGradient (φ ·.2) z)) := by
    apply ContDiff.sum
    intro j _
    exact ((contDiff_apply ℝ ℝ j).comp hb).mul (hg j)
  simpa [coefficientAt]
    using (contDiff_smooth_backward_residual A hA (φ ·.2) hw).add hdot

/-- Solve the signed Dirichlet source problem on any bounded open set with a smooth
stationary supersolution vanishing on the frontier. We start one time unit early so
that the bottom face also lies in the interior of the solution. -/
theorem exists_signed_source_correction {d} {Ω}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    a T lam (hlam : 0 < lam)
    A (hA : IsSmoothCoefficient A)
    (hlo : HasLowerEllipticity lam A)
    b (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (barrier : ∀ M, 0 ≤ M → ∃ f : PDE.Vec d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ y ∈ Ω, 0 ≤ f y) ∧ (∀ y ∈ frontier Ω, f y = 0) ∧
      ∀ z ∈ scalarParabolicClosedCylinder (a - 1) T Ω,
        scalarParabolicZeroOrderOperator A b (fun _ _ => 0) (fun p => f p.2) z ≤ -M)
    (F : TimeVelocity d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ W, IsClassicalBackwardDirichletSolution a T Ω A b (fun _ _ => 0)
      (fun t y => F (t, y)) (fun _ => 0) (fun _ => 0) W := by
  classical
  let s := a - 1
  have hleft := sub_lt_self a zero_lt_one
  let K := scalarParabolicClosedCylinder s T Ω
  let U := scalarParabolicOpenCylinder s T Ω
  have hU : IsOpen U := isOpen_Ioo.prod hΩ
  have hK : IsCompact K := isCompact_Icc.prod hΩb.isCompact_closure
  have hUK : U ⊆ K := prod_mono Ioo_subset_Icc_self subset_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨f, hf, hfn, hfz, hfop⟩ := barrier M hM
  let p := fun z : TimeVelocity d => M * (T - z.1)
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := contDiff_const.mul (contDiff_const.sub contDiff_fst)
  have hlp (z) : scalarParabolicOperator A b p z ≤ -M := by
    have ht : scalarTimeDerivative p z = -M := by
      change deriv (fun r => M * (T-r)) z.1 = _
      simp
    have hg : PDE.classicalGradient (fun _ : PDE.Vec d => M * (T - z.1)) = 0 := by
      ext; simp [PDE.classicalGradient]
    simp [scalarParabolicOperator, ht, scalarSpatialHessian, scalarSpatialGradient,
      matrixContraction, PDE.vecDot, hg, p]
  obtain ⟨w, hw, he, hbound⟩ := solution_between_barriers hU hK hUK hlam hlo hA hb hF
    (fun z hz => (hC z (hUK hz)).trans (le_max_left _ _)) hp (hf.comp contDiff_snd)
    (fun z hz => mul_nonneg hM (sub_nonneg.mpr hz.1.2.le)) (fun z hz => hfn _ hz.2)
    (fun z _ => hlp z) (fun z hz => by
      simpa [scalarParabolicZeroOrderOperator] using! hfop z (hUK hz))
  let W := U.piecewise w (fun _ => 0)
  have hwc : ContinuousOn W (scalarParabolicClosedCylinder a T Ω) := by
    let B := fun z : TimeVelocity d => 2 * min |p z| |f z.2|
    have hB : Continuous B := continuous_const.mul (hp.continuous.abs.min (hf.continuous.comp continuous_snd).abs)
    have hbnd z : ‖W z‖ ≤ B z := by
      by_cases hz : z ∈ U
      · rw [show W z = w z from piecewise_eq_of_mem U w _ hz, Real.norm_eq_abs]
        exact (hbound z hz).trans (mul_le_mul_of_nonneg_left
          (min_le_min (le_abs_self _) (le_abs_self _)) (by norm_num))
      rw [show W z = 0 from piecewise_eq_of_notMem U w _ hz, norm_zero]
      exact mul_nonneg (by norm_num) (le_min (abs_nonneg _) (abs_nonneg _))
    intro z hz
    by_cases hu : z ∈ U
    · apply (hw.continuousOn.continuousAt (hU.mem_nhds hu)).congr_of_eventuallyEq _ |>.continuousWithinAt
      filter_upwards [hU.mem_nhds hu] with y hy using piecewise_eq_of_mem U w _ hy
    have h0 : B z = 0 := by
      by_cases ht : z.1 = T
      · simp [B, p, ht]
      have hf : z.2 ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hz.2, fun h => hu ⟨⟨hleft.trans_le hz.1.1, lt_of_le_of_ne hz.1.2 ht⟩,h⟩⟩
      simp [B, hfz _ hf]
    change Tendsto W _ (𝓝 (W z))
    rw [show W z = 0 from piecewise_eq_of_notMem U w _ hu]
    exact tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hbnd
      (h0 ▸ hB.continuousWithinAt))
  let D := scalarParabolicOpenCylinder a T Ω
  have hsub : D ⊆ U := prod_mono (Ioo_subset_Ioo hleft.le le_rfl) (Subset.refl _)
  have hWD : EqOn W w D := by
    intro z hz
    exact piecewise_eq_of_mem U w (fun _ => 0) (hsub hz)
  have hD : IsOpen D := isOpen_Ioo.prod hΩ
  have hWr := Occupation.isScalarC12On_congr_open hD ⟨hw.continuousOn.mono hsub,
    fun z hz => hw.timeSlice_differentiableAt (hsub hz),
    fun z hz => hw.spatialSlice_contDiffAt (hsub hz),
    hw.continuousOn_scalarTimeDerivative.mono hsub,
    hw.continuousOn_scalarSpatialGradient.mono hsub,
    hw.continuousOn_scalarSpatialHessian.mono hsub⟩ hWD
  obtain ⟨hdt, hdg, hdd⟩ := Occupation.scalarJet_eqOn_of_eqOn_open hD hWD
  refine ⟨W, hwc, hWr, ?_, ?_, ?_⟩
  · intro z hz
    simp only [scalarParabolicZeroOrderOperator_apply, zero_mul, add_zero,
      hdt hz, hdg hz, hdd hz] at ⊢
    simpa using he (hsub hz)
  · intro y _
    exact piecewise_eq_of_notMem U w (fun _ => 0)
      (fun h => (lt_irrefl T) h.1.2)
  · intro z hz
    have hzo := by
      have hf := hz.2
      rw [hΩ.frontier_eq] at hf
      exact hf.2
    exact piecewise_eq_of_notMem U w (fun _ => 0) (hzo ·.2)

/-- Every smooth signed source has a continuous zero-boundary classical correction on a ball. -/
theorem exists_signed_source_ball_correction {d} (hd : 0 < d)
    v₀ r (hr : 0 < r) a T
    lam (hlam : 0 < lam)
    A (hA : IsSmoothCoefficient A)
    (hlo : HasLowerEllipticity lam A)
    (F : TimeVelocity d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ W,
      IsClassicalBackwardDirichletSolution a T (PDE.euclideanBall v₀ r) A
        (fun _ _ => 0) (fun _ _ => 0) (fun t y => F (t, y))
        (fun _ => 0) (fun _ => 0) W := by
  refine exists_signed_source_correction (PDE.isOpen_euclideanBall v₀ r)
    (Occupation.isBounded_euclideanBall v₀ hr) a T lam hlam A hA hlo
    (fun _ _ => 0) contDiff_const ?_ F hF
  intro M hM
  exact ⟨_, contDiff_sourceBallBarrier v₀ r lam M,
    fun y hy => sourceBallBarrier_nonneg v₀ r lam M hlam hM (subset_closure hy),
    fun _ => sourceBallBarrier_zero_frontier v₀ r lam M,
    fun z _ => scalarOperator_sourceBallBarrier_le hd v₀ r lam M hlam hM A hlo z⟩

end HypoellipticAleksandrov.Parabolic.LocalHolder
