module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.FieldChaosConstantTrick

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

/-- The exact-scale identity for arbitrary `IsGMCOf` versions, expressed jointly on finite
families of nonnegative compactly supported tests. The independent Gaussian comes from the
constant shift in the logarithmic covariance, and the affine Jacobian is `c^2`. -/
theorem gmc_affine_test_vector_law {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {a : ℂ} {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1) (f : Fin m → BoundedContinuousFunction ℂ ℝ) (hf_nonneg : ∀ j x, 0 ≤ f j x) (hf_support : ∀ j, tsupport (f j) ⊆ Metric.closedBall a (c * R)) :
    Measure.map (fun ω j => ∫ x, f j x ∂M ω) P =
      Measure.map (fun p  => fun j =>
        c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
          ∫ x, f j (a + c • x) ∂M p.1)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩)) := by
  classical
  obtain ⟨Xc, hXc, hMlim⟩ := hM.2
  let σ  := -Real.log c
  let G  := gaussianReal 0 ⟨σ,
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩
  have hG : IsProbabilityMeasure G := by
    grind [ProbabilityTheory.instIsProbabilityMeasureGaussianReal]
  let  := hX.1
  let  := hG
  have hgap : 0 < (min (1 - R) (1 - (‖a‖ + c * R))) := by
    positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (by
      have hlim  :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      exact hlim.eventually (isOpen_Iio.mem_nhds hgap))
  have hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1 := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by
      simp_all
    linarith
  have htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1 := by
    intro x hx
    have hxR : ‖x - a‖ ≤ c * R := by
      simp_all [dist_eq_norm]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := Eq.trans_le (by simp) (norm_add_le _ _)
      _ ≤ c * R + ‖a‖ := by linarith
      _ ≤ 1 := by linarith
  have hsourceCut (n : ℕ) (x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}) :
      ‖x.1‖ + Real.exp (-(N + n : ℕ)) ≤ 1 := by
    have hxR : ‖x.1‖ ≤ R := by
      have hxmem  := x.2
      change dist x.1 0 ≤ R at hxmem
      simp_all
    have hn : N ≤ ((N + n : ℕ) : ℝ) := by simp
    have hexp  :=
      Real.exp_le_exp.mpr (neg_le_neg hn)
    grind
  have htargetCut (n : ℕ) (x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}) :
      ‖a + c • x.1‖ + Real.exp (-((N + n : ℕ) - Real.log c)) ≤ 1 := by
    have hxR : ‖x.1‖ ≤ R := by
      have hxmem  := x.2
      change dist x.1 0 ≤ R at hxmem
      simp_all
    have hnorm : ‖a + c • x.1‖ ≤ ‖a‖ + c * R := ((norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc])).trans (by gcongr)
    have hexpScale s : Real.exp (-(s - Real.log c)) ≤ Real.exp (-s) := by
      exact Eq.trans_le (by
              rw [show -(s - Real.log c) = (-s) + Real.log c by ring, Real.exp_add,
                Real.exp_log hc]) (Eq.trans_le (by ring) ((mul_le_mul_of_nonneg_right hc1 (Real.exp_nonneg _)).trans_eq (one_mul _)))
    have hexp : Real.exp (-(((N + n : ℕ) : ℝ) - Real.log c)) ≤
        Real.exp (-(N : ℝ)) := (hexpScale _).trans <|
          Real.exp_le_exp.mpr (neg_le_neg (by simp))
    grind
  let affine : ContinuousMap ℂ ℂ := ⟨fun x => a + c • x, by fun_prop⟩
  let g : Fin m → BoundedContinuousFunction ℂ ℝ := fun j => (f j).compContinuous affine
  have htargetZero j : ∀ x, x ∉ Metric.closedBall a (c * R) → f j x = 0 :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset (hf_support j)
  have himage : (fun x  => a + c • x) '' Metric.closedBall (0 : ℂ) R =
      Metric.closedBall a (c * R) := complex_affine_image_closedBall hc
  have hbaseZero j : ∀ x, x ∉ Metric.closedBall (0 : ℂ) R → g j x = 0 := by
    intro x hx
    change f j (a + c • x) = 0
    apply htargetZero j
    intro hy
    have hy' : a + c • x ∈ (fun y : ℂ => a + c • y) '' Metric.closedBall (0 : ℂ) R := by
      grind
    obtain ⟨y, hyball, hyEq⟩ := hy'
    have hxy : x = y := (show Function.Injective (fun x  => a + c • x) by
        intro x y hxy
        exact (smul_right_injective ℂ hc.ne') (add_left_cancel hxy)) (by grind)
    grind
  let scaleFactor (w : ℝ) := c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
  have hscaleFactor : Measurable scaleFactor := by
    fun_prop
  let scaleSeq : ℕ → ℝ := fun n => (N + n : ℕ)
  have hscaleSeq : Tendsto scaleSeq atTop atTop := by
    dsimp [scaleSeq]
    simpa only [Nat.cast_add] using
      (tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop)
  let targetSeq : ℕ → ℝ := fun n => scaleSeq n - Real.log c
  let targetCutoff : ℕ → Ω → Fin m → ℝ := fun n ω j =>
    ∫ x, f j x ∂regularizedGMC P Xc γ (targetSeq n) ω
  let baseCutoff : ℕ → Ω → Fin m → ℝ := fun n ω j =>
    ∫ x, g j x ∂regularizedGMC P Xc γ (scaleSeq n) ω
  let limitTarget : Ω → Fin m → ℝ := fun ω j => ∫ x, f j x ∂M ω
  let limitBase : Ω → Fin m → ℝ := fun ω j => ∫ x, g j x ∂M ω
  let cutoffProduct : ℕ → Ω × ℝ → Fin m → ℝ := fun n p j =>
    scaleFactor p.2 * baseCutoff n p.1 j
  let limitProduct : Ω × ℝ → Fin m → ℝ := fun p j =>
    scaleFactor p.2 * limitBase p.1 j
  have hconvTarget j :
      TendstoInMeasure P (fun n ω => targetCutoff n ω j) atTop
        (fun ω => limitTarget ω j) := (hMlim (f j)).comp (by
      dsimp [targetSeq]
      simpa [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-Real.log c) hscaleSeq))
  have hconvBase j :
      TendstoInMeasure P (fun n ω => baseCutoff n ω j) atTop
        (fun ω => limitBase ω j) := (hMlim (g j)).comp hscaleSeq
  have hcutTarget n j : AEMeasurable
      (fun ω => targetCutoff n ω j) P := by
    apply regularizedGMC_test_integral_aemeasurable hX hXc γ (targetSeq n) Metric.isClosed_closedBall.measurableSet (by fun_prop) htargetUnit (htargetZero j)
  have hcutBase n j : AEMeasurable
      (fun ω => baseCutoff n ω j) P := by
    apply regularizedGMC_test_integral_aemeasurable hX hXc γ (scaleSeq n) Metric.isClosed_closedBall.measurableSet (by fun_prop) hsourceUnit (hbaseZero j)
  have hcutTargetVec n : AEMeasurable (targetCutoff n) P := by
    apply aemeasurable_pi_iff.2
    intro j
    exact hcutTarget n j
  have hcutProduct n : AEMeasurable (cutoffProduct n) (P.prod G) := by
    fun_prop
  have hlimitTarget : AEMeasurable limitTarget P := by
    apply aemeasurable_pi_iff.2
    intro j
    exact (hconvTarget j).aemeasurable fun n => hcutTarget n j
  have hlimitProduct : AEMeasurable limitProduct (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hbaseP  :=
      (hconvBase j).aemeasurable fun n => hcutBase n j
    fun_prop
  have hcutLaw n : Measure.map (targetCutoff n) P =
      Measure.map (cutoffProduct n) (P.prod G) := by
    have h := regularizedGMC_affine_cutoff_test_vector_law hX hXc γ hR _ hc hc1 (hsourceCut n) (htargetCut n) hsourceUnit htargetUnit f hf_nonneg hf_support
    simpa [targetCutoff, cutoffProduct, baseCutoff, scaleFactor, scaleSeq,
      targetSeq, σ, G, g, BoundedContinuousFunction.compContinuous_apply, affine] using h
  have hconvProduct j :
      TendstoInMeasure (P.prod G) (fun n p => cutoffProduct n p j) atTop
        (fun p => limitProduct p j) :=
    tendstoInMeasure_mul_snd_of_tendstoInMeasure
      (fun n ω => baseCutoff n ω j) (fun ω => limitBase ω j) scaleFactor
      hscaleFactor (hconvBase j)
  apply gmc_limit_test_vector_law <;> assumption

end DOZZ.Proofs
