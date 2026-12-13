module

public import HypoellipticAleksandrov.Parabolic.ABP
public import HypoellipticAleksandrov.Parabolic.MovingLensSign
public import HypoellipticAleksandrov.Parabolic.ScalingMeasure
public import HypoellipticAleksandrov.Parabolic.WeakJetCutoff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FunProp

/-!
# Exponential time conjugation for the forward parabolic operator

Multiplication by `exp (rho * (t - tBase))` removes a zeroth-order term from
the project-sign operator `∂t - A : Dv²`.  The identities are local in the
scalar function and impose no sign condition on `rho`, coefficient
regularity, ellipticity, or parabolic estimate.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter
open scoped Topology

section
variable {d : ℕ}

/-- The positive exponential weight based at the time `tBase`. -/
def exponentialTimeWeight (rho tBase : ℝ) (z : TimeVelocity d) : ℝ :=
  Real.exp (rho * (z.1 - tBase))

/-- The exponential time conjugate of a scalar function. -/
def exponentialConjugate (rho tBase : ℝ)
    (w : TimeVelocity d → ℝ) (z : TimeVelocity d) : ℝ :=
  exponentialTimeWeight rho tBase z * w z

/-- Evaluation of the exponential time weight. -/
@[simp] theorem exponentialTimeWeight_apply rho tBase
    (z : TimeVelocity d) :
    exponentialTimeWeight rho tBase z = Real.exp (rho * (z.1 - tBase)) :=
  rfl

/-- The exponential time weight is strictly positive at every point. -/
theorem exponentialTimeWeight_pos rho tBase (z : TimeVelocity d) :
    0 < exponentialTimeWeight rho tBase z :=
  Real.exp_pos _

/-- The exponential time weight is globally smooth. -/
theorem contDiff_exponentialTimeWeight rho tBase :
    ContDiff ℝ ⊤ (exponentialTimeWeight (d := d) rho tBase) := by
  unfold exponentialTimeWeight
  fun_prop

private theorem fderiv_exponentialTimeWeight_apply rho tBase
    (z direction : TimeVelocity d) :
    fderiv ℝ (exponentialTimeWeight rho tBase) z direction =
      exponentialTimeWeight rho tBase z * (rho * direction.1) := by
  unfold exponentialTimeWeight
  rw [fderiv_exp (by fun_prop)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul (by fun_prop) rho]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_fun_sub (by fun_prop) (by fun_prop)]
  simp [fderiv_timeCoordinate_apply, fderiv_const_apply, sub_zero]

private theorem fderiv_fderiv_exponentialTimeWeight_apply
    rho tBase (z direction₁ direction₂ : TimeVelocity d) :
    fderiv ℝ (fderiv ℝ (exponentialTimeWeight rho tBase)) z direction₁ direction₂ =
      exponentialTimeWeight rho tBase z * rho ^ 2 * direction₁.1 * direction₂.1 := by
  let e : TimeVelocity d → ℝ := exponentialTimeWeight rho tBase
  have he : ContDiff ℝ 2 e :=
    (contDiff_exponentialTimeWeight rho tBase).of_le (by norm_num)
  calc
    fderiv ℝ (fderiv ℝ e) z direction₁ direction₂ =
        fderiv ℝ (fderiv ℝ e · direction₂) z direction₁ :=
      fderiv_fderiv_apply_eq_fderiv_eval he.contDiffAt
    _ = fderiv ℝ (e · * (rho * direction₂.1)) z direction₁ := by
      congr 2
      funext y
      exact fderiv_exponentialTimeWeight_apply rho tBase y direction₂
    _ = e z * rho ^ 2 * direction₁.1 * direction₂.1 := by
      rw [fderiv_mul_const ((contDiff_exponentialTimeWeight rho tBase).differentiable (by norm_num) z)
        (rho * direction₂.1)]
      simp
      rw [fderiv_exponentialTimeWeight_apply]
      ring

section
variable {rho tBase : ℝ} {w : TimeVelocity d → ℝ} {z : TimeVelocity d} (hw : ContDiffAt ℝ 2 w z)
include hw

/-- The exact time derivative after exponential time conjugation. -/
theorem timeDerivative_exponentialConjugate :
    timeDerivative (exponentialConjugate rho tBase w) z =
      exponentialTimeWeight rho tBase z * (timeDerivative w z + rho * w z) := by
  unfold timeDerivative exponentialConjugate
  rw [fderiv_fun_mul ((contDiff_exponentialTimeWeight rho tBase).differentiable (by norm_num) z) (hw.differentiableAt (by norm_num))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rw [fderiv_exponentialTimeWeight_apply]
  ring

/-- The exact velocity Hessian after exponential time conjugation. -/
theorem velocityHessian_exponentialConjugate :
    velocityHessian (exponentialConjugate rho tBase w) z =
      exponentialTimeWeight rho tBase z • velocityHessian w z := by
  let e : TimeVelocity d → ℝ := exponentialTimeWeight rho tBase
  let g := exponentialConjugate rho tBase w
  have he : ContDiff ℝ 2 e :=
    (contDiff_exponentialTimeWeight rho tBase).of_le (by norm_num)
  have heDiff := he.differentiable (by norm_num) z
  have hwDiff := hw.differentiableAt (by norm_num)
  ext i j
  let direction₁ : TimeVelocity d := (0, Pi.single i 1)
  let direction₂ : TimeVelocity d := (0, Pi.single j 1)
  have hFirst :
      (fderiv ℝ g · direction₂) =ᶠ[𝓝 z]
        fun y => e y * fderiv ℝ w y direction₂ + w y * fderiv ℝ e y direction₂ := by
    filter_upwards [hw.eventually (by norm_num)] with y hy
    change fderiv ℝ (fun x => e x * w x) y direction₂ =
      _
    rw [fderiv_fun_mul (he.differentiable (by norm_num) y) (hy.differentiableAt (by norm_num))]
    rfl
  change fderiv ℝ (fderiv ℝ g) z direction₁ direction₂ =
    (e z • velocityHessian w z) i j
  calc
    fderiv ℝ (fderiv ℝ g) z direction₁ direction₂ =
    fderiv ℝ (fderiv ℝ g · direction₂) z direction₁ :=
      fderiv_fderiv_apply_eq_fderiv_eval (he.contDiffAt.mul hw)
    _ = fderiv ℝ
        (fun y => e y * fderiv ℝ w y direction₂ + w y * fderiv ℝ e y direction₂)
          z direction₁ := congrArg (· direction₁)
        (hFirst.fderiv_eq (𝕜 := ℝ))
    _ = e z * fderiv ℝ (fderiv ℝ w) z direction₁ direction₂ +
          fderiv ℝ e z direction₁ * fderiv ℝ w z direction₂ +
          w z * fderiv ℝ (fderiv ℝ e) z direction₁ direction₂ +
          fderiv ℝ w z direction₁ * fderiv ℝ e z direction₂ := by
      have hEvalW :=
        ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (hasFDerivAt_const direction₂ z).differentiableAt
      have hEvalE :=
        ((he.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (hasFDerivAt_const direction₂ z).differentiableAt
      let first := fun y => e y * fderiv ℝ w y direction₂
      let second := fun y => w y * fderiv ℝ e y direction₂
      have hfirst : DifferentiableAt ℝ first z := heDiff.mul hEvalW
      have hsecond : DifferentiableAt ℝ second z := hwDiff.mul hEvalE
      calc
        fderiv ℝ
            (fun y => e y * fderiv ℝ w y direction₂ + w y * fderiv ℝ e y direction₂)
            z direction₁ =
            fderiv ℝ first z direction₁ + fderiv ℝ second z direction₁ := by
          change fderiv ℝ (first + second) z direction₁ = _
          rw [fderiv_add hfirst hsecond]
          rfl
        _ = e z * fderiv ℝ (fderiv ℝ w) z direction₁ direction₂ +
            fderiv ℝ e z direction₁ * fderiv ℝ w z direction₂ +
            w z * fderiv ℝ (fderiv ℝ e) z direction₁ direction₂ +
            fderiv ℝ w z direction₁ * fderiv ℝ e z direction₂ := by
          rw [fderiv_fun_mul heDiff hEvalW,
            fderiv_fun_mul hwDiff hEvalE]
          simp
          rw [← fderiv_fderiv_apply_eq_fderiv_eval hw,
            ← fderiv_fderiv_apply_eq_fderiv_eval he.contDiffAt,
            fderiv_exponentialTimeWeight_apply,
            fderiv_exponentialTimeWeight_apply,
            fderiv_fderiv_exponentialTimeWeight_apply]
          ring
    _ = (e z • velocityHessian w z) i j := by
      dsimp only [direction₁, direction₂]
      rw [fderiv_exponentialTimeWeight_apply, fderiv_exponentialTimeWeight_apply,
        fderiv_fderiv_exponentialTimeWeight_apply]
      simp only [mul_zero, zero_mul, add_zero,
        Matrix.smul_apply, smul_eq_mul, velocityHessian]

end

/-- At a point, exponential conjugation preserves a nonpositive scalar sign. -/
theorem exponentialConjugate_nonpos_iff rho tBase
    w (z : TimeVelocity d) :
    exponentialConjugate rho tBase w z ≤ 0 ↔ w z ≤ 0 := by
  rw [exponentialConjugate]
  constructor
  · intro h
    exact nonpos_of_mul_nonpos_right h (exponentialTimeWeight_pos rho tBase z)
  · intro hw
    exact mul_nonpos_of_nonneg_of_nonpos (exponentialTimeWeight_pos rho tBase z).le hw

end

end HypoellipticAleksandrov.Parabolic

/-!
# The local ABP bridge for the parabolic Harnack argument

This file proves the translated, radius-one-half ABP consequence used in
Krylov--Safonov Lemma 3.2.  It turns local classical data on the inner
cylinder into the globally regular data required by the unit ABP
estimate, removes the zeroth-order term by exponential conjugation, and then
uses the exact parabolic restricted-norm scaling formula.
-/

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped MatrixOrder Topology

section
variable {d : ℕ}

/-- The affine map from the unit cylinder to the local ABP cylinder centered
at `v0`. -/
def localABPAffine (v0 : PDE.Vec d) : TimeVelocity d → TimeVelocity d :=
  parabolicAffine (3 / 4) v0 (1 / 2)

/-- The open inner cylinder `(3/4, 1) × B_(1/2)(v0)`, presented as the affine
image of the reference parabolic interior. -/
def localABPInterior (v0 : PDE.Vec d) : Set (TimeVelocity d) :=
  localABPAffine v0 '' parabolicInterior 1 0

/-- The compact closure of the local inner ABP cylinder. -/
def localABPClosure (v0 : PDE.Vec d) : Set (TimeVelocity d) :=
  localABPAffine v0 '' closedParabolicCylinder 1 0

/-- The initial-plus-lateral, but not terminal, boundary of the local ABP
cylinder. -/
def localABPForwardBoundary (v0 : PDE.Vec d) : Set (TimeVelocity d) :=
  localABPAffine v0 '' forwardParabolicBoundary 1 0

section
variable (v0 : PDE.Vec d)

/-- The local ABP interior is contained in its compact closure. -/
theorem localABPInterior_subset_closure :
    localABPInterior v0 ⊆ localABPClosure v0 := Set.image_mono (parabolicInterior_subset_closedParabolicCylinder 1 0)

end

section
variable (v0 : PDE.Vec d)

/-- The local forward boundary is contained in the compact local ABP closure. -/
theorem localABPForwardBoundary_subset_closure :
    localABPForwardBoundary v0 ⊆ localABPClosure v0 := Set.image_mono (by
        intro z hz
        rcases mem_forwardParabolicBoundary_iff.mp hz with hinitial | hlateral
        · rcases z with ⟨t, v⟩
          rcases hinitial with ⟨ht, hv⟩
          change t = 0 at ht
          subst t
          simp_all
        · rcases z with ⟨t, v⟩
          rcases hlateral with ⟨ht0, ht1, hsphere⟩
          exact mem_closedParabolicCylinder_iff.mpr
            ⟨ht0, ht1, hsphere.le⟩)

/-- The terminal centre is in the local ABP closure. -/
theorem localABPTarget_mem_closure :
    (1, v0) ∈ localABPClosure v0 := by
  refine ⟨(1, 0), ?_, ?_⟩
  · exact mem_closedParabolicCylinder_iff.mpr ⟨by norm_num, by norm_num, by
      change _ ≤ 1 ^ 2
      simp⟩
  · simp only [localABPAffine, parabolicAffine]
    ext
    · norm_num [div_pow]
    simp

end

end

private theorem eventualEq_nhds_of_eventualEq_nhdsSet {α : Type*}
    {β} [TopologicalSpace α] {K} {f g : α → β} {x}
    (hx : x ∈ K) (hfg : f =ᶠ[𝓝ˢ K] g) : f =ᶠ[𝓝 x] g :=
  eventually_nhdsSet_iff_forall.mp hfg x hx

/-- Common proof of the local ABP consequences with ellipticity on the compact
cylinder actually used by the cutoff-and-pullback construction. -/
theorem exists_local_abp_inner_cylinder_of_lower_ellipticity_on_closure
    d (hd : 0 < d) lam (hlam : 0 < lam) :
    ∃ C, 0 < C ∧
      ∀ U B
        w F (v0 : PDE.Vec d) rho,
        IsOpen U →
        localABPClosure v0 ⊆ U →
        IsContinuousCoefficientOn B U →
        ContDiffOn ℝ 2 w U →
        ContinuousOn F U →
        HasLowerEllipticityOn lam B (localABPClosure v0) →
        IsNonnegativeOn F (localABPInterior v0) →
        (∀ z ∈ localABPInterior v0,
          parabolicOperator B w z + rho * w z ≤ F z) →
        (∀ z ∈ localABPForwardBoundary v0, w z ≤ 0) →
        w (1, v0) ≤
          C * (1 / 2) ^ (d / ((d : ℝ) + 1)) *
            Real.exp (-rho / 4) *
              parabolicLpNormOn d
                (fun z => Real.exp (rho * (z.1 - 3 / 4)) * F z)
                (localABPInterior v0) := by
  obtain ⟨C, hC, hABP⟩ :=
    parabolic_abp_unit_of_lower_ellipticity d hd lam hlam
  refine ⟨C, hC, ?_⟩
  intro U B w F v0 rho hU hKU hB hw hF hLow hFnonneg hineq hboundary
  let K := localABPClosure v0
  obtain ⟨b, hbSmooth, hbOne, hbSupport⟩ :=
    exists_smooth_cutoff_tsupport_subset ((isCompact_closedParabolicCylinder 1 0).image
        (contDiff_parabolicAffine (3 / 4) v0 (1 / 2)).continuous) hU hKU
  let ew := exponentialConjugate rho (3 / 4) w
  let H := fun z => exponentialTimeWeight rho (3 / 4) z * F z
  let g := fun z => b z * ew z
  let G := fun z => b z * H z
  let Bbar := cutoffExtendCoefficient b B lam
  have hH := (contDiff_exponentialTimeWeight rho (3 / 4)).continuous.continuousOn.mul hF
  have hEW :=
    (((contDiff_exponentialTimeWeight rho (3 / 4)).of_le (by norm_num)).contDiffOn).mul hw
  have hconj : IsParabolicSubsolutionOn B H ew (localABPInterior v0) := by
    intro z hz
    have hzK := localABPInterior_subset_closure v0 hz
    have hzU := hKU hzK
    rw [show parabolicOperator B (exponentialConjugate rho (3 / 4) w) z = exponentialTimeWeight rho (3 / 4) z * (parabolicOperator B w z + rho * w z) from by
        rw [parabolicOperator_apply, parabolicOperator_apply,
          timeDerivative_exponentialConjugate (hw.contDiffAt (hU.mem_nhds hzU)),
          velocityHessian_exponentialConjugate (hw.contDiffAt (hU.mem_nhds hzU)),
          HypoellipticAleksandrov.matrixContraction_smul_right]
        ring]
    exact mul_le_mul_of_nonneg_left (hineq z hz)
      (exponentialTimeWeight_pos rho (3 / 4) z).le
  have hg := by
    exact contDiff_cutoff_mul_of_tsupport_subset hU
      (hbSmooth.of_le (WithTop.coe_le_coe.mpr le_top)) hbSupport hEW
  have hG := by
    exact continuous_cutoff_mul_of_tsupport_subset hU
      (hbSmooth.of_le (WithTop.coe_le_coe.mpr le_top)) hbSupport hH
  have hBbar : IsContinuousCoefficient Bbar := by
    exact continuous_coefficientAt_cutoffExtendCoefficient hU
      (hbSmooth.of_le (WithTop.coe_le_coe.mpr le_top)) hbSupport hB
  have hgEq : g =ᶠ[𝓝ˢ K] ew := cutoff_mul_eventuallyEq hbOne
  have hGEq : G =ᶠ[𝓝ˢ K] H := cutoff_mul_eventuallyEq hbOne
  have hBbarEq : coefficientAt Bbar =ᶠ[𝓝ˢ K] coefficientAt B := coefficientAt_cutoffExtendCoefficient_eventuallyEq hbOne
  have hlocalSub : IsParabolicSubsolutionOn Bbar G g (localABPInterior v0) := by
    intro x hx
    have hxK := localABPInterior_subset_closure v0 hx
    have hgx := eventualEq_nhds_of_eventualEq_nhdsSet hxK hgEq
    have hGx := eventualEq_nhds_of_eventualEq_nhdsSet hxK hGEq
    have hBx := eventualEq_nhds_of_eventualEq_nhdsSet hxK hBbarEq
    have hoperator : parabolicOperator Bbar g x = parabolicOperator B ew x := by
      unfold parabolicOperator
      rw [timeDerivative_congr_of_eventuallyEq hgx, hBx.self_of_nhds,
        velocityHessian_congr_of_eventuallyEq hgx]
    calc
      parabolicOperator Bbar g x = parabolicOperator B ew x := hoperator
      _ ≤ H x := hconj x hx
      _ = G x := (hGx.self_of_nhds).symm
  let a := localABPAffine v0
  let Bhat := pullbackCoefficient Bbar (3 / 4) v0 (1 / 2)
  let uhat := pullbackScalar g (3 / 4) v0 (1 / 2)
  let fhat := fun z => (1 / 2 : ℝ) ^ 2 * G (a z)
  have ha : a = parabolicAffine (3 / 4) v0 (1 / 2) := rfl
  have haCont := (contDiff_parabolicAffine (3 / 4) v0 (1 / 2)).continuous
  have hBhat := hBbar.comp haCont
  have huhat := hg.comp (contDiff_parabolicAffine (3 / 4) v0 (1 / 2))
  have hfhat : Continuous fhat := continuous_const.mul (hG.comp haCont)
  have hLowHat : ∀ z ∈ closedParabolicCylinder 1 0,
      lam • (1 : PDE.Mat d) ≤ coefficientAt Bhat z := by
    intro z hz
    have hzK : a z ∈ K := ⟨z, hz, rfl⟩
    have hBz := eventualEq_nhds_of_eventualEq_nhdsSet hzK hBbarEq
    change _ ≤ coefficientAt Bbar (a z)
    rw [hBz.self_of_nhds]
    exact hLow (a z) hzK
  have hsubHat : IsParabolicSubsolutionOn Bhat fhat uhat
      (parabolicInterior 1 0) := by
    intro z hz
    have hza : a z ∈ localABPInterior v0 := ⟨z, hz, rfl⟩
    rw [show parabolicOperator Bhat uhat z =
        (1 / 2 : ℝ) ^ 2 * parabolicOperator Bbar g (a z) by
      exact parabolicOperator_pullbackScalar hg.contDiffAt]
    exact mul_le_mul_of_nonneg_left (hlocalSub (a z) hza) (sq_nonneg (1 / 2))
  have hboundaryHat : ∀ z ∈ forwardParabolicBoundary 1 0,
      uhat z ≤ 0 := by
    intro z hz
    have hza : a z ∈ localABPForwardBoundary v0 := ⟨z, hz, rfl⟩
    have hzaK := localABPForwardBoundary_subset_closure v0 hza
    have hgz := eventualEq_nhds_of_eventualEq_nhdsSet hzaK hgEq
    have hew := by
      exact (exponentialConjugate_nonpos_iff rho (3 / 4) w (a z)).mpr
        (hboundary (a z) hza)
    change g (a z) ≤ 0
    rw [hgz.self_of_nhds]
    exact hew
  have hABPPoint := hABP (by norm_num) (by norm_num)
    0 Bhat fhat uhat hBhat hfhat huhat hLowHat hsubHat hboundaryHat
      (1, 0) (mem_closedParabolicCylinder_iff.mpr ⟨by norm_num, by norm_num, by
          change _ ≤ 1 ^ 2
          simp⟩)
  have hnormMax :
      parabolicLpNormOn d (fun z => max (fhat z) 0)
          (parabolicInterior 1 0) =
        parabolicLpNormOn d (fun z => (1 / 2 : ℝ) ^ 2 * H (a z))
          (parabolicInterior 1 0) := by
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem (measurableSet_parabolicInterior 1 0)]
      with z hz
    have hza : a z ∈ localABPInterior v0 := ⟨z, hz, rfl⟩
    dsimp [fhat]
    rw [(eventualEq_nhds_of_eventualEq_nhdsSet (localABPInterior_subset_closure v0 hza) hGEq).self_of_nhds, max_eq_left]
    refine mul_nonneg (sq_nonneg (1 / 2)) ?_
    exact mul_nonneg (exponentialTimeWeight_pos rho (3 / 4) (a z)).le
      (hFnonneg (a z) hza)
  have hnorm := parabolicLpNormOn_pullback (3 / 4) v0
    (by norm_num : 0 < (1 / 2 : ℝ)) H (parabolicInterior 1 0)
  have hnorm' :
      parabolicLpNormOn d (fun z => (1 / 2 : ℝ) ^ 2 * H (a z))
          (parabolicInterior 1 0) =
        (1 / 2 : ℝ) ^ (d / ((d : ℝ) + 1)) *
          parabolicLpNormOn d H (localABPInterior v0) := by
    simpa [a, H, localABPAffine, localABPInterior] using hnorm
  have htargetK := localABPTarget_mem_closure v0
  have htargetg := eventualEq_nhds_of_eventualEq_nhdsSet htargetK hgEq
  have htargetWeight : exponentialTimeWeight rho (3 / 4) (1, v0) =
      Real.exp (rho / 4) := by
    rw [exponentialTimeWeight_apply]
    congr 1
    ring
  have hweighted :
      exponentialTimeWeight rho (3 / 4) (1, v0) * w (1, v0) ≤
        C * (1 / 2 : ℝ) ^ (d / ((d : ℝ) + 1)) *
          parabolicLpNormOn d H (localABPInterior v0) := by
    have huTarget : uhat (1, 0) = g (1, v0) := by
      exact congrArg g (by
        simp only [localABPAffine, parabolicAffine]
        ext
        · norm_num [div_pow]
        simp)
    rw [huTarget, htargetg.self_of_nhds] at hABPPoint
    change exponentialTimeWeight rho (3 / 4) (1, v0) * w (1, v0) ≤ _
      at hABPPoint
    rw [hnormMax, hnorm'] at hABPPoint
    simpa only [mul_assoc] using hABPPoint
  have hcancel : Real.exp (-rho / 4) * Real.exp (rho / 4) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  calc
    w (1, v0) = Real.exp (-rho / 4) *
        (exponentialTimeWeight rho (3 / 4) (1, v0) * w (1, v0)) := by
      rw [htargetWeight, ← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-rho / 4) *
        (C * (1 / 2 : ℝ) ^ (d / ((d : ℝ) + 1)) *
          parabolicLpNormOn d H (localABPInterior v0)) :=
      mul_le_mul_of_nonneg_left hweighted (Real.exp_pos _).le
    _ = C * (1 / 2 : ℝ) ^ (d / ((d : ℝ) + 1)) *
          Real.exp (-rho / 4) *
            parabolicLpNormOn d
              (fun z => Real.exp (rho * (z.1 - 3 / 4)) * F z)
              (localABPInterior v0) := by
      dsimp [H, exponentialTimeWeight]
      ring

end HypoellipticAleksandrov.Parabolic

/-!
# Closure of local lower ellipticity

This module records that lower Loewner ellipticity is closed under limits of
continuous coefficient fields.  It is deliberately pointwise: no openness,
compactness, or positive ellipticity constant is needed for this extension.
-/

namespace HypoellipticAleksandrov.Parabolic

open Matrix Set
open scoped MatrixOrder

namespace HasLowerEllipticityOn

/-- A continuous lower ellipticity bound extends to the closure whenever the
closure stays within the coefficient's continuity set. -/
theorem closure
    {d} {lam} {A : CoefficientField d}
    {S U}
    (h : HasLowerEllipticityOn lam A S)
    (hcont : IsContinuousCoefficientOn A U)
    (hclosureU : _root_.closure S ⊆ U) :
    HasLowerEllipticityOn lam A (_root_.closure S) := by
  have hmaps : MapsTo (coefficientAt A) S
      {M : PDE.Mat d | lam • (1 : PDE.Mat d) ≤ M} := h
  intro z hz
  have hzLower := (hmaps.closure_of_continuousOn (ContinuousOn.mono hcont hclosureU)) hz
  have isClosed_setOf_lowerEllipticity : IsClosed {M : PDE.Mat d | lam • 1 ≤ M} :=
    (isClosed_posSemidef d).preimage (continuous_id.sub continuous_const)
  rwa [(isClosed_setOf_lowerEllipticity).closure_eq] at hzLower

end HasLowerEllipticityOn

end HypoellipticAleksandrov.Parabolic

namespace HypoellipticAleksandrov.Parabolic

open Filter Set
open scoped Topology

/-!
# Local geometry for the near-one density argument

This file records the coordinate containments and boundary-closure facts for
the fixed local ABP cylinder used in the near-one density-to-point argument.
It contains no PDE estimate or barrier operator calculation.
-/

section
variable {d : ℕ}

/-- A closed round Euclidean ball is contained in the coordinate closed cube
of the same nonnegative radius. -/
theorem euclideanClosedBall_subset_velocityClosedCube
    {v₀ : PDE.Vec d} {r} (hr : 0 ≤ r) :
    PDE.euclideanClosedBall v₀ r ⊆ velocityClosedCube v₀ r := fun v hv i => abs_le_of_sq_le_sq ((PDE.sq_apply_le_vecNormSq (v - v₀) i).trans hv) hr

private theorem euclideanClosedBall_subset_closure_euclideanBall
    (v₀ : PDE.Vec d) :
    PDE.euclideanClosedBall v₀ 1 ⊆ closure (PDE.euclideanBall v₀ 1) := by
  intro v hv
  let c : ℕ → ℝ := fun n => 1 - 1 / (n + 1 : ℝ)
  have hc : Tendsto c atTop (𝓝 1) := by
    dsimp [c]
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0))
  apply mem_closure_of_tendsto (by
    simpa using (hc.smul_const (v - v₀)).add
      (tendsto_const_nhds : Tendsto (fun _ => v₀) atTop (𝓝 v₀)))
  filter_upwards [] with n
  have hdenom : 0 < (n : ℝ) + 1 := by positivity
  have hc_nonneg : 0 ≤ c n := by
    bound
  have hdist : PDE.euclideanSqDist (v - v₀) 0 = PDE.euclideanSqDist v v₀ := by
    calc
      PDE.euclideanSqDist (v - v₀) 0 =
          PDE.euclideanSqDist (v - v₀ + v₀) (0 + v₀) := by
        rw [PDE.euclideanSqDist_add_right]
      _ = PDE.euclideanSqDist v v₀ := by simp
  change _ < 1 ^ 2
  rw [PDE.euclideanSqDist_affine_center, hdist]
  calc
    c n ^ 2 * PDE.euclideanSqDist v v₀ ≤ c n ^ 2 * 1 ^ 2 :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ < 1 ^ 2 := by
      have hsq := (sq_lt_sq₀ hc_nonneg zero_le_one).mpr (by
        rw [sub_lt_iff_lt_add]
        exact lt_add_of_pos_right _ (one_div_pos.mpr hdenom))
      norm_num at hsq ⊢
      exact hsq

private theorem closedParabolicCylinder_one_subset_closure_parabolicInterior :
    closedParabolicCylinder 1 0 ⊆
      closure (parabolicInterior 1 (0 : PDE.Vec d)) := by
  intro z hz
  rw [parabolicInterior, closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  exact ⟨⟨(mem_closedParabolicCylinder_iff.mp hz).1,
      (mem_closedParabolicCylinder_iff.mp hz).2.1⟩,
    euclideanClosedBall_subset_closure_euclideanBall 0
      (mem_closedParabolicCylinder_iff.mp hz).2.2⟩

section
variable {v₀ : PDE.Vec d} (hv₀ : v₀ ∈ velocityClosedCube 0 (1 / 2 : ℝ))
include hv₀

/-- The compact local ABP cylinder lies in the supplied unit closed
coordinate box whenever its centre lies in the half cube. -/
theorem localABPClosure_subset_parabolicClosedBox_one :
    localABPClosure v₀ ⊆ parabolicClosedBox 1 1 0 0 := by
  rintro z ⟨w, hw, rfl⟩
  rcases mem_closedParabolicCylinder_iff.mp hw with ⟨hw0, hw1, hwv⟩
  apply mem_parabolicClosedBox_iff.mpr
  constructor
  · nlinarith
  constructor
  · nlinarith
  · intro i
    have hwcoord :=
      euclideanClosedBall_subset_velocityClosedCube (by norm_num) hwv i
    have hvcoord := hv₀ i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hwcoord hvcoord ⊢
    grind

/-- The open local ABP cylinder lies in the unit open coordinate box whenever
its centre lies in the half closed cube. -/
theorem localABPInterior_subset_parabolicBox_one :
    localABPInterior v₀ ⊆ parabolicBox 1 1 0 0 := by
  rintro z ⟨w, hw, rfl⟩
  rcases mem_parabolicInterior_iff.mp hw with ⟨hw0, hw1, hwv⟩
  apply mem_parabolicBox_iff.mpr
  constructor
  · nlinarith
  constructor
  · nlinarith
  · intro i
    have hwcoord :=
      euclideanBall_subset_velocityCube (by norm_num) hwv i
    have hvcoord := hv₀ i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hwcoord hvcoord ⊢
    have hvabs : |v₀ i| ≤ 1 / 2 := by
      simpa only [Pi.zero_apply, sub_zero] using hvcoord
    rw [sub_zero] at hwcoord
    calc
      |v₀ i + (1 / 2) * w.2 i - (0 : PDE.Vec d) i| =
          |v₀ i + (1 / 2) * w.2 i| := by simp
      _ ≤ |v₀ i| + |(1 / 2) * w.2 i| := abs_add_le _ _
      _ = |v₀ i| + (1 / 2) * |w.2 i| := by simp
      _ < 1 / 2 + (1 / 2 : ℝ) * 1 := by linarith
      _ = 1 := by norm_num

end

/-- Every initial or lateral local ABP boundary point is a limit of points of
the open local ABP cylinder. -/
theorem localABPForwardBoundary_subset_closure_interior
    (v₀ : PDE.Vec d) :
    localABPForwardBoundary v₀ ⊆ closure (localABPInterior v₀) := by
  calc
    localABPAffine v₀ '' forwardParabolicBoundary 1 0 ⊆
        localABPAffine v₀ '' closure (parabolicInterior 1 0) :=
      Set.image_mono (by
          intro z hz
          apply closedParabolicCylinder_one_subset_closure_parabolicInterior
          rcases mem_forwardParabolicBoundary_iff.mp hz with hinitial | hlateral
          · aesop
          · rcases hlateral with ⟨ht0, ht1, hsphere⟩
            apply mem_closedParabolicCylinder_iff.mpr
            refine ⟨ht0, ht1, ?_⟩
            change PDE.euclideanSqDist z.2 0 ≤ 1 ^ 2
            exact hsphere.le)
    _ ⊆ closure (localABPAffine v₀ '' parabolicInterior 1 0) :=
      image_closure_subset_closure_image
        (contDiff_parabolicAffine (3 / 4) v₀ (1 / 2)).continuous

private theorem closure_velocityCube_zero_one :
    closure (velocityCube 0 1) =
      velocityClosedCube (0 : PDE.Vec d) 1 := by
  rw [velocityCube_eq_pi, closure_pi_set, velocityClosedCube_eq_pi]
  simp [Pi.zero_apply, zero_sub, zero_add, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- The normalized closed coordinate box is exactly the closure of its open
counterpart. -/
theorem closure_parabolicBox_one :
    closure (parabolicBox 1 1 0 (0 : PDE.Vec d)) =
      parabolicClosedBox 1 1 0 0 := by
  simp [parabolicBox, parabolicClosedBox]
  rw [closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1),
    closure_velocityCube_zero_one]

end

end HypoellipticAleksandrov.Parabolic
