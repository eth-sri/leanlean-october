module

public import HypoellipticAleksandrov.Ambient.MatrixContraction
public import HypoellipticAleksandrov.Coefficients.Ellipticity
public import HypoellipticAleksandrov.Parabolic.Derivatives
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import PDEFoundation.Sobolev.WeakDerivative

/-!
# Scalar classical parabolic carrier

This module records the exact anisotropic `C^{1,2}` carrier and plus-sign
scalar parabolic operator used by the backward maximum principle.  It supplies only
the definitions and elementary accessors needed to state that principle; no
maximum theorem is proved here.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

section
variable {n : ℕ}

/-- The open scalar parabolic cylinder `(r₀, r₁) × Ω`. -/
def scalarParabolicOpenCylinder (r₀ r₁ : ℝ) (Ω : Set (PDE.Vec n)) :
    Set (TimeVelocity n) :=
  Set.Ioo r₀ r₁ ×ˢ Ω

/-- The closed scalar parabolic cylinder `[r₀, r₁] × closure Ω`. -/
def scalarParabolicClosedCylinder (r₀ r₁ : ℝ) (Ω : Set (PDE.Vec n)) :
    Set (TimeVelocity n) :=
  Set.Icc r₀ r₁ ×ˢ closure Ω

/-- The terminal face `{r₁} × closure Ω` of a scalar parabolic cylinder. -/
def scalarParabolicTerminalFace (r₁ : ℝ) (Ω : Set (PDE.Vec n)) :
    Set (TimeVelocity n) :=
  ({r₁} : Set ℝ) ×ˢ closure Ω

/-- The lateral face `[r₀, r₁] × frontier Ω` of a scalar parabolic cylinder. -/
def scalarParabolicLateralFace (r₀ r₁ : ℝ) (Ω : Set (PDE.Vec n)) :
    Set (TimeVelocity n) :=
  Set.Icc r₀ r₁ ×ˢ frontier Ω

section
variable {r₀ r₁ r : ℝ} {Ω : Set (PDE.Vec n)} {y : PDE.Vec n}

/-- Membership in an open scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicOpenCylinder_iff :
    (r, y) ∈ scalarParabolicOpenCylinder r₀ r₁ Ω ↔
      r₀ < r ∧ r < r₁ ∧ y ∈ Ω := by
  constructor
  · rintro ⟨⟨hr₀, hr₁⟩, hy⟩
    exact ⟨hr₀, hr₁, hy⟩
  · rintro ⟨hr₀, hr₁, hy⟩
    exact ⟨⟨hr₀, hr₁⟩, hy⟩

/-- Membership in a closed scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicClosedCylinder_iff :
    (r, y) ∈ scalarParabolicClosedCylinder r₀ r₁ Ω ↔
      r₀ ≤ r ∧ r ≤ r₁ ∧ y ∈ closure Ω := by
  constructor
  · rintro ⟨⟨hr₀, hr₁⟩, hy⟩
    exact ⟨hr₀, hr₁, hy⟩
  · rintro ⟨hr₀, hr₁, hy⟩
    exact ⟨⟨hr₀, hr₁⟩, hy⟩

end

/-- Membership in the terminal face of a scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicTerminalFace_iff {r₁ r}
    {Ω} {y : PDE.Vec n} :
    (r, y) ∈ scalarParabolicTerminalFace r₁ Ω ↔ r = r₁ ∧ y ∈ closure Ω := by
  simp [scalarParabolicTerminalFace]

/-- Membership in the lateral face of a scalar parabolic cylinder. -/
@[simp] theorem mem_scalarParabolicLateralFace_iff {r₀ r₁ r}
    {Ω} {y : PDE.Vec n} :
    (r, y) ∈ scalarParabolicLateralFace r₀ r₁ Ω ↔
      r₀ ≤ r ∧ r ≤ r₁ ∧ y ∈ frontier Ω := by
  constructor
  · rintro ⟨⟨hr₀, hr₁⟩, hy⟩
    exact ⟨hr₀, hr₁, hy⟩
  · rintro ⟨hr₀, hr₁, hy⟩
    exact ⟨⟨hr₀, hr₁⟩, hy⟩

/-- The time derivative of `u`, with the velocity coordinate fixed. -/
def scalarTimeDerivative (u : TimeVelocity n → ℝ) (z : TimeVelocity n) : ℝ :=
  deriv (fun r : ℝ => u (r, z.2)) z.1

/-- The spatial coordinate gradient of `u` at a fixed time. -/
def scalarSpatialGradient (u : TimeVelocity n → ℝ) (z : TimeVelocity n) :
    PDE.Vec n :=
  PDE.classicalGradient (fun y : PDE.Vec n => u (z.1, y)) z.2

/-- The spatial Hessian of `u`, indexed as `D_i(D_j u)`. -/
def scalarSpatialHessian (u : TimeVelocity n → ℝ) (z : TimeVelocity n) :
    PDE.Mat n :=
  fun i j =>
    (fderiv ℝ (fun y : PDE.Vec n =>
      PDE.classicalGradient (fun w : PDE.Vec n => u (z.1, w)) y) z.2
      (PDE.basisVec i)) j

/--
The anisotropic scalar `C^{1,2}` regularity required by the classical
parabolic maximum principle.  It demands no mixed or second time derivatives.
-/
def IsScalarC12On (u : TimeVelocity n → ℝ) (D : Set (TimeVelocity n)) : Prop :=
  ContinuousOn u D ∧
    (∀ z ∈ D, DifferentiableAt ℝ (fun r : ℝ => u (r, z.2)) z.1) ∧
    (∀ z ∈ D, ContDiffAt ℝ 2 (fun y : PDE.Vec n => u (z.1, y)) z.2) ∧
    ContinuousOn (scalarTimeDerivative u) D ∧
    ContinuousOn (scalarSpatialGradient u) D ∧
    ContinuousOn (scalarSpatialHessian u) D

end

namespace IsScalarC12On

section
variable {n : ℕ} {u : TimeVelocity n → ℝ} {D : Set (TimeVelocity n)} (h : IsScalarC12On u D)
include h

/-- The function itself is continuous on the specified set. -/
theorem continuousOn :
    ContinuousOn u D :=
  h.1

section
variable {z : TimeVelocity n} (hz : z ∈ D)
include hz

/-- Each fixed-velocity time slice is differentiable at points of the set. -/
theorem timeSlice_differentiableAt :
    DifferentiableAt ℝ (fun r => u (r, z.2)) z.1 :=
  h.2.1 z hz

/-- Each fixed-time spatial slice is `C²` at points of the set. -/
theorem spatialSlice_contDiffAt :
    ContDiffAt ℝ 2 (fun y : PDE.Vec n => u (z.1, y)) z.2 :=
  h.2.2.1 z hz

end

/-- The scalar time derivative is continuous on the specified set. -/
theorem continuousOn_scalarTimeDerivative :
    ContinuousOn (scalarTimeDerivative u) D :=
  h.2.2.2.1

/-- The scalar spatial gradient is continuous on the specified set. -/
theorem continuousOn_scalarSpatialGradient :
    ContinuousOn (scalarSpatialGradient u) D :=
  h.2.2.2.2.1

/-- The scalar spatial Hessian is continuous on the specified set. -/
theorem continuousOn_scalarSpatialHessian :
    ContinuousOn (scalarSpatialHessian u) D :=
  h.2.2.2.2.2

/-- The fixed-velocity time slice has derivative `scalarTimeDerivative`. -/
theorem timeSlice_hasDerivAt {z : TimeVelocity n}
    (hz : z ∈ D) :
    HasDerivAt (fun r => u (r, z.2)) (scalarTimeDerivative u z) z.1 := (h.timeSlice_differentiableAt hz).hasDerivAt

end

end IsScalarC12On

/-- The scalar parabolic operator `∂_r + a : D²_y + b · D_y`. -/
def scalarParabolicOperator {n : ℕ} (a : CoefficientField n)
    (b : ℝ → PDE.Vec n → PDE.Vec n) (u : TimeVelocity n → ℝ)
    (z : TimeVelocity n) : ℝ :=
  scalarTimeDerivative u z +
    matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) +
    PDE.vecDot (b z.1 z.2) (scalarSpatialGradient u z)

/-- Evaluation of the scalar parabolic operator. -/
@[simp] theorem scalarParabolicOperator_apply {n} a
    b u
    (z : TimeVelocity n) :
    scalarParabolicOperator a b u z =
      scalarTimeDerivative u z +
        matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) +
        PDE.vecDot (b z.1 z.2) (scalarSpatialGradient u z) :=
  rfl

open Filter Set Matrix
open scoped MatrixOrder Topology

/-!
# Scalar backward parabolic maximum principle

This file proves the scalar, plus-sign maximum principle on an arbitrary open
bounded velocity domain.  The initial face is handled by compact cylinders
whose lower time is strictly later than the original initial time, followed by
closed-cylinder continuity.  In particular, neither the PDE nor `C^{1,2}`
regularity is queried at the initial face.
-/

section
variable {n : ℕ}

private def insetCylinder (α r₁ : ℝ) (Ω : Set (PDE.Vec n)) :
    Set (TimeVelocity n) :=
  Set.Icc α r₁ ×ˢ closure Ω

private def insetActive (α r₁ : ℝ) (Ω : Set (PDE.Vec n)) :
    Set (TimeVelocity n) :=
  Set.Ico α r₁ ×ˢ Ω

private def terminalTilt (u : TimeVelocity n → ℝ) (ε r₁ : ℝ) :
    TimeVelocity n → ℝ :=
  fun z => u z - ε * (r₁ - z.1)

private theorem insetActive_subset_original_open {r₀ α r₁}
    {Ω : Set (PDE.Vec n)} (hr₀α : r₀ < α) :
    insetActive α r₁ Ω ⊆ scalarParabolicOpenCylinder r₀ r₁ Ω := by
  rintro z ⟨⟨hzα, hzr₁⟩, hzΩ⟩
  exact ⟨⟨lt_of_lt_of_le hr₀α hzα, hzr₁⟩, hzΩ⟩

end

theorem fderiv_fderiv_apply_nonpos_of_isLocalMax_affineLine_of_continuous
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x q}
    (hg : ContDiffAt ℝ 2 g x)
    (hmax : IsLocalMax (fun r : ℝ => g (x + r • q)) 0) :
    fderiv ℝ (fderiv ℝ g) x q q ≤ 0 := by
  have hgAtLineZero : ContinuousAt g (x + (0 : ℝ) • q) := by
    simpa using hg.continuousAt
  exact deriv_deriv_nonpos_of_isLocalMax_local hmax
    (hasDerivAt_deriv_restrict_affine_line_local hg)
      (hgAtLineZero.comp' (f := fun r => x + r • q) (hasDerivAt_affine_line_of_continuous x q 0).continuousAt)

section
variable {n : ℕ}

section
variable {u : TimeVelocity n → ℝ} {z : TimeVelocity n}
  (hu : ContDiffAt ℝ 2 (fun y : PDE.Vec n => u (z.1, y)) z.2)
include hu

theorem scalarSpatialHessian_eq_secondFDeriv
    i j :
    scalarSpatialHessian u z i j =
      fderiv ℝ (fderiv ℝ (fun y : PDE.Vec n => u (z.1, y))) z.2
        (PDE.basisVec i) (PDE.basisVec j) := by
  let g := fun y => u (z.1, y)
  have hsecond :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : ∀ j,
      DifferentiableAt ℝ (fderiv ℝ g · (PDE.basisVec j)) z.2 := by
    intro j
    exact (hsecond.clm_apply (hasFDerivAt_const (PDE.basisVec j) z.2)).differentiableAt
  change (fderiv ℝ (fun y => fun j =>
      fderiv ℝ g y (PDE.basisVec j)) z.2 (PDE.basisVec i)) j = _
  rw [fderiv_pi hdiff]
  simpa using congrArg (· (PDE.basisVec i))
    (hsecond.clm_apply (hasFDerivAt_const (PDE.basisVec j) z.2)).fderiv

private theorem scalarSpatialHessian_quadratic_eq
    (q : PDE.Vec n) :
    dotProduct q ((scalarSpatialHessian u z).mulVec q) =
      fderiv ℝ (fderiv ℝ (fun y => u (z.1, y))) z.2 q q := by
  let H := fderiv ℝ (fderiv ℝ (fun y => u (z.1, y))) z.2
  change (∑ i : Fin n, q i * ∑ j : Fin n,
      scalarSpatialHessian u z i j * q j) = _
  simp_rw [scalarSpatialHessian_eq_secondFDeriv hu]
  calc
    (∑ i : Fin n, q i * ∑ j : Fin n,
        H (PDE.basisVec i) (PDE.basisVec j) * q j) =
        ∑ i : Fin n, q i * H (PDE.basisVec i)
          (∑ j : Fin n, q j • PDE.basisVec j) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [map_sum]
      simp
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin n, q i * H (PDE.basisVec i) q := by
      rw [PDE.sum_smul_basisVec]
    _ = H (∑ i : Fin n, q i • PDE.basisVec i) q := by simp
    _ = H q q := by rw [PDE.sum_smul_basisVec]

theorem scalarSpatialHessian_isSymm_of_contDiffAt :
    (scalarSpatialHessian u z).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  rw [scalarSpatialHessian_eq_secondFDeriv hu,
    scalarSpatialHessian_eq_secondFDeriv hu]
  exact
    (hu.isSymmSndFDerivAt (by norm_num)).eq (PDE.basisVec j) (PDE.basisVec i)

section
variable (hmax : IsLocalMax (fun y : PDE.Vec n => u (z.1, y)) z.2)
include hmax

theorem neg_scalarSpatialHessian_posSemidef_of_spatial_localMax :
    (-scalarSpatialHessian u z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    exact congrArg Neg.neg ((scalarSpatialHessian_isSymm_of_contDiffAt hu).apply i j)
  · intro q
    rw [neg_mulVec, dotProduct_neg]
    change -dotProduct q
      ((scalarSpatialHessian u z).mulVec q) ≥ 0
    rw [scalarSpatialHessian_quadratic_eq hu q]
    refine neg_nonneg.mpr
      (fderiv_fderiv_apply_nonpos_of_isLocalMax_affineLine_of_continuous hu ?_)
    have hmaxAtLineZero : IsLocalMax (fun y => u (z.1, y))
        (z.2 + (0 : ℝ) • q) := by
      simpa using hmax
    exact hmaxAtLineZero.comp_continuous
      (g := fun r => z.2 + r • q)
      (hasDerivAt_affine_line_of_continuous z.2 q 0).continuousAt

theorem scalarSpatialGradient_eq_zero_of_spatial_localMax :
    scalarSpatialGradient u z = 0 := by
  ext i
  exact congrArg (· (PDE.basisVec i)) (hmax.hasFDerivAt_eq_zero
    (hu.differentiableAt (by norm_num)).hasFDerivAt)

end

end

section
variable {A H : PDE.Mat n} (hA : A.PosSemidef)
include hA

theorem trace_mul_nonneg_of_posSemidef (hH : H.PosSemidef) :
    0 ≤ (A * H).trace := by
  classical
  let S := CFC.sqrt H
  have hconj := hA.mul_mul_conjTranspose_same S
  calc
    0 ≤ (S * A * Sᴴ).trace := hconj.trace_nonneg
    _ = (S * A * S).trace := by rw [(CFC.sqrt_nonneg H |>.posSemidef).isHermitian.eq]
    _ = (A * S * S).trace := (Matrix.trace_mul_cycle A S S).symm
    _ = (A * (S * S)).trace := by rw [Matrix.mul_assoc]
    _ = (A * H).trace := by rw [show S * S = H by
      exact CFC.sqrt_mul_sqrt_self H hH.nonneg]

theorem matrixContraction_nonpos_of_psd_neg (hH : (-H).PosSemidef) (hHsymm : H.IsSymm) :
    matrixContraction A H ≤ 0 := by
  have htrace := trace_mul_nonneg_of_posSemidef hA hH
  rw [matrixContraction_eq_trace_mul_of_isSymm A H hHsymm]
  calc
    (A * H).trace = -(A * (-H)).trace := by simp
    _ ≤ 0 := neg_nonpos.mpr htrace

end

private theorem terminalTilt_spatialHessian_eq u
    ε r₁ (z : TimeVelocity n) :
    scalarSpatialHessian (terminalTilt u ε r₁) z = scalarSpatialHessian u z := by
  have hgradient :
      (PDE.classicalGradient (fun w => u (z.1, w) - ε * (r₁ - z.1))) =
        (PDE.classicalGradient (fun w => u (z.1, w))) := by
    funext y
    ext i
    exact congrArg (fun L : PDE.Vec n →L[ℝ] ℝ => L (PDE.basisVec i))
      (fderiv_sub_const (ε * (r₁ - z.1)))
  change (fun i j => fderiv ℝ
      (PDE.classicalGradient
        (fun w => u (z.1, w) - ε * (r₁ - z.1)))
      z.2 (PDE.basisVec i) j) = _
  simp [hgradient]
  rfl

private theorem terminalTilt_timeDerivative_eq {u}
    {D} {z : TimeVelocity n} (hu : IsScalarC12On u D)
    (hz : z ∈ D) ε r₁ :
    scalarTimeDerivative (terminalTilt u ε r₁) z = scalarTimeDerivative u z + ε := by
  have hderiv : HasDerivAt (fun r => terminalTilt u ε r₁ (r, z.2))
      (scalarTimeDerivative u z + ε) z.1 := by
    convert (hu.timeSlice_hasDerivAt hz).sub
      ((hasDerivAt_const (x := z.1) (c := ε)).mul
        ((hasDerivAt_const (x := z.1) (c := r₁)).sub (hasDerivAt_id z.1))) using 1
    all_goals simp only [Pi.sub_def, Pi.mul_def, Pi.add_def, id_eq,
      terminalTilt] <;> ring
  exact hderiv.deriv

private theorem timeDerivative_terminalTilt_nonpos_of_inset_localMax {α r₁} {Ω} {w}
    {z : TimeVelocity n} (hz : z ∈ insetActive α r₁ Ω)
    (hmax : IsLocalMaxOn w (insetCylinder α r₁ Ω) z)
    (hderiv : HasDerivAt (fun r => w (r, z.2)) (scalarTimeDerivative w z) z.1) :
    scalarTimeDerivative w z ≤ 0 := by
  have htime := by
    simpa [Function.comp_def, id_eq] using hmax.comp_continuousOn
      (s := Set.Icc α r₁)
      (by intro r hr; exact ⟨hr, subset_closure hz.2⟩)
      (continuous_id.prodMk continuous_const).continuousOn ⟨hz.1.1, le_of_lt hz.1.2⟩
  exact nonpos_of_mul_nonpos_right (htime.hasFDerivWithinAt_nonpos hderiv.hasFDerivAt.hasFDerivWithinAt
    (by
      apply sub_mem_posTangentConeAt_of_segment_subset
      intro s hs
      exact ⟨le_trans hz.1.1 (segment_subset_Icc (le_of_lt hz.1.2) hs).1,
        (segment_subset_Icc (le_of_lt hz.1.2) hs).2⟩)) (sub_pos.mpr hz.1.2)

private theorem le_on_insetCylinder_of_terminal_lateral_le {Ω} {r₀ α r₁}
    (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hr₀α : r₀ < α) (hαr₁ : α < r₁) (a : CoefficientField n)
    b
    (haPsd : ∀ r y, (a r y).PosSemidef) u
    (hu : ContinuousOn u (scalarParabolicClosedCylinder r₀ r₁ Ω))
    (huC12 : IsScalarC12On u (scalarParabolicOpenCylinder r₀ r₁ Ω))
    (hsub : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      0 ≤ scalarParabolicOperator a b u z)
    {M ε} (hε : 0 < ε)
    (hterminal : ∀ z ∈ scalarParabolicTerminalFace r₁ Ω, u z ≤ M)
    (hlateral : ∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, u z ≤ M) :
    ∀ z ∈ insetCylinder α r₁ Ω, terminalTilt u ε r₁ z ≤ M := by
  intro z hz
  by_cases hKempty : (insetCylinder α r₁ Ω).Nonempty
  · obtain ⟨zmax, hzmax, hmax⟩ :=
      (isCompact_Icc.prod hΩbounded.isCompact_closure).exists_isMaxOn hKempty
        (show ContinuousOn (terminalTilt u ε r₁) (insetCylinder α r₁ Ω) from by
            apply (hu.mono (by
              rintro q ⟨⟨hqα, hqr₁⟩, hqΩ⟩
              exact ⟨⟨le_trans (le_of_lt hr₀α) hqα, hqr₁⟩, hqΩ⟩)).sub
            fun_prop)
    have hmaxle := hmax hz
    by_cases hzactive : zmax ∈ insetActive α r₁ Ω
    · have hsubmax := hsub zmax
        (insetActive_subset_original_open hr₀α hzactive)
      have scalarOperator_nonpos_at_inset_tilt_max : scalarParabolicOperator a b u zmax + ε ≤ 0 := by
        have hzopen :=
          insetActive_subset_original_open hr₀α hzactive
        have hspatialMax := by
          have hslice := by
            simpa [Function.comp_def, id_eq] using hmax.localize.comp_continuousOn
              (by intro y hy; exact ⟨⟨hzactive.1.1, le_of_lt hzactive.1.2⟩, subset_closure hy⟩)
              (continuous_const.prodMk continuous_id).continuousOn hzactive.2
          exact hslice.isLocalMax (hΩopen.mem_nhds hzactive.2)
        have htiltDiff : ContDiffAt ℝ 2 (fun y => terminalTilt u ε r₁ (zmax.1, y)) zmax.2 := by
          simpa [terminalTilt] using (huC12.spatialSlice_contDiffAt hzopen).sub contDiffAt_const
        have hgradientTilt :=
          scalarSpatialGradient_eq_zero_of_spatial_localMax htiltDiff hspatialMax
        have hgradient := hgradientTilt
        rw [show scalarSpatialGradient (terminalTilt u ε r₁) zmax = scalarSpatialGradient u zmax from by
            ext i
            simp [terminalTilt, scalarSpatialGradient, PDE.classicalGradient,
              fderiv_sub_const]] at hgradient
        have hhessianTilt :=
          neg_scalarSpatialHessian_posSemidef_of_spatial_localMax htiltDiff hspatialMax
        have hcontraction :=
          matrixContraction_nonpos_of_psd_neg (haPsd zmax.1 zmax.2) (by
            rw [← terminalTilt_spatialHessian_eq]
            exact hhessianTilt)
            (scalarSpatialHessian_isSymm_of_contDiffAt (huC12.spatialSlice_contDiffAt hzopen))
        have htimeTilt : scalarTimeDerivative (terminalTilt u ε r₁) zmax ≤ 0 := by
          refine timeDerivative_terminalTilt_nonpos_of_inset_localMax hzactive hmax.localize
            ?_
          rw [terminalTilt_timeDerivative_eq huC12 hzopen ε r₁]
          convert (huC12.timeSlice_hasDerivAt hzopen).sub
            ((hasDerivAt_const (x := zmax.1) (c := ε)).mul
              ((hasDerivAt_const (x := zmax.1) (c := r₁)).sub (hasDerivAt_id zmax.1))) using 1
          all_goals simp only [Pi.sub_def, Pi.mul_def, Pi.add_def, id_eq,
          terminalTilt] <;> ring
        rw [terminalTilt_timeDerivative_eq huC12 hzopen ε r₁] at htimeTilt
        rw [scalarParabolicOperator_apply, hgradient]
        simp only [PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        linarith
      exact False.elim ((not_lt_of_ge scalarOperator_nonpos_at_inset_tilt_max) (by
        linarith))
    · refine hmaxle.trans ?_
      have hzmaxBoundary : zmax ∈ insetCylinder α r₁ Ω \ insetActive α r₁ Ω :=
        ⟨hzmax, hzactive⟩
      have insetCylinder_diff_insetActive_eq :
        insetCylinder α r₁ Ω \ insetActive α r₁ Ω =
        scalarParabolicTerminalFace r₁ Ω ∪
          (Set.Icc α r₁ ×ˢ frontier Ω) := by
        ext z
        rcases z with ⟨r, y⟩
        rw [hΩopen.frontier_eq]
        constructor
        · rintro ⟨⟨⟨hrα, hr₁⟩, hycl⟩, hnot⟩
          by_cases hr : r = r₁
          · left
            exact ⟨hr, hycl⟩
          · right
            refine ⟨⟨hrα, hr₁⟩, ?_⟩
            exact ⟨hycl, fun hy => hnot ⟨⟨hrα, lt_of_le_of_ne hr₁ hr⟩, hy⟩⟩
        · rintro (hterminal | hlateral)
          · rcases hterminal with ⟨hr, hycl⟩
            simp only [mem_singleton_iff] at hr
            subst r
            refine ⟨⟨⟨le_of_lt hαr₁, le_rfl⟩, hycl⟩, ?_⟩
            simp [insetActive]
          · rcases hlateral with ⟨⟨hrα, hr₁⟩, hycl, hynot⟩
            refine ⟨⟨⟨hrα, hr₁⟩, hycl⟩, ?_⟩
            intro hactive
            exact hynot hactive.2
      rw [insetCylinder_diff_insetActive_eq] at hzmaxBoundary
      rcases hzmaxBoundary with hterminalFace | hlateralFace
      · calc
          terminalTilt u ε r₁ zmax ≤ u zmax := sub_le_self _ (mul_nonneg (le_of_lt hε)
              (sub_nonneg.mpr hterminalFace.1.le))
          _ ≤ M := hterminal zmax hterminalFace
      · calc
          terminalTilt u ε r₁ zmax ≤ u zmax := sub_le_self _ (mul_nonneg (le_of_lt hε)
              (sub_nonneg.mpr hlateralFace.1.2))
          _ ≤ M := hlateral zmax ⟨⟨le_trans (le_of_lt hr₀α) hlateralFace.1.1,
              hlateralFace.1.2⟩, hlateralFace.2⟩
  · exact (hKempty ⟨z, hz⟩).elim

/-
The remaining comparison assembly is deliberately kept below the pointwise
calculus lemmas so the initial-face continuity argument never enters the
active-set branch.
-/

private theorem le_at_strictly_later_time {Ω} {r₀ r r₁}
    (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hr₀r : r₀ < r) (hrr₁ : r < r₁) (a : CoefficientField n)
    b
    (haPsd : ∀ r y, (a r y).PosSemidef) u
    (hu : ContinuousOn u (scalarParabolicClosedCylinder r₀ r₁ Ω))
    (huC12 : IsScalarC12On u (scalarParabolicOpenCylinder r₀ r₁ Ω))
    (hsub : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      0 ≤ scalarParabolicOperator a b u z)
    {M} (hterminal : ∀ z ∈ scalarParabolicTerminalFace r₁ Ω, u z ≤ M)
    (hlateral : ∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, u z ≤ M)
    {y} (hyclosure : y ∈ closure Ω) :
    u (r, y) ≤ M := by
  by_contra hnot
  let α := (r₀ + r) / 2
  have hzinset : (r, y) ∈ insetCylinder α r₁ Ω :=
    ⟨⟨le_of_lt (by dsimp [α]; linarith), le_of_lt hrr₁⟩, hyclosure⟩
  let ε := (u (r, y) - M) / (2 * (r₁ - r))
  have hgap := sub_pos.mpr hrr₁
  have hε : 0 < ε := div_pos (sub_pos.mpr (lt_of_not_ge hnot)) (by positivity)
  have htilt := le_on_insetCylinder_of_terminal_lateral_le hΩopen hΩbounded (by dsimp [α]; linarith) (by dsimp [α]; linarith) a b
    haPsd u hu huC12 hsub hε hterminal hlateral (z := (r, y)) hzinset
  dsimp [terminalTilt, ε] at htilt
  have hdenom : 2 * (r₁ - r) ≠ 0 := by positivity
  have hhalf : (u (r, y) - M) / (2 * (r₁ - r)) * (r₁ - r) =
      (u (r, y) - M) / 2 := by
    field_simp [hdenom]
  linarith

/--
If the scalar plus-sign parabolic operator is nonnegative on the open cylinder,
then terminal and lateral constant upper bounds control the whole closed cylinder.
The proof uses strictly inset cylinders before passing to the initial face by
continuity, so no derivative or PDE assertion is used at the initial time.
-/
theorem scalar_le_on_closedCylinder_of_terminal_lateral_le {Ω} {r₀ r₁}
    (hΩopen : IsOpen Ω)
    (hΩbounded : Bornology.IsBounded Ω)
    (hr : r₀ < r₁)
    a
    b
    (haContinuous : IsContinuousCoefficient a)
    (hbContinuous : Continuous (fun z : TimeVelocity n => b z.1 z.2))
    (haPsd : ∀ r y, (a r y).PosSemidef)
    u
    (hu : ContinuousOn u (scalarParabolicClosedCylinder r₀ r₁ Ω))
    (huC12 : IsScalarC12On u (scalarParabolicOpenCylinder r₀ r₁ Ω))
    (hsub : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      0 ≤ scalarParabolicOperator a b u z)
    {M}
    (hterminal : ∀ z ∈ scalarParabolicTerminalFace r₁ Ω, u z ≤ M)
    (hlateral : ∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, u z ≤ M) :
    ∀ z ∈ scalarParabolicClosedCylinder r₀ r₁ Ω, u z ≤ M := by
  intro z hz
  rcases z with ⟨r, y⟩
  rcases hz with ⟨⟨hr₀, hr₁⟩, hyclosure⟩
  by_cases hyr₀ : r = r₀
  · subst r
    by_cases hyΩ : y ∈ Ω
    · let t : ℕ → ℝ := fun k => r₀ + (r₁ - r₀) * (1 / ((k : ℝ) + 1))
      have ht : Tendsto t atTop (𝓝 r₀) := by
        dsimp [t]
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      apply le_of_tendsto ((hu (r₀, y) ⟨⟨le_rfl, le_of_lt hr⟩,
        subset_closure hyΩ⟩).tendsto.comp (by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by
            rw [nhds_prod_eq]
            exact ht.prodMk (tendsto_const_nhds), ?_⟩
          filter_upwards with k
          have hk : 0 < (k : ℝ) + 1 := by positivity
          have hsmall : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one₀ hk).mpr (by linarith)
          exact ⟨⟨by nlinarith [one_div_pos.mpr hk],
            by nlinarith⟩, subset_closure hyΩ⟩))
      filter_upwards [eventually_ge_atTop 1] with k hkNat
      have hk : 0 < (k : ℝ) + 1 := by positivity
      have hsmall : 1 / ((k : ℝ) + 1) < 1 := (div_lt_one₀ hk).mpr (by
        exact_mod_cast Nat.lt_succ_of_le hkNat)
      exact le_at_strictly_later_time hΩopen hΩbounded
        (by nlinarith [one_div_pos.mpr hk])
        (by nlinarith) a b haPsd u hu huC12 hsub hterminal hlateral
        (subset_closure hyΩ)
    · exact hlateral (r₀, y) ⟨⟨le_rfl, le_of_lt hr⟩, by
        rw [hΩopen.frontier_eq]
        exact ⟨hyclosure, hyΩ⟩⟩
  · by_cases hrterminal : r = r₁
    · exact hterminal (r, y) ⟨hrterminal, hyclosure⟩
    · exact le_at_strictly_later_time hΩopen hΩbounded
        (lt_of_le_of_ne hr₀ (Ne.symm hyr₀)) (lt_of_le_of_ne hr₁ hrterminal)
        a b haPsd u hu huC12 hsub hterminal hlateral hyclosure

end

end HypoellipticAleksandrov.Parabolic
