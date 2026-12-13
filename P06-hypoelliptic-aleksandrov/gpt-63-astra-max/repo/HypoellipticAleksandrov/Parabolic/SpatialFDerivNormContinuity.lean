module

public import HypoellipticAleksandrov.Parabolic.ScalarMaximum

/-!
# Scalar parabolic Dirichlet data

This module records the supplied-data language for the bounded scalar
parabolic Dirichlet problem.  It defines neighbourhood smoothness, the
zero-order operator, terminal-corner compatibility, and the classical
solution predicate; it proves no existence or regularity result.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

section
variable {n : ℕ}

/-- The backward scalar operator with its source zero-order term. -/
def scalarParabolicZeroOrderOperator
    (a : CoefficientField n)
    (b : ℝ → PDE.Vec n → PDE.Vec n)
    (c : ℝ → PDE.Vec n → ℝ)
    (u : TimeVelocity n → ℝ)
    (z : TimeVelocity n) : ℝ :=
  scalarParabolicOperator a b u z + c z.1 z.2 * u z

/-- Evaluation of the scalar parabolic operator with its zero-order term. -/
@[simp] theorem scalarParabolicZeroOrderOperator_apply
    a
    b
    c
    u
    (z : TimeVelocity n) :
    scalarParabolicZeroOrderOperator a b c u z =
      scalarTimeDerivative u z +
        matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) +
        PDE.vecDot (b z.1 z.2) (scalarSpatialGradient u z) +
        c z.1 z.2 * u z :=
  rfl

/-- A supplied classical solution of the backward scalar Dirichlet problem. -/
def IsClassicalBackwardDirichletSolution
    (r₀ r₁ : ℝ) (Ω : Set (PDE.Vec n))
    (a : CoefficientField n)
    (b : ℝ → PDE.Vec n → PDE.Vec n)
    (c F : ℝ → PDE.Vec n → ℝ)
    (phi : PDE.Vec n → ℝ) (h u : TimeVelocity n → ℝ) : Prop :=
  ContinuousOn u (scalarParabolicClosedCylinder r₀ r₁ Ω) ∧
    IsScalarC12On u (scalarParabolicOpenCylinder r₀ r₁ Ω) ∧
    (∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      scalarParabolicZeroOrderOperator a b c u z = F z.1 z.2) ∧
    (∀ y ∈ closure Ω, u (r₁, y) = phi y) ∧
    (∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, u z = h z)

end

open Filter Set Matrix
open scoped MatrixOrder Topology

/-!
# Scalar zero-order backward parabolic maximum principle

This file proves the scalar backward maximum principle with a nonpositive
zero-order coefficient on an arbitrary open bounded velocity domain.  The
initial face is handled by compact cylinders whose lower time is strictly later
than the original initial time, followed by closed-cylinder continuity.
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

private theorem terminalTilt_spatialGradient_eq u
    ε r₁ (z : TimeVelocity n) :
    scalarSpatialGradient (terminalTilt u ε r₁) z = scalarSpatialGradient u z := by
  ext i
  simp [terminalTilt, scalarSpatialGradient, PDE.classicalGradient,
    fderiv_sub_const]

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
    all_goals
      aesop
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

private theorem le_on_insetCylinder_of_zeroOrder_terminal_lateral_le {Ω} {r₀ α r₁}
    (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hr₀α : r₀ < α) (hαr₁ : α < r₁) (a : CoefficientField n)
    b c
    (haPsd : ∀ r y, (a r y).PosSemidef)
    (hc : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω, c z.1 z.2 ≤ 0)
    w
    (hw : ContinuousOn w (scalarParabolicClosedCylinder r₀ r₁ Ω))
    (hwC12 : IsScalarC12On w (scalarParabolicOpenCylinder r₀ r₁ Ω))
    (hPDE : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      0 ≤ scalarParabolicZeroOrderOperator a b c w z)
    {ε} (hε : 0 < ε)
    (hterminal : ∀ z ∈ scalarParabolicTerminalFace r₁ Ω, w z ≤ 0)
    (hlateral : ∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, w z ≤ 0) :
    ∀ z ∈ insetCylinder α r₁ Ω, terminalTilt w ε r₁ z ≤ 0 := by
  intro z hz
  by_cases hKempty : (insetCylinder α r₁ Ω).Nonempty
  · obtain ⟨zmax, hzmax, hmax⟩ :=
      (isCompact_Icc.prod hΩbounded.isCompact_closure).exists_isMaxOn hKempty
        (show ContinuousOn (terminalTilt w ε r₁) (insetCylinder α r₁ Ω) from by
            have hu : ContinuousOn w (insetCylinder α r₁ Ω) := hw.mono (by
              rintro q ⟨⟨hqα, hqr₁⟩, hqΩ⟩
              exact ⟨⟨le_trans (le_of_lt hr₀α) hqα, hqr₁⟩, hqΩ⟩)
            apply hu.sub
            fun_prop)
    refine (hmax hz).trans ?_
    by_cases hzactive : zmax ∈ insetActive α r₁ Ω
    · by_contra hnot
      have hzopen :=
        insetActive_subset_original_open hr₀α hzactive
      have hprincipal : scalarParabolicOperator a b w zmax + ε ≤ 0 := by
        have hzopen :=
          insetActive_subset_original_open hr₀α hzactive
        have hspatialMax := by
          have hslice := by
            simpa [Function.comp_def, id_eq] using hmax.localize.comp_continuousOn
              (by intro y hy; exact ⟨⟨hzactive.1.1, le_of_lt hzactive.1.2⟩, subset_closure hy⟩)
              (continuous_const.prodMk continuous_id).continuousOn hzactive.2
          exact hslice.isLocalMax (hΩopen.mem_nhds hzactive.2)
        have htiltDiff : ContDiffAt ℝ 2 (fun y => terminalTilt w ε r₁ (zmax.1, y)) zmax.2 := by
          simpa [terminalTilt] using (hwC12.spatialSlice_contDiffAt hzopen).sub contDiffAt_const
        have hgradientTilt :=
          scalarSpatialGradient_eq_zero_of_spatial_localMax htiltDiff hspatialMax
        have hgradient := hgradientTilt
        rw [terminalTilt_spatialGradient_eq] at hgradient
        have hhessianTilt :=
          neg_scalarSpatialHessian_posSemidef_of_spatial_localMax htiltDiff hspatialMax
        have hcontraction :=
          matrixContraction_nonpos_of_psd_neg (haPsd zmax.1 zmax.2) (by
            rw [← terminalTilt_spatialHessian_eq]
            exact hhessianTilt)
            (scalarSpatialHessian_isSymm_of_contDiffAt (hwC12.spatialSlice_contDiffAt hzopen))
        have htimeTilt : scalarTimeDerivative (terminalTilt w ε r₁) zmax ≤ 0 := by
          refine timeDerivative_terminalTilt_nonpos_of_inset_localMax hzactive hmax.localize
            ?_
          rw [terminalTilt_timeDerivative_eq hwC12 hzopen ε r₁]
          convert (hwC12.timeSlice_hasDerivAt hzopen).sub
            ((hasDerivAt_const (x := zmax.1) (c := ε)).mul
              ((hasDerivAt_const (x := zmax.1) (c := r₁)).sub (hasDerivAt_id zmax.1))) using 1
          all_goals
          try simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq, terminalTilt]
          first | rfl | (funext r; ring) | ring
        rw [terminalTilt_timeDerivative_eq hwC12 hzopen ε r₁] at htimeTilt
        rw [scalarParabolicOperator_apply, hgradient]
        simp only [PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        linarith
      have hcAt := hc zmax hzopen
      have hctilt :=
        mul_nonpos_of_nonpos_of_nonneg hcAt (lt_of_not_ge hnot).le
      have hcorrection :=
        mul_nonneg (neg_nonneg.mpr hcAt) (mul_nonneg hε.le (sub_nonneg.mpr hzactive.1.2.le))
      have hzeroTiltEq :
          scalarParabolicZeroOrderOperator a b c (terminalTilt w ε r₁) zmax =
            scalarParabolicZeroOrderOperator a b c w zmax + ε -
              c zmax.1 zmax.2 * (ε * (r₁ - zmax.1)) := by
        simp [scalarParabolicZeroOrderOperator_apply,
          terminalTilt_timeDerivative_eq hwC12 hzopen ε r₁,
          terminalTilt_spatialHessian_eq, terminalTilt_spatialGradient_eq]
        dsimp [terminalTilt]
        ring
      have hzeroTiltPos :
          0 < scalarParabolicZeroOrderOperator a b c (terminalTilt w ε r₁) zmax := by linarith [hPDE zmax hzopen]
      refine (not_lt_of_ge ?_) hzeroTiltPos
      rw [scalarParabolicZeroOrderOperator_apply,
        terminalTilt_timeDerivative_eq hwC12 hzopen ε r₁,
        terminalTilt_spatialHessian_eq, terminalTilt_spatialGradient_eq]
      rw [scalarParabolicOperator_apply] at hprincipal
      linarith
    · have hzmaxBoundary : zmax ∈ insetCylinder α r₁ Ω \ insetActive α r₁ Ω :=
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
          terminalTilt w ε r₁ zmax ≤ w zmax := sub_le_self _ (mul_nonneg hε.le
              (sub_nonneg.mpr hterminalFace.1.le))
          _ ≤ 0 := hterminal zmax hterminalFace
      · calc
          terminalTilt w ε r₁ zmax ≤ w zmax := sub_le_self _ (mul_nonneg hε.le
              (sub_nonneg.mpr hlateralFace.1.2))
          _ ≤ 0 := hlateral zmax
            ⟨⟨le_trans (le_of_lt hr₀α) hlateralFace.1.1, hlateralFace.1.2⟩,
              hlateralFace.2⟩
  · exact (hKempty ⟨z, hz⟩).elim

/-
The remaining comparison assembly is deliberately kept below the pointwise
calculus lemmas so the initial-face continuity argument never enters the
active-set branch.
-/

private theorem le_zero_at_strictly_later_time {Ω} {r₀ r r₁}
    (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hr₀r : r₀ < r) (hrr₁ : r < r₁) (a : CoefficientField n)
    b c
    (haPsd : ∀ r y, (a r y).PosSemidef)
    (hc : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω, c z.1 z.2 ≤ 0)
    w
    (hw : ContinuousOn w (scalarParabolicClosedCylinder r₀ r₁ Ω))
    (hwC12 : IsScalarC12On w (scalarParabolicOpenCylinder r₀ r₁ Ω))
    (hPDE : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      0 ≤ scalarParabolicZeroOrderOperator a b c w z)
    (hterminal : ∀ z ∈ scalarParabolicTerminalFace r₁ Ω, w z ≤ 0)
    (hlateral : ∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, w z ≤ 0)
    {y} (hyclosure : y ∈ closure Ω) :
    w (r, y) ≤ 0 := by
  by_contra hnot
  let α := (r₀ + r) / 2
  have hzinset : (r, y) ∈ insetCylinder α r₁ Ω :=
    ⟨⟨le_of_lt (by dsimp [α]; linarith), le_of_lt hrr₁⟩, hyclosure⟩
  let ε := w (r, y) / (2 * (r₁ - r))
  have hgap := sub_pos.mpr hrr₁
  have hε : 0 < ε := div_pos (lt_of_not_ge hnot) (by positivity)
  have htilt := le_on_insetCylinder_of_zeroOrder_terminal_lateral_le
    hΩopen hΩbounded (by dsimp [α]; linarith) (by dsimp [α]; linarith) a b c haPsd hc w hw hwC12 hPDE hε hterminal hlateral
    (z := (r, y)) hzinset
  dsimp [terminalTilt, ε] at htilt
  have hdenom : 2 * (r₁ - r) ≠ 0 := by positivity
  have hhalf : w (r, y) / (2 * (r₁ - r)) * (r₁ - r) = w (r, y) / 2 := by
    field_simp [hdenom]
  linarith

/--
If the backward scalar operator with a nonpositive zero-order coefficient is
nonnegative on the open cylinder, then nonpositive terminal and lateral data
control the whole closed cylinder.  The proof uses strictly inset cylinders
before passing to the initial face by continuity.
-/
theorem scalar_le_zero_on_closedCylinder_of_zeroOrderOperator_nonneg {Ω} {r₀ r₁}
    (hΩOpen : IsOpen Ω)
    (hΩBounded : Bornology.IsBounded Ω)
    (hr : r₀ < r₁)
    a
    b
    c
    (haContinuous : IsContinuousCoefficient a)
    (hbContinuous : Continuous (fun z : TimeVelocity n => b z.1 z.2))
    (haPsd : ∀ r y, (a r y).PosSemidef)
    (hc : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      c z.1 z.2 ≤ 0)
    w
    (hw : ContinuousOn w (scalarParabolicClosedCylinder r₀ r₁ Ω))
    (hwC12 : IsScalarC12On w (scalarParabolicOpenCylinder r₀ r₁ Ω))
    (hPDE : ∀ z ∈ scalarParabolicOpenCylinder r₀ r₁ Ω,
      0 ≤ scalarParabolicZeroOrderOperator a b c w z)
    (hTerminal : ∀ z ∈ scalarParabolicTerminalFace r₁ Ω, w z ≤ 0)
    (hLateral : ∀ z ∈ scalarParabolicLateralFace r₀ r₁ Ω, w z ≤ 0) :
    ∀ z ∈ scalarParabolicClosedCylinder r₀ r₁ Ω, w z ≤ 0 := by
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
      apply le_of_tendsto ((hw (r₀, y) ⟨⟨le_rfl, le_of_lt hr⟩,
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
      exact le_zero_at_strictly_later_time hΩOpen hΩBounded
        (by nlinarith [one_div_pos.mpr hk])
        (by nlinarith) a b c haPsd hc w hw hwC12 hPDE hTerminal hLateral
        (subset_closure hyΩ)
    · exact hLateral (r₀, y) ⟨⟨le_rfl, le_of_lt hr⟩, by
        rw [hΩOpen.frontier_eq]
        exact ⟨hyclosure, hyΩ⟩⟩
  · by_cases hrterminal : r = r₁
    · exact hTerminal (r, y) ⟨hrterminal, hyclosure⟩
    · exact le_zero_at_strictly_later_time hΩOpen hΩBounded
        (lt_of_le_of_ne hr₀ (Ne.symm hyr₀)) (lt_of_le_of_ne hr₁ hrterminal)
        a b c haPsd hc w hw hwC12 hPDE hTerminal hLateral hyclosure

end

open scoped BigOperators

/-!
# Spatial Fréchet-derivative coordinate norms

This module defines the Euclidean and Frobenius norms of spatial-coordinate
Fréchet derivatives on the native time--velocity carrier.
-/

open scoped Matrix.Norms.Elementwise

end HypoellipticAleksandrov.Parabolic
