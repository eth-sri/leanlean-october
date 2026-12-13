module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MinorantMassComparison
public import HypoellipticAleksandrov.Parabolic.HarnackUnitCylinder.Assembly

/-!
# The Harnack chain of the common terminal minorant (companion paper, Lemma 3.6)

* `normalized_six_step_harnack`: six translated applications of the unit-cylinder
  Harnack inequality `parabolic_harnack_unit_cylinder` join `(1, 0)` to `(4, v)`, `|v| < 1`,
  inside `(0, ∞) × B₄`, giving `𝔥⁶ u (1, 0) ≤ u (4, v)`.
* `normalized_minorant_comparison`: the Harnack inequality is applied to the time-reversed
  classical scalar solutions supplied by the parabolic marginal bundle; testing against smooth
  compactly supported data gives the measure inequality
  `h • P (T-1, T, 0) ≤ P (T-4, T, v)` for `|v| < 1`, with `h = 𝔥⁶`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open Set MeasureTheory
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal MatrixOrder Topology

/-! ### Calculus for the affine change of scalar variables -/

/-- The anisotropic `C^{1,2}` class is stable under affine changes of variables. -/
theorem isScalarC12On_comp_scalarAffine {d} {u}
    {S S'} {α a} {c : PDE.Vec d} {e}
    (hu : IsScalarC12On u S') (hmaps : MapsTo (scalarAffine α a c e) S S') :
    IsScalarC12On (fun p => u (scalarAffine α a c e p)) S := by
  have hcont := (contDiff_scalarAffine α a c e).continuous
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun r : ℝ => u (r, c + e • z.2)) (α + a * z.1) :=
    fun z hz => hu.timeSlice_differentiableAt (hmaps hz)
  have hspace : ∀ z ∈ S, ContDiffAt ℝ 2 (fun y => u (α + a * z.1, y))
      (c + e • z.2) := fun z hz => hu.spatialSlice_contDiffAt (hmaps hz)
  refine ⟨hu.continuousOn.comp hcont.continuousOn hmaps, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact DifferentiableAt.comp (g := fun r : ℝ => u (r, c + e • z.2)) z.1 (hdiff z hz) (by fun_prop)
  · intro z hz
    exact ContDiffAt.comp (g := fun y => u (α + a * z.1, y)) z.2 (hspace z hz) (by fun_prop)
  · refine ContinuousOn.congr (f := fun z => a * scalarTimeDerivative u (scalarAffine α a c e z))
      (continuousOn_const.mul
        (hu.continuousOn_scalarTimeDerivative.comp hcont.continuousOn hmaps)) ?_
    intro z hz
    exact scalarTimeDerivative_comp_scalarAffine (hdiff z hz)
  · refine ContinuousOn.congr
      (ContinuousOn.const_smul
        (hu.continuousOn_scalarSpatialGradient.comp hcont.continuousOn hmaps) e) ?_
    intro z hz
    have hV := (hspace z hz).differentiableAt (by norm_num)
    have hA : HasFDerivAt (fun y : PDE.Vec d => c + e • y)
        (e • ContinuousLinearMap.id ℝ (PDE.Vec d)) z.2 :=
      ((hasFDerivAt_id (𝕜 := ℝ) z.2).const_smul e).const_add c
    funext i
    change fderiv ℝ ((fun y : PDE.Vec d => u (α + a * z.1, y)) ∘ fun y => c + e • y) z.2
        (PDE.basisVec i) = e * fderiv ℝ (fun y : PDE.Vec d => u (α + a * z.1, y))
          (c + e • z.2) (PDE.basisVec i)
    rw [(hV.hasFDerivAt.comp z.2 hA).fderiv]
    simp
  · refine ContinuousOn.congr
      (f := fun z => e ^ 2 • scalarSpatialHessian u (scalarAffine α a c e z))
      (ContinuousOn.const_smul
        (hu.continuousOn_scalarSpatialHessian.comp hcont.continuousOn hmaps) (e ^ 2)) ?_
    intro z hz
    exact scalarSpatialHessian_comp_scalarAffine (hspace z hz)

/-! ### The six-step Harnack chain -/

/-- **Six-step Harnack chain** (companion paper, Lemma 3.6, analytic part).  Translated
applications of the unit-cylinder Harnack inequality along the points
`(1 + j/2, (j/6) v)`, `j = 0, ..., 6`, with cylinders in `(0, ∞) × B₄`. -/
theorem normalized_six_step_harnack d (hd : 1 ≤ d)
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ hfrak, 0 < hfrak ∧
      ∀ (B : CoefficientField d) u,
        IsContinuousCoefficientOn B (Ioi 0 ×ˢ PDE.euclideanBall 0 4) →
        (∀ p ∈ Ioi 0 ×ˢ PDE.euclideanBall 0 4, (coefficientAt B p).IsSymm) →
        HasLowerEllipticityOn lam B (Ioi 0 ×ˢ PDE.euclideanBall 0 4) →
        HasUpperEllipticityOn Lam B (Ioi 0 ×ˢ PDE.euclideanBall 0 4) →
        IsScalarC12On u (Ioi 0 ×ˢ PDE.euclideanBall 0 4) →
        IsNonnegativeOn u (Ioi 0 ×ˢ PDE.euclideanBall 0 4) →
        (∀ p ∈ Ioi 0 ×ˢ PDE.euclideanBall 0 4,
          scalarTimeDerivative u p =
            matrixContraction (coefficientAt B p) (scalarSpatialHessian u p)) →
        ∀ v ∈ PDE.euclideanBall 0 1, hfrak ^ 6 * u (1, 0) ≤ u (4, v) := by
  obtain ⟨hf, hfpos, hfH⟩ := parabolic_harnack_unit_cylinder d hd lam hlam Lam hlamLam
  refine ⟨hf, hfpos, ?_⟩
  intro B u hcont hsymm hlow hup hC12 hnn heq v hv
  have hv' := by
    have := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := (0 : PDE.Vec d))
      (by norm_num : (0 : ℝ) < 1)).1 hv
    simpa using this
  -- one translated application of the Harnack inequality
  have step : ∀ t0 c p p', 0 < t0 → c ∈ PDE.euclideanBall 0 1 →
      p - c ∈ PDE.euclideanBall 0 (1 / 2) → p' - c ∈ PDE.euclideanBall 0 (1 / 2) →
      ∀ t t', t = t0 + 3 / 8 → t' = t0 + 7 / 8 → hf * u (t, p) ≤ u (t', p') := by
    intro t0 c p p' ht0 hc hp hp' t t' ht ht'
    have hc' := by
      have := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := (0 : PDE.Vec d))
        (by norm_num : (0 : ℝ) < 1)).1 hc
      simpa using this
    have hmaps : MapsTo (scalarAffine t0 1 c 1)
        (Ioo (0 : ℝ) 1 ×ˢ PDE.euclideanBall (0 : PDE.Vec d) 1)
        (Ioi (0 : ℝ) ×ˢ PDE.euclideanBall (0 : PDE.Vec d) 4) := by
      rintro ⟨s, w⟩ ⟨⟨hs0, hs1⟩, hw⟩
      refine ⟨?_, ?_⟩
      · change 0 < t0 + 1 * s
        linarith
      · have hw' := by
          have := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := (0 : PDE.Vec d))
            (by norm_num : (0 : ℝ) < 1)).1 hw
          simpa using this
        rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 4), sub_zero]
        change PDE.vecEuclideanNorm (c + (1 : ℝ) • w) < 4
        rw [one_smul]
        linarith [PDE.vecEuclideanNorm_add_le c w]
    have hu12 := isScalarC12On_comp_scalarAffine hC12 hmaps
    have hP0 : ((3 / 8), p - c) ∈ Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ
        PDE.euclideanBall (0 : PDE.Vec d) (1 / 2) :=
      ⟨⟨by norm_num, by norm_num⟩, hp⟩
    have hP1 : ((7 / 8), p' - c) ∈ Ioo (3 / 4 : ℝ) 1 ×ˢ
        PDE.euclideanBall (0 : PDE.Vec d) (1 / 2) :=
      ⟨⟨by norm_num, by norm_num⟩, hp'⟩
    have key := hfH (fun s w => B (t0 + 1 * s) (c + (1 : ℝ) • w))
      (fun z => u (scalarAffine t0 1 c 1 z))
      (hcont.comp (contDiff_scalarAffine t0 1 c 1).continuous.continuousOn hmaps)
      (fun z hz => hsymm _ (hmaps hz))
      (fun z hz => hlow _ (hmaps hz)) (fun z hz => hup _ (hmaps hz)) hu12
      (fun z hz => hnn _ (hmaps hz))
      (by
        intro z hz
        rw [scalarTimeDerivative_comp_scalarAffine (hC12.timeSlice_differentiableAt (hmaps hz)),
          scalarSpatialHessian_comp_scalarAffine (hC12.spatialSlice_contDiffAt (hmaps hz)),
          show coefficientAt (fun s w => B (t0 + 1 * s) (c + (1 : ℝ) • w)) z =
            coefficientAt B (scalarAffine t0 1 c 1 z) from rfl,
          one_pow, one_smul, one_mul]
        exact heq _ (hmaps hz))
      _ hP0 _ hP1
    have e0 : scalarAffine t0 1 c 1 ((3 / 8), p - c) = (t, p) := by
      simp [scalarAffine, ht]
    have e1 : scalarAffine t0 1 c 1 ((7 / 8), p' - c) = (t', p') := by
      simp [scalarAffine, ht']
    simpa [e0, e1] using key
  -- the chain
  have chain : ∀ j : ℕ, j ≤ 6 →
      hf ^ j * u (1, 0) ≤ u (1 + (j : ℝ) / 2, ((j : ℝ) / 6) • v) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hjR : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hnv0 := PDE.vecEuclideanNorm_nonneg v
      have hstep := step (5 / 8 + (j : ℝ) / 2) (((2 * j + 1) / 12 : ℝ) • v)
        (((j : ℝ) / 6) • v) ((((j + 1 : ℕ) : ℝ) / 6) • v) (by positivity) (by
          rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1), sub_zero,
            PDE.vecEuclideanNorm_smul, abs_of_nonneg (by positivity)]
          nlinarith) (by
          have : ((j : ℝ) / 6) • v - ((2 * j + 1) / 12 : ℝ) • v = (-(1 / 12 : ℝ)) • v := by
            module
          rw [this, PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 2),
            sub_zero, PDE.vecEuclideanNorm_smul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
          nlinarith) (by
          have : (((j + 1 : ℕ) : ℝ) / 6) • v - (((2 * j + 1) / 12 : ℝ)) • v =
              ((1 / 12 : ℝ)) • v := by
            push_cast
            module
          rw [this, PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 2),
            sub_zero, PDE.vecEuclideanNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
          nlinarith)
        (1 + (j : ℝ) / 2) (1 + ((j + 1 : ℕ) : ℝ) / 2) (by ring) (by push_cast; ring)
      calc hf ^ (j + 1) * u (1, 0) = hf * (hf ^ j * u (1, 0)) := by ring
        _ ≤ hf * u (1 + (j : ℝ) / 2, ((j : ℝ) / 6) • v) :=
          mul_le_mul_of_nonneg_left ih' hfpos.le
        _ ≤ u (1 + ((j + 1 : ℕ) : ℝ) / 2, (((j + 1 : ℕ) : ℝ) / 6) • v) := hstep
  have h6 := chain 6 le_rfl
  norm_num at h6
  convert h6 using 2

/-! ### Time reversal of the supplied scalar solutions -/

section
variable {d : ℕ}

/-- The time reversal `(θ, v) ↦ (T - θ, v)`, written as an affine scalar change of variables. -/
abbrev timeReversal (T : ℝ) : TimeVelocity d → TimeVelocity d :=
  scalarAffine T (-1) 0 1

theorem timeReversal_apply T θ (v : PDE.Vec d) :
    timeReversal T (θ, v) = (T - θ, v) := by
  simp [timeReversal, scalarAffine, sub_eq_add_neg]

section
variable {Ω : Set (PDE.Vec d)}

theorem timeReversal_mapsTo T :
    MapsTo (timeReversal T) (Ioi 0 ×ˢ Ω)
      (ParabolicProbe.scalarPastOpenCylinder Ω stationary T) := by
  rintro ⟨θ, v⟩ ⟨hθ, hv⟩
  rw [mem_scalarPastOpenCylinder_stationary, timeReversal_apply]
  exact ⟨by simpa using hθ, hv⟩

section
variable (hΩ : IsOpen Ω) {B : CoefficientField d} {T : ℝ} {F : BoundedBorel (PDE.Vec d)}
  {V : TimeVelocity d → ℝ}
  (hV : ParabolicProbe.IsClassicalScalarTerminalSolution Ω stationary
      (zIndependentCoefficient B) T F V)
include hΩ hV

/-- The time-reversed classical scalar solution solves the forward equation with the
reversed coefficient. -/
theorem timeReversed_equation :
    ∀ p ∈ Ioi 0 ×ˢ Ω,
      scalarTimeDerivative (fun p => V (timeReversal T p)) p =
        matrixContraction (coefficientAt B (timeReversal T p))
          (scalarSpatialHessian (fun p => V (timeReversal T p)) p) := by
  intro p hp
  have hc12 := isScalarC12On_of_isOpen_contDiffOn_two
    (isOpen_scalarPastOpenCylinder_stationary hΩ T) (hV.2.2.1.of_le (by norm_num))
  have hop := hV.2.2.2.1 _ (timeReversal_mapsTo T hp)
  have hgrad : PDE.vecDot ((0 : ℝ → PDE.Vec d → PDE.Vec d)
      (timeReversal T p).1 (timeReversal T p).2)
      (scalarSpatialGradient V (timeReversal T p)) = 0 := by
    simp [PDE.vecDot]
  rw [scalarParabolicOperator_apply, hgrad, add_zero] at hop
  rw [scalarTimeDerivative_comp_scalarAffine (hc12.timeSlice_differentiableAt (timeReversal_mapsTo T hp)), scalarSpatialHessian_comp_scalarAffine
    (hc12.spatialSlice_contDiffAt (timeReversal_mapsTo T hp)),
    one_pow, one_smul]
  have hop' : scalarTimeDerivative V (timeReversal T p) =
      -matrixContraction (coefficientAt B (timeReversal T p))
        (scalarSpatialHessian V (timeReversal T p)) := by
    have : zIndependentCoefficient B (timeReversal T p).1 (timeReversal T p).2 0 =
        coefficientAt B (timeReversal T p) := rfl
    rw [this] at hop
    linarith
  rw [hop']
  ring

end

end

end

/-! ### The measure comparison -/

/-!
# Uniform lower mass for the common minorant

A smooth terminal cutoff and the stationary polynomial comparison give a
positive mass independent of the center, radius, terminal time and coefficients.
-/

/-- Uniform mass bound at one parabolic radius before the terminal time. -/
theorem minorant_mass_floor d (hd : 1 ≤ d)
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ Cstar q0, 0 < Cstar ∧ q0 = Real.exp (-Cstar / 9) ∧ 0 < q0 ∧
      ∀ B, IsSectionTwoCoefficient lam Lam B →
      ∀ (v0 : PDE.Vec d) ρ T R, 0 < ρ → R = 4 * ρ →
      ∀ K,
        HasParabolicMarginalBundle (PDE.euclideanBall v0 R) stationary
          (PDE.isOpen_euclideanBall v0 R).measurableSet
          (zIndependentCoefficient B) K →
      ∀ qlate,
        qlate.1 = (T - ρ ^ 2, T, v0) →
        ENNReal.ofReal q0 ≤
          P K (PDE.isOpen_euclideanBall v0 R).measurableSet qlate
            (PDE.euclideanBall v0 R) := by
  obtain ⟨N, hN, _hchoice, hc⟩ := exists_retention_barrier_order d hd lam Lam hlam hlamLam
  let Cstar := 2 * N * d * Lam
  have hLam := hlam.trans_le hlamLam
  refine ⟨Cstar, Real.exp (-Cstar / 9), by dsimp [Cstar]; positivity, rfl, Real.exp_pos _, ?_⟩
  intro B hB v0 ρ T R hρ hR K hpar qlate hql
  subst R
  have hΩ := PDE.isOpen_euclideanBall v0 (4 * ρ)
  obtain ⟨φ, hφ, hφc, hφsupp, hφbound, hφone⟩ :=
    exists_smooth_cutoff (PDE.isCompact_euclideanClosedBall v0 (by positivity : 0 ≤ 3 * ρ)) hΩ
      (PDE.euclideanClosedBall_subset_euclideanBall (by positivity) (by linarith))
  obtain ⟨V, hV, -, hVeval⟩ := exists_scalar_probe hΩ.measurableSet B K hpar
    φ hφ hφc hφsupp T
  let φ' := fun y => φ (parabolicAffine v0 ρ y)
  have hφ' := hφ.comp (contDiff_parabolicAffine v0 ρ)
  have hc' := hφc.comp_homeomorph (parabolicAffineHomeo v0 hρ)
  have hW := isClassicalScalarTerminalSolution_comp_minorantAffine hΩ B T v0 hρ
    (parabolicAffine_preimage_ball v0 hρ).symm 0
    (smoothTestBorel φ hφ.continuous hφc) (smoothTestBorel φ' hφ'.continuous hc')
    (fun _ => rfl) (by
      simpa only [mul_zero, add_zero] using hV)
  have hdom : ∀ y : PDE.Vec d, barrier N 3 y ≤
      smoothTestBorel φ' hφ'.continuous hc' y := by
    intro y
    change barrier N 3 y ≤ φ (parabolicAffine v0 ρ y)
    by_cases hy : y ∈ PDE.euclideanBall 0 3
    · have hyc : parabolicAffine v0 ρ y ∈ PDE.euclideanClosedBall v0 (3 * ρ) := by
        change PDE.euclideanSqDist (v0 + ρ • y) v0 ≤ (3 * ρ) ^ 2
        rw [add_comm, PDE.euclideanSqDist_affine_center]
        change PDE.vecNormSq (y - 0) < 3 ^ 2 at hy
        rw [sub_zero] at hy
        simp only [PDE.euclideanSqDist, sub_zero]
        nlinarith [sq_pos_of_pos hρ]
      rw [hφone _ hyc]
      exact ((retention_polynomial_barrier (d := d) hN 3 (by norm_num)).2.1 y).2
    · rw [((retention_polynomial_barrier hN 3 (by norm_num)).2.2.2.2 y hy).1]
      exact (hφbound _).1
  have hfloor := minorant_scalar_barrier_floor hN lam Lam hlam hlamLam hc
    (normalizedParabolicCoefficient B T ρ v0)
    (normalizedParabolicCoefficient_sectionTwo lam Lam B hB T v0 ρ hρ)
    _ _ hW hdom
  have hpoint : minorantAffine T ρ v0 (-1, 0) = (T - ρ ^ 2, v0) := by
    simp [minorantAffine, scalarAffine, sub_eq_add_neg]
  change Real.exp (-Cstar / 9) ≤ V (minorantAffine T ρ v0 (-1, 0)) at hfloor
  rw [hpoint] at hfloor
  have hv0 : v0 ∈ movingDomain (PDE.euclideanBall v0 (4 * ρ)) stationary (T - ρ ^ 2) := by
    grind
  have heval := hVeval (T - ρ ^ 2) (by nlinarith [sq_nonneg ρ]) v0 hv0
  have hq : scalarQuery (T - ρ ^ 2) T (by nlinarith [sq_nonneg ρ]) v0 hv0 = qlate :=
    Subtype.ext hql.symm
  rw [hq] at heval
  rw [heval] at hfloor
  exact (ENNReal.ofReal_le_ofReal hfloor).trans ((integral_le_measure (μ := P K hΩ.measurableSet qlate) (fun y _ => (hφbound y).2)
    (fun y hy => (hy (mem_univ y)).elim)).trans_eq (by
    rw [← measure_add_measure_compl hΩ.measurableSet,
      P_compl_eq_zero_stationary, add_zero]))

/-!
# The common terminal minorant

Rescale the supplied scalar probe itself and apply the six-step Harnack theorem.
The mass floor uses the same original marginal kernel and uniform constants.
-/

section
variable (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
include hd hlam hlamLam

/-- The measure comparison after arbitrary parabolic translation and scaling. -/
theorem scaled_minorant_comparison :
    ∃ h, 0 < h ∧
      ∀ B, IsSectionTwoCoefficient lam Lam B →
      ∀ (v0 : PDE.Vec d) ρ T, 0 < ρ →
      ∀ K,
        HasParabolicMarginalBundle (PDE.euclideanBall v0 (4 * ρ)) stationary
          (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) K →
      ∀ qearly qlate,
        qearly.1 = (T - 4 * ρ ^ 2, T, qearly.1.2.2) →
        qlate.1 = (T - ρ ^ 2, T, v0) →
        qearly.1.2.2 ∈ PDE.euclideanBall v0 ρ →
        ENNReal.ofReal h • P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate ≤
          P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet qearly := by
  obtain ⟨hf, hfpos, hfH⟩ := normalized_six_step_harnack d hd lam Lam hlam hlamLam
  refine ⟨hf ^ 6, pow_pos hfpos 6, ?_⟩
  intro B hB v0 ρ T hρ K hpar qearly qlate hqe hql hv
  have hΩo := PDE.isOpen_euclideanBall v0 (4 * ρ)
  rcases qearly with ⟨⟨σ, τ, y⟩, hστ, hy⟩
  rcases qlate with ⟨⟨σ', τ', y'⟩, hστ', hy'⟩
  dsimp only at hqe hql hv
  simp only [Prod.mk.injEq, and_true] at hqe hql
  obtain ⟨hσ, hτ⟩ := hqe
  obtain ⟨hσ', hτ', hy0⟩ := hql
  subst y'
  subst hσ hσ'
  have hT1 := hτ.symm
  have hT2 := hτ'.symm
  subst hT1 hT2
  have hfin : IsFiniteMeasure (ENNReal.ofReal (hf ^ 6) •
      P K hΩo.measurableSet ⟨(T - ρ ^ 2, T, v0), hστ', hy'⟩) := by
    refine ⟨?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine measure_le_of_smooth_integral_le hΩo ?_ ?_
  · rw [Measure.smul_apply, P_compl_eq_zero_stationary, smul_zero]
  · intro φ hφ hφc hφsupp h01
    obtain ⟨V, hV, -, hVeval⟩ := exists_scalar_probe hΩo.measurableSet B K hpar
      φ hφ hφc hφsupp T
    let W := fun p => V (minorantAffine T ρ v0 p)
    have hW := isClassicalScalarTerminalSolution_comp_minorantAffine hΩo B T v0 hρ
      (parabolicAffine_preimage_ball v0 hρ).symm 0
      (smoothTestBorel φ hφ.continuous hφc) (smoothTestBorel (fun w => φ (parabolicAffine v0 ρ w)) (hφ.comp (contDiff_parabolicAffine v0 ρ)).continuous
        (hφc.comp_homeomorph (parabolicAffineHomeo v0 hρ)))
      (fun _ => rfl) (by
        simpa using hV)
    have hB' := normalizedParabolicCoefficient_sectionTwo lam Lam B hB T v0 ρ hρ
    let w := ρ⁻¹ • (y - v0)
    have hwpoint : parabolicAffine v0 ρ w = y := by
      simp [w, parabolicAffine, smul_smul, ne_of_gt hρ]
    have hnonneg : IsNonnegativeOn (fun p => W (timeReversal 0 p))
        (Ioi (0 : ℝ) ×ˢ PDE.euclideanBall 0 4) := by
      intro p hp
      have hpball : parabolicAffine v0 ρ p.2 ∈ PDE.euclideanBall v0 (4 * ρ) := by
        rw [← parabolicAffine_preimage_ball v0 hρ] at hp
        exact hp.2
      have ht : T + ρ ^ 2 * (-p.1) ≤ T := by
        nlinarith only [mul_nonneg (sq_nonneg ρ) (show 0 ≤ p.1 from hp.1.le)]
      have he := by
        simpa using timeReversal_apply 0 p.1 p.2
      change 0 ≤ W (timeReversal 0 p)
      rw [he]
      change 0 ≤ V (T + ρ ^ 2 * (-p.1), parabolicAffine v0 ρ p.2)
      rw [hVeval _ ht (parabolicAffine v0 ρ p.2)
        (by simpa using hpball)]
      exact integral_nonneg fun x => (h01 x).1
    have key := hfH (fun θ v => (normalizedParabolicCoefficient B T ρ v0) (0 + -1 * θ) (0 + (1 : ℝ) • v))
      (fun p => W (timeReversal 0 p))
      ((show Continuous (coefficientAt (normalizedParabolicCoefficient B T ρ v0)) from by
          refine continuous_matrix fun i j => ?_
          exact (hB'.2.2.1 i j).continuous.comp
            (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := (0 : PDE.Vec d)))))).continuousOn.comp (contDiff_scalarAffine 0 (-1) 0 1).continuous.continuousOn
        (fun p _ => mem_univ _))
      (fun p _ => hB'.2.2.2.1 _ _)
      (fun p _ => hB'.2.2.2.2.1 _ _) (fun p _ => hB'.2.2.2.2.2 _ _)
      (isScalarC12On_comp_scalarAffine
        (isScalarC12On_of_isOpen_contDiffOn_two (isOpen_scalarPastOpenCylinder_stationary (PDE.isOpen_euclideanBall 0 4) 0)
          (hW.2.2.1.of_le (by norm_num))) (timeReversal_mapsTo 0))
      hnonneg (timeReversed_equation (PDE.isOpen_euclideanBall 0 4) hW) w (by
        change PDE.vecNormSq (w - 0) < _
        simp
        have heq : PDE.vecNormSq (y - v0) = ρ ^ 2 * PDE.vecNormSq w := by
          rw [← hwpoint]
          change PDE.euclideanSqDist (v0 + ρ • w) v0 = _
          rw [add_comm, PDE.euclideanSqDist_affine_center]
          simp [PDE.euclideanSqDist, sub_zero]
        change PDE.vecNormSq (y - v0) < _ at hv
        nlinarith [sq_pos_of_pos hρ])
    have e1 : minorantAffine T ρ v0 (timeReversal 0 (1, 0)) =
        (T - ρ ^ 2, v0) := by
      simp [minorantAffine, scalarAffine, timeReversal, sub_eq_add_neg]
    have e4 : minorantAffine T ρ v0 (timeReversal 0 (4, w)) =
        (T - 4 * ρ ^ 2, y) := by
      rw [timeReversal_apply]
      simp [zero_sub]
      change (T + ρ ^ 2 * (-4), parabolicAffine v0 ρ w) = _
      rw [hwpoint]
      congr 1
      ring
    change hf ^ 6 * V (minorantAffine T ρ v0 (timeReversal 0 (1, 0))) ≤
      V (minorantAffine T ρ v0 (timeReversal 0 (4, w))) at key
    rw [e1, e4] at key
    rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_pos hfpos 6).le, smul_eq_mul]
    change hf ^ 6 * ∫ x, φ x ∂P K hΩo.measurableSet
        (scalarQuery (T - ρ ^ 2) T hστ' v0 hy') ≤
      ∫ x, φ x ∂P K hΩo.measurableSet (scalarQuery (T - 4 * ρ ^ 2) T hστ y hy)
    rw [← hVeval (T - ρ ^ 2) hστ' v0 hy', ← hVeval (T - 4 * ρ ^ 2) hστ y hy]
    exact key

end

end HypoellipticAleksandrov.KineticAleksandrov.Decay
