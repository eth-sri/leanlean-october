module

public import HypoellipticAleksandrov.Parabolic.LocalHolder.ReplacementContinuousBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.LocalizedKrylov
public import HypoellipticAleksandrov.Parabolic.LocalHolder.HarnackOscillationScaling
public import HypoellipticAleksandrov.Parabolic.LocalHolder.SourceComparisonCalculus
public import HypoellipticAleksandrov.Parabolic.LocalHolder.ReplacementApproxSquareNorm

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.LocalHolder
open PDE
open scoped Matrix.Norms.Elementwise
open Set

variable {d : ℕ}

/-- Reflection transports an arbitrary open cylinder to the reversed time cylinder. -/
theorem timeReflection_mem_openCylinder_iff (a T : ℝ)
    (Ω : Set (Vec d)) (z : TimeVelocity d) :
    timeReflection z ∈ scalarParabolicOpenCylinder a T Ω ↔
      z ∈ scalarParabolicOpenCylinder (1 - T) (1 - a) Ω := by
  change (a < 1 - z.1 ∧ 1 - z.1 < T) ∧ z.2 ∈ Ω ↔
    ((1 - T < z.1 ∧ z.1 < 1 - a) ∧ z.2 ∈ Ω)
  constructor <;> rintro ⟨⟨hlo, hhi⟩, hy⟩ <;> refine ⟨⟨?_, ?_⟩, hy⟩ <;> linarith

/-- Reflection transports an arbitrary closed cylinder to the reversed time cylinder. -/
theorem timeReflection_mem_closedCylinder_iff (a T : ℝ)
    (Ω : Set (Vec d)) (z : TimeVelocity d) :
    timeReflection z ∈ scalarParabolicClosedCylinder a T Ω ↔
      z ∈ scalarParabolicClosedCylinder (1 - T) (1 - a) Ω := by
  change (a ≤ 1 - z.1 ∧ 1 - z.1 ≤ T) ∧ z.2 ∈ closure Ω ↔
    ((1 - T ≤ z.1 ∧ z.1 ≤ 1 - a) ∧ z.2 ∈ closure Ω)
  constructor <;> rintro ⟨⟨hlo, hhi⟩, hy⟩ <;> refine ⟨⟨?_, ?_⟩, hy⟩ <;> linarith

/-- A zero initial/lateral forward solution obeys the signed source time bound. -/
theorem abs_zeroBoundary_forward_le_time {Ω : Set (Vec d)} {a T : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (haT : a < T)
    (A : CoefficientField d) (hAc : IsContinuousCoefficient A)
    (hApsd : ∀ t y, (A t y).PosSemidef)
    (u : TimeVelocity d → ℝ)
    (hu : IsScalarC12On u (scalarParabolicOpenCylinder a T Ω))
    (hc : ContinuousOn u (scalarParabolicClosedCylinder a T Ω))
    (hi : ∀ y ∈ closure Ω, u (a, y) = 0)
    (hl : ∀ z ∈ Icc a T ×ˢ frontier Ω, u z = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ z ∈ scalarParabolicOpenCylinder a T Ω,
      |scalarTimeDerivative u z -
        matrixContraction (coefficientAt A z) (scalarSpatialHessian u z)| ≤ M) :
    ∀ z ∈ scalarParabolicClosedCylinder a T Ω, |u z| ≤ M * (z.1 - a) := by
  let F : ℝ → Vec d → ℝ := fun t y =>
    -(scalarTimeDerivative u (1 - t, y) -
      matrixContraction (A (1 - t) y) (scalarSpatialHessian u (1 - t, y)))
  have hopen : timeReflection ⁻¹' scalarParabolicOpenCylinder a T Ω =
      scalarParabolicOpenCylinder (1 - T) (1 - a) Ω := by
    ext z
    exact timeReflection_mem_openCylinder_iff a T Ω z
  have hreg := isScalarC12On_timeReflectedScalar hu
  rw [hopen] at hreg
  have hsol : IsClassicalBackwardDirichletSolution (1 - T) (1 - a) Ω
      (timeReflectedCoefficient A) (fun _ _ => 0) (fun _ _ => 0) F
      (fun _ => 0) (fun _ => 0) (timeReflectedScalar u) := by
    refine ⟨hc.comp continuous_timeReflection.continuousOn (fun z hz =>
      (timeReflection_mem_closedCylinder_iff a T Ω z).mpr hz), hreg, ?_, ?_, ?_⟩
    · intro z hz
      have hzu := (timeReflection_mem_openCylinder_iff a T Ω z).mpr hz
      rw [scalarParabolicZeroOrderOperator_apply,
        scalarTimeDerivative_timeReflectedScalar_C12 hu hzu,
        scalarSpatialHessian_timeReflectedScalar_C12]
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      dsimp only [F, timeReflection, coefficientAt, timeReflectedCoefficient]
      ring
    · intro y hy
      change u (1 - (1 - a), y) = 0
      simpa only [sub_sub_cancel] using hi y hy
    · intro z hz
      apply hl (timeReflection z)
      exact ⟨⟨by dsimp [timeReflection]; linarith [hz.1.2],
        by dsimp [timeReflection]; linarith [hz.1.1]⟩, hz.2⟩
  have hbound := abs_zeroBoundary_solution_le_time hΩo hΩb (by linarith)
    (timeReflectedCoefficient A) (isContinuousCoefficient_timeReflected hAc)
    (fun t y => hApsd (1 - t) y) F M hM (fun z hz => by
      simpa only [F, abs_neg, timeReflection, coefficientAt] using
        hf (timeReflection z) ((timeReflection_mem_openCylinder_iff a T Ω z).mpr hz))
    (timeReflectedScalar u) hsol
  intro z hz
  have hz' : timeReflection z ∈
      scalarParabolicClosedCylinder (1 - T) (1 - a) Ω := by
    exact (timeReflection_mem_closedCylinder_iff (1 - T) (1 - a) Ω z).mpr
      (by simpa only [sub_sub_cancel] using hz)
  have hb := hbound (timeReflection z) hz'
  change |u (timeReflection (timeReflection z))| ≤ M * (1 - a - (1 - z.1)) at hb
  rw [timeReflection_involutive z] at hb
  convert hb using 1; ring

/-- A homogeneous replacement with the same forward traces has the sharp residual bound. -/
theorem abs_forward_replacement_error_le_time {Ω : Set (Vec d)}
    {a T : ℝ} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (haT : a < T)
    (A : CoefficientField d) (hAc : IsContinuousCoefficient A)
    (hApsd : ∀ t y, (A t y).PosSemidef)
    (w v : TimeVelocity d → ℝ)
    (hw : IsScalarC12On w (scalarParabolicOpenCylinder a T Ω))
    (hv : IsScalarC12On v (scalarParabolicOpenCylinder a T Ω))
    (hwc : ContinuousOn w (scalarParabolicClosedCylinder a T Ω))
    (hvc : ContinuousOn v (scalarParabolicClosedCylinder a T Ω))
    (he : EqOn v w (({a} ×ˢ closure Ω) ∪ (Icc a T ×ˢ frontier Ω)))
    (hve : ∀ z ∈ scalarParabolicOpenCylinder a T Ω,
      scalarTimeDerivative v z =
        matrixContraction (coefficientAt A z) (scalarSpatialHessian v z))
    (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ z ∈ scalarParabolicOpenCylinder a T Ω,
      |scalarTimeDerivative w z -
        matrixContraction (coefficientAt A z) (scalarSpatialHessian w z)| ≤ M) :
    ∀ z ∈ scalarParabolicClosedCylinder a T Ω, |w z - v z| ≤ M * (z.1 - a) := by
  apply abs_zeroBoundary_forward_le_time hΩo hΩb haT A hAc hApsd
    (fun z => w z - v z) (isScalarC12On_sub hw hv) (hwc.sub hvc)
  · intro y hy
    exact sub_eq_zero.mpr (he (Or.inl ⟨mem_singleton a, hy⟩)).symm
  · intro z hz
    exact sub_eq_zero.mpr (he (Or.inr hz)).symm
  · exact hM
  · intro z hz
    rw [scalarTimeDerivative_sub hw hv hz, scalarSpatialHessian_sub hw hv hz]
    have hlin : matrixContraction (coefficientAt A z)
        (scalarSpatialHessian w z - scalarSpatialHessian v z) =
        matrixContraction (coefficientAt A z) (scalarSpatialHessian w z) -
          matrixContraction (coefficientAt A z) (scalarSpatialHessian v z) := by
      simp only [matrixContraction, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hlin, hve z hz]
    have hcancel : scalarTimeDerivative w z -
        matrixContraction (coefficientAt A z) (scalarSpatialHessian v z) -
          (matrixContraction (coefficientAt A z) (scalarSpatialHessian w z) -
            matrixContraction (coefficientAt A z) (scalarSpatialHessian v z)) =
        scalarTimeDerivative w z -
          matrixContraction (coefficientAt A z) (scalarSpatialHessian w z) := by ring
    rw [hcancel]
    exact hf z hz

/-- The forward replacement error is uniformly bounded over the entire finite horizon. -/
theorem abs_forward_replacement_error_le_horizon {Ω : Set (Vec d)}
    {a T : ℝ} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (haT : a < T)
    (A : CoefficientField d) (hAc : IsContinuousCoefficient A)
    (hApsd : ∀ t y, (A t y).PosSemidef)
    (w v : TimeVelocity d → ℝ)
    (hw : IsScalarC12On w (scalarParabolicOpenCylinder a T Ω))
    (hv : IsScalarC12On v (scalarParabolicOpenCylinder a T Ω))
    (hwc : ContinuousOn w (scalarParabolicClosedCylinder a T Ω))
    (hvc : ContinuousOn v (scalarParabolicClosedCylinder a T Ω))
    (he : EqOn v w (({a} ×ˢ closure Ω) ∪ (Icc a T ×ˢ frontier Ω)))
    (hve : ∀ z ∈ scalarParabolicOpenCylinder a T Ω,
      scalarTimeDerivative v z =
        matrixContraction (coefficientAt A z) (scalarSpatialHessian v z))
    (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ z ∈ scalarParabolicOpenCylinder a T Ω,
      |scalarTimeDerivative w z -
        matrixContraction (coefficientAt A z) (scalarSpatialHessian w z)| ≤ M) :
    ∀ z ∈ scalarParabolicClosedCylinder a T Ω, |w z - v z| ≤ M * (T - a) := by
  intro z hz
  exact (abs_forward_replacement_error_le_time hΩo hΩb haT A hAc hApsd
    w v hw hv hwc hvc he hve M hM hf z hz).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.1.2 a) hM)

section
variable (hLE : KineticAleksandrov.LiebermanEllipsoidDirichletStatement)
include hLE

/-- The planned forward replacement has the exact initial/lateral traces and source error. -/
theorem exists_parabolic_homogeneous_replacement
    {N : ℕ} (hN : 1 ≤ N) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : CoefficientField N) (hA : IsSmoothCoefficient A)
    (hs : IsSymmetricCoefficient A) (hlo : HasLowerEllipticity lam A)
    (hhi : HasUpperEllipticity Lam A)
    (a T : ℝ) (haT : a < T) (v₀ : Vec N) (r : ℝ) (hr : 0 < r)
    (w : TimeVelocity N → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : IsScalarC12On w (scalarParabolicOpenCylinder a T (euclideanBall v₀ r)))
    (hc : ContinuousOn w (scalarParabolicClosedCylinder a T (euclideanBall v₀ r)))
    (hf : ∀ z ∈ scalarParabolicOpenCylinder a T (euclideanBall v₀ r),
      |scalarTimeDerivative w z - matrixContraction (coefficientAt A z)
        (scalarSpatialHessian w z)| ≤ M) :
    ∃ v : TimeVelocity N → ℝ,
      IsScalarC12On v (scalarParabolicOpenCylinder a T (euclideanBall v₀ r)) ∧
      ContinuousOn v (scalarParabolicClosedCylinder a T (euclideanBall v₀ r)) ∧
      EqOn v w ((({a} : Set ℝ) ×ˢ closure (euclideanBall v₀ r)) ∪
        (Icc a T ×ˢ frontier (euclideanBall v₀ r))) ∧
      (∀ z ∈ scalarParabolicOpenCylinder a T (euclideanBall v₀ r),
        scalarTimeDerivative v z = matrixContraction (coefficientAt A z)
          (scalarSpatialHessian v z)) ∧
      ∀ z ∈ scalarParabolicClosedCylinder a T (euclideanBall v₀ r),
        |w z - v z| ≤ M * (T - a) := by
  let Ω := euclideanBall v₀ r
  let B := timeReflectedCoefficient A
  have hBs : IsSmoothCoefficient B := by
    have hR : ContDiff ℝ (⊤ : ℕ∞) (@timeReflection N) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    exact hA.comp hR
  have hBl : HasLowerEllipticity lam B := fun t y => hlo (1 - t) y
  have hBu : HasUpperEllipticity Lam B := fun t y => hhi (1 - t) y
  have hwr : ContinuousOn (timeReflectedScalar w)
      (scalarParabolicClosedCylinder (1 - T) (1 - a) Ω) :=
    hc.comp continuous_timeReflection.continuousOn
      (fun z hz => (timeReflection_mem_closedCylinder_iff a T Ω z).mpr hz)
  obtain ⟨u, hu⟩ := exists_continuous_backward_homogeneous_replacement
    (lt_of_lt_of_le Nat.zero_lt_one hN) v₀ r hr (1 - T) (1 - a)
    (by linarith only [haT]) lam Lam hlam hLam B hBs hBl hBu
    (timeReflectedScalar w) hwr
  have hopen : MapsTo timeReflection (scalarParabolicOpenCylinder a T Ω)
      (scalarParabolicOpenCylinder (1 - T) (1 - a) Ω) := by
    intro z hz
    exact ⟨⟨by dsimp [timeReflection]; linarith only [hz.1.2],
      by dsimp [timeReflection]; linarith only [hz.1.1]⟩, hz.2⟩
  have hclosed : MapsTo timeReflection (scalarParabolicClosedCylinder a T Ω)
      (scalarParabolicClosedCylinder (1 - T) (1 - a) Ω) := by
    intro z hz
    exact ⟨⟨by dsimp [timeReflection]; linarith only [hz.1.2],
      by dsimp [timeReflection]; linarith only [hz.1.1]⟩, hz.2⟩
  let v := timeReflectedScalar u
  have hv12 : IsScalarC12On v (scalarParabolicOpenCylinder a T Ω) :=
    let h1 := isScalarC12On_timeReflectedScalar hu.2.1
    ⟨h1.1.mono hopen, fun z hz => h1.2.1 z (hopen hz), fun z hz => h1.2.2.1 z (hopen hz),
      h1.2.2.2.1.mono hopen, h1.2.2.2.2.1.mono hopen, h1.2.2.2.2.2.mono hopen⟩
  have hvc : ContinuousOn v (scalarParabolicClosedCylinder a T Ω) :=
    hu.1.comp continuous_timeReflection.continuousOn hclosed
  have htrace : EqOn v w (({a} ×ˢ closure Ω) ∪ (Icc a T ×ˢ frontier Ω)) := by
    intro z hz
    rcases hz with hz | hz
    · have ht : z.1 = a := mem_singleton_iff.mp hz.1
      have he := hu.2.2.2.1 z.2 hz.2
      simpa only [v, timeReflectedScalar, timeReflection, ← ht, sub_sub_cancel,
        Prod.mk.eta] using he
    · have hrz : timeReflection z ∈ scalarParabolicLateralFace (1 - T) (1 - a) Ω :=
        ⟨⟨by dsimp [timeReflection]; linarith only [hz.1.2],
          by dsimp [timeReflection]; linarith only [hz.1.1]⟩, hz.2⟩
      have he := hu.2.2.2.2 (timeReflection z) hrz
      simpa only [v, timeReflectedScalar, timeReflection, sub_sub_cancel, Prod.mk.eta] using he
  have hve : ∀ z ∈ scalarParabolicOpenCylinder a T Ω,
      scalarTimeDerivative v z =
        matrixContraction (coefficientAt A z) (scalarSpatialHessian v z) := by
    intro z hz
    have he := hu.2.2.1 (timeReflection z) (hopen hz)
    simp only [scalarParabolicZeroOrderOperator_apply, vecDot, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, B, timeReflectedCoefficient,
      timeReflection, sub_sub_cancel] at he
    rw [scalarTimeDerivative_timeReflectedScalar_C12 hu.2.1 (hopen hz),
      scalarSpatialHessian_timeReflectedScalar_C12]
    change -scalarTimeDerivative u (timeReflection z) =
      matrixContraction (A z.1 z.2) (scalarSpatialHessian u (timeReflection z))
    change scalarTimeDerivative u (timeReflection z) +
      matrixContraction (A z.1 z.2) (scalarSpatialHessian u (timeReflection z)) = 0 at he
    linarith only [he]
  refine ⟨v, hv12, hvc, htrace, hve, ?_⟩
  exact abs_forward_replacement_error_le_horizon (isOpen_euclideanBall v₀ r)
    (KineticAleksandrov.Occupation.isBounded_euclideanBall v₀ hr) haT A hA.continuous
    (KineticAleksandrov.Occupation.posSemidef_of_lower_loewner hlam hlo)
    w v hw hv12 hc hvc htrace hve M hM hf

/-- Bounded forcing adds at most `4 M r²` to the structural range contraction. -/
theorem exists_forced_range_contraction
    (N : ℕ) (hN : 1 ≤ N) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ (A : CoefficientField N), IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ∀ (T : ℝ) (v₀ : Vec N) (r : ℝ), 0 < r →
      ∀ (w : TimeVelocity N → ℝ) (M : ℝ), 0 ≤ M →
        IsScalarC12On w
          (scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r)) →
        ContinuousOn w
          (scalarParabolicClosedCylinder (T - r ^ 2) T (euclideanBall v₀ r)) →
        (∀ z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r),
          |scalarTimeDerivative w z -
            matrixContraction (coefficientAt A z) (scalarSpatialHessian w z)| ≤ M) →
        ∀ l b : ℝ,
          (∀ z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r),
            l ≤ w z ∧ w z ≤ b) →
        ∃ l' b' : ℝ, b' - l' ≤ θ * (b - l) + 4 * M * r ^ 2 ∧
          ∀ z ∈ scalarParabolicOpenCylinder (T - (r / 2) ^ 2) T
            (euclideanBall v₀ (r / 2)), l' ≤ w z ∧ w z ≤ b' := by
  obtain ⟨θ, hθ, hθ1, hc⟩ := exists_homogeneous_range_contraction N hN lam Lam hlam hLam
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro A hA hs hlo hhi T v₀ r hr w M hM hw hwc hf l b hb
  have haT := sub_lt_self T (sq_pos_of_pos hr)
  obtain ⟨v, hv, hvc, htrace, he, herr⟩ := exists_parabolic_homogeneous_replacement
    hLE hN lam Lam hlam hLam A hA hs hlo hhi (T - r ^ 2) T haT v₀ r hr w M hM hw hwc hf
  have herr' (z : TimeVelocity N)
      (hz : z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r)) :
      |w z - v z| ≤ M * r ^ 2 := by
    have h := herr z ⟨⟨hz.1.1.le, hz.1.2.le⟩, subset_closure hz.2⟩
    simpa using h
  have hvb : ∀ z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r),
      l - M * r ^ 2 ≤ v z ∧ v z ≤ b + M * r ^ 2 := by
    intro z hz
    have hd := abs_le.mp (herr' z hz)
    constructor <;> linarith only [hd.1, hd.2, (hb z hz).1, (hb z hz).2]
  obtain ⟨l', b', hwidth, hbounds⟩ := hc A hA hs hlo hhi T v₀ r hr v hv he
    (l - M * r ^ 2) (b + M * r ^ 2) hvb
  refine ⟨l' - M * r ^ 2, b' + M * r ^ 2, ?_, ?_⟩
  · have hh : 0 ≤ (1 - θ) * (M * r ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hθ1.le) (mul_nonneg hM (sq_nonneg r))
    linarith
  · intro z hz
    have hzU : z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T
        (euclideanBall v₀ r) := by
      constructor
      · constructor
        · nlinarith only [hz.1.1, sq_pos_of_pos hr]
        · exact hz.1.2
      · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
        have hn := (mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hr)).mp hz.2
        exact hn.trans (half_lt_self hr)
    have hd := abs_le.mp (herr' z hzU)
    constructor <;> linarith only [hd.1, hd.2, (hbounds z hz).1, (hbounds z hz).2]

/-- The forced recurrence gives uniform geometric decay on nested physical cylinders. -/
theorem exists_forced_dyadic_range_decay
    (N : ℕ) (hN : 1 ≤ N) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ q K : ℝ, (1 / 2 : ℝ) ≤ q ∧ q < 1 ∧ 0 < K ∧
      ∀ (A : CoefficientField N), IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ∀ (U : Set (TimeVelocity N)) (T : ℝ) (v₀ : Vec N) (r : ℝ),
        0 < r → r ≤ 1 →
        scalarParabolicClosedCylinder (T - r ^ 2) T (euclideanBall v₀ r) ⊆ U →
      ∀ (w : TimeVelocity N → ℝ) (M : ℝ), 0 ≤ M →
        IsScalarC12On w U → (∀ z ∈ U, |w z| ≤ M) →
        (∀ z ∈ U, |scalarTimeDerivative w z -
          matrixContraction (coefficientAt A z) (scalarSpatialHessian w z)| ≤ M) →
        ∀ (n : ℕ) (z z' : TimeVelocity N),
          z ∈ scalarParabolicOpenCylinder (T - dyadicRadius r n ^ 2) T
            (euclideanBall v₀ (dyadicRadius r n)) →
          z' ∈ scalarParabolicOpenCylinder (T - dyadicRadius r n ^ 2) T
            (euclideanBall v₀ (dyadicRadius r n)) →
          |w z - w z'| ≤ K * M * q ^ n := by
  obtain ⟨θ, hθ, hθ1, hc⟩ := exists_forced_range_contraction hLE N hN lam Lam hlam hLam
  let q := (1 + θ) / 2
  have hqhalf : (1 / 2 : ℝ) ≤ q := by dsimp [q]; linarith only [hθ]
  have hq1 : q < 1 := by dsimp [q]; linarith only [hθ1]
  have hgap : 0 < q - θ := by dsimp [q]; linarith only [hθ1]
  let K := 2 + 4 / (q - θ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK2 : 2 ≤ K := le_add_of_nonneg_right (div_nonneg (by norm_num) hgap.le)
  have hKgap : 4 ≤ (q - θ) * K := by
    dsimp [K]
    have heq : (q - θ) * (2 + 4 / (q - θ)) = 2 * (q - θ) + 4 := by
      field_simp [hgap.ne']
    rw [heq]
    linarith only [hgap]
  refine ⟨q, K, hqhalf, hq1, hK, ?_⟩
  intro A hA hs hlo hhi U T v₀ r hr hr1 hU w M hM hw hb hf
  let Q (n : ℕ) := scalarParabolicOpenCylinder (T - dyadicRadius r n ^ 2) T
    (euclideanBall v₀ (dyadicRadius r n))
  have hclosed (n : ℕ) : scalarParabolicClosedCylinder (T - dyadicRadius r n ^ 2) T
      (euclideanBall v₀ (dyadicRadius r n)) ⊆ U :=
    (backward_ball_closed_mono T v₀ (dyadicRadius_pos hr n)
      (dyadicRadius_le hr.le n)).trans hU
  have hQU (n : ℕ) : Q n ⊆ U := by
    intro z hz
    exact hclosed n ⟨⟨hz.1.1.le, hz.1.2.le⟩, subset_closure hz.2⟩
  have hne (n : ℕ) : (w '' Q n).Nonempty :=
    (backward_ball_nonempty T v₀ (dyadicRadius_pos hr n)).image w
  have hab (n : ℕ) : BddAbove (w '' Q n) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact le_of_abs_le (hb z (hQU n hz))
  have hbb (n : ℕ) : BddBelow (w '' Q n) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact neg_le_of_abs_le (hb z (hQU n hz))
  let f (n : ℕ) := sSup (w '' Q n) - sInf (w '' Q n)
  have hrec (n : ℕ) : f (n + 1) ≤ θ * f n + (4 * M * r ^ 2) * (1 / 4 : ℝ) ^ n := by
    have hbounds : ∀ z ∈ Q n, sInf (w '' Q n) ≤ w z ∧ w z ≤ sSup (w '' Q n) :=
      fun z hz => ⟨csInf_le (hbb n) (mem_image_of_mem w hz),
        le_csSup (hab n) (mem_image_of_mem w hz)⟩
    obtain ⟨l, b, hwidth, hbounds'⟩ := hc A hA hs hlo hhi T v₀ (dyadicRadius r n)
      (dyadicRadius_pos hr n) w M hM
      ⟨hw.1.mono (hQU n), fun z hz => hw.2.1 z (hQU n hz), fun z hz => hw.2.2.1 z (hQU n hz),
        hw.2.2.2.1.mono (hQU n), hw.2.2.2.2.1.mono (hQU n), hw.2.2.2.2.2.mono (hQU n)⟩
      (hw.continuousOn.mono (hclosed n)) (fun z hz => hf z (hQU n hz))
      (sInf (w '' Q n)) (sSup (w '' Q n)) hbounds
    have hb' : ∀ z ∈ Q (n + 1), l ≤ w z ∧ w z ≤ b := by
      intro z hz
      apply hbounds'
      simpa only [Q, dyadicRadius_succ] using hz
    have hsup : sSup (w '' Q (n + 1)) ≤ b := csSup_le (hne _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hb' z hz).2)
    have hinf : l ≤ sInf (w '' Q (n + 1)) := le_csInf (hne _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hb' z hz).1)
    have hwidth' := hwidth
    rw [dyadicRadius_sq] at hwidth'
    change _ ≤ θ * f n + _ at hwidth'
    nlinarith
  have hbase : f 0 ≤ K * M := by
    have hsup : sSup (w '' Q 0) ≤ M := csSup_le (hne _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact le_of_abs_le (hb z (hQU 0 hz)))
    have hinf : -M ≤ sInf (w '' Q 0) := le_csInf (hne _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact neg_le_of_abs_le (hb z (hQU 0 hz)))
    have hkm := mul_le_mul_of_nonneg_right hK2 hM
    dsimp [f]
    linarith
  have hforce : 4 * M * r ^ 2 ≤ (q - θ) * (K * M) := by
    have hrsq : r ^ 2 ≤ 1 := by nlinarith only [hr.le, hr1]
    have h := mul_le_mul_of_nonneg_right hKgap hM
    nlinarith
  have hdecay := forced_recurrence_le_geometric hθ (by linarith only [hqhalf])
    (by positivity : 0 ≤ 4 * M * r ^ 2) hforce f hbase hrec
  intro n z z' hz hz'
  have hlz := csInf_le (hbb n) (mem_image_of_mem w hz)
  have huz := le_csSup (hab n) (mem_image_of_mem w hz)
  have hlz' := csInf_le (hbb n) (mem_image_of_mem w hz')
  have huz' := le_csSup (hab n) (mem_image_of_mem w hz')
  have hn := hdecay n
  dsimp only [f] at hn
  rw [abs_le]
  constructor <;> linarith only [hlz, huz, hlz', huz', hn]

end

end HypoellipticAleksandrov.Parabolic.LocalHolder
