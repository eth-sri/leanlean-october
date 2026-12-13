module

public import HypoellipticAleksandrov.Statements.ParabolicHarnack
public import HypoellipticAleksandrov.Parabolic.AffineScalarCalculus
public import HypoellipticAleksandrov.Parabolic.LocalHolder.SourceComparisonCalculus

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.LocalHolder
open PDE
open scoped Matrix.Norms.Elementwise
open Set

section
variable (N : ℕ) (hN : 1 ≤ N) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
include hN hlam hLam

/-- A structural constant contracts every homogeneous unit-cylinder range. -/
theorem exists_unit_homogeneous_range_contraction :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      ∀ (A : CoefficientField N) (v : TimeVelocity N → ℝ),
        IsContinuousCoefficientOn A (Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1) →
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1, (coefficientAt A z).IsSymm) →
        HasLowerEllipticityOn lam A (Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1) →
        HasUpperEllipticityOn Lam A (Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1) →
        IsScalarC12On v (Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1) →
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1,
          scalarTimeDerivative v z =
            matrixContraction (coefficientAt A z) (scalarSpatialHessian v z)) →
        ∀ l b : ℝ, (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1, l ≤ v z ∧ v z ≤ b) →
        ∃ l' b' : ℝ, b' - l' = (1 - h) * (b - l) ∧
          ∀ z ∈ Ioo (3 / 4 : ℝ) 1 ×ˢ euclideanBall 0 (1 / 2 : ℝ),
            l' ≤ v z ∧ v z ≤ b' := by
  obtain ⟨h₀, hh₀, harnack⟩ := parabolic_harnack_unit_cylinder N hN lam hlam Lam hLam
  let h := min h₀ 1
  have hh := lt_min hh₀ zero_lt_one
  refine ⟨h, hh, min_le_right _ _, ?_⟩
  intro A v hA hs hlo hhi hv he l b hbound
  let p : TimeVelocity N := (3 / 8, 0)
  have hp : p ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ) ×ˢ
      euclideanBall 0 (1 / 2 : ℝ) := by
    constructor
    · norm_num [p]
    · simp [p, euclideanBall]
  have hpU : p ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1 := by
    constructor
    · norm_num [p]
    · simp [p, euclideanBall]
  have haffine (k c : ℝ) : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1,
      scalarTimeDerivative (fun q => k * v q + c) z =
        matrixContraction (coefficientAt A z)
          (scalarSpatialHessian (fun q => k * v q + c) z) := by
    intro z hz
    rw [scalarTimeDerivative_const_mul_add_const, scalarSpatialHessian_const_mul_add_const,
      matrixContraction_smul_right, he z hz]
  have hn (z : TimeVelocity N) (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1) :
      0 ≤ 1 * v z + -l := by linarith only [(hbound z hz).1]
  have hn' (z : TimeVelocity N) (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1) :
      0 ≤ -1 * v z + b := by linarith only [(hbound z hz).2]
  refine ⟨l + h * (v p - l), b - h * (b - v p), by ring, ?_⟩
  intro z hz
  have hlow := harnack A (fun q => 1 * v q + -l) hA hs hlo hhi
    (hv.const_mul_add_const 1 (-l)) hn (haffine 1 (-l)) p hp z hz
  have hupp := harnack A (fun q => -1 * v q + b) hA hs hlo hhi
    (hv.const_mul_add_const (-1) b) hn' (haffine (-1) b) p hp z hz
  have hlscale : h * (v p - l) ≤ h₀ * (v p - l) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (hbound p hpU).1)
  have huscale : h * (b - v p) ≤ h₀ * (b - v p) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (hbound p hpU).2)
  constructor <;> linarith only [hlow, hupp, hlscale, huscale]

/-- The Harnack contraction transports with unchanged structural constants. -/
theorem exists_homogeneous_range_contraction :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ (A : CoefficientField N), IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
      ∀ (T : ℝ) (v₀ : Vec N) (r : ℝ), 0 < r →
      ∀ (v : TimeVelocity N → ℝ),
        IsScalarC12On v
          (scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r)) →
        (∀ z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r),
          scalarTimeDerivative v z =
            matrixContraction (coefficientAt A z) (scalarSpatialHessian v z)) →
        ∀ l b : ℝ,
          (∀ z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r),
            l ≤ v z ∧ v z ≤ b) →
        ∃ l' b' : ℝ, b' - l' = θ * (b - l) ∧
          ∀ z ∈ scalarParabolicOpenCylinder (T - (r / 2) ^ 2) T
            (euclideanBall v₀ (r / 2)), l' ≤ v z ∧ v z ≤ b' := by
  obtain ⟨h, hh, hh1, hc⟩ :=
    exists_unit_homogeneous_range_contraction N hN lam Lam hlam hLam
  refine ⟨1 - h, sub_nonneg.mpr hh1, by linarith only [hh], ?_⟩
  intro A hA hs hlo hhi T v₀ r hr v hv he l b hb
  let D := scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v₀ r)
  let U := Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec N) 1
  let a := parabolicAffine (T - r ^ 2) v₀ r
  have hm : MapsTo a U D := parabolicAffine_mapsTo_backward_ball T v₀ hr
  have hD : IsOpen D := isOpen_Ioo.prod (isOpen_euclideanBall v₀ r)
  obtain ⟨hvhat, hj⟩ := KrylovEstimate.scalarC12On_affine_pullback hD v hv
    (T - r ^ 2) v₀ hr
  have hvU : IsScalarC12On (v ∘ a) U := by
    rcases hvhat with ⟨hv₀, ht, hv₂, hdt, hdg, hdh⟩
    exact ⟨hv₀.mono hm, fun z hz => ht z (hm hz), fun z hz => hv₂ z (hm hz),
      hdt.mono hm, hdg.mono hm, hdh.mono hm⟩
  have heU : ∀ z ∈ U, scalarTimeDerivative (v ∘ a) z =
      matrixContraction (coefficientAt (pullbackCoefficient A (T - r ^ 2) v₀ r) z)
        (scalarSpatialHessian (v ∘ a) z) := by
    intro z hz
    rw [(hj z (hm hz)).1, (hj z (hm hz)).2, coefficientAt_pullbackCoefficient,
      matrixContraction_smul_right, he _ (hm hz)]
  have hAc :=
    IsContinuousCoefficientOn.pullback
      (hA.continuous.continuousOn : IsContinuousCoefficientOn A D) hm
  have hsU : ∀ z ∈ U,
      (coefficientAt (pullbackCoefficient A (T - r ^ 2) v₀ r) z).IsSymm := by
    intro z _
    exact hs _ _
  have hloU : HasLowerEllipticityOn lam
      (pullbackCoefficient A (T - r ^ 2) v₀ r) U := by
    intro z _
    exact hlo _ _
  have hhiU : HasUpperEllipticityOn Lam
      (pullbackCoefficient A (T - r ^ 2) v₀ r) U := by
    intro z _
    exact hhi _ _
  obtain ⟨l', b', hw, hbounds⟩ := hc
    (pullbackCoefficient A (T - r ^ 2) v₀ r) (v ∘ a) hAc hsU hloU hhiU hvU heU
    l b (fun z hz => hb _ (hm hz))
  refine ⟨l', b', hw, ?_⟩
  intro z hz
  have hn := backward_half_ball_inverse_mem T v₀ hr hz
  have h := hbounds _ hn
  simpa only [Function.comp_def, a, parabolicAffine_inverse_apply T v₀ hr z] using h

end

end HypoellipticAleksandrov.Parabolic.LocalHolder
