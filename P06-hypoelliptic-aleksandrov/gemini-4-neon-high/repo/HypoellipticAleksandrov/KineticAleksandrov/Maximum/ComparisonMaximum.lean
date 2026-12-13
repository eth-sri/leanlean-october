module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Compact
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open Set

section
open HypoellipticAleksandrov.Parabolic
section
variable {d : ℕ}

/-- All classical kinetic derivatives of a constant vanish. -/
theorem comparison_const_formulas (c : ℝ) (P : KineticPoint d) :
    kineticTimeDerivative (fun _ : KineticPoint d => c) P = 0 ∧
    kineticPositionGradient (fun _ : KineticPoint d => c) P = 0 ∧
    kineticVelocityGradient (fun _ : KineticPoint d => c) P = 0 ∧
    kineticVelocityHessian (fun _ : KineticPoint d => c) P = 0 := by
  refine ⟨deriv_const _ _,?_,?_,?_⟩
  · ext i
    simp [kineticPositionGradient, classicalGradient]
  · ext i
    simp [kineticVelocityGradient, classicalGradient]
  · have hg : (fun v : Vec d => classicalGradient (fun _ : Vec d => c) v) =
        fun _ => 0 := by
      funext v
      ext i
      simp [classicalGradient]
    unfold kineticVelocityHessian
    rw [hg]
    ext i j
    simp

/-- Constants belong to the exact anisotropic kinetic classical class on every set. -/
theorem comparison_regular_const (c : ℝ) (D : Set (KineticPoint d)) :
    IsKineticC112On (fun _ : KineticPoint d => c) D := by
  refine ⟨continuousOn_const,fun _ _ => differentiableAt_const c,
    fun _ _ => contDiffAt_const,fun _ _ => contDiffAt_const,?_,?_,?_,?_⟩
  · have h : kineticTimeDerivative (fun _ : KineticPoint d => c) = fun _ => 0 :=
      funext fun P => (comparison_const_formulas c P).1
    rw [h]
    exact continuousOn_const
  · have h : kineticPositionGradient (fun _ : KineticPoint d => c) = fun _ => 0 :=
      funext fun P => (comparison_const_formulas c P).2.1
    rw [h]
    exact continuousOn_const
  · have h : kineticVelocityGradient (fun _ : KineticPoint d => c) = fun _ => 0 :=
      funext fun P => (comparison_const_formulas c P).2.2.1
    rw [h]
    exact continuousOn_const
  · have h : kineticVelocityHessian (fun _ : KineticPoint d => c) = fun _ => 0 :=
      funext fun P => (comparison_const_formulas c P).2.2.2
    rw [h]
    exact continuousOn_const

/-- The general forward kinetic operator annihilates constants. -/
theorem comparison_forwardOperator_const
    (A : FullKineticCoefficient d) (c : ℝ) (P : KineticPoint d) :
    forwardKineticOperator A (fun _ : KineticPoint d => c) P = 0 := by
  obtain ⟨ht,hx,_,hv⟩ := comparison_const_formulas c P
  rw [forwardKineticOperator_apply,ht,hx,hv]
  simp [vecDot, matrixContraction]

/-- Restriction to a smaller set preserves the exact anisotropic classical class. -/
theorem comparison_regular_mono {u : KineticPoint d → ℝ}
    {D S : Set (KineticPoint d)} (hu : IsKineticC112On u D) (hSD : S ⊆ D) :
    IsKineticC112On u S :=
  ⟨hu.continuousOn.mono hSD,
    fun _ hp => hu.timeSlice_differentiableAt (hSD hp),
    fun _ hp => hu.positionSlice_contDiffAt (hSD hp),
    fun _ hp => hu.velocitySlice_contDiffAt (hSD hp),
    hu.continuousOn_kineticTimeDerivative.mono hSD,
    hu.continuousOn_kineticPositionGradient.mono hSD,
    hu.continuousOn_kineticVelocityGradient.mono hSD,
    hu.continuousOn_kineticVelocityHessian.mono hSD⟩
end

end

section
open MeasureTheory HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder Matrix.Norms.Elementwise ContDiff
/-- Reflection fixes relative velocity and reverses relative position. -/
theorem kineticReflection_relative {d : ℕ} (P₀ P : KineticPoint d) :
    relativeVelocity (kineticReflection P₀) (kineticReflection P) =
        relativeVelocity P₀ P ∧
      relativePosition (kineticReflection P₀) (kineticReflection P) =
        -relativePosition P₀ P := by
  constructor
  · rfl
  · ext i
    simp [relativePosition, kineticReflection]
    ring

/-- Reflection is continuous in the existing product topology. -/
theorem continuous_kineticReflection (d : ℕ) :
    Continuous (kineticReflection (d := d)) :=
  KineticPoint.continuous_mk continuous_time.neg continuous_position.neg continuous_velocity

/-- The reflection as a homeomorphism of the existing kinetic carrier. -/
def kineticReflectionHomeomorph (d : ℕ) : KineticPoint d ≃ₜ KineticPoint d where
  toFun := kineticReflection
  invFun := kineticReflection
  left_inv := kineticReflection_involutive
  right_inv := kineticReflection_involutive
  continuous_toFun := continuous_kineticReflection d
  continuous_invFun := continuous_kineticReflection d

section
variable {d : ℕ}

private theorem neg_ball (x y : Vec d) (r : ℝ) :
    -x ∈ euclideanBall (-y) r ↔ x ∈ euclideanBall y r := by
  change vecNormSq (-x - -y) < r ^ 2 ↔ vecNormSq (x-y) < r ^ 2
  rw [show -x - -y = -(x-y) by abel, vecNormSq_neg]

private theorem neg_sphere (x y : Vec d) (r : ℝ) :
    -x ∈ euclideanSphere (-y) r ↔ x ∈ euclideanSphere y r := by
  change vecNormSq (-x - -y) = r ^ 2 ↔ vecNormSq (x-y) = r ^ 2
  rw [show -x - -y = -(x-y) by abel, vecNormSq_neg]

private theorem reflected_mem_forward
    (P₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    kineticReflection P ∈ forwardCylinder (kineticReflection P₀) R hR ↔
      P ∈ backwardCylinder P₀ R := by
  rw [mem_forwardCylinder_iff, mem_backwardCylinder_iff]
  rw [(kineticReflection_relative P₀ P).2]
  have hb := neg_ball (relativePosition P₀ P) (0 : Vec d) (R ^ 3)
  simp only [neg_zero] at hb
  simp only [kineticReflection, neg_lt_neg_iff, hb]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> refine ⟨?_,?_,h3,h4⟩ <;> linarith

/-- Reflection maps the backward cylinder onto the source forward cylinder. -/
theorem kineticReflection_image_backwardCylinder
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    kineticReflection '' backwardCylinder P₀ R =
      forwardCylinder (kineticReflection P₀) R hR := by
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (reflected_mem_forward P₀ Q R hR).2 hQ
  · intro hP
    refine ⟨kineticReflection P, ?_, kineticReflection_involutive P⟩
    apply (reflected_mem_forward P₀ (kineticReflection P) R hR).1
    rwa [kineticReflection_involutive P]

/-- Reflection maps the prescribed kinetic boundary onto the exit boundary. -/
theorem kineticReflection_image_kineticBoundary
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    kineticReflection '' kineticBoundary P₀ R =
      exitBoundary (kineticReflection P₀) R hR := by
  have hc : kineticReflection '' closure (backwardCylinder P₀ R) =
      closure (forwardCylinder (kineticReflection P₀) R hR) := by
    rw [← kineticReflection_image_backwardCylinder P₀ R hR]
    exact (kineticReflectionHomeomorph d).image_closure _
  have hmem : ∀ P, kineticReflection P ∈
      exitBoundary (kineticReflection P₀) R hR ↔ P ∈ kineticBoundary P₀ R := by
    intro P
    rw [mem_exitBoundary_iff, mem_kineticBoundary_iff, ← hc]
    have hi : kineticReflection P ∈ kineticReflection '' closure (backwardCylinder P₀ R) ↔
        P ∈ closure (backwardCylinder P₀ R) := by
      exact kineticReflection_involutive.injective.mem_set_image
    rw [hi, (kineticReflection_relative P₀ P).1,
      (kineticReflection_relative P₀ P).2]
    have hs := neg_sphere (relativePosition P₀ P) (0 : Vec d) (R ^ 3)
    simp only [neg_zero] at hs
    have hd : vecDot (relativeVelocity P₀ P) (-relativePosition P₀ P) =
        -vecDot (relativeVelocity P₀ P) (relativePosition P₀ P) := by
      simp [vecDot, Finset.sum_neg_distrib]
    have ht : -P.time = -P₀.time + R ^ 2 ↔ P.time = P₀.time - R ^ 2 := by
      constructor <;> intro h <;> linarith
    simp only [kineticReflection, hs, hd, neg_nonneg, ht]
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (hmem Q).2 hQ
  · intro hP
    refine ⟨kineticReflection P, ?_, kineticReflection_involutive P⟩
    apply (hmem (kineticReflection P)).1
    rw [kineticReflection_involutive P]
    exact hP

end

/-- Reflection preserves unnormalised product Lebesgue measure. -/
theorem measurePreserving_kineticReflection (d : ℕ) :
    MeasurePreserving (kineticReflection (d := d)) volume volume := by
  let e := (KineticPoint.homeomorphProd d).toMeasurableEquiv
  have he := KineticPoint.measurePreserving_equivProd d
  have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    ((Measure.measurePreserving_neg (volume : Measure (Vec d))).prod
      (MeasurePreserving.id (volume : Measure (Vec d))))
  exact (he.symm e).comp (hp.comp he)

private theorem coefficientTimeReflection_preserving (d : ℕ) :
    MeasurePreserving (fun z : TimeVelocity d => (-z.1,z.2)) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure (Vec d)))

section
variable {d : ℕ} (A : CoefficientField d)

/-- Source coefficient reflection preserves the Borel coefficient class. -/
theorem isBorelCoefficient_kineticReflectedCoefficient (hA : IsBorelCoefficient A) :
    IsBorelCoefficient (kineticReflectedCoefficient A) :=
  hA.comp ((continuous_fst.neg.prodMk continuous_snd).measurable)

/-- Source coefficient reflection preserves pointwise symmetry. -/
theorem isSymmetricCoefficient_kineticReflectedCoefficient (hA : IsSymmetricCoefficient A) :
    IsSymmetricCoefficient (kineticReflectedCoefficient A) := fun s v => hA (-s) v

/-- Source coefficient reflection preserves almost-everywhere ellipticity bounds. -/
theorem ellipticityAE_kineticReflectedCoefficient (lam Lam : ℝ)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A) :
    HasLowerEllipticityAE lam (kineticReflectedCoefficient A) ∧
      HasUpperEllipticityAE Lam (kineticReflectedCoefficient A) := by
  exact ⟨(coefficientTimeReflection_preserving d).quasiMeasurePreserving.ae hlo,
    (coefficientTimeReflection_preserving d).quasiMeasurePreserving.ae hhi⟩

/-- Source time reflection preserves the existing C-infinity coefficient class. -/
theorem isSmoothCoefficient_kineticReflectedCoefficient
    (hA : IsSmoothCoefficient A) :
    IsSmoothCoefficient (kineticReflectedCoefficient A) :=
  hA.comp (contDiff_fst.neg.prodMk contDiff_snd)
end

end

section
variable {d : ℕ} (Z₀ : KineticPoint d)

/-- Free-transport coordinates as a homeomorphism, preserving the existing carrier. -/
def relativeHomeomorph :
    KineticPoint d ≃ₜ ℝ × (Vec d × Vec d) where
  toFun P := (P.time, (relativePosition Z₀ P, relativeVelocity Z₀ P))
  invFun q := ⟨q.1, Z₀.position + (q.1-Z₀.time) • Z₀.velocity + q.2.1,
    Z₀.velocity + q.2.2⟩
  left_inv P := by
    ext i <;> simp [relativePosition, relativeVelocity] <;> ring
  right_inv q := by
    rcases q with ⟨s,Y,V⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> ext i <;> simp [relativePosition, relativeVelocity] <;> ring
  continuous_toFun := continuous_time.prodMk
    ((continuous_position.sub continuous_const |>.sub
      ((continuous_time.sub continuous_const).smul continuous_const)).prodMk
      (continuous_velocity.sub continuous_const))
  continuous_invFun := KineticPoint.continuous_mk continuous_fst
    ((continuous_const.add ((continuous_fst.sub continuous_const).smul continuous_const)).add
      continuous_snd.fst) (continuous_const.add continuous_snd.snd)

/-- A compact closed rectangle in free-transport coordinates. -/
def relativeClosedBox (a b rv rx : ℝ) :
    Set (KineticPoint d) :=
  (relativeHomeomorph Z₀) ⁻¹'
    (Icc a b ×ˢ (euclideanClosedBall 0 rx ×ˢ euclideanClosedBall 0 rv))

/-- Closed relative-coordinate rectangles are compact for nonnegative radii. -/
theorem isCompact_relativeClosedBox
    (a b rv rx : ℝ) (hv : 0 ≤ rv) (hx : 0 ≤ rx) :
    IsCompact (relativeClosedBox Z₀ a b rv rx) := by
  have hc := (isCompact_Icc : IsCompact (Icc a b)).prod
    ((isCompact_euclideanClosedBall (0 : Vec d) hx).prod
      (isCompact_euclideanClosedBall (0 : Vec d) hv))
  simpa only [relativeClosedBox, Homeomorph.image_symm] using
    hc.image (relativeHomeomorph Z₀).symm.continuous

end

/-- Positivity and the exact squared-radius identity for inner scaling. -/
theorem innerRatio_spec (R : ℝ) (hR : 0 < R) (δ : ℝ)
    (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    0 < innerRatio R hR δ hδ0 hδlt ∧ innerRatio R hR δ hδ0 hδlt < 1 ∧
      (innerRatio R hR δ hδ0 hδlt) ^ 2 * R ^ 2 = R ^ 2 - 2 * δ := by
  have hr2 := sq_pos_of_pos hR
  have hdiv : 0 < 2 * δ / R ^ 2 := div_pos (by linarith) hr2
  have hdivlt : 2 * δ / R ^ 2 < 1 := (div_lt_one hr2).2 (by linarith)
  have hb : 0 < 1 - 2 * δ / R ^ 2 := by linarith
  unfold innerRatio
  refine ⟨sqrt_pos.2 hb, ?_, ?_⟩
  · exact (sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by linarith)
  · rw [sq_sqrt hb.le]
    field_simp

section
variable {d : ℕ}

/-- Shifting to the inner centre does not change the relative coordinates. -/
theorem innerCentre_relative (Z₀ P : KineticPoint d) (δ : ℝ) :
    relativePosition (innerCentre Z₀ δ) P = relativePosition Z₀ P ∧
      relativeVelocity (innerCentre Z₀ δ) P = relativeVelocity Z₀ P := by
  constructor
  · ext i
    simp [innerCentre, relativePosition]
    ring
  · rfl

/-- Inner cylinder identification, with radius positivity supplied as part of the result. -/
theorem innerCylinder_eq_forwardCylinder
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    ∃ hr : 0 < innerRatio R hR δ hδ0 hδlt * R,
      innerCylinder Z₀ R hR δ hδ0 hδlt =
        forwardCylinder (innerCentre Z₀ δ) (innerRatio R hR δ hδ0 hδlt * R) hr := by
  obtain ⟨hρ, _, hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  refine ⟨mul_pos hρ hR, ?_⟩
  ext P
  rw [mem_innerCylinder_iff, mem_forwardCylinder_iff, (innerCentre_relative Z₀ P δ).1]
  have hv : P.velocity ∈ euclideanBall (innerCentre Z₀ δ).velocity
      (innerRatio R hR δ hδ0 hδlt * R) ↔
      relativeVelocity Z₀ P ∈ euclideanBall 0 (innerRatio R hR δ hδ0 hδlt * R) := by
    simp [euclideanBall, euclideanSqDist, relativeVelocity, innerCentre]
  rw [hv, mul_pow]
  simp only [innerCentre]
  have ht : Z₀.time + δ + (innerRatio R hR δ hδ0 hδlt)^2 * R^2 =
      Z₀.time + R^2 - δ := by linarith
  simp only [ht, mul_pow]

/-- Inner closures obey the explicit weak coordinate bounds. -/
theorem closure_innerCylinder_bounds
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ⊆
      relativeClosedBox Z₀ (Z₀.time+δ) (Z₀.time+R^2-δ)
        (innerRatio R hR δ hδ0 hδlt * R)
        ((innerRatio R hR δ hδ0 hδlt)^3 * R^3) := by
  have hρ := (innerRatio_spec R hR δ hδ0 hδlt).1
  apply closure_minimal
  · intro P hP
    rcases hP with ⟨h1,h2,hv,hx⟩
    exact ⟨⟨h1.le,h2.le⟩, euclideanBall_subset_euclideanClosedBall _ _ hx,
      euclideanBall_subset_euclideanClosedBall _ _ hv⟩
  · exact (isCompact_relativeClosedBox Z₀ _ _ _ _ (mul_pos hρ hR).le
      (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3))).isClosed

/-- Inner-cylinder closure is contained in the original open cylinder. -/
theorem closure_innerCylinder_subset
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ⊆ forwardCylinder Z₀ R hR := by
  obtain ⟨hρ,hρ1,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  intro P hP
  rcases closure_innerCylinder_bounds Z₀ R hR δ hδ0 hδlt hP with ⟨⟨h1,h2⟩,hx,hv⟩
  change Z₀.time + δ ≤ P.time at h1
  change P.time ≤ Z₀.time + R^2 - δ at h2
  change relativeVelocity Z₀ P ∈ euclideanClosedBall 0
    (innerRatio R hR δ hδ0 hδlt * R) at hv
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have hb := euclideanClosedBall_subset_euclideanBall (mul_pos hρ hR).le
      (show innerRatio R hR δ hδ0 hδlt * R < R by nlinarith) hv
    simpa [euclideanBall, euclideanSqDist, relativeVelocity] using hb
  · apply euclideanClosedBall_subset_euclideanBall
      (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3)) _ hx
    have hp : (innerRatio R hR δ hδ0 hδlt)^3 < 1 :=
      pow_lt_one₀ hρ.le hρ1 (by norm_num)
    nlinarith [pow_pos hR 3]

/-- Inner closures are compact in the existing finite-dimensional coordinate topology. -/
theorem isCompact_closure_innerCylinder
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    IsCompact (closure (innerCylinder Z₀ R hR δ hδ0 hδlt)) := by
  have hρ := (innerRatio_spec R hR δ hδ0 hδlt).1
  exact (isCompact_relativeClosedBox Z₀ _ _ _ _ (mul_pos hρ hR).le
    (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3))).of_isClosed_subset
      isClosed_closure (closure_innerCylinder_bounds Z₀ R hR δ hδ0 hδlt)

/-- Original forward closures satisfy the weak coordinate bounds. -/
theorem closure_forwardCylinder_bounds
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    closure (forwardCylinder Z₀ R hR) ⊆
      relativeClosedBox Z₀ Z₀.time (Z₀.time + R^2) R (R^3) := by
  apply closure_minimal
  · intro P hP
    rcases hP with ⟨h1,h2,hv,hx⟩
    refine ⟨⟨h1.le,h2.le⟩, euclideanBall_subset_euclideanClosedBall _ _ hx, ?_⟩
    have hb := euclideanBall_subset_euclideanClosedBall _ _ hv
    simpa [relativeHomeomorph, relativeVelocity, euclideanClosedBall,
      euclideanSqDist] using hb
  · exact (isCompact_relativeClosedBox Z₀ _ _ _ _ hR.le (pow_nonneg hR.le 3)).isClosed

/-- Original forward closures are compact in the coordinate topology. -/
theorem isCompact_closure_forwardCylinder
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    IsCompact (closure (forwardCylinder Z₀ R hR)) :=
  (isCompact_relativeClosedBox Z₀ _ _ _ _ hR.le (pow_nonneg hR.le 3)).of_isClosed_subset
    isClosed_closure (closure_forwardCylinder_bounds Z₀ R hR)

/-- Every interior point lies in all sufficiently near-to-original inner cylinders. -/
theorem innerCylinder_exhaustion
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    ∀ P ∈ forwardCylinder Z₀ R hR, ∃ η : ℝ, 0 < η ∧
      ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2), δ < η →
        P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt := by
  intro P hP
  let ρ : ℝ → ℝ := fun δ => sqrt (1 - 2 * δ / R^2)
  have hc : Continuous ρ :=
    continuous_sqrt.comp (continuous_const.sub
      ((continuous_const.mul continuous_id).div_const _))
  let E : Set ℝ := {δ | Z₀.time + δ < P.time ∧ P.time < Z₀.time + R^2 - δ ∧
    euclideanSqDist (relativeVelocity Z₀ P) 0 < (ρ δ * R)^2 ∧
    euclideanSqDist (relativePosition Z₀ P) 0 < ((ρ δ)^3 * R^3)^2}
  have ho : IsOpen E :=
    (isOpen_lt (continuous_const.add continuous_id) continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_const.add continuous_const).sub
        continuous_id)).inter
      ((isOpen_lt continuous_const ((hc.mul continuous_const).pow 2)).inter
        (isOpen_lt continuous_const (((hc.pow 3).mul continuous_const).pow 2))))
  have h0 : (0 : ℝ) ∈ E := by
    rcases hP with ⟨h1,h2,hv,hx⟩
    have hv' : euclideanSqDist (relativeVelocity Z₀ P) 0 < R^2 := by
      simpa [euclideanBall, euclideanSqDist, relativeVelocity] using hv
    change euclideanSqDist (relativePosition Z₀ P) 0 < (R^3)^2 at hx
    simpa [E,ρ] using And.intro h1 (And.intro h2 (And.intro hv' hx))
  obtain ⟨η,hη,he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη
  exact he (show δ ∈ Metric.ball 0 η by simpa [dist_eq,abs_of_pos hδ0])

end

section
open Filter
open scoped Topology
section
variable {d : ℕ}

/-- The Euclidean open ball has the expected closure on the native vector carrier. -/
theorem comparison_closure_euclideanBall_zero {R : ℝ} (hR : 0 < R) :
    closure (euclideanBall (0 : Vec d) R) = euclideanClosedBall 0 R := by
  apply Subset.antisymm
  · exact closure_minimal (euclideanBall_subset_euclideanClosedBall _ _)
      (isClosed_euclideanClosedBall _ _)
  · intro x hx
    have ht : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) := by
      have hc : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
      simpa only [one_smul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with r hr
    change vecNormSq (r • x - 0) < R ^ 2
    change vecNormSq (x - 0) ≤ R ^ 2 at hx
    simp only [sub_zero, vecNormSq_smul] at hx ⊢
    have hsq : r ^ 2 < 1 := by nlinarith [hr.1,hr.2]
    calc r ^ 2 * vecNormSq x ≤ r ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg r)
      _ < R ^ 2 := by nlinarith [sq_pos_of_pos hR]

/-- A forward cylinder is the open product box in its free-transport coordinates. -/
theorem comparison_forwardCylinder_eq_preimage
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    forwardCylinder Z₀ R hR = (relativeHomeomorph Z₀) ⁻¹'
      (Ioo Z₀.time (Z₀.time + R ^ 2) ×ˢ
        (euclideanBall 0 (R ^ 3) ×ˢ euclideanBall 0 R)) := by
  ext P
  simp only [mem_forwardCylinder_iff, mem_preimage, mem_prod, mem_Ioo]
  dsimp only [relativeHomeomorph]
  simp only [euclideanBall, euclideanSqDist, relativeVelocity, sub_zero]
  tauto

/-- The closed forward cylinder is the exact closed product box, including all faces. -/
theorem comparison_closure_forwardCylinder_eq
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    closure (forwardCylinder Z₀ R hR) =
      relativeClosedBox Z₀ Z₀.time (Z₀.time + R ^ 2) R (R ^ 3) := by
  rw [comparison_forwardCylinder_eq_preimage, ← (relativeHomeomorph Z₀).preimage_closure,
    closure_prod_eq, closure_prod_eq, closure_Ioo (by nlinarith [sq_pos_of_pos hR]),
    comparison_closure_euclideanBall_zero (pow_pos hR 3),
    comparison_closure_euclideanBall_zero hR]
  rfl

/-- Forward kinetic cylinders are open in the physical topology. -/
theorem isOpen_forwardCylinder
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    IsOpen (forwardCylinder Z₀ R hR) := by
  rw [comparison_forwardCylinder_eq_preimage]
  exact (isOpen_Ioo.prod ((isOpen_euclideanBall _ _).prod
    (isOpen_euclideanBall _ _))).preimage (relativeHomeomorph Z₀).continuous

/-- A vector with strictly inward normal component stays in the closed ball for short time. -/
theorem comparison_inward_segment (Y V : Vec d) (r : ℝ)
    (hY : vecNormSq Y ≤ r ^ 2)
    (hin : ¬ (vecNormSq Y = r ^ 2 ∧ 0 ≤ vecDot V Y)) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 ≤ h → h < η →
      vecNormSq (Y + h • V) ≤ r ^ 2 := by
  by_cases hstrict : vecNormSq Y < r ^ 2
  · have hc : Continuous (fun h : ℝ => vecNormSq (Y + h • V)) :=
      continuous_vecNormSq.comp (continuous_const.add (continuous_id.smul continuous_const))
    have he : ∀ᶠ h in 𝓝 (0 : ℝ), vecNormSq (Y + h • V) < r ^ 2 := by
      apply hc.continuousAt.eventually_lt continuousAt_const
      simpa only [zero_smul, add_zero] using hstrict
    obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨η,hη,fun h hh hhη => (he ?_).le⟩
    simpa only [dist_eq, sub_zero, abs_of_nonneg hh] using hhη
  · have heq : vecNormSq Y = r ^ 2 := le_antisymm hY (le_of_not_gt hstrict)
    have hdot := lt_of_not_ge (fun h => hin ⟨heq,h⟩)
    have hnorm := vecNormSq_nonneg V
    have hden : 0 < vecNormSq V + 1 := by positivity
    refine ⟨-vecDot V Y / (vecNormSq V + 1), div_pos (neg_pos.mpr hdot) hden,?_⟩
    intro h hh hhη
    have hb :=
      (lt_div_iff₀ hden).mp hhη
    have hm : h * (2 * vecDot V Y + h * vecNormSq V) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh (by linarith)
    have hd : vecDot Y (h • V) = h * vecDot V Y := by
      simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [vecNormSq_add_expand, vecNormSq_smul, hd, heq]
    nlinarith only [hm]

/-- Physical free transport remains in the closed cylinder at every non-exit point. -/
theorem comparison_freeTransport_stays
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) {P : KineticPoint d}
    (hP : P ∈ closure (forwardCylinder Z₀ R hR))
    (hnot : P ∉ exitBoundary Z₀ R hR) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 ≤ h → h < η →
      (⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ : KineticPoint d) ∈
        closure (forwardCylinder Z₀ R hR) := by
  have hb := closure_forwardCylinder_bounds Z₀ R hR hP
  rcases hb with ⟨⟨ht0,ht1⟩,hx,hv⟩
  change Z₀.time ≤ P.time at ht0
  change P.time ≤ Z₀.time + R ^ 2 at ht1
  have htime : P.time < Z₀.time + R ^ 2 := by
    apply lt_of_le_of_ne ht1
    intro heq
    exact hnot ((mem_exitBoundary_iff Z₀ P R hR).2 ⟨hP,Or.inl heq⟩)
  have hin : ¬ (vecNormSq (relativePosition Z₀ P) = (R ^ 3) ^ 2 ∧
      0 ≤ vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P)) := by
    intro hh
    apply hnot ((mem_exitBoundary_iff Z₀ P R hR).2 ⟨hP,Or.inr (Or.inr ?_)⟩)
    refine ⟨?_,hh.2⟩
    simpa only [euclideanSphere, euclideanSqDist, mem_ofPred_eq,
      relativeHomeomorph, sub_zero] using hh.1
  have hx' : vecNormSq (relativePosition Z₀ P) ≤ (R ^ 3) ^ 2 := by
    change vecNormSq (relativePosition Z₀ P - 0) ≤ (R ^ 3) ^ 2 at hx
    simpa only [sub_zero] using hx
  obtain ⟨r,hr,hstay⟩ := comparison_inward_segment _ _ _ hx' hin
  refine ⟨min r (Z₀.time + R ^ 2 - P.time), lt_min hr (sub_pos.mpr htime),?_⟩
  intro h hh hη
  rw [comparison_closure_forwardCylinder_eq]
  change (Z₀.time ≤ P.time + h ∧ P.time + h ≤ Z₀.time + R ^ 2) ∧
    relativePosition Z₀ ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ ∈
      euclideanClosedBall 0 (R ^ 3) ∧
    relativeVelocity Z₀ ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ ∈
      euclideanClosedBall 0 R
  refine ⟨⟨by linarith,by have := lt_of_lt_of_le hη (min_le_right _ _); linarith⟩,?_,hv⟩
  have heq : relativePosition Z₀ ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ =
      relativePosition Z₀ P + h • relativeVelocity Z₀ P := by
    ext i
    simp only [relativePosition, relativeVelocity, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  simpa only [euclideanClosedBall, euclideanSqDist, mem_ofPred_eq,
      relativeHomeomorph, sub_zero] using
    hstay h hh (lt_of_lt_of_le hη (min_le_left _ _))
end

end

section
open HypoellipticAleksandrov.Parabolic Filter
open scoped Topology
section
variable {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)

/-- The velocity of a non-exit point is strictly inside the velocity ball. -/
theorem comparison_velocity_interior {P : KineticPoint d}
    (hP : P ∈ closure (forwardCylinder Z₀ R hR))
    (hnot : P ∉ exitBoundary Z₀ R hR) :
    P.velocity ∈ euclideanBall Z₀.velocity R := by
  have hb := (closure_forwardCylinder_bounds Z₀ R hR hP).2.2
  change vecNormSq (P.velocity - Z₀.velocity - 0) ≤ R ^ 2 at hb
  simp only [sub_zero] at hb
  apply lt_of_le_of_ne hb
  intro heq
  apply hnot ((mem_exitBoundary_iff Z₀ P R hR).2 ⟨hP,Or.inr (Or.inl ?_)⟩)
  exact heq

/-- At a non-exit closed-cylinder maximum, transport plus diffusion is nonpositive.
Only the source anisotropic regularity on an open neighbourhood is used. -/
theorem comparison_operator_nonpos_at_max
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (hQD : closure (forwardCylinder Z₀ R hR) ⊆ D)
    {u : KineticPoint d → ℝ} (hu : IsKineticC112On u D)
    (A : FullKineticCoefficient d) {P : KineticPoint d}
    (hP : P ∈ closure (forwardCylinder Z₀ R hR))
    (hnot : P ∉ exitBoundary Z₀ R hR)
    (hmax : IsMaxOn u (closure (forwardCylinder Z₀ R hR)) P)
    (hA : (A P.time P.position P.velocity).PosSemidef) :
    forwardKineticOperator A u P ≤ 0 := by
  have htransport := hasDerivAt_freeTransport hD hu (hQD hP)
  obtain ⟨η,hη,hstay⟩ := comparison_freeTransport_stays Z₀ R hR hP hnot
  have hmaxTransport : ∀ᶠ h in 𝓝 (0 : ℝ), 0 ≤ h →
      u ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ ≤
        u ⟨P.time + 0,P.position + (0 : ℝ) • P.velocity,P.velocity⟩ := by
    filter_upwards [Iio_mem_nhds hη] with h hh hhn
    simpa only [mem_ofPred_eq,add_zero,zero_smul] using hmax (hstay h hhn hh)
  have ht := deriv_nonpos_of_future_localMax htransport.differentiableAt hmaxTransport
  rw [htransport.deriv] at ht
  have hv : IsLocalMax (fun v => u ⟨P.time,P.position,v⟩) P.velocity := by
    have hpv := comparison_velocity_interior Z₀ R hR hP hnot
    filter_upwards [(isOpen_euclideanBall Z₀.velocity R).mem_nhds hpv] with v hv
    apply hmax
    rw [comparison_closure_forwardCylinder_eq]
    have hb := closure_forwardCylinder_bounds Z₀ R hR hP
    change (Z₀.time ≤ P.time ∧ P.time ≤ Z₀.time + R ^ 2) ∧
      relativePosition Z₀ P ∈ euclideanClosedBall 0 (R ^ 3) ∧
      v - Z₀.velocity ∈ euclideanClosedBall 0 R
    refine ⟨hb.1,hb.2.1,?_⟩
    have hclosed := euclideanBall_subset_euclideanClosedBall _ _ hv
    simpa only [euclideanClosedBall, euclideanSqDist, mem_ofPred_eq, sub_zero] using hclosed
  have hdiff := matrixContraction_sliceHessian_nonpos_of_localMax
    (hu.velocitySlice_contDiffAt (hQD hP)) hv hA
  rw [forwardKineticOperator_apply, kineticVelocityHessian_eq_sliceHessian]
  exact add_nonpos ht hdiff

/-- A positive maximum of a strict subsolution is on the exit boundary. -/
theorem comparison_inner_maximum_exclusion
    {D : Set (KineticPoint d)} (hD : IsOpen D)
    (hQD : closure (forwardCylinder Z₀ R hR) ⊆ D)
    {u : KineticPoint d → ℝ} (hu : IsKineticC112On u D)
    (A : FullKineticCoefficient d)
    (hA : ∀ P ∈ D, (A P.time P.position P.velocity).PosSemidef)
    (hstrict : ∀ P ∈ D, 0 < u P → 0 < forwardKineticOperator A u P)
    {P : KineticPoint d} (hP : P ∈ closure (forwardCylinder Z₀ R hR))
    (hmax : IsMaxOn u (closure (forwardCylinder Z₀ R hR)) P) (hpos : 0 < u P) :
    P ∈ exitBoundary Z₀ R hR := by
  by_contra hnot
  exact (not_le.mpr (hstrict P (hQD hP) hpos))
    (comparison_operator_nonpos_at_max Z₀ R hR hD hQD hu A hP hnot hmax (hA P (hQD hP)))
end

end

end HypoellipticAleksandrov.KineticAleksandrov
