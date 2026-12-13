module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 5 geometry and reflection API

Literal source definitions and complete formula characterizations.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise
open HypoellipticAleksandrov.Parabolic

section
variable {d : ℕ}

/-- The forward cylinder in physical `(s,X,v)` coordinates, with positive radius. -/
def forwardCylinder (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    Set (KineticPoint d) :=
  {P | Z₀.time < P.time ∧ P.time < Z₀.time + R ^ 2 ∧
    P.velocity ∈ PDE.euclideanBall Z₀.velocity R ∧
    relativePosition Z₀ P ∈ PDE.euclideanBall (0 : PDE.Vec d) (R ^ 3)}

/-- Complete literal membership characterization of the forward cylinder. -/
theorem mem_forwardCylinder_iff Z₀ P
    R hR :
    P ∈ forwardCylinder Z₀ R hR ↔
      Z₀.time < P.time ∧ P.time < Z₀.time + R ^ 2 ∧
        P.velocity ∈ PDE.euclideanBall Z₀.velocity R ∧
        relativePosition Z₀ P ∈ PDE.euclideanBall (0 : PDE.Vec d) (R ^ 3) := Iff.rfl

/-- Terminal, velocity, and outgoing or grazing position faces of the forward cylinder. -/
def exitBoundary (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    Set (KineticPoint d) :=
  closure (forwardCylinder Z₀ R hR) ∩
    ({P | P.time = Z₀.time + R ^ 2} ∪
      {P | P.velocity ∈ PDE.euclideanSphere Z₀.velocity R} ∪
      {P | relativePosition Z₀ P ∈
          PDE.euclideanSphere (0 : PDE.Vec d) (R ^ 3) ∧
        0 ≤ PDE.vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P)})

/-- Complete face-by-face characterization of the exit boundary. -/
theorem mem_exitBoundary_iff Z₀ P
    R hR :
    P ∈ exitBoundary Z₀ R hR ↔
      P ∈ closure (forwardCylinder Z₀ R hR) ∧
        (P.time = Z₀.time + R ^ 2 ∨
          P.velocity ∈ PDE.euclideanSphere Z₀.velocity R ∨
          (relativePosition Z₀ P ∈ PDE.euclideanSphere (0 : PDE.Vec d) (R ^ 3) ∧
            0 ≤ PDE.vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P))) := by
  simp [exitBoundary, mem_inter_iff, mem_union, mem_ofPred_eq, or_assoc]

/-- Source reflection of time and position, leaving velocity fixed. -/
def kineticReflection (P : KineticPoint d) : KineticPoint d :=
  ⟨-P.time, -P.position, P.velocity⟩

/-- Reflection is an involution on the same kinetic carrier. -/
theorem kineticReflection_involutive :
    Function.Involutive (kineticReflection (d := d)) := by
  intro P
  ext <;> simp [kineticReflection]

/-- Pull back a time-velocity coefficient by the source time reflection about zero. -/
def kineticReflectedCoefficient (A : CoefficientField d) : CoefficientField d :=
  fun s v => A (-s) v

/-- The general forward kinetic operator in literal `(s,X,v)` field order. -/
def forwardKineticOperator (A : FullKineticCoefficient d)
    (U : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ :=
  kineticTimeDerivative U P + PDE.vecDot P.velocity (kineticPositionGradient U P) +
    matrixContraction (fullKineticCoefficientAt A P) (kineticVelocityHessian U P)

/-- Complete literal characterization of the general forward kinetic operator. -/
theorem forwardKineticOperator_apply A
    U (P : KineticPoint d) :
    forwardKineticOperator A U P =
      kineticTimeDerivative U P + PDE.vecDot P.velocity (kineticPositionGradient U P) +
        matrixContraction (A P.time P.position P.velocity) (kineticVelocityHessian U P) :=
  rfl

end

/-- Literal inner scaling factor, restricted to the source parameter carrier. -/
def innerRatio (R : ℝ) (hR : 0 < R) (δ : ℝ)
    (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : ℝ :=
  Real.sqrt (1 - 2 * δ / R ^ 2)

section
variable {d : ℕ}

/-- The explicit inner cylinder in the original centre's relative coordinates. -/
def innerCylinder (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : Set (KineticPoint d) :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  {P | Z₀.time + δ < P.time ∧ P.time < Z₀.time + R ^ 2 - δ ∧
    relativeVelocity Z₀ P ∈ PDE.euclideanBall (0 : PDE.Vec d) (ρ * R) ∧
    relativePosition Z₀ P ∈ PDE.euclideanBall (0 : PDE.Vec d) (ρ ^ 3 * R ^ 3)}

/-- Complete membership characterization of the literal inner cylinder. -/
theorem mem_innerCylinder_iff Z₀ P R hR
    δ hδ0 hδlt :
    P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt ↔
      Z₀.time + δ < P.time ∧ P.time < Z₀.time + R ^ 2 - δ ∧
        relativeVelocity Z₀ P ∈ PDE.euclideanBall 0
          (innerRatio R hR δ hδ0 hδlt * R) ∧
        relativePosition Z₀ P ∈ PDE.euclideanBall (0 : PDE.Vec d)
          ((innerRatio R hR δ hδ0 hδlt) ^ 3 * R ^ 3) := Iff.rfl

/-- The inner cylinder's centre as a genuine forward kinetic cylinder. -/
def innerCentre (Z₀ : KineticPoint d) (δ : ℝ) : KineticPoint d :=
  ⟨Z₀.time + δ, Z₀.position + δ • Z₀.velocity, Z₀.velocity⟩

/-- Literal affine retraction converted from relative to physical coordinates. -/
def innerRetraction (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2)
    (P : KineticPoint d) : KineticPoint d :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  let s := Z₀.time + δ + ρ ^ 2 * (P.time - Z₀.time)
  ⟨s, Z₀.position + (s - Z₀.time) • Z₀.velocity + ρ ^ 3 • relativePosition Z₀ P,
    Z₀.velocity + ρ • relativeVelocity Z₀ P⟩

/-- The inner exit boundary is the exit boundary of the identified inner cylinder. -/
def innerExitBoundary (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : Set (KineticPoint d) :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ∩
    ({P | P.time = Z₀.time + R ^ 2 - δ} ∪
      {P | relativeVelocity Z₀ P ∈ PDE.euclideanSphere (0 : PDE.Vec d) (ρ * R)} ∪
      {P | relativePosition Z₀ P ∈ PDE.euclideanSphere (0 : PDE.Vec d) (ρ ^ 3 * R ^ 3) ∧
        0 ≤ PDE.vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P)})

/-- Complete literal membership characterization of the inner exit boundary. -/
theorem mem_innerExitBoundary_iff
    Z₀ P R hR
    δ hδ0 hδlt :
    P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt ↔
      let ρ := innerRatio R hR δ hδ0 hδlt
      P ∈ closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ∧
        (P.time = Z₀.time + R ^ 2 - δ ∨
          relativeVelocity Z₀ P ∈ PDE.euclideanSphere 0 (ρ * R) ∨
          (relativePosition Z₀ P ∈ PDE.euclideanSphere (0 : PDE.Vec d)
            (ρ ^ 3 * R ^ 3) ∧
            0 ≤ PDE.vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P))) := by
  dsimp [innerExitBoundary]
  simp [mem_inter_iff, mem_union, mem_ofPred_eq, or_assoc]

/-- Literal conjugate reflection of the source affine inner retraction. -/
def reflectedInnerRetraction (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2)
    (P : KineticPoint d) : KineticPoint d :=
  kineticReflection (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt
    (kineticReflection P))

end

/-! # The Green-density Hölder bound used by abstract Aleksandrov comparison -/

section
variable {E : Type*} [MeasurableSpace E]

/-- The real-valued seminorm formula for an a.e. nonnegative real source. -/
theorem abp_eLpNorm_toReal_nonneg
    {μ : Measure E} {g} {p} (hp : 0 < p)
    (hg : MemLp g (ENNReal.ofReal p) μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (eLpNorm g (ENNReal.ofReal p) μ).toReal = (∫ x, g x ^ p ∂μ) ^ (1 / p) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)]
  simp only [one_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [hnn] with x hx
  rw [Real.norm_of_nonneg hx]

/-- A positive Green density with its source norm bound gives the potential estimate. -/
theorem abp_potential_holder
    (μ Γ : Measure E) G g {q p K} (hpq : q.HolderConjugate p)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hΓ : Γ = μ.withDensity (fun x => ENNReal.ofReal (G x)))
    (hGq : MemLp G (ENNReal.ofReal q) μ) (hgp : MemLp g (ENNReal.ofReal p) μ)
    (hbound : (eLpNorm G (ENNReal.ofReal q) μ).toReal ≤ K) :
    ∫ x, g x ∂Γ ≤ K * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  rw [hΓ,integral_withDensity_eq_integral_toReal_smul hG.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have heq : (fun x => (ENNReal.ofReal (G x)).toReal • g x) = fun x => G x * g x := by
    funext x
    rw [ENNReal.toReal_ofReal (hG0 x)]
    rfl
  rw [heq]
  have hnn : ∀ᵐ x ∂μ, 0 ≤ G x := Filter.Eventually.of_forall hG0
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hnn hg0 hGq hgp
  rw [← abp_eLpNorm_toReal_nonneg hpq.pos hGq hnn,
    ← abp_eLpNorm_toReal_nonneg hpq.symm.pos hgp hg0] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hbound ENNReal.toReal_nonneg)

end

open Filter
open scoped Topology

/-! # Dominated convergence for the fixed-inner-cylinder error -/

/-- Bounded nonnegative errors converging a.e. vanish in every finite real Lp norm. -/
theorem borel_bounded_error_norm_tendsto {E} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {p B} (hp : 0 < p) (hB : 0 ≤ B)
    (e : ℕ → E → ℝ) (hm : ∀ j, AEStronglyMeasurable (e j) μ)
    (hnn : ∀ j, ∀ᵐ z ∂μ, 0 ≤ e j z)
    (hb : ∀ j, ∀ᵐ z ∂μ, e j z ≤ B)
    (hc : ∀ᵐ z ∂μ, Tendsto (fun j => e j z) atTop (𝓝 0)) :
    Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal) atTop (𝓝 0) := by
  have hmem j : MemLp (e j) (ENNReal.ofReal p) μ := by
    apply (memLp_const B).of_le (hm j)
    filter_upwards [hnn j,hb j] with z hz hzB
    simpa [Real.norm_of_nonneg hz, Real.norm_of_nonneg hB] using hzB
  have hpower j :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hm j)
  have hbound j : ∀ᵐ z ∂μ, ‖e j z ^ p‖ ≤ B ^ p := by
    filter_upwards [hnn j,hb j] with z hz hzB
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz _)]
    gcongr
  have hi := tendsto_integral_of_dominated_convergence (fun _ => B ^ p)
    hpower (integrable_const _) hbound (by
      filter_upwards [hc] with z hz
      simpa only [Function.comp_def,Real.zero_rpow hp.ne'] using
        (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hz)
  simp only [integral_zero] at hi
  have ht := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0).comp hi
  simp only [Function.comp_def,Real.zero_rpow (by positivity : 1 / p ≠ 0)] at ht
  convert ht using 1
  funext j
  exact abp_eLpNorm_toReal_nonneg hp (hmem j) (hnn j)

open scoped ContDiff

/-! # Reflection of kinetic cylinders, coefficients and slice jets -/

/-- Reflection fixes relative velocity and reverses relative position. -/
theorem kineticReflection_relative {d} (P₀ P : KineticPoint d) :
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
theorem continuous_kineticReflection d :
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

section
variable (x y : PDE.Vec d)

private theorem neg_ball r :
    -x ∈ PDE.euclideanBall (-y) r ↔ x ∈ PDE.euclideanBall y r := by
  change PDE.vecNormSq (-x - -y) < r ^ 2 ↔ PDE.vecNormSq (x-y) < r ^ 2
  rw [show -x - -y = -(x-y) by abel, PDE.vecNormSq_neg]

private theorem neg_sphere r :
    -x ∈ PDE.euclideanSphere (-y) r ↔ x ∈ PDE.euclideanSphere y r := by
  change PDE.vecNormSq (-x - -y) = r ^ 2 ↔ PDE.vecNormSq (x-y) = r ^ 2
  rw [show -x - -y = -(x-y) by abel, PDE.vecNormSq_neg]

end

private theorem reflected_mem_forward
    (P₀ P : KineticPoint d) R hR :
    kineticReflection P ∈ forwardCylinder (kineticReflection P₀) R hR ↔
      P ∈ backwardCylinder P₀ R := by
  rw [mem_forwardCylinder_iff, mem_backwardCylinder_iff]
  rw [(kineticReflection_relative P₀ P).2]
  have hb := neg_ball (relativePosition P₀ P) 0 (R ^ 3)
  simp only [neg_zero] at hb
  simp only [kineticReflection, neg_lt_neg_iff, hb]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> refine ⟨?_,?_,h3,h4⟩ <;> linarith

section
variable (P₀ : KineticPoint d)

/-- Reflection maps the backward cylinder onto the source forward cylinder. -/
theorem kineticReflection_image_backwardCylinder R hR :
    kineticReflection '' backwardCylinder P₀ R =
      forwardCylinder (kineticReflection P₀) R hR := by
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (reflected_mem_forward P₀ Q R hR).2 hQ
  · intro hP
    refine ⟨kineticReflection P, ?_, kineticReflection_involutive P⟩
    apply (reflected_mem_forward P₀ (kineticReflection P) R hR).1
    rw [kineticReflection_involutive]
    exact hP

/-- Reflection maps the prescribed kinetic boundary onto the exit boundary. -/
theorem kineticReflection_image_kineticBoundary R hR :
    kineticReflection '' kineticBoundary P₀ R =
      exitBoundary (kineticReflection P₀) R hR := by
  have hc : kineticReflection '' closure (backwardCylinder P₀ R) =
      closure (forwardCylinder (kineticReflection P₀) R hR) := by
    rw [← kineticReflection_image_backwardCylinder]
    exact (kineticReflectionHomeomorph d).image_closure _
  have hmem : ∀ P, kineticReflection P ∈
      exitBoundary (kineticReflection P₀) R hR ↔ P ∈ kineticBoundary P₀ R := by
    intro P
    rw [mem_exitBoundary_iff, mem_kineticBoundary_iff, ← hc]
    rw [kineticReflection_involutive.injective.mem_set_image, (kineticReflection_relative P₀ P).1,
      (kineticReflection_relative P₀ P).2]
    have hs := neg_sphere (relativePosition P₀ P) 0 (R ^ 3)
    simp only [neg_zero] at hs
    have hd : PDE.vecDot (relativeVelocity P₀ P) (-relativePosition P₀ P) =
        -PDE.vecDot (relativeVelocity P₀ P) (relativePosition P₀ P) := by
      simp [PDE.vecDot, Finset.sum_neg_distrib]
    have ht : -P.time = -P₀.time + R ^ 2 ↔ P.time = P₀.time - R ^ 2 := by
      constructor <;> intro h <;> linarith
    simp [kineticReflection, hs, hd, ht]
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (hmem Q).2 hQ
  · intro hP
    refine ⟨kineticReflection P, ?_, kineticReflection_involutive P⟩
    apply (hmem (kineticReflection P)).1
    rw [kineticReflection_involutive]
    exact hP

end

end

/-- Reflection preserves unnormalised product Lebesgue measure. -/
theorem measurePreserving_kineticReflection d :
    MeasurePreserving (kineticReflection (d := d)) volume volume := by
  have he := KineticPoint.measurePreserving_equivProd d
  exact (he.symm ((KineticPoint.homeomorphProd d).toMeasurableEquiv)).comp (((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    ((Measure.measurePreserving_neg (volume : Measure (PDE.Vec d))).prod
      (MeasurePreserving.id volume))).comp he)

section
variable {d : ℕ} (A : CoefficientField d)

/-- Source coefficient reflection preserves pointwise symmetry. -/
theorem isSymmetricCoefficient_kineticReflectedCoefficient (hA : IsSymmetricCoefficient A) :
    IsSymmetricCoefficient (kineticReflectedCoefficient A) := fun s v => hA (-s) v

/-- Source time reflection preserves the existing C-infinity coefficient class. -/
theorem isSmoothCoefficient_kineticReflectedCoefficient
    (hA : IsSmoothCoefficient A) :
    IsSmoothCoefficient (kineticReflectedCoefficient A) :=
  hA.comp (contDiff_fst.neg.prodMk contDiff_snd)

end

/-! # Slice-calculus identities for the kinetic reflection -/

section
variable {d : ℕ}

section
variable (u : KineticPoint d → ℝ) (P : KineticPoint d)

/-- Time differentiation under reflection reverses sign, including total derivative values. -/
theorem kineticTimeDerivative_reflection :
    kineticTimeDerivative (u ∘ kineticReflection) P =
      -kineticTimeDerivative u (kineticReflection P) := deriv_comp_neg (u ⟨·, -P.position, P.velocity⟩) P.time

/-- Position differentiation under reflection reverses sign. -/
theorem kineticPositionGradient_reflection :
    kineticPositionGradient (u ∘ kineticReflection) P =
      -kineticPositionGradient u (kineticReflection P) := by
  ext i
  let f := fun x => u ⟨-P.time,x,P.velocity⟩
  let e := ContinuousLinearEquiv.neg ℝ (M := PDE.Vec d)
  change (fderiv ℝ (f ∘ e) P.position) (PDE.basisVec i) =
    -(fderiv ℝ f (-P.position)) (PDE.basisVec i)
  rw [e.comp_right_fderiv]
  simp [e]

/-- The unchanged velocity coordinate leaves the velocity Hessian unchanged. -/
theorem kineticVelocityHessian_reflection :
    kineticVelocityHessian (u ∘ kineticReflection) P =
      kineticVelocityHessian u (kineticReflection P) := rfl

end

/-- Reflection reverses the operator, including the total derivative evaluator convention. -/
theorem reflectedKineticOperator_reflection
    A u (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient (kineticReflectedCoefficient A))
        (u ∘ kineticReflection) P =
      -backwardOperatorOfTimeVelocityCoefficient A u (kineticReflection P) := by
  rw [forwardKineticOperator_apply, backwardOperatorOfTimeVelocityCoefficient_apply,
    kineticTimeDerivative_reflection, kineticPositionGradient_reflection,
    kineticVelocityHessian_reflection]
  simp only [ofTimeVelocityCoefficient, kineticReflectedCoefficient, kineticReflection]
  have hdot : PDE.vecDot P.velocity (-kineticPositionGradient u (kineticReflection P)) =
      -PDE.vecDot P.velocity (kineticPositionGradient u (kineticReflection P)) := by
    simp [PDE.vecDot, Finset.sum_neg_distrib]
  simp only [kineticReflection] at hdot
  rw [hdot]
  ring

/-- Anisotropic regularity is preserved by source reflection on any domain. -/
theorem isKineticC112On_kineticReflection
    (u : KineticPoint d → ℝ) D
    (hu : IsKineticC112On u D) :
    IsKineticC112On (u ∘ kineticReflection) (kineticReflection ⁻¹' D) := by
  rcases hu with ⟨hc,ht,hx,hv,hct,hcx,hcv,hch⟩
  have hR : ContinuousOn (kineticReflection) (kineticReflection ⁻¹' D) :=
    (continuous_kineticReflection d).continuousOn
  have hm : MapsTo (kineticReflection) (kineticReflection ⁻¹' D) D :=
    fun _ h => h
  refine ⟨hc.comp hR hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    exact (ht (kineticReflection P) hP).comp P.time differentiableAt_id.neg
  · intro P hP
    have hf : ContDiffAt ℝ 1 (fun x : PDE.Vec d => u ⟨-P.time, x, P.velocity⟩)
        (-P.position) := hx (kineticReflection P) hP
    exact hf.comp P.position
      (contDiffAt_id.neg : ContDiffAt ℝ 1 (fun x : PDE.Vec d => -x) P.position)
  · intro P hP
    exact hv (kineticReflection P) hP
  · rw [show kineticTimeDerivative (u ∘ kineticReflection) =
        fun P => -kineticTimeDerivative u (kineticReflection P) from
          funext (kineticTimeDerivative_reflection u)]
    exact (hct.comp hR hm).neg
  · rw [show kineticPositionGradient (u ∘ kineticReflection) =
        fun P => -kineticPositionGradient u (kineticReflection P) from
          funext (kineticPositionGradient_reflection u)]
    exact (hcx.comp hR hm).neg
  · exact hcv.comp hR hm
  · exact hch.comp hR hm

end

/-! # Inner-cylinder scales, shifted centres and compact coordinate bounds -/

section
variable {d : ℕ}

/-- Free-transport coordinates as a homeomorphism, preserving the existing carrier. -/
def relativeHomeomorph (Z₀ : KineticPoint d) :
    KineticPoint d ≃ₜ ℝ × (PDE.Vec d × PDE.Vec d) where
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
def relativeClosedBox (Z₀ : KineticPoint d) (a b rv rx : ℝ) :
    Set (KineticPoint d) :=
  (relativeHomeomorph Z₀) ⁻¹'
    (Icc a b ×ˢ (PDE.euclideanClosedBall 0 rx ×ˢ PDE.euclideanClosedBall 0 rv))

/-- Closed relative-coordinate rectangles are compact for nonnegative radii. -/
theorem isCompact_relativeClosedBox (Z₀ : KineticPoint d)
    a b rv rx (hv : 0 ≤ rv) (hx : 0 ≤ rx) :
    IsCompact (relativeClosedBox Z₀ a b rv rx) := by
  simpa [relativeClosedBox, Homeomorph.image_symm] using
    ((isCompact_Icc : IsCompact (Icc a b)).prod
      ((PDE.isCompact_euclideanClosedBall (0 : PDE.Vec d) hx).prod
        (PDE.isCompact_euclideanClosedBall 0 hv))).image (relativeHomeomorph Z₀).symm.continuous

end

/-- Positivity and the exact squared-radius identity for inner scaling. -/
theorem innerRatio_spec R hR δ
    hδ0 hδlt :
    0 < innerRatio R hR δ hδ0 hδlt ∧ innerRatio R hR δ hδ0 hδlt < 1 ∧
      (innerRatio R hR δ hδ0 hδlt) ^ 2 * R ^ 2 = R ^ 2 - 2 * δ := by
  have hr2 := sq_pos_of_pos hR
  have hdiv : 0 < 2 * δ / R ^ 2 := div_pos (by linarith) hr2
  have hdivlt : 2 * δ / R ^ 2 < 1 := (div_lt_one hr2).2 (by linarith)
  have hb : 0 < 1 - 2 * δ / R ^ 2 := by linarith
  unfold innerRatio
  refine ⟨Real.sqrt_pos.2 hb, ?_, ?_⟩
  · exact (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by linarith)
  · rw [Real.sq_sqrt hb.le]
    field_simp

/-- Shifting to the inner centre does not change the relative coordinates. -/
theorem innerCentre_relative {d} (Z₀ P : KineticPoint d) δ :
    relativePosition (innerCentre Z₀ δ) P = relativePosition Z₀ P ∧
      relativeVelocity (innerCentre Z₀ δ) P = relativeVelocity Z₀ P := by
  constructor
  · ext i
    simp [innerCentre, relativePosition]
    ring
  · rfl

section
variable {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ)

/-- Inner cylinder identification, with radius positivity supplied as part of the result. -/
theorem innerCylinder_eq_forwardCylinder hR
    δ hδ0 hδlt :
    ∃ hr,
      innerCylinder Z₀ R hR δ hδ0 hδlt =
        forwardCylinder (innerCentre Z₀ δ) (innerRatio R hR δ hδ0 hδlt * R) hr := by
  obtain ⟨hρ, _, hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  refine ⟨mul_pos hρ hR, ?_⟩
  ext P
  rw [mem_innerCylinder_iff, mem_forwardCylinder_iff, (innerCentre_relative Z₀ P δ).1]
  have hv : P.velocity ∈ PDE.euclideanBall (innerCentre Z₀ δ).velocity
      (innerRatio R hR δ hδ0 hδlt * R) ↔
      relativeVelocity Z₀ P ∈ PDE.euclideanBall 0 (innerRatio R hR δ hδ0 hδlt * R) := by
    simp [PDE.euclideanBall, PDE.euclideanSqDist, relativeVelocity, innerCentre]
  rw [hv, mul_pow]
  simp only [innerCentre]
  have ht : Z₀.time + δ + innerRatio R hR δ hδ0 hδlt^2 * R^2 =
      Z₀.time + R^2 - δ := by linarith
  simp [ht, mul_pow]

/-- Inner closures obey the explicit weak coordinate bounds. -/
theorem closure_innerCylinder_bounds hR
    δ hδ0 hδlt :
    closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ⊆
      relativeClosedBox Z₀ (Z₀.time+δ) (Z₀.time+R^2-δ)
        (innerRatio R hR δ hδ0 hδlt * R)
        ((innerRatio R hR δ hδ0 hδlt)^3 * R^3) := by
  have hρ := (innerRatio_spec R hR δ hδ0 hδlt).1
  apply closure_minimal
  · intro P hP
    rcases hP with ⟨h1,h2,hv,hx⟩
    exact ⟨⟨h1.le,h2.le⟩, PDE.euclideanBall_subset_euclideanClosedBall _ _ hx,
      PDE.euclideanBall_subset_euclideanClosedBall _ _ hv⟩
  · exact (isCompact_relativeClosedBox Z₀ _ _ _ _ (mul_pos hρ hR).le
      (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3))).isClosed

/-- Inner-cylinder closure is contained in the original open cylinder. -/
theorem closure_innerCylinder_subset hR
    δ hδ0 hδlt :
    closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ⊆ forwardCylinder Z₀ R hR := by
  obtain ⟨hρ,hρ1,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  intro P hP
  rcases closure_innerCylinder_bounds Z₀ R hR δ hδ0 hδlt hP with ⟨⟨h1,h2⟩,hx,hv⟩
  change _ ≤ P.time at h1
  change P.time ≤ _ at h2
  change relativeVelocity Z₀ P ∈ _ at hv
  refine ⟨by linarith,by linarith,?_,?_⟩
  · simpa [PDE.euclideanBall, PDE.euclideanSqDist, relativeVelocity] using
      PDE.euclideanClosedBall_subset_euclideanBall (mul_pos hρ hR).le
        (show innerRatio R hR δ hδ0 hδlt * R < R by nlinarith) hv
  · apply PDE.euclideanClosedBall_subset_euclideanBall
      (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3)) _ hx
    have hp : innerRatio R hR δ hδ0 hδlt^3 < 1 := pow_lt_one₀ hρ.le hρ1 (by norm_num)
    nlinarith [pow_pos hR 3]

/-- Inner closures are compact in the existing finite-dimensional coordinate topology. -/
theorem isCompact_closure_innerCylinder hR
    δ hδ0 hδlt :
    IsCompact (closure (innerCylinder Z₀ R hR δ hδ0 hδlt)) := by
  have hρ := (innerRatio_spec R hR δ hδ0 hδlt).1
  exact (isCompact_relativeClosedBox Z₀ _ _ _ _ (mul_pos hρ hR).le
    (mul_nonneg (pow_nonneg hρ.le 3) (pow_nonneg hR.le 3))).of_isClosed_subset
      isClosed_closure (closure_innerCylinder_bounds Z₀ R hR δ hδ0 hδlt)

/-- Original forward closures satisfy the weak coordinate bounds. -/
theorem closure_forwardCylinder_bounds hR :
    closure (forwardCylinder Z₀ R hR) ⊆
      relativeClosedBox Z₀ Z₀.time (Z₀.time + R^2) R (R^3) := by
  apply closure_minimal
  · intro P hP
    rcases hP with ⟨h1,h2,hv,hx⟩
    refine ⟨⟨h1.le,h2.le⟩, PDE.euclideanBall_subset_euclideanClosedBall _ _ hx, ?_⟩
    simpa [relativeHomeomorph, relativeVelocity, PDE.euclideanClosedBall,
      PDE.euclideanSqDist] using PDE.euclideanBall_subset_euclideanClosedBall _ _ hv
  · exact (isCompact_relativeClosedBox Z₀ _ _ _ _ hR.le (pow_nonneg hR.le 3)).isClosed

/-- Original forward closures are compact in the coordinate topology. -/
theorem isCompact_closure_forwardCylinder hR :
    IsCompact (closure (forwardCylinder Z₀ R hR)) :=
  (isCompact_relativeClosedBox Z₀ _ _ _ _ hR.le (pow_nonneg hR.le 3)).of_isClosed_subset
    isClosed_closure (closure_forwardCylinder_bounds Z₀ R hR)

/-- Every interior point lies in all sufficiently near-to-original inner cylinders. -/
theorem innerCylinder_exhaustion hR :
    ∀ P ∈ forwardCylinder Z₀ R hR, ∃ η, 0 < η ∧
      ∀ δ hδ0 hδlt, δ < η →
        P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt := by
  intro P hP
  let ρ := fun δ => Real.sqrt (1 - 2 * δ / R^2)
  have hc : Continuous ρ :=
    Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_const.mul continuous_id).div_const _))
  let E := {δ | Z₀.time + δ < P.time ∧ P.time < Z₀.time + R^2 - δ ∧
    PDE.euclideanSqDist (relativeVelocity Z₀ P) 0 < (ρ δ * R)^2 ∧
    PDE.euclideanSqDist (relativePosition Z₀ P) 0 < (ρ δ^3 * R^3)^2}
  have h0 : 0 ∈ E := by
    rcases hP with ⟨h1,h2,hv,hx⟩
    have hv' : PDE.euclideanSqDist (relativeVelocity Z₀ P) 0 < R^2 := by
      simpa [PDE.euclideanBall, PDE.euclideanSqDist, relativeVelocity] using hv
    change _ < (R^3)^2 at hx
    aesop
  obtain ⟨η,hη,he⟩ := Metric.mem_nhds_iff.mp (((isOpen_lt (continuous_const.add continuous_id) continuous_const).inter
    ((isOpen_lt continuous_const ((continuous_const.add continuous_const).sub
      continuous_id)).inter
    ((isOpen_lt continuous_const ((hc.mul continuous_const).pow 2)).inter
      (isOpen_lt continuous_const (((hc.pow 3).mul continuous_const).pow 2))))).mem_nhds h0)
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη
  exact he (show δ ∈ Metric.ball 0 η by simpa [Real.dist_eq,abs_of_pos hδ0])

end

/-! # Reflected inner cylinders and their exact boundaries -/

section
variable {d : ℕ}

section
variable (S : Set (KineticPoint d))

/-- Applying an involutive reflection twice to a set gives the same set. -/
theorem kineticReflection_image_image :
    kineticReflection '' (kineticReflection '' S) = S := by
  rw [image_image]
  have he : (fun x : KineticPoint d => kineticReflection (kineticReflection x)) = id :=
    funext kineticReflection_involutive
  rw [he, image_id]

/-- Closure commutes with the reflection homeomorphism. -/
theorem kineticReflection_image_closure :
    kineticReflection '' closure S = closure (kineticReflection '' S) :=
  (kineticReflectionHomeomorph d).image_closure S

end

section
variable (Z₀ : KineticPoint d)

/-- The inverse reflection maps forward cylinders onto backward cylinders. -/
theorem kineticReflection_image_forwardCylinder R hR :
    kineticReflection '' forwardCylinder Z₀ R hR =
      backwardCylinder (kineticReflection Z₀) R := by
  have h := congrArg (kineticReflection '' ·)
    (kineticReflection_image_backwardCylinder (kineticReflection Z₀) R hR)
  rw [kineticReflection_image_image, kineticReflection_involutive] at h
  exact h.symm

/-- The inverse reflection maps exit boundaries onto kinetic boundaries. -/
theorem kineticReflection_image_exitBoundary R hR :
    kineticReflection '' exitBoundary Z₀ R hR = kineticBoundary (kineticReflection Z₀) R := by
  have h := congrArg (kineticReflection '' ·)
    (kineticReflection_image_kineticBoundary (kineticReflection Z₀) R hR)
  rw [kineticReflection_image_image, kineticReflection_involutive] at h
  exact h.symm

/-- Inner boundary identification uses no arbitrary positive-radius witness. -/
theorem innerExitBoundary_eq_exitBoundary R hR
    δ hδ0 hδlt :
    ∃ hr,
      innerExitBoundary Z₀ R hR δ hδ0 hδlt =
        exitBoundary (innerCentre Z₀ δ) (innerRatio R hR δ hδ0 hδlt * R) hr := by
  obtain ⟨hr,heq⟩ := innerCylinder_eq_forwardCylinder Z₀ R hR δ hδ0 hδlt
  have hs := (innerRatio_spec R hR δ hδ0 hδlt).2.2
  refine ⟨hr,?_⟩
  ext P
  rw [mem_innerExitBoundary_iff, mem_exitBoundary_iff]
  rw [heq,
    (innerCentre_relative Z₀ P δ).1, (innerCentre_relative Z₀ P δ).2]
  have ht : (innerCentre Z₀ δ).time + (innerRatio R hR δ hδ0 hδlt * R)^2 =
      Z₀.time+R^2-δ := by simp [innerCentre, mul_pow]; linarith
  rw [ht]
  simp [PDE.euclideanSphere, PDE.euclideanSqDist, relativeVelocity, innerCentre, mul_pow]

end

section
variable (P₀ : KineticPoint d)

private theorem reflected_innerCentre δ :
    kineticReflection (innerCentre (kineticReflection P₀) δ) =
      ⟨P₀.time-δ,P₀.position-δ • P₀.velocity,P₀.velocity⟩ := by
  ext i <;> simp [kineticReflection,innerCentre] <;> ring

/-- Reflection identifies the inner cylinder with a genuine backward cylinder. -/
theorem kineticReflection_image_innerCylinder R hR
    δ hδ0 hδlt :
    kineticReflection '' innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt =
      backwardCylinder
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R) := by
  obtain ⟨hr,h⟩ := innerCylinder_eq_forwardCylinder (kineticReflection P₀) R hR δ hδ0 hδlt
  rw [h,kineticReflection_image_forwardCylinder,reflected_innerCentre]

/-- Reflection of the inner exit boundary is the shifted backward kinetic boundary. -/
theorem kineticReflection_image_innerExitBoundary R hR
    δ hδ0 hδlt :
    kineticReflection '' innerExitBoundary (kineticReflection P₀) R hR δ hδ0 hδlt =
      kineticBoundary
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R) := by
  obtain ⟨hr,h⟩ := innerExitBoundary_eq_exitBoundary (kineticReflection P₀) R hR δ hδ0 hδlt
  rw [h,kineticReflection_image_exitBoundary,reflected_innerCentre]

/-- Reflected inner closures lie in the original backward open cylinder. -/
theorem closure_reflected_innerCylinder_subset R hR
    δ hδ0 hδlt :
    closure (kineticReflection ''
      innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt) ⊆ backwardCylinder P₀ R := by
  rw [← kineticReflection_image_closure]
  calc
    kineticReflection '' closure (innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt) ⊆
        kineticReflection '' forwardCylinder (kineticReflection P₀) R hR :=
      image_mono (closure_innerCylinder_subset _ R hR δ hδ0 hδlt)
    _ = backwardCylinder P₀ R := by
      rw [kineticReflection_image_forwardCylinder, kineticReflection_involutive]

/-- Reflected inner closures are compact in the same topology. -/
theorem isCompact_closure_reflected_innerCylinder R hR
    δ hδ0 hδlt :
    IsCompact (closure (kineticReflection ''
      innerCylinder (kineticReflection P₀) R hR δ hδ0 hδlt)) := by
  rw [← kineticReflection_image_closure]
  exact (isCompact_closure_innerCylinder _ R hR δ hδ0 hδlt).image
    (continuous_kineticReflection d)

end

end

/-! # Affine inner-cylinder maps and boundary surjectivity -/

section
variable {d : ℕ}

/-- The retraction has exactly the source formula on relative coordinates. -/
theorem innerRetraction_relative (Z₀ P : KineticPoint d) R hR
    δ hδ0 hδlt :
    let ρ := innerRatio R hR δ hδ0 hδlt
    let Q := innerRetraction Z₀ R hR δ hδ0 hδlt P
    Q.time = Z₀.time + δ + ρ ^ 2 * (P.time - Z₀.time) ∧
      relativePosition Z₀ Q = ρ ^ 3 • relativePosition Z₀ P ∧
      relativeVelocity Z₀ Q = ρ • relativeVelocity Z₀ P := by
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · ext i
    simp [relativePosition, innerRetraction]
    ring
  · ext i
    simp [relativeVelocity, innerRetraction]

/-- The affine inner map as a homeomorphism, with an explicit positive-scaling inverse. -/
def innerRetractionHomeomorph (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) : KineticPoint d ≃ₜ KineticPoint d :=
  let ρ := innerRatio R hR δ hδ0 hδlt
  let hρ := (innerRatio_spec R hR δ hδ0 hδlt).1.ne'
  let ht := ((Homeomorph.subRight Z₀.time).trans
    (Homeomorph.mulLeft₀ (ρ^2) (pow_ne_zero 2 hρ))).trans
      (Homeomorph.addLeft (Z₀.time+δ))
  let hx := Homeomorph.smulOfNeZero (ρ^3) (pow_ne_zero 3 hρ) (α := PDE.Vec d)
  let hv := Homeomorph.smulOfNeZero ρ hρ (α := PDE.Vec d)
  ((relativeHomeomorph Z₀).trans (ht.prodCongr (hx.prodCongr hv))).trans
    (relativeHomeomorph Z₀).symm

section
variable (x : PDE.Vec d) (a r : ℝ) (ha : 0 < a)
include ha

private theorem smul_ball_iff :
    a • x ∈ PDE.euclideanBall 0 (a*r) ↔ x ∈ PDE.euclideanBall 0 r := by
  change PDE.vecNormSq (a • x - 0) < (a*r)^2 ↔ PDE.vecNormSq (x-0) < r^2
  simp [sub_zero, PDE.vecNormSq_smul, mul_pow]
  exact mul_lt_mul_iff_right₀ (sq_pos_of_pos ha)

private theorem smul_sphere_iff :
    a • x ∈ PDE.euclideanSphere 0 (a*r) ↔ x ∈ PDE.euclideanSphere 0 r := by
  change PDE.vecNormSq (a • x - 0) = (a*r)^2 ↔ PDE.vecNormSq (x-0) = r^2
  simp only [sub_zero, PDE.vecNormSq_smul, mul_pow]
  constructor
  · exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos ha))
  · intro h
    rw [h]

end

private theorem retraction_mem_inner_iff
    (Z₀ P : KineticPoint d) R hR
    δ hδ0 hδlt :
    innerRetraction Z₀ R hR δ hδ0 hδlt P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt ↔
      P ∈ forwardCylinder Z₀ R hR := by
  obtain ⟨hρ,_,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
  dsimp only at hr
  rw [mem_innerCylinder_iff, mem_forwardCylinder_iff, hr.1, hr.2.1, hr.2.2,
    smul_ball_iff _ _ _ hρ, smul_ball_iff _ _ _ (pow_pos hρ 3)]
  have hv : relativeVelocity Z₀ P ∈ PDE.euclideanBall 0 R ↔
      P.velocity ∈ PDE.euclideanBall Z₀.velocity R := by
    simp [relativeVelocity, PDE.euclideanBall, PDE.euclideanSqDist]
  rw [hv]
  constructor <;> rintro ⟨h1,h2,hv,hx⟩ <;> refine ⟨?_,?_,hv,hx⟩ <;>
    nlinarith [sq_pos_of_pos hρ]

section
variable (Z₀ : KineticPoint d)

/-- Retraction maps the original open cylinder onto the explicit inner cylinder. -/
theorem innerRetraction_image_forwardCylinder R hR
    δ hδ0 hδlt :
    innerRetraction Z₀ R hR δ hδ0 hδlt '' forwardCylinder Z₀ R hR =
      innerCylinder Z₀ R hR δ hδ0 hδlt := by
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (retraction_mem_inner_iff Z₀ Q R hR δ hδ0 hδlt).2 hQ
  · intro hP
    let e := innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt
    refine ⟨e.symm P,?_,e.apply_symm_apply P⟩
    apply (retraction_mem_inner_iff Z₀ (e.symm P) R hR δ hδ0 hδlt).1
    change e (e.symm P) ∈ _
    simpa using hP

/-- Retraction is onto on the closures. -/
theorem innerRetraction_image_closure R hR
    δ hδ0 hδlt :
    innerRetraction Z₀ R hR δ hδ0 hδlt '' closure (forwardCylinder Z₀ R hR) =
      closure (innerCylinder Z₀ R hR δ hδ0 hδlt) := by
  rw [← innerRetraction_image_forwardCylinder]
  exact (innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt).image_closure _

end

private theorem retraction_mem_exit_iff (Z₀ P : KineticPoint d) R hR
    δ hδ0 hδlt :
    innerRetraction Z₀ R hR δ hδ0 hδlt P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt ↔
      P ∈ exitBoundary Z₀ R hR := by
  obtain ⟨hρ,_,hs⟩ := innerRatio_spec R hR δ hδ0 hδlt
  have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
  dsimp only at hr
  rw [mem_innerExitBoundary_iff,mem_exitBoundary_iff]
  dsimp only
  rw [← innerRetraction_image_closure]
  have hi : innerRetraction Z₀ R hR δ hδ0 hδlt P ∈
      innerRetraction Z₀ R hR δ hδ0 hδlt '' closure (forwardCylinder Z₀ R hR) ↔
      P ∈ closure (forwardCylinder Z₀ R hR) :=
    (innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt).injective.mem_set_image
  rw [hi,hr.1,hr.2.1,hr.2.2,smul_sphere_iff _ _ _ hρ,
    smul_sphere_iff _ _ _ (pow_pos hρ 3)]
  have ht : Z₀.time+δ+innerRatio R hR δ hδ0 hδlt^2*(P.time-Z₀.time) =
      Z₀.time+R^2-δ ↔ P.time = Z₀.time+R^2 := by
    constructor <;> intro h <;> nlinarith [sq_pos_of_pos hρ]
  have hv : relativeVelocity Z₀ P ∈ PDE.euclideanSphere 0 R ↔
      P.velocity ∈ PDE.euclideanSphere Z₀.velocity R := by
    simp [relativeVelocity,PDE.euclideanSphere,PDE.euclideanSqDist]
  rw [ht,hv]
  have hd :
    PDE.vecDot (relativeVelocity Z₀ (innerRetraction Z₀ R hR δ hδ0 hδlt P))
      (relativePosition Z₀ (innerRetraction Z₀ R hR δ hδ0 hδlt P)) =
    innerRatio R hR δ hδ0 hδlt^4 *
      PDE.vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P) := by
    have hr := innerRetraction_relative Z₀ P R hR δ hδ0 hδlt
    rw [hr.2.1,hr.2.2]
    unfold PDE.vecDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  simp_all

/-- Retraction is onto on the exit boundaries, including grazing points. -/
theorem innerRetraction_image_exitBoundary
    (Z₀ : KineticPoint d) R hR
    δ hδ0 hδlt :
    innerRetraction Z₀ R hR δ hδ0 hδlt '' exitBoundary Z₀ R hR =
      innerExitBoundary Z₀ R hR δ hδ0 hδlt := by
  ext P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact (retraction_mem_exit_iff Z₀ Q R hR δ hδ0 hδlt).2 hQ
  · intro hP
    let e := innerRetractionHomeomorph Z₀ R hR δ hδ0 hδlt
    refine ⟨e.symm P,?_,e.apply_symm_apply P⟩
    apply (retraction_mem_exit_iff Z₀ (e.symm P) R hR δ hδ0 hδlt).1
    change e (e.symm P) ∈ _
    simpa using hP

end

/-! # Uniform convergence of the affine inner maps on fixed compact closures -/

/-- Exact epsilon formulation of uniform convergence on the original closure. -/
theorem innerRetraction_uniformly_to_identity {d}
    (Z₀ : KineticPoint d) R hR :
    ∀ ε, 0 < ε → ∃ η, 0 < η ∧
      ∀ δ hδ0 hδlt, δ < η →
        ∀ P ∈ closure (forwardCylinder Z₀ R hR),
          dist (innerRetraction Z₀ R hR δ hδ0 hδlt P) P < ε := by
  let f : ℝ → KineticPoint d → KineticPoint d := fun δ P =>
    let ρ := Real.sqrt (1 - 2 * δ / R ^ 2)
    let s := Z₀.time + δ + ρ ^ 2 * (P.time - Z₀.time)
    ⟨s, Z₀.position + (s - Z₀.time) • Z₀.velocity + ρ ^ 3 • relativePosition Z₀ P,
      Z₀.velocity + ρ • relativeVelocity Z₀ P⟩
  have hc : Continuous (Function.uncurry f) := by
    have ht : Continuous (fun q : ℝ × KineticPoint d => q.2.time) :=
      continuous_time.comp continuous_snd
    have hρ : Continuous (fun q : ℝ × KineticPoint d =>
        Real.sqrt (1 - 2 * q.1 / R^2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.mul continuous_fst).div_const _))
    have hs : Continuous (fun q : ℝ × KineticPoint d => Z₀.time + q.1 +
        (Real.sqrt (1 - 2 * q.1 / R^2))^2 * (q.2.time - Z₀.time)) :=
      (continuous_const.add continuous_fst).add
      ((hρ.pow 2).mul (ht.sub continuous_const))
    exact KineticPoint.continuous_mk hs
      ((continuous_const.add ((hs.sub continuous_const).smul continuous_const)).add
        ((hρ.pow 3).smul (((continuous_position.comp continuous_snd).sub continuous_const).sub
          ((ht.sub continuous_const).smul continuous_const))))
      (continuous_const.add (hρ.smul ((continuous_velocity.comp continuous_snd).sub continuous_const)))
  have h0 : ∀ P, f 0 P = P := by
    intro P
    ext i <;> simp [f, relativePosition, relativeVelocity] <;> ring
  intro ε hε
  obtain ⟨v,hv,he⟩ := (isCompact_closure_forwardCylinder Z₀ R hR).mem_uniformity_of_prod hc.continuousOn (mem_univ 0)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨η,hη,hηv⟩ := Metric.mem_nhds_iff.mp (by simpa using hv)
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  have he' := he δ (hηv (show δ ∈ Metric.ball 0 η by simpa [Real.dist_eq,abs_of_pos hδ0])) P hP
  rw [h0] at he'
  exact he'

/-! # The reflected affine maps used in the Borel-coefficient boundary passage -/

section
variable {d : ℕ}

section
variable (P₀ : KineticPoint d)

private theorem reflection_closure_backward R hR :
    kineticReflection '' closure (backwardCylinder P₀ R) =
      closure (forwardCylinder (kineticReflection P₀) R hR) := by
  rw [kineticReflection_image_closure,
    kineticReflection_image_backwardCylinder]

/-- Reflected retraction maps the original closure onto the inner backward closure. -/
theorem reflectedInnerRetraction_image_closure R hR
    δ hδ0 hδlt :
    reflectedInnerRetraction P₀ R hR δ hδ0 hδlt '' closure (backwardCylinder P₀ R) =
      closure (backwardCylinder
        ⟨P₀.time - δ, P₀.position - δ • P₀.velocity, P₀.velocity⟩
        (innerRatio R hR δ hδ0 hδlt * R)) := by
  change (kineticReflection ∘ (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt ∘
    kineticReflection)) '' _ = _
  simp [Function.comp_def]
  rw [← image_image,
    ← image_image (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt)
      kineticReflection, reflection_closure_backward P₀ R hR,
    innerRetraction_image_closure,kineticReflection_image_closure,
    kineticReflection_image_innerCylinder]

end

/-- Reflection preserves the existing product-metric distance, used only topologically. -/
theorem dist_kineticReflection (P Q : KineticPoint d) :
    dist (kineticReflection P) (kineticReflection Q) = dist P Q := by
  change dist (-P.time,(-P.position,P.velocity)) (-Q.time,(-Q.position,Q.velocity)) =
    dist (P.time,(P.position,P.velocity)) (Q.time,(Q.position,Q.velocity))
  simp [Prod.dist_eq, dist_neg_neg]

/-- Uniform convergence of reflected retractions on the original backward closure. -/
theorem reflectedInnerRetraction_uniformly_to_identity
    (P₀ : KineticPoint d) R hR :
    ∀ ε, 0 < ε → ∃ η, 0 < η ∧
      ∀ δ hδ0 hδlt, δ < η →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          dist (reflectedInnerRetraction P₀ R hR δ hδ0 hδlt P) P < ε := by
  intro ε hε
  obtain ⟨η,hη,he⟩ := innerRetraction_uniformly_to_identity (kineticReflection P₀) R hR ε hε
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  have h := he δ hδ0 hδlt hδη (kineticReflection P) (by
    rw [← reflection_closure_backward]
    exact mem_image_of_mem _ hP)
  have hd := dist_kineticReflection
    (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt (kineticReflection P))
    (kineticReflection P)
  rw [kineticReflection_involutive] at hd
  change dist (kineticReflection
    (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt (kineticReflection P))) P < ε
  rw [hd]
  exact h

end

end HypoellipticAleksandrov.KineticAleksandrov
