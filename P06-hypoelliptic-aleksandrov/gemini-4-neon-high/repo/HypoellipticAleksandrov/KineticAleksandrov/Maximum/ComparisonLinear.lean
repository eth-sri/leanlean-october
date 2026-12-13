module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import HypoellipticAleksandrov.Parabolic.Geometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE

section
open Set MeasureTheory HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder Matrix.Norms.Elementwise
section
variable {d : ℕ}

/-- The forward cylinder in physical `(s,X,v)` coordinates, with positive radius. -/
def forwardCylinder (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    Set (KineticPoint d) :=
  {P | Z₀.time < P.time ∧ P.time < Z₀.time + R ^ 2 ∧
    P.velocity ∈ euclideanBall Z₀.velocity R ∧
    relativePosition Z₀ P ∈ euclideanBall (0 : Vec d) (R ^ 3)}

/-- Complete literal membership characterization of the forward cylinder. -/
theorem mem_forwardCylinder_iff (Z₀ P : KineticPoint d)
    (R : ℝ) (hR : 0 < R) :
    P ∈ forwardCylinder Z₀ R hR ↔
      Z₀.time < P.time ∧ P.time < Z₀.time + R ^ 2 ∧
        P.velocity ∈ euclideanBall Z₀.velocity R ∧
        relativePosition Z₀ P ∈ euclideanBall (0 : Vec d) (R ^ 3) := Iff.rfl

/-- Terminal, velocity, and outgoing or grazing position faces of the forward cylinder. -/
def exitBoundary (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    Set (KineticPoint d) :=
  closure (forwardCylinder Z₀ R hR) ∩
    ({P | P.time = Z₀.time + R ^ 2} ∪
      {P | P.velocity ∈ euclideanSphere Z₀.velocity R} ∪
      {P | relativePosition Z₀ P ∈
          euclideanSphere (0 : Vec d) (R ^ 3) ∧
        0 ≤ vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P)})

/-- Complete face-by-face characterization of the exit boundary. -/
theorem mem_exitBoundary_iff (Z₀ P : KineticPoint d)
    (R : ℝ) (hR : 0 < R) :
    P ∈ exitBoundary Z₀ R hR ↔
      P ∈ closure (forwardCylinder Z₀ R hR) ∧
        (P.time = Z₀.time + R ^ 2 ∨
          P.velocity ∈ euclideanSphere Z₀.velocity R ∨
          (relativePosition Z₀ P ∈ euclideanSphere (0 : Vec d) (R ^ 3) ∧
            0 ≤ vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P))) := by
  simp only [exitBoundary, mem_inter_iff, mem_union, mem_ofPred_eq, or_assoc]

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
  kineticTimeDerivative U P + vecDot P.velocity (kineticPositionGradient U P) +
    matrixContraction (fullKineticCoefficientAt A P) (kineticVelocityHessian U P)

/-- Complete literal characterization of the general forward kinetic operator. -/
theorem forwardKineticOperator_apply (A : FullKineticCoefficient d)
    (U : KineticPoint d → ℝ) (P : KineticPoint d) :
    forwardKineticOperator A U P =
      kineticTimeDerivative U P + vecDot P.velocity (kineticPositionGradient U P) +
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
    relativeVelocity Z₀ P ∈ euclideanBall (0 : Vec d) (ρ * R) ∧
    relativePosition Z₀ P ∈ euclideanBall (0 : Vec d) (ρ ^ 3 * R ^ 3)}

/-- Complete membership characterization of the literal inner cylinder. -/
theorem mem_innerCylinder_iff (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt ↔
      Z₀.time + δ < P.time ∧ P.time < Z₀.time + R ^ 2 - δ ∧
        relativeVelocity Z₀ P ∈ euclideanBall (0 : Vec d)
          (innerRatio R hR δ hδ0 hδlt * R) ∧
        relativePosition Z₀ P ∈ euclideanBall (0 : Vec d)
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
      {P | relativeVelocity Z₀ P ∈ euclideanSphere (0 : Vec d) (ρ * R)} ∪
      {P | relativePosition Z₀ P ∈ euclideanSphere (0 : Vec d) (ρ ^ 3 * R ^ 3) ∧
        0 ≤ vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P)})

/-- Complete literal membership characterization of the inner exit boundary. -/
theorem mem_innerExitBoundary_iff
    (Z₀ P : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2) :
    P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt ↔
      let ρ := innerRatio R hR δ hδ0 hδlt
      P ∈ closure (innerCylinder Z₀ R hR δ hδ0 hδlt) ∧
        (P.time = Z₀.time + R ^ 2 - δ ∨
          relativeVelocity Z₀ P ∈ euclideanSphere (0 : Vec d) (ρ * R) ∨
          (relativePosition Z₀ P ∈ euclideanSphere (0 : Vec d)
            (ρ ^ 3 * R ^ 3) ∧
            0 ≤ vecDot (relativeVelocity Z₀ P) (relativePosition Z₀ P))) := by
  dsimp only [innerExitBoundary]
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, or_assoc]

/-- Literal conjugate reflection of the source affine inner retraction. -/
def reflectedInnerRetraction (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlt : δ < R ^ 2 / 2)
    (P : KineticPoint d) : KineticPoint d :=
  kineticReflection (innerRetraction (kineticReflection P₀) R hR δ hδ0 hδlt
    (kineticReflection P))
end

end

section
open MeasureTheory
/-- The real-valued seminorm formula for an a.e. nonnegative real source. -/
theorem abp_eLpNorm_toReal_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {g : E → ℝ} {p : ℝ} (hp : 0 < p)
    (hg : MemLp g (ENNReal.ofReal p) μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (eLpNorm g (ENNReal.ofReal p) μ).toReal = (∫ x, g x ^ p ∂μ) ^ (1 / p) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le]
  have hi : 0 ≤ ∫ x, ‖g x‖ ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _)]
  simp only [one_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [hnn] with x hx
  rw [Real.norm_of_nonneg hx]

/-- A positive Green density with its source norm bound gives the potential estimate. -/
theorem abp_potential_holder {E : Type*} [MeasurableSpace E]
    (μ Γ : Measure E) (G g : E → ℝ) {q p K : ℝ} (hpq : q.HolderConjugate p)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hΓ : Γ = μ.withDensity (fun x => ENNReal.ofReal (G x)))
    (hGq : MemLp G (ENNReal.ofReal q) μ) (hgp : MemLp g (ENNReal.ofReal p) μ)
    (hbound : (eLpNorm G (ENNReal.ofReal q) μ).toReal ≤ K) :
    ∫ x, g x ∂Γ ≤ K * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  rw [hΓ,integral_withDensity_eq_integral_toReal_smul (hG.ennreal_ofReal)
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

section
open MeasureTheory Filter
open scoped Topology
section
variable {E : Type*}

/-- Bounded nonnegative errors converging a.e. vanish in every finite real Lp norm. -/
theorem borel_bounded_error_norm_tendsto [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (e : ℕ → E → ℝ) (hm : ∀ j, AEStronglyMeasurable (e j) μ)
    (hnn : ∀ j, ∀ᵐ z ∂μ, 0 ≤ e j z)
    (hb : ∀ j, ∀ᵐ z ∂μ, e j z ≤ B)
    (hc : ∀ᵐ z ∂μ, Tendsto (fun j => e j z) atTop (𝓝 0)) :
    Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal) atTop (𝓝 0) := by
  have hmem j : MemLp (e j) (ENNReal.ofReal p) μ := by
    apply (memLp_const B).of_le (hm j)
    filter_upwards [hnn j,hb j] with z hz hzB
    simpa only [Real.norm_of_nonneg hz,Real.norm_of_nonneg hB] using hzB
  have hpower j : AEStronglyMeasurable (fun z => e j z ^ p) μ :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hm j)
  have hbound j : ∀ᵐ z ∂μ, ‖e j z ^ p‖ ≤ B ^ p := by
    filter_upwards [hnn j,hb j] with z hz hzB
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz _)]
    exact Real.rpow_le_rpow hz hzB hp.le
  have hconv : ∀ᵐ z ∂μ, Tendsto (fun j => e j z ^ p) atTop (𝓝 0) := by
    filter_upwards [hc] with z hz
    simpa only [Function.comp_def,Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hz
  have hi := tendsto_integral_of_dominated_convergence (fun _ : E => B ^ p)
    hpower (integrable_const _) hbound hconv
  simp only [integral_zero] at hi
  have hr := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0
  have ht := hr.comp hi
  simp only [Function.comp_def,Real.zero_rpow (by positivity : 1 / p ≠ 0)] at ht
  convert ht using 1
  funext j
  exact abp_eLpNorm_toReal_nonneg hp (hmem j) (hnn j)

/-- The Lp triangle inequality with finite real-valued norms. -/
theorem borel_real_norm_add_le [MeasurableSpace E] {μ : Measure E}
    {p : ℝ} (hp : 1 ≤ p) {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    (eLpNorm (f + g) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal +
      (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  have ht := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp) (f := f) (g := g))
  simpa only [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using ht

/-- Vanishing nonnegative error implies convergence of the actual perturbed source norms. -/
theorem borel_source_norm_tendsto [MeasurableSpace E] {μ : Measure E}
    {p : ℝ} (hp : 1 ≤ p) (F : E → ℝ) (G e : ℕ → E → ℝ)
    (hF : MemLp F (ENNReal.ofReal p) μ)
    (he : ∀ j, MemLp (e j) (ENNReal.ofReal p) μ)
    (hGm : ∀ j, AEStronglyMeasurable (G j) μ)
    (hFn : ∀ᵐ z ∂μ, 0 ≤ F z) (hGn : ∀ j, ∀ᵐ z ∂μ, 0 ≤ G j z)
    (hen : ∀ j, ∀ᵐ z ∂μ, 0 ≤ e j z)
    (hclose : ∀ j, ∀ᵐ z ∂μ, |G j z - F z| ≤ e j z)
    (ht : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun j => (eLpNorm (G j) (ENNReal.ofReal p) μ).toReal) atTop
      (𝓝 (eLpNorm F (ENNReal.ofReal p) μ).toReal) := by
  have hdom j : ∀ᵐ z ∂μ, ‖G j z‖ ≤ ‖(F + e j) z‖ := by
    filter_upwards [hFn,hGn j,hen j,hclose j] with z hFz hGz hez hcl
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hGz,Real.norm_of_nonneg (add_nonneg hFz hez)]
    have hab := (abs_le.mp hcl).2
    exact by linarith only [hab]
  have hGp j : MemLp (G j) (ENNReal.ofReal p) μ :=
    (hF.add (he j)).of_le (hGm j) (hdom j)
  have hu j : (eLpNorm (G j) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm F (ENNReal.ofReal p) μ).toReal +
      (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal := by
    apply (ENNReal.toReal_mono (hF.add (he j)).eLpNorm_ne_top
      (eLpNorm_mono_ae (hGm j) (hdom j))).trans
    exact borel_real_norm_add_le hp hF (he j)
  have hl j : (eLpNorm F (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (G j) (ENNReal.ofReal p) μ).toReal +
      (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal := by
    apply (ENNReal.toReal_mono ((hGp j).add (he j)).eLpNorm_ne_top
      (eLpNorm_mono_ae hF.aestronglyMeasurable ?_)).trans
    · exact borel_real_norm_add_le hp (hGp j) (he j)
    · filter_upwards [hFn,hGn j,hen j,hclose j] with z hFz hGz hez hcl
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg hFz,Real.norm_of_nonneg (add_nonneg hGz hez)]
      have hab := (abs_le.mp hcl).1
      linarith only [hab]
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := ht ε hε
  refine ⟨N,fun j hj => ?_⟩
  have hb := hN j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] at hb
  rw [Real.dist_eq]
  have ha : |(eLpNorm (G j) (ENNReal.ofReal p) μ).toReal -
      (eLpNorm F (ENNReal.ofReal p) μ).toReal| ≤
      (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal := by
    rw [abs_le]
    constructor <;> linarith only [hu j,hl j]
  exact ha.trans_lt hb
end

end

section
open MeasureTheory Filter Set
open scoped Topology
/-- Eventual a.e. coverage exhausts the nonnegative finite source norm. -/
theorem borel_indicator_norm_tendsto {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : ℝ} (hp : 0 < p) (F : E → ℝ) (hF : MemLp F (ENNReal.ofReal p) μ)
    (hnn : ∀ᵐ z ∂μ, 0 ≤ F z) (S : ℕ → Set E) (hS : ∀ j, MeasurableSet (S j))
    (hcover : ∀ᵐ z ∂μ, ∀ᶠ j in atTop, z ∈ S j) :
    Tendsto (fun j => (eLpNorm ((S j).indicator F) (ENNReal.ofReal p) μ).toReal)
      atTop (𝓝 (eLpNorm F (ENNReal.ofReal p) μ).toReal) := by
  let G := fun j => (S j).indicator F
  have hG j : MemLp (G j) (ENNReal.ofReal p) μ := hF.indicator (hS j)
  have hGn j : ∀ᵐ z ∂μ, 0 ≤ G j z := by
    filter_upwards [hnn] with z hz
    by_cases hs : z ∈ S j
    · simpa only [G,indicator_of_mem hs] using hz
    · simp only [G,indicator_of_notMem hs,le_refl]
  have hmeas j : AEStronglyMeasurable (fun z => ‖G j z‖ ^ p) μ :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hG j).aestronglyMeasurable.norm
  have hi : Integrable (fun z => ‖F z‖ ^ p) μ := by
    have ht := hF.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp.le] using ht
  have hb j : ∀ᵐ z ∂μ, ‖‖G j z‖ ^ p‖ ≤ ‖F z‖ ^ p := by
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    by_cases hs : z ∈ S j
    · simp only [G,indicator_of_mem hs,le_refl]
    · simp only [G,indicator_of_notMem hs,norm_zero,norm_nonneg]
  have hc : ∀ᵐ z ∂μ, Tendsto (fun j => ‖G j z‖ ^ p) atTop (𝓝 (‖F z‖ ^ p)) := by
    filter_upwards [hcover] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with j hj
    simp only [G,indicator_of_mem hj]
  have ht := tendsto_integral_of_dominated_convergence (fun z => ‖F z‖ ^ p)
    hmeas hi hb hc
  have hroot := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).continuousAt.tendsto.comp
    ht
  have heq j : (eLpNorm (G j) (ENNReal.ofReal p) μ).toReal =
      (∫ z, ‖G j z‖ ^ p ∂μ) ^ (1 / p) := by
    rw [abp_eLpNorm_toReal_nonneg hp (hG j) (hGn j)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hGn j] with z hz
    rw [Real.norm_of_nonneg hz]
  have heqF : (eLpNorm F (ENNReal.ofReal p) μ).toReal =
      (∫ z, ‖F z‖ ^ p ∂μ) ^ (1 / p) := by
    rw [abp_eLpNorm_toReal_nonneg hp hF hnn]
    congr 1
    apply integral_congr_ae
    filter_upwards [hnn] with z hz
    rw [Real.norm_of_nonneg hz]
  simpa only [Function.comp_def,← heq,← heqF,G] using hroot
end

section
open MeasureTheory
/-- Tonelli lifts every a.e. time--velocity assertion, with no position dependence. -/
theorem borel_timeVelocity_ae_lift {d : ℕ} {p : (ℝ × Vec d) → Prop}
    (hp : ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)), p z) :
    ∀ᵐ P ∂(volume : Measure (KineticPoint d)), p (P.time,P.velocity) := by
  have hproj : Measure.QuasiMeasurePreserving
      (Prod.fst : (ℝ × Vec d) × Vec d → ℝ × Vec d) volume volume :=
    Measure.quasiMeasurePreserving_fst
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × Vec d) × Vec d ≃ᵐ
        ℝ × (Vec d × Vec d)) volume volume := volume_preserving_prodAssoc
  have hswap : MeasurePreserving
      (fun z : ℝ × (Vec d × Vec d) => (z.1,z.2.2,z.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have hback := MeasurePreserving.symm MeasurableEquiv.prodAssoc hassoc
  have hp' := (hproj.comp (hback.comp hswap).quasiMeasurePreserving).ae hp
  exact (KineticPoint.measurePreserving_equivProd d).quasiMeasurePreserving.ae hp'
end

section
open HypoellipticAleksandrov.Parabolic Filter Set
open scoped Topology
section
variable {d : ℕ} (u : KineticPoint d → ℝ) (P : KineticPoint d)

/-- The position differential encoded by the existing classical gradient. -/
def comparisonPositionDifferential : Vec d →L[ℝ] ℝ :=
  ∑ i : Fin d, kineticPositionGradient u P i • ContinuousLinearMap.proj i

/-- The encoded differential agrees with the actual position-slice differential. -/
theorem comparisonPositionDifferential_eq_fderiv :
    comparisonPositionDifferential u P =
      fderiv ℝ (fun x => u ⟨P.time,x,P.velocity⟩) P.position := by
  ext v
  rw [fderiv_apply_eq_vecDot_classicalGradient]
  simp only [comparisonPositionDifferential, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    kineticPositionGradient, vecDot]

end

/-- Continuity of the existing position gradient implies continuity of its differential. -/
theorem continuousOn_comparisonPositionDifferential {d : ℕ}
    {u : KineticPoint d → ℝ} {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) :
    ContinuousOn (comparisonPositionDifferential u) D := by
  unfold comparisonPositionDifferential
  apply continuousOn_finsetSum
  intro i _
  exact ((continuous_apply i).comp_continuousOn
    hu.continuousOn_kineticPositionGradient).smul continuousOn_const

/-- Continuous partial derivatives give the derivative along physical free transport. -/
theorem hasDerivAt_freeTransport {d : ℕ} {D : Set (KineticPoint d)}
    (hD : IsOpen D) {u : KineticPoint d → ℝ} (hu : IsKineticC112On u D)
    {P : KineticPoint d} (hP : P ∈ D) :
    HasDerivAt (fun r : ℝ => u ⟨P.time + r,P.position + r • P.velocity,P.velocity⟩)
      (kineticTimeDerivative u P + vecDot P.velocity (kineticPositionGradient u P)) 0 := by
  let ι : ℝ × Vec d → KineticPoint d := fun z => ⟨z.1,z.2,P.velocity⟩
  have hι : Continuous ι :=
    KineticPoint.continuous_mk continuous_fst continuous_snd continuous_const
  have hev : ∀ᶠ z in 𝓝 (P.time,P.position), ι z ∈ D :=
    hι.continuousAt (hD.mem_nhds hP)
  let f : ℝ → Vec d → ℝ := fun s x => u ⟨s,x,P.velocity⟩
  let ft : ℝ → Vec d → ℝ →L[ℝ] ℝ := fun s x =>
    ContinuousLinearMap.toSpanSingleton ℝ (kineticTimeDerivative u ⟨s,x,P.velocity⟩)
  let fx : ℝ → Vec d → Vec d →L[ℝ] ℝ := fun s x =>
    comparisonPositionDifferential u ⟨s,x,P.velocity⟩
  have ht : ∀ᶠ z in 𝓝 (P.time,P.position), HasFDerivAt (f · z.2) (ft z.1 z.2) z.1 := by
    filter_upwards [hev] with z hz
    exact (hu.timeSlice_differentiableAt hz).hasDerivAt.hasFDerivAt
  have hx : ∀ᶠ z in 𝓝 (P.time,P.position), HasFDerivAt (f z.1 ·) (fx z.1 z.2) z.2 := by
    filter_upwards [hev] with z hz
    dsimp only [fx]
    rw [comparisonPositionDifferential_eq_fderiv]
    exact (hu.positionSlice_contDiffAt hz).differentiableAt (by norm_num) |>.hasFDerivAt
  have hiP : ι (P.time,P.position) = P := by cases P; rfl
  have hct : ContinuousAt (fun z : ℝ × Vec d => ft z.1 z.2) (P.time,P.position) := by
    have hc : ContinuousAt (kineticTimeDerivative u) (ι (P.time,P.position)) := by
      rw [hiP]
      exact hu.continuousOn_kineticTimeDerivative.continuousAt (hD.mem_nhds hP)
    have hcι : ContinuousAt (kineticTimeDerivative u ∘ ι) (P.time,P.position) :=
      hc.comp hι.continuousAt
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      hcι
  have hcx : ContinuousAt (fun z : ℝ × Vec d => fx z.1 z.2) (P.time,P.position) := by
    have hc : ContinuousAt (comparisonPositionDifferential u) (ι (P.time,P.position)) := by
      rw [hiP]
      exact (continuousOn_comparisonPositionDifferential hu).continuousAt (hD.mem_nhds hP)
    change ContinuousAt (comparisonPositionDifferential u ∘ ι) (P.time,P.position)
    exact hc.comp hι.continuousAt
  have hj := (hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := ft) (f₂ := fx)
    (u := (P.time,P.position)) ht hx hct hcx).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => (P.time + r,P.position + r • P.velocity))
      (1,P.velocity) 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id 0).const_add P.time).prodMk
        (((hasDerivAt_id 0).smul_const P.velocity).const_add P.position)
  have hj' := hj
  rw [show (P.time,P.position) =
    (P.time + 0,P.position + (0 : ℝ) • P.velocity) by simp only [add_zero,zero_smul]] at hj'
  have hc := hj'.comp_hasDerivAt 0 hline
  convert hc using 1
  · rfl
  · simp only [Function.HasUncurry.uncurry,id_eq,add_zero,zero_smul,
      ContinuousLinearMap.coprod_apply,
      ft,fx,ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    rw [comparisonPositionDifferential_eq_fderiv,
      fderiv_apply_eq_vecDot_classicalGradient, vecDot_comm]
    rfl
end

section
open HypoellipticAleksandrov.Parabolic Set
section
variable {d : ℕ} {u v : KineticPoint d → ℝ}

/-- Additivity of the kinetic time derivative under its slice differentiability. -/
theorem comparison_time_add {P : KineticPoint d}
    (hu : DifferentiableAt ℝ (fun t => u ⟨t,P.position,P.velocity⟩) P.time)
    (hv : DifferentiableAt ℝ (fun t => v ⟨t,P.position,P.velocity⟩) P.time) :
    kineticTimeDerivative (fun Q => u Q + v Q) P =
      kineticTimeDerivative u P + kineticTimeDerivative v P := deriv_add hu hv

/-- Additivity of the kinetic velocity Hessian with only velocity-slice regularity. -/
theorem comparison_hessian_add {P : KineticPoint d}
    (hu : ContDiffAt ℝ 2 (fun w => u ⟨P.time,P.position,w⟩) P.velocity)
    (hv : ContDiffAt ℝ 2 (fun w => v ⟨P.time,P.position,w⟩) P.velocity) :
    kineticVelocityHessian (fun Q => u Q + v Q) P =
      kineticVelocityHessian u P + kineticVelocityHessian v P := by
  simp only [kineticVelocityHessian_eq_sliceHessian]
  exact sliceHessian_add hu hv

/-- Sums preserve the exact anisotropic kinetic classical class. -/
theorem comparison_regular_add
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) (hv : IsKineticC112On v D) :
    IsKineticC112On (fun P => u P + v P) D := by
  refine ⟨hu.continuousOn.add hv.continuousOn,fun P hP =>
    (hu.timeSlice_differentiableAt hP).add (hv.timeSlice_differentiableAt hP),
    fun P hP => (hu.positionSlice_contDiffAt hP).add (hv.positionSlice_contDiffAt hP),
    fun P hP => (hu.velocitySlice_contDiffAt hP).add (hv.velocitySlice_contDiffAt hP),
    ?_,?_,?_,?_⟩
  · apply (hu.continuousOn_kineticTimeDerivative.add hv.continuousOn_kineticTimeDerivative).congr
    intro P hP
    exact (comparison_time_add (hu.timeSlice_differentiableAt hP)
      (hv.timeSlice_differentiableAt hP))
  · apply (hu.continuousOn_kineticPositionGradient.add
      hv.continuousOn_kineticPositionGradient).congr
    intro P hP
    exact (classicalGradient_add
      ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))
      ((hv.positionSlice_contDiffAt hP).differentiableAt (by norm_num)))
  · apply (hu.continuousOn_kineticVelocityGradient.add
      hv.continuousOn_kineticVelocityGradient).congr
    intro P hP
    exact (classicalGradient_add
      ((hu.velocitySlice_contDiffAt hP).differentiableAt (by norm_num))
      ((hv.velocitySlice_contDiffAt hP).differentiableAt (by norm_num)))
  · apply (hu.continuousOn_kineticVelocityHessian.add hv.continuousOn_kineticVelocityHessian).congr
    intro P hP
    exact (comparison_hessian_add (hu.velocitySlice_contDiffAt hP)
      (hv.velocitySlice_contDiffAt hP))

end

section
variable {d : ℕ}

/-- Scalar multiplication preserves the exact anisotropic kinetic classical class. -/
theorem comparison_regular_const_mul {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) (c : ℝ) :
    IsKineticC112On (fun P => c * u P) D := by
  refine ⟨continuousOn_const.mul hu.continuousOn,
    fun P hP => (hu.timeSlice_differentiableAt hP).const_mul c,
    fun P hP => contDiffAt_const.mul (hu.positionSlice_contDiffAt hP),
    fun P hP => contDiffAt_const.mul (hu.velocitySlice_contDiffAt hP),?_,?_,?_,?_⟩
  · apply ((continuousOn_const (c := c)).mul hu.continuousOn_kineticTimeDerivative).congr
    intro P hP
    exact (deriv_const_mul c (hu.timeSlice_differentiableAt hP))
  · apply ((continuousOn_const (c := c)).smul hu.continuousOn_kineticPositionGradient).congr
    intro P hP
    exact (classicalGradient_const_mul c
      ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num)))
  · apply ((continuousOn_const (c := c)).smul hu.continuousOn_kineticVelocityGradient).congr
    intro P hP
    exact (classicalGradient_const_mul c
      ((hu.velocitySlice_contDiffAt hP).differentiableAt (by norm_num)))
  · apply ((continuousOn_const (c := c)).smul hu.continuousOn_kineticVelocityHessian).congr
    intro P hP
    simp
    exact (sliceHessian_const_mul c (hu.velocitySlice_contDiffAt hP))

/-- The general forward operator is additive on its source classical class. -/
theorem comparison_forwardOperator_add {u v : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) (hv : IsKineticC112On v D)
    (A : FullKineticCoefficient d) {P : KineticPoint d} (hP : P ∈ D) :
    forwardKineticOperator A (fun Q => u Q + v Q) P =
      forwardKineticOperator A u P + forwardKineticOperator A v P := by
  rw [forwardKineticOperator_apply,
    comparison_time_add (hu.timeSlice_differentiableAt hP) (hv.timeSlice_differentiableAt hP),
    show kineticPositionGradient (fun Q => u Q + v Q) P =
      kineticPositionGradient u P + kineticPositionGradient v P from classicalGradient_add
        ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))
        ((hv.positionSlice_contDiffAt hP).differentiableAt (by norm_num)),
    comparison_hessian_add (hu.velocitySlice_contDiffAt hP) (hv.velocitySlice_contDiffAt hP)]
  simp only [HypoellipticAleksandrov.matrixContraction_add_right, vecDot, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, forwardKineticOperator_apply]
  ring

/-- The general forward operator is homogeneous on its source classical class. -/
theorem comparison_forwardOperator_const_mul {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) (c : ℝ)
    (A : FullKineticCoefficient d) {P : KineticPoint d} (hP : P ∈ D) :
    forwardKineticOperator A (fun Q => c * u Q) P = c * forwardKineticOperator A u P := by
  rw [forwardKineticOperator_apply,
    show kineticTimeDerivative (fun Q => c * u Q) P = c * kineticTimeDerivative u P from
      deriv_const_mul c (hu.timeSlice_differentiableAt hP),
    show kineticPositionGradient (fun Q => c * u Q) P = c • kineticPositionGradient u P from
      classicalGradient_const_mul c
        ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))]
  have hh : kineticVelocityHessian (fun Q => c * u Q) P = c • kineticVelocityHessian u P := by
    simp only [kineticVelocityHessian_eq_sliceHessian]
    exact sliceHessian_const_mul c (hu.velocitySlice_contDiffAt hP)
  rw [hh]
  simp only [HypoellipticAleksandrov.matrixContraction_smul_right, vecDot, Pi.smul_apply,
    smul_eq_mul, forwardKineticOperator_apply]
  rw [show (∑ i, P.velocity i * (c * kineticPositionGradient u P i)) =
    c * ∑ i, P.velocity i * kineticPositionGradient u P i by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  ring
end

end

end HypoellipticAleksandrov.KineticAleksandrov
