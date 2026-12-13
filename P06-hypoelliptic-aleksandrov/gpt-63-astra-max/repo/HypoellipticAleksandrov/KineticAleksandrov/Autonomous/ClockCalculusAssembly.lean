module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PairGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsGeometry
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import PDEFoundation.Sobolev.OneDimensional.SmoothTransport
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Literal autonomous scalar setting and one-sign velocity intervals

Source: Section 5, `s:autonomous#smooth-setting` and `e:intervals`.
The physical field order is `(s,X,v)`; clock points have field order `(sigma,z,y)`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

/-- The existing physical one-dimensional spacetime carrier. -/
abbrev Point := KineticPoint 1

/-- Smooth scalar coefficients with the source pointwise ellipticity bounds. -/
structure SmoothAutonomous (lam Lam : ℝ) where
  a : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a)
  bounds : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam

/-- A source velocity interval, with ordered finite endpoints. -/
structure Interval where
  lo : ℝ
  hi : ℝ
  ordered : lo < hi

/-- The open interval denoted by the endpoint data. -/
def Interval.carrier (H : Interval) : Set ℝ := Set.Ioo H.lo H.hi

/-- Clock data; the radius restriction is exactly that of `l:clock`. -/
structure Clock where
  vbar : ℝ
  r : ℝ
  nonzero : vbar ≠ 0
  positive : 0 < r
  radius : r ≤ (2 / 3 : ℝ) * |vbar|

/-- Closed core velocity interval. -/
def Clock.core (c : Clock) : Set ℝ :=
  Set.Icc (c.vbar - c.r / 4) (c.vbar + c.r / 4)

/-- Open entrance velocity interval. -/
def Clock.entrance (c : Clock) : Set ℝ :=
  Set.Ioo (c.vbar - c.r / 2) (c.vbar + c.r / 2)

/-- Open active velocity interval. -/
def Clock.active (c : Clock) : Set ℝ :=
  Set.Ioo (c.vbar - 3 * c.r / 4) (c.vbar + 3 * c.r / 4)

/-- Normalized active velocity interval. -/
def normalizedActive : Set ℝ := Set.Ioo (-3 / 4 : ℝ) (3 / 4)

/-- Lift the scalar autonomous coefficient to the full coefficient carrier. -/
def autonomousCoefficient (a : ℝ → ℝ → ℝ) : FullKineticCoefficient 1 :=
  fun _ x v _ _ => a (x 0) (v 0)

/-- Exchange physical position and velocity for the Section Two evolution carrier. -/
def evolutionCoefficient (a : ℝ → ℝ → ℝ) : FullKineticCoefficient 1 :=
  fun _ y z _ _ => a (z 0) (y 0)

/-- Source reflection of an autonomous coefficient. -/
def reflectedAutonomous (a : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x v => a (-x) v

/-- The scalar forward operator, retaining the kinetic derivative evaluators. -/
def forwardScalarOperator (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) : ℝ :=
  Parabolic.kineticTimeDerivative u p +
    p.velocity 0 * Parabolic.kineticPositionGradient u p 0 +
      a (p.position 0) (p.velocity 0) * Parabolic.kineticVelocityHessian u p 0 0

open MeasureTheory

/-! # The preliminary autonomous p-six hypothesis

This is exactly the statement body of PLAN-AUTONOMOUS section 62, not its proof.
-/

/-- The preliminary comparison constant is chosen before the coefficient and solution. -/
def SmoothAutonomousP6Statement (lam Lam : ℝ) : Prop :=
  ∃ C_A : ℝ, 0 < C_A ∧ ∀ (A : SmoothAutonomous lam Lam)
    (O : Set Point) (_hO : IsOpen O) (u : Point → ℝ),
    Parabolic.IsKineticC112On u O →
    (∀ᵐ p ∂volume.restrict O, autonomousScalarOperator A.a u p = 0) →
    Holder.IsAdmissibleSolution (autonomousCoefficient A.a) O 6 C_A u

open HypoellipticAleksandrov.Parabolic

/-! # Scalar/full operator and autonomous reflection identities -/

section
variable (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point)

/-- The full backward operator is the autonomous scalar operator in dimension one. -/
theorem backwardOperator_autonomous :
    backwardOperator (autonomousCoefficient a) u p = autonomousScalarOperator a u p := by
  simp [backwardOperator, autonomousScalarOperator, autonomousCoefficient,
    fullKineticCoefficientAt, matrixContraction, PDE.vecDot, Fin.sum_univ_one]

/-- The full forward operator agrees with the scalar forward evaluator. -/
theorem forwardOperator_autonomous :
    forwardKineticOperator (autonomousCoefficient a) u p = forwardScalarOperator a u p := by
  simp [forwardKineticOperator, forwardScalarOperator, autonomousCoefficient,
    fullKineticCoefficientAt, matrixContraction, PDE.vecDot, Fin.sum_univ_one]

/-- The source reflection converts the autonomous backward equation to its forward equation. -/
theorem autonomousScalarOperator_reflection :
    forwardScalarOperator (reflectedAutonomous a) (u ∘ kineticReflection) p =
      -autonomousScalarOperator a u (kineticReflection p) := by
  rw [forwardScalarOperator, autonomousScalarOperator, kineticTimeDerivative_reflection,
    kineticPositionGradient_reflection, kineticVelocityHessian_reflection]
  simp only [reflectedAutonomous, kineticReflection, Pi.neg_apply]
  ring

end

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

/-- Reflection preserves the scalar pointwise coefficient bounds. -/
theorem reflectedAutonomous_bounds :
    ∀ x v, lam ≤ reflectedAutonomous A.a x v ∧ reflectedAutonomous A.a x v ≤ Lam := fun x v => A.bounds (-x) v

/-- Reflection preserves genuine C-infinity smoothness of the scalar coefficient. -/
theorem reflectedAutonomous_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (reflectedAutonomous A.a)) := A.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd)

end

/-! # Total scalar derivative bridges for the one-dimensional kinetic carrier -/

/-- The unique native coordinate direction agrees with scalar differentiation,
including Mathlib's total derivative convention at nonsmooth points. -/
theorem scalar_deriv_eq_native (f : PDE.Vec 1 → ℝ) v :
    deriv (fun t => f (fun _ => t)) (v 0) = (fderiv ℝ f v) (PDE.basisVec 0) := by
  have he := congrArg (· 1)
    (PDE.scalarToVecOneContinuousLinearEquiv.comp_right_fderiv
      (f := f) (x := v 0))
  have h1 : (PDE.scalarToVecOneContinuousLinearEquiv : ℝ →L[ℝ] PDE.Vec 1) 1 =
      PDE.basisVec 0 := PDE.scalarToVecOneContinuousLinearEquiv_one
  have hv : PDE.scalarToVecOneContinuousLinearEquiv (v 0) = v := by
    ext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  rw [ContinuousLinearMap.comp_apply, h1, hv] at he
  exact he

section
variable (u : Point → ℝ) (p : Point)

/-- Native position differentiation is the scalar position derivative. -/
theorem kineticPositionGradient_scalar :
    kineticPositionGradient u p 0 =
      deriv (fun x => u ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) := (scalar_deriv_eq_native (u ⟨p.time, ·, p.velocity⟩) p.position).symm

/-- Native velocity differentiation is the scalar velocity derivative. -/
theorem kineticVelocityGradient_scalar :
    kineticVelocityGradient u p 0 =
      deriv (fun v => u ⟨p.time, p.position, fun _ => v⟩) (p.velocity 0) := (scalar_deriv_eq_native (u ⟨p.time, p.position, ·⟩) p.velocity).symm

/-- The native velocity Hessian is the second scalar velocity derivative. -/
theorem kineticVelocityHessian_scalar :
    kineticVelocityHessian u p 0 0 =
      deriv (deriv (fun v => u ⟨p.time, p.position, fun _ => v⟩)) (p.velocity 0) := by
  let g :=
    fun v => kineticVelocityGradient u ⟨p.time, p.position, v⟩
  have hg := by
    funext t
    exact kineticVelocityGradient_scalar u ⟨p.time, p.position, fun _ => t⟩
  have he := scalar_deriv_eq_native (g · 0) p.velocity
  rw [hg] at he
  have hi : (fderiv ℝ (g · 0) p.velocity) (PDE.basisVec 0) =
      (fderiv ℝ g p.velocity (PDE.basisVec 0)) 0 := by
    let E := PDE.scalarToVecOneContinuousLinearEquiv.symm
    change (fderiv ℝ (E ∘ g) p.velocity) (PDE.basisVec 0) = _
    rw [E.comp_fderiv]
    rfl
  exact hi.symm.trans he.symm

end

/-! # Exact cutoff errors for the physical kinetic operator

The position and velocity cutoffs are separate scalar functions. The product
identity contains no derivative of the coefficient field.
-/

/-- Product of scalar position and velocity cutoffs with a physical test function. -/
def spatialCutoffTest (chi psi : ℝ → ℝ) (phi : Point → ℝ) (p : Point) : ℝ :=
  chi (p.position 0)*psi (p.velocity 0)*phi p

/-- Scalar second-derivative Leibniz rule for C² factors. -/
theorem second_deriv_product (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) v :
    deriv (deriv (fun w => f w*g w)) v =
      deriv (deriv f) v*g v+2*deriv f v*deriv g v+f v*deriv (deriv g) v := by
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  have heq : deriv (fun w => f w*g w) =
      fun w => deriv f w*g w+f w*deriv g w := by
    funext w
    exact deriv_fun_mul (hd w) (he w)
  have h₁ : DifferentiableAt ℝ (fun w => deriv f w*g w) v :=
    (hf.differentiable_deriv_two v).mul (he v)
  have h₂ : DifferentiableAt ℝ (fun w => f w*deriv g w) v :=
    (hd v).mul (hg.differentiable_deriv_two v)
  rw [heq, deriv_fun_add h₁ h₂,
    deriv_fun_mul (hf.differentiable_deriv_two v) (he v),
    deriv_fun_mul (hd v) (hg.differentiable_deriv_two v)]
  ring

/-- Exact physical cutoff product rule, with only the actual slice regularity. -/
theorem spatialCutoffTest_operator a chi psi
    (hchi : ContDiff ℝ 2 chi) (hpsi : ContDiff ℝ 2 psi)
    phi p
    (ht : DifferentiableAt ℝ (fun t => phi ⟨t, p.position, p.velocity⟩) p.time)
    (hx : DifferentiableAt ℝ (fun x => phi ⟨p.time, fun _ => x, p.velocity⟩)
      (p.position 0))
    (hv : ContDiff ℝ 2 (fun v => phi ⟨p.time, p.position, fun _ => v⟩)) :
    forwardScalarOperator a (spatialCutoffTest chi psi phi) p =
      chi (p.position 0)*psi (p.velocity 0)*forwardScalarOperator a phi p+
      p.velocity 0*deriv chi (p.position 0)*psi (p.velocity 0)*phi p+
      a (p.position 0) (p.velocity 0)*chi (p.position 0)*
        deriv (deriv psi) (p.velocity 0)*phi p+
      2*a (p.position 0) (p.velocity 0)*chi (p.position 0)*deriv psi (p.velocity 0)*
        kineticVelocityGradient phi p 0 := by
  have hc := hchi.differentiable (by norm_num)
  have htime : kineticTimeDerivative (spatialCutoffTest chi psi phi) p =
      chi (p.position 0)*psi (p.velocity 0)*kineticTimeDerivative phi p := by
    change deriv (fun t => chi (p.position 0)*psi (p.velocity 0)*
      phi ⟨t, p.position, p.velocity⟩) p.time = _
    exact deriv_const_mul _ ht
  have hposition : kineticPositionGradient (spatialCutoffTest chi psi phi) p 0 =
      deriv chi (p.position 0)*psi (p.velocity 0)*phi p+
        chi (p.position 0)*psi (p.velocity 0)*kineticPositionGradient phi p 0 := by
    rw [kineticPositionGradient_scalar, kineticPositionGradient_scalar]
    change deriv (fun x => chi x*psi (p.velocity 0)*
      phi ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) = _
    rw [deriv_fun_mul ((hc _).mul_const _) hx, deriv_mul_const (hc _) _]
    have he : phi ⟨p.time, fun _ => p.position 0, p.velocity⟩ = phi p := by
      congr 1
      ext i
      · rfl
      · rw [Fin.eq_zero i]
      · rfl
    rw [he]
  have hvelocity : kineticVelocityHessian (spatialCutoffTest chi psi phi) p 0 0 =
      chi (p.position 0)*
        (deriv (deriv psi) (p.velocity 0)*phi p+
          2*deriv psi (p.velocity 0)*kineticVelocityGradient phi p 0+
          psi (p.velocity 0)*kineticVelocityHessian phi p 0 0) := by
    rw [kineticVelocityHessian_scalar, kineticVelocityHessian_scalar,
      kineticVelocityGradient_scalar]
    have he : (fun v => spatialCutoffTest chi psi phi
        ⟨p.time, p.position, fun _ => v⟩) =
        fun v => chi (p.position 0)*(psi v*phi ⟨p.time, p.position, fun _ => v⟩) := by
      funext v
      dsimp [spatialCutoffTest]
      ring
    rw [he, deriv_const_mul_field', deriv_const_mul_field,
      second_deriv_product psi _ hpsi hv]
    have he' : phi ⟨p.time, p.position, fun _ => p.velocity 0⟩ = phi p := by
      congr 1
      ext i
      · rfl
      · rfl
      · rw [Fin.eq_zero i]
    rw [he']
  dsimp [forwardScalarOperator]
  rw [htime, hposition, hvelocity]
  ring

/-! # Pointwise quantitative bounds on the genuine cutoff product error

These lemmas isolate the spatial and velocity derivative scales and require no
coefficient derivatives. They are estimates on cutoffs, not a singular Green function.
-/

/-- Bound the three product-error terms from scalar cutoff and barrier bounds. -/
theorem cutoff_error_abs_le (a Lam v chi psi dx dv dvv phi phiv DX DV DVV B0 B1 : ℝ)
    (ha : 0 ≤ a) (haL : a ≤ Lam) (hc : |chi| ≤ 1) (hp : |psi| ≤ 1)
    (hx : |dx| ≤ DX) (hv : |dv| ≤ DV) (hvv : |dvv| ≤ DVV)
    (hb : |phi| ≤ B0) (hbv : |phiv| ≤ B1) :
    |v*dx*psi*phi+a*chi*dvv*phi+2*a*chi*dv*phiv| ≤
      |v| *DX*B0+Lam*DVV*B0+2*Lam*DV*B1 := by
  have hDX := (abs_nonneg dx).trans hx
  have hDV := (abs_nonneg dv).trans hv
  have hDVV := (abs_nonneg dvv).trans hvv
  have hB0 := (abs_nonneg phi).trans hb
  have hLam := ha.trans haL
  have ha' : |a| ≤ Lam := by rwa [abs_of_nonneg]
  have h₁ : |v*dx*psi*phi| ≤ |v| *DX*B0 := by
    simp [abs_mul]
    calc
      _ ≤ |v| *DX*1*B0 := by gcongr
      _ = _ := by ring
  have h₂ : |a*chi*dvv*phi| ≤ Lam*DVV*B0 := by
    simp [abs_mul]
    calc
      _ ≤ Lam*1*DVV*B0 := by gcongr
      _ = _ := by ring
  have h₃ : |2*a*chi*dv*phiv| ≤ 2*Lam*DV*B1 := by
    simp
    calc
      _ ≤ 2*Lam*1*DV*B1 := by gcongr
      _ = _ := by ring
  linarith only [(abs_add_le (v*dx*psi*phi+a*chi*dvv*phi) (2*a*chi*dv*phiv)).trans
    (add_le_add (abs_add_le _ _) le_rfl), h₁, h₂, h₃]

/-! # Anisotropic cutoff scales

A position cutoff uses radius R³ and a velocity cutoff radius R. Their actual
first and second derivatives provide the R⁻³, R⁻¹ and R⁻² Green error scales.
-/

/-- Rescale a scalar cutoff by its physical radius. -/
def scaledScalarCutoff (chi : ℝ → ℝ) (R : ℝ) : ℝ → ℝ := fun s => chi (s/R)

section
variable (chi : ℝ → ℝ) (hchi : ContDiff ℝ 2 chi)
include hchi

/-- The first derivative has the exact inverse-radius factor. -/
theorem scaledScalarCutoff_deriv
    R s :
    deriv (scaledScalarCutoff chi R) s = deriv chi (s/R)/R := by
  change deriv (chi ∘ (·/R)) s = _
  simpa [id_eq, one_div, div_eq_mul_inv, one_mul] using (((hchi.differentiable (by norm_num) (s/R)).hasDerivAt).comp s ((hasDerivAt_id s).div_const R)).deriv

/-- The second derivative has the exact inverse-square radius factor. -/
theorem scaledScalarCutoff_second_deriv
    {R} (hR : R ≠ 0) s :
    deriv (deriv (scaledScalarCutoff chi R)) s = deriv (deriv chi) (s/R)/R^2 := by
  have he := by
    funext t
    exact scaledScalarCutoff_deriv chi hchi R t
  rw [he]
  have hc := (hchi.differentiable_deriv_two (s/R)).hasDerivAt
  have hs := (hasDerivAt_id s).div_const R
  have hd := by
    simpa only [Function.comp_def, id_eq] using ((hc.comp s hs).div_const R).deriv
  rw [hd]
  field_simp

/-- Uniform first-derivative bounds acquire one inverse-radius factor. -/
theorem scaledScalarCutoff_deriv_bound
    {R} (hR : 0 < R) C (hC : ∀ s, |deriv chi s| ≤ C) s :
    |deriv (scaledScalarCutoff chi R) s| ≤ C/R := by
  rw [scaledScalarCutoff_deriv chi hchi, abs_div, abs_of_pos hR]
  bound

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory
open scoped Classical

/-! # Literal alternating entrance and exit recursion

Index zero represents the source's first entrance measure. The measure sum includes
this initial visit once. The kernels are the Borel exit families consumed from AU-06;
this module makes no assertion that a finite-union exit family has been constructed.
-/

/-- Internal velocity boundary in the literal open physical time slab. -/
def visitBoundary (s T : ℝ) (I J : Interval) : Set Point :=
  {p | s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier I.carrier ∩ J.carrier}

/-- The internal boundary is measurable in physical coordinates. -/
theorem measurableSet_visitBoundary s T I J :
    MeasurableSet (visitBoundary s T I J) := by
  have ht : MeasurableSet {p : Point | p.time ∈ Ioo s T} :=
    isOpen_Ioo.measurableSet.preimage continuous_time.measurable
  have hv : MeasurableSet {p : Point | p.velocity 0 ∈ frontier I.carrier ∩ J.carrier} :=
    (isClosed_frontier.measurableSet.inter isOpen_Ioo.measurableSet).preimage
      ((continuous_apply 0).comp continuous_velocity).measurable
  convert ht.inter hv using 1
  ext p
  simp [visitBoundary, mem_inter_iff, mem_ofPred_eq, mem_Ioo, and_assoc]

/-- Initial entrance, including the initial point exactly when it is already in the interval. -/
def visitInitial (P : Point) (I : Interval) (Sin : Set Point)
    (exitWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then Measure.dirac P
  else (exitWaiting P).restrict Sin

/-- Entrance measures, with index zero denoting the source's first visit. -/
def visitGamma (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point) : ℕ → Measure Point
  | 0 => visitInitial P I Sin exitWaiting
  | n + 1 => (exitWaiting ∘ₘ ((exitActive ∘ₘ
      visitGamma P I Sin Sout exitActive exitWaiting n).restrict Sout)).restrict Sin

/-- Exit from the active domain onto the internal outgoing face. -/
def visitBeta (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point) (n : ℕ) : Measure Point :=
  (exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict Sout

/-- Every entrance is finite when both consumed exit kernels are finite. -/
instance visitGamma_isFiniteMeasure (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point)
    [IsFiniteKernel exitActive] [IsFiniteKernel exitWaiting] (n : ℕ) :
    IsFiniteMeasure (visitGamma P I Sin Sout exitActive exitWaiting n) := by
  induction n with
  | zero =>
    dsimp only [visitGamma, visitInitial]
    split <;> infer_instance
  | succ n ih =>
    dsimp only [visitGamma]
    infer_instance

/-- Every active outgoing measure is finite. -/
instance visitBeta_isFiniteMeasure (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point)
    [IsFiniteKernel exitActive] [IsFiniteKernel exitWaiting] (n : ℕ) :
    IsFiniteMeasure (visitBeta P I Sin Sout exitActive exitWaiting n) := by
  dsimp only [visitBeta]
  infer_instance

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

/-! # The literal position clock and its inverse

The clock uses the existing kinetic carrier in the order `(sigma,z,y)`.
-/

/-- The position clock of `e:clock`. -/
def Clock.map (c : Clock) (e p : Point) : Point :=
  ⟨(p.position 0 - e.position 0) / (c.vbar * c.r ^ 2),
    fun _ => (p.position 0 - e.position 0 - c.vbar * (p.time - e.time)) / c.r ^ 3,
    fun _ => (p.velocity 0 - c.vbar) / c.r⟩

/-- The literal inverse position clock of `e:clock-inverse`. -/
def Clock.inverse (c : Clock) (e p : Point) : Point :=
  ⟨e.time + c.r ^ 2 * p.time - c.r ^ 3 / c.vbar * p.position 0,
    fun _ => e.position 0 + c.vbar * c.r ^ 2 * p.time,
    fun _ => c.vbar + c.r * p.velocity 0⟩

section
variable (c : Clock)

/-- Applying the inverse after the clock recovers the physical point. -/
theorem Clock.inverse_map e p : c.inverse e (c.map e p) = p := by
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  ext i
  · simp [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi := Fin.eq_zero i
    subst i
    simp [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi := Fin.eq_zero i
    subst i
    simp [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring

/-- Applying the clock after its inverse recovers the normalized point. -/
theorem Clock.map_inverse e p : c.map e (c.inverse e p) = p := by
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  ext i
  · simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi := Fin.eq_zero i
    subst i
    simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi := Fin.eq_zero i
    subst i
    simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring

end

/-- The clock is a global equivalence; its strip restriction is supplied below. -/
def Clock.equiv (c : Clock) (e : Point) : Point ≃ Point where
  toFun := c.map e
  invFun := c.inverse e
  left_inv := c.inverse_map e
  right_inv := c.map_inverse e

section
variable (c : Clock)

/-- Active velocity membership is exactly normalized active velocity membership. -/
theorem Clock.mem_active_iff v :
    v ∈ c.active ↔ (v - c.vbar) / c.r ∈ normalizedActive := by
  simp [normalizedActive]
  rw [lt_div_iff₀ c.positive, div_lt_iff₀ c.positive]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

section
variable {v : ℝ} (hv : v ∈ c.active)
include hv

/-- Velocity in the active interval differs from the centre by less than half its size. -/
theorem Clock.active_distance :
    |v - c.vbar| < |c.vbar| / 2 := by
  have hh : |v - c.vbar| < 3 * c.r / 4 := by
    rw [abs_lt]
    exact ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
  linarith only [hh, c.radius]

/-- The two source absolute-velocity bounds on the active interval. -/
theorem Clock.active_abs_bounds :
    |c.vbar| / 2 ≤ |v| ∧ |v| ≤ 3 * |c.vbar| / 2 := by
  have hd := c.active_distance hv
  have h1 := abs_sub_abs_le_abs_sub c.vbar v
  have ht := abs_add_le (v - c.vbar) c.vbar
  rw [sub_add_cancel] at ht
  grind

end

/-- The affine clock is continuous for the existing physical topology. -/
theorem Clock.continuous_map e : Continuous (c.map e) := by
  have hx : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  exact KineticPoint.continuous_mk
    ((hx.sub continuous_const).div_const _)
    (continuous_pi fun _ =>
      ((hx.sub continuous_const).sub (continuous_const.mul
        (continuous_time.sub continuous_const))).div_const _)
    (continuous_pi fun _ => (((continuous_apply 0).comp continuous_velocity).sub continuous_const).div_const _)

/-- The inverse affine clock is continuous too. -/
theorem Clock.continuous_inverse e : Continuous (c.inverse e) := KineticPoint.continuous_mk
    ((continuous_const.add (continuous_const.mul continuous_time)).sub
      (continuous_const.mul ((continuous_apply 0).comp continuous_position)))
    (continuous_pi fun _ => continuous_const.add (continuous_const.mul continuous_time))
    (continuous_pi fun _ => continuous_const.add (continuous_const.mul
      ((continuous_apply 0).comp continuous_velocity)))

end

/-- The clock homeomorphism uses the same maps as the algebraic inverse theorem. -/
def Clock.homeomorph (c : Clock) (e : Point) : Point ≃ₜ Point where
  toEquiv := c.equiv e
  continuous_toFun := c.continuous_map e
  continuous_invFun := c.continuous_inverse e

open MeasureTheory

/-! # Affine clock Jacobian in scalar coordinates

Scalar coordinates use Mathlib's native `Fin 3 → ℝ`, in the order `(sigma,z,y)`
for inputs of the inverse and `(s,X,v)` for its outputs.
-/

/-- Physical scalar coordinates on the existing kinetic point carrier. -/
def scalarCoordinates (p : Point) : Fin 3 → ℝ := ![p.time, p.position 0, p.velocity 0]

/-- Reconstruct a kinetic point from scalar coordinates. -/
def scalarPoint (p : Fin 3 → ℝ) : Point := ⟨p 0, fun _ => p 1, fun _ => p 2⟩

/-- Scalar coordinates retain all information on the one-dimensional kinetic carrier. -/
theorem scalarPoint_coordinates p : scalarPoint (scalarCoordinates p) = p := by
  ext i
  · rfl
  · have hi := Fin.eq_zero i
    subst i
    rfl
  · have hi := Fin.eq_zero i
    subst i
    rfl

/-- The coordinate reconstruction is an inverse in the other direction as well. -/
theorem scalarCoordinates_point p : scalarCoordinates (scalarPoint p) = p := by
  ext i
  fin_cases i <;> rfl

/-- The actual matrix of the inverse clock's linear part. -/
def Clock.inverseMatrix (c : Clock) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c.r ^ 2, -(c.r ^ 3 / c.vbar), 0;
    c.vbar * c.r ^ 2, 0, 0;
    0, 0, c.r]

/-- The inverse clock written on native scalar coordinates. -/
def Clock.inverseCoordinates (c : Clock) (e : Point) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  scalarCoordinates (c.inverse e (scalarPoint q))

section
variable (c : Clock)

/-- Its linear part plus its physical starting-point translation is exactly the inverse clock. -/
theorem Clock.inverseCoordinates_eq e q :
    c.inverseCoordinates e q = c.inverseMatrix.mulVec q + ![e.time, e.position 0, c.vbar] := by
  ext i
  fin_cases i <;>
    simp [Clock.inverseCoordinates, Clock.inverseMatrix, Clock.inverse,
      scalarCoordinates, scalarPoint, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The inverse clock determinant is positive and equals the source factor `r^6`. -/
theorem Clock.det_inverseMatrix : c.inverseMatrix.det = c.r ^ 6 := by
  simp [Clock.inverseMatrix, Matrix.det_fin_three]
  field_simp [c.nonzero]

/-- The absolute Jacobian of the inverse is exactly the source normalization. -/
theorem Clock.abs_det_inverseMatrix : |c.inverseMatrix.det| = c.r ^ 6 := by
  rw [c.det_inverseMatrix, abs_of_nonneg (pow_nonneg c.positive.le 6)]

/-- In scalar coordinates, the inverse clock pushes volume to `r^(-6)` times volume. -/
theorem Clock.map_inverseCoordinates_volume e :
    Measure.map (c.inverseCoordinates e) volume =
      ENNReal.ofReal ((c.r ^ 6)⁻¹) • volume := by
  have hdet : c.inverseMatrix.det ≠ 0 := by
    rw [c.det_inverseMatrix]
    exact pow_ne_zero _ (ne_of_gt c.positive)
  have heq : c.inverseCoordinates e =
      (· + ![e.time, e.position 0, c.vbar]) ∘
        Matrix.toLin' c.inverseMatrix := by
    funext q
    exact c.inverseCoordinates_eq e q
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop),
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Measure.map_smul _ (by fun_prop),
    map_add_right_eq_self]
  rw [abs_inv, c.abs_det_inverseMatrix]

end

/-- The literal scalar-coordinate measurable equivalence. -/
def scalarMeasurableEquiv : Point ≃ᵐ (Fin 3 → ℝ) where
  toFun := scalarCoordinates
  invFun := scalarPoint
  left_inv := scalarPoint_coordinates
  right_inv := scalarCoordinates_point
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact continuous_time.measurable
    · exact (continuous_apply 0 |>.comp continuous_position).measurable
    · exact (continuous_apply 0 |>.comp continuous_velocity).measurable
  measurable_invFun := by
    change Measurable ((KineticPoint.equivProd 1).symm ∘
      fun p : Fin 3 → ℝ => (p 0, (fun _ => p 1, fun _ => p 2)))
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_pi_apply 0).prodMk
        ((Measurable.of_eval fun _ => measurable_pi_apply 1).prodMk
          (Measurable.of_eval fun _ => measurable_pi_apply 2)))

/-- The scalar coordinates preserve the source product volume without any factor. -/
theorem scalarCoordinates_volumePreserving :
    MeasurePreserving scalarMeasurableEquiv volume volume := by
  have hm := ((volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm).comp (((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ => ℝ)).symm).comp (((MeasurePreserving.id (volume : Measure ℝ)).prod (PDE.volumePreserving_vecOneEquivReal.prod
    PDE.volumePreserving_vecOneEquivReal)).comp (KineticPoint.measurePreserving_equivProd 1)))
  apply hm.congr scalarMeasurableEquiv.measurable
  apply Filter.Eventually.of_forall
  intro p
  ext i
  fin_cases i <;> rfl

/-- The inverse clock rescales the actual kinetic volume, not a replacement measure. -/
theorem Clock.map_inverse_volume (c : Clock) e :
    Measure.map (c.inverse e) volume = ENNReal.ofReal ((c.r ^ 6)⁻¹) •
      volume := by
  have heq : c.inverse e = scalarPoint ∘ c.inverseCoordinates e ∘ scalarCoordinates := rfl
  have hc : Measurable scalarCoordinates := scalarMeasurableEquiv.measurable
  have hp : Measurable scalarPoint := scalarMeasurableEquiv.symm.measurable
  have hi : Measurable (c.inverseCoordinates e) := by
    rw [show c.inverseCoordinates e = fun p =>
      Matrix.toLin' c.inverseMatrix p + ![e.time, e.position 0, c.vbar] from
        funext (c.inverseCoordinates_eq e)]
    fun_prop
  have hm : Measure.map scalarCoordinates volume = volume :=
    scalarCoordinates_volumePreserving.map_eq
  rw [heq, ← Measure.map_map hp (hi.comp hc), ← Measure.map_map hi hc,
    hm, c.map_inverseCoordinates_volume,
    Measure.map_smul _ hp.aemeasurable]
  exact congrArg (ENNReal.ofReal ((c.r ^ 6)⁻¹) • ·) (scalarCoordinates_volumePreserving.symm).map_eq

/-- The forward clock in the same native scalar coordinates as its inverse. -/
def Clock.mapCoordinates (c : Clock) (e : Point) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  scalarCoordinates (c.map e (scalarPoint q))

/-- Smoothness of the global forward coordinate map. -/
theorem Clock.mapCoordinates_smooth (c : Clock) e :
    ContDiff ℝ (⊤ : ℕ∞) (c.mapCoordinates e) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;>
    dsimp [Clock.mapCoordinates, Clock.map, scalarCoordinates, scalarPoint] <;> fun_prop

/-! # Literal clock coefficients and their local calculus

The coefficient formulas are asserted on `|y| < 1`; no global ellipticity is
claimed for the raw total division formulas outside that source region.
-/

/-- The normalized autonomous diffusion, independent of the old time coordinate `z`. -/
def Clock.diffusion (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) (s y : ℝ) : ℝ :=
  |c.vbar| * a (e.position 0 + c.vbar * c.r ^ 2 * s) (c.vbar + c.r * y) /
    |c.vbar + c.r * y|

/-- The normalized transport drift from `e:clock-coefficients`. -/
def Clock.drift (c : Clock) (y : ℝ) : ℝ := |c.vbar| * y / |c.vbar + c.r * y|

section
variable (c : Clock) {y : ℝ} (hy : |y| < 1)
include hy

/-- Uniform denominator bounds in the entire cutoff region. -/
theorem Clock.normalized_abs_bounds :
    |c.vbar| / 3 ≤ |c.vbar + c.r * y| ∧
      |c.vbar + c.r * y| ≤ 5 * |c.vbar| / 3 := by
  have hmul : |c.r * y| ≤ c.r := by
    rw [abs_mul, abs_of_pos c.positive]
    exact mul_le_of_le_one_right c.positive.le hy.le
  have ht := abs_add_le c.vbar (c.r * y)
  have hl := abs_sub_abs_le_abs_sub c.vbar (c.vbar + c.r * y)
  have heq : |c.vbar - (c.vbar + c.r * y)| = |c.r * y| := by simp
  rw [heq] at hl
  constructor <;> linarith only [hmul, ht, hl, c.radius]

/-- The denominator cannot vanish on the cutoff region. -/
theorem Clock.normalized_ne_zero :
    c.vbar + c.r * y ≠ 0 := by
  apply abs_pos.mp
  linarith only [(c.normalized_abs_bounds hy).1, abs_pos.mpr c.nonzero]

end

section
variable (c : Clock) {y : ℝ} (hy : |y| < 1)
include hy

/-- The exact derivative formula of the clock drift on the cutoff region. -/
theorem Clock.hasDerivAt_drift :
    HasDerivAt c.drift (c.vbar ^ 2 / (c.vbar + c.r * y) ^ 2) y := by
  have hne := c.normalized_ne_zero hy
  have hs : (0 < c.vbar → 0 < c.vbar + c.r * y) ∧ (c.vbar < 0 → c.vbar + c.r * y < 0) := by
    have hmul : |c.r * y| ≤ c.r := by
      rw [abs_mul, abs_of_pos c.positive]
      exact mul_le_of_le_one_right c.positive.le hy.le
    have hh := abs_le.mp hmul
    constructor
    · intro hv
      have hr := c.radius
      rw [abs_of_pos hv] at hr
      linarith
    · intro hv
      have hr := c.radius
      rw [abs_of_neg hv] at hr
      linarith
  have ha := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id y).const_mul c.r).const_add c.vbar
  have hn := by
    simpa only [mul_one, id_eq] using! (hasDerivAt_id y).const_mul |c.vbar|
  rcases lt_or_gt_of_ne c.nonzero with hv | hv
  · have hden := (hasDerivAt_abs_neg (hs.2 hv)).comp y ha
    have hd := hn.div hden (abs_ne_zero.mpr hne)
    convert! hd using 1
    simp only [Function.comp_apply]
    rw [abs_of_neg hv, abs_of_neg (hs.2 hv)]
    field_simp
    ring
  · have hden := (hasDerivAt_abs_pos (hs.1 hv)).comp y ha
    have hd := hn.div hden (abs_ne_zero.mpr hne)
    convert! hd using 1
    simp only [Function.comp_apply]
    rw [abs_of_pos hv, abs_of_pos (hs.1 hv)]
    field_simp
    ring

end

open scoped Topology

/-! # Local directional chain rules used by the position clock -/

/-- The scalar-coordinate direction corresponding to a named field. -/
def coordinateDirection (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The directional derivative in native scalar coordinates. -/
def directional (f : (Fin 3 → ℝ) → ℝ) (d q : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f q d

/-- Exact derivative of a straight scalar-coordinate line. -/
theorem hasDerivAt_coordinateLine (q d : Fin 3 → ℝ) t₀ t :
    HasDerivAt (fun t : ℝ => q + (t-t₀) • d) d t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, one_mul] using!
    (((hasDerivAt_id t).sub_const t₀).mul_const (d i)).const_add (q i)

/-- The first chain rule along an affine line, with local differentiability only. -/
theorem deriv_coordinateLine f q d
    (t₀ : ℝ) (hf : DifferentiableAt ℝ f q) :
    deriv (fun t => f (q + (t-t₀) • d)) t₀ = directional f d q := by
  have hq : q + (t₀-t₀) • d = q := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f q) (q + (t₀-t₀) • d) := by
    simpa only [hq] using! hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt t₀ (hasDerivAt_coordinateLine q d t₀ t₀)
  simpa only [hq, directional] using! h.deriv

/-- The second directional chain rule; finite C-two regularity supplies the neighborhood. -/
theorem deriv_deriv_coordinateLine f q d
    (t₀ : ℝ) (hf : ContDiffAt ℝ 2 f q) :
    deriv (deriv (fun t => f (q + (t-t₀) • d))) t₀ =
      directional (directional f d) d q := by
  have hc : ContinuousAt (fun t => q + (t-t₀) • d) t₀ := by fun_prop
  have hq : q + (t₀-t₀) • d = q := by simp
  change Filter.Tendsto _ (𝓝 t₀) (𝓝 (q + (t₀-t₀) • d)) at hc
  rw [hq] at hc
  have he : deriv (fun t => f (q + (t-t₀) • d)) =ᶠ[𝓝 t₀]
      fun t => directional f d (q + (t-t₀) • d) := by
    filter_upwards [hc.eventually (hf.eventually (by norm_num))] with t ht
    have hl := deriv_coordinateLine f (q + (t-t₀) • d) d t
      (ht.differentiableAt (by norm_num))
    have heq : (fun s => f (q + (t-t₀) • d + (s-t) • d)) =
        fun s => f (q + (s-t₀) • d) := by
      funext s
      congr 1
      ext i
      simp
      ring
    rw [heq] at hl
    exact hl
  rw [he.deriv_eq]
  have hd : ContDiffAt ℝ 1 (directional f d) q := (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact deriv_coordinateLine (directional f d) q d t₀
    (hd.differentiableAt (by norm_num))

/-- A named partial derivative is the scalar derivative on its coordinate line. -/
theorem deriv_coordinate_slice f q
    i (hf : DifferentiableAt ℝ f q) :
    deriv (fun t => f (Function.update q i t)) (q i) =
      directional f (coordinateDirection i) q := by
  have he : (fun t => f (Function.update q i t)) =
      fun t => f (q + (t-q i) • coordinateDirection i) := by
    funext t
    congr 1
    ext j
    by_cases hij : j = i
    · subst j
      simp [coordinateDirection]
    · simp [coordinateDirection, hij]
  rw [he]
  exact deriv_coordinateLine f q (coordinateDirection i) (q i) hf

/-- The second named partial derivative is likewise the scalar second slice derivative. -/
theorem deriv_deriv_coordinate_slice f q
    i (hf : ContDiffAt ℝ 2 f q) :
    deriv (deriv (fun t => f (Function.update q i t))) (q i) =
      directional (directional f (coordinateDirection i)) (coordinateDirection i) q := by
  have he : (fun t => f (Function.update q i t)) =
      fun t => f (q + (t-q i) • coordinateDirection i) := by
    funext t
    congr 1
    ext j
    by_cases hij : j = i
    · subst j
      simp [coordinateDirection]
    · simp [coordinateDirection, hij]
  rw [he]
  exact deriv_deriv_coordinateLine f q (coordinateDirection i) (q i) hf

open HypoellipticAleksandrov.Parabolic

/-! # The three affine clock slices and the scalar/native derivative bridge -/

/-- Clock direction when physical time alone varies. -/
def Clock.timeDirection (c : Clock) : Fin 3 → ℝ :=
  (-c.vbar / c.r ^ 3) • coordinateDirection 1

/-- Clock direction when physical position alone varies. -/
def Clock.positionDirection (c : Clock) : Fin 3 → ℝ :=
  (1 / (c.vbar * c.r ^ 2)) • coordinateDirection 0 +
    (1 / c.r ^ 3) • coordinateDirection 1

/-- Clock direction when physical velocity alone varies. -/
def Clock.velocityDirection (c : Clock) : Fin 3 → ℝ :=
  (1 / c.r) • coordinateDirection 2

section
variable (c : Clock)

/-- The physical time slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_time_line e p t :
    scalarCoordinates (c.map e ⟨t, p.position, p.velocity⟩) =
      scalarCoordinates (c.map e p) + (t-p.time) • c.timeDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.timeDirection, coordinateDirection]
  all_goals ring

/-- The physical position slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_position_line e p x :
    scalarCoordinates (c.map e ⟨p.time, fun _ => x, p.velocity⟩) =
      scalarCoordinates (c.map e p) + (x-p.position 0) • c.positionDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.positionDirection, coordinateDirection]
  all_goals ring

/-- The physical velocity slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_velocity_line e p v :
    scalarCoordinates (c.map e ⟨p.time, p.position, fun _ => v⟩) =
      scalarCoordinates (c.map e p) + (v-p.velocity 0) • c.velocityDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.velocityDirection, coordinateDirection]
  all_goals ring

end

/-- Every scalar coordinate slice reconstructs its literal kinetic slice. -/
theorem scalarPoint_update p i t :
    scalarPoint (Function.update (scalarCoordinates p) i t) =
      match i with
      | 0 => ⟨t, p.position, p.velocity⟩
      | 1 => ⟨p.time, fun _ => t, p.velocity⟩
      | 2 => ⟨p.time, p.position, fun _ => t⟩ := by
  fin_cases i <;> ext j
  all_goals try (have hj := Fin.eq_zero j; subst j)
  all_goals simp [scalarPoint, scalarCoordinates, Function.update]

/-- Native kinetic derivatives equal the three scalar-coordinate directional derivatives. -/
theorem kinetic_derivatives_directional h p
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates p)) :
    kineticTimeDerivative h p =
        directional (h ∘ scalarPoint) (coordinateDirection 0) (scalarCoordinates p) ∧
      kineticPositionGradient h p 0 =
        directional (h ∘ scalarPoint) (coordinateDirection 1) (scalarCoordinates p) ∧
      kineticVelocityHessian h p 0 0 =
        directional (directional (h ∘ scalarPoint) (coordinateDirection 2))
          (coordinateDirection 2) (scalarCoordinates p) := by
  have hf := hh.differentiableAt (by norm_num)
  have h0 := deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 0 hf
  have h1 := deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 1 hf
  have h2 := deriv_deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 2 hh
  simp only [Function.comp_apply, scalarPoint_update] at h0 h1 h2
  exact ⟨h0, (kineticPositionGradient_scalar h p).trans h1,
    (kineticVelocityHessian_scalar h p).trans h2⟩

/-! # Exact operator conjugacy for the position clock -/

private theorem directional_smul f d q
    k : directional f (k • d) q = k * directional f d q := by
  simp [directional]

private theorem second_directional_smul f d q
    k (hf : ContDiffAt ℝ 2 f q) :
    directional (directional f (k • d)) (k • d) q =
      k ^ 2 * directional (directional f d) d q := by
  have hd : DifferentiableAt ℝ (directional f d) q :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [funext (directional_smul f d · k), directional_smul]
  change k * (fderiv ℝ (k * directional f d ·) q) d = _
  rw [fderiv_const_mul hd k]
  simp only [smul_apply, smul_eq_mul, directional]
  ring

/-- The normalized forward operator in clock field order `(sigma,z,y)`. -/
def Clock.normalizedOperator (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point)
    (h : Point → ℝ) (q : Point) : ℝ :=
  kineticTimeDerivative h q +
    c.diffusion a e q.time (q.velocity 0) * kineticVelocityHessian h q 0 0 +
      c.drift (q.velocity 0) * kineticPositionGradient h q 0

/-- Exact pointwise conjugacy; C-two at the image suffices for this internal chain-rule lemma. -/
theorem Clock.conjugacy_at (c : Clock) a e p
    h (hp : p.velocity 0 ∈ c.active)
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates (c.map e p))) :
    forwardScalarOperator a (h ∘ c.map e) p =
      |p.velocity 0| / (|c.vbar| * c.r ^ 2) *
        c.normalizedOperator a e h (c.map e p) := by
  have ht :
    kineticTimeDerivative (h ∘ c.map e) p =
      directional (h ∘ scalarPoint) c.timeDirection (scalarCoordinates (c.map e p)) ∧
    kineticPositionGradient (h ∘ c.map e) p 0 =
      directional (h ∘ scalarPoint) c.positionDirection (scalarCoordinates (c.map e p)) ∧
    kineticVelocityHessian (h ∘ c.map e) p 0 0 =
      directional (directional (h ∘ scalarPoint) c.velocityDirection)
        c.velocityDirection (scalarCoordinates (c.map e p)) := by
    have ht : (fun t => h (c.map e ⟨t, p.position, p.velocity⟩)) =
        fun t => (h ∘ scalarPoint)
          (scalarCoordinates (c.map e p) + (t-p.time) • c.timeDirection) := by
      funext t
      rw [← c.map_time_line]
      rfl
    have hx : (fun x => h (c.map e ⟨p.time, fun _ => x, p.velocity⟩)) =
        fun x => (h ∘ scalarPoint)
          (scalarCoordinates (c.map e p) + (x-p.position 0) • c.positionDirection) := by
      funext x
      rw [← c.map_position_line]
      rfl
    have hv : (fun v => h (c.map e ⟨p.time, p.position, fun _ => v⟩)) =
        fun v => (h ∘ scalarPoint)
          (scalarCoordinates (c.map e p) + (v-p.velocity 0) • c.velocityDirection) := by
      funext v
      rw [← c.map_velocity_line]
      rfl
    rw [kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
    change deriv _ p.time = _ ∧ deriv _ (p.position 0) = _ ∧ deriv (deriv _) (p.velocity 0) = _
    simp only [Function.comp_apply]
    rw [ht, hx, hv]
    exact ⟨deriv_coordinateLine _ _ _ _ (hh.differentiableAt (by norm_num)),
      deriv_coordinateLine _ _ _ _ (hh.differentiableAt (by norm_num)),
      deriv_deriv_coordinateLine _ _ _ _ hh⟩
  have hn := kinetic_derivatives_directional h (c.map e p) hh
  rw [forwardScalarOperator, Clock.normalizedOperator, ht.1, ht.2.1, ht.2.2,
    hn.1, hn.2.1, hn.2.2]
  have hx : directional (h ∘ scalarPoint) c.positionDirection
      (scalarCoordinates (c.map e p)) =
      1 / (c.vbar * c.r ^ 2) *
        directional (h ∘ scalarPoint) (coordinateDirection 0)
          (scalarCoordinates (c.map e p)) +
      1 / c.r ^ 3 * directional (h ∘ scalarPoint) (coordinateDirection 1)
        (scalarCoordinates (c.map e p)) := by
    simp [Clock.positionDirection, directional, map_add, map_smul, smul_eq_mul]
  rw [hx, Clock.timeDirection, directional_smul, Clock.velocityDirection,
    second_directional_smul _ _ _ _ hh]
  have hvel : c.vbar + c.r * (c.map e p).velocity 0 = p.velocity 0 := by
    exact congrArg (·.velocity 0) (c.inverse_map e p)
  simp only [Clock.diffusion, Clock.drift, (congrArg (·.position 0) (c.inverse_map e p)), hvel]
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  have hpne : p.velocity 0 ≠ 0 := by
    apply abs_pos.mp
    linarith only [(c.active_abs_bounds hp).1, abs_pos.mpr c.nonzero]
  have hs := c.active_distance hp
  rcases lt_or_gt_of_ne c.nonzero with hc | hc
  · have hpneg : p.velocity 0 < 0 := by
      rw [abs_of_neg hc] at hs
      linarith only [(abs_lt.mp hs).2, hc]
    rw [abs_of_neg hc, abs_of_neg hpneg]
    simp only [Clock.map]
    field_simp [hr, hv, hpne]
    ring
  · have hppos : 0 < p.velocity 0 := by
      rw [abs_of_pos hc] at hs
      linarith only [(abs_lt.mp hs).1, hc]
    rw [abs_of_pos hc, abs_of_pos hppos]
    simp only [Clock.map]
    field_simp [hr, hv, hpne]
    ring

open HypoellipticAleksandrov.KineticAleksandrov.TheoremA

/-! # Source-smooth operator conjugacy in the transported carrier -/

/-- The local normalized scalar diffusion on the full coefficient carrier. -/
def Clock.normalizedCoefficient (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) :
    FullKineticCoefficient 1 := fun s y _ _ _ => c.diffusion a e s (y 0)

/-- The local normalized scalar transport on the drift carrier. -/
def Clock.normalizedDrift (c : Clock) : PDE.Vec 1 → PDE.Vec 1 :=
  fun y _ => c.drift (y 0)

/-- Exact field-order identification with the Section Two operator. -/
theorem Clock.normalizedOperator_eq_transport (c : Clock) a
    e q h :
    c.normalizedOperator a e h q =
      transportedForwardOperator (c.normalizedCoefficient a e) c.normalizedDrift
        (h ∘ sectionTwoPoint) (sectionTwoPoint q) := by
  simp only [Clock.normalizedOperator, transportedForwardOperator, Clock.normalizedCoefficient,
    Clock.normalizedDrift, fullKineticCoefficientAt, sectionTwoPoint,
    matrixContraction, PDE.vecDot, Fin.sum_univ_one]
  rfl

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
