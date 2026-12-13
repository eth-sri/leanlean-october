module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.CompositionTraceComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TruncationWeakAdjoint
public import HypoellipticAleksandrov.Parabolic.HarnackUnitCylinder.ClassicalWeakEquation
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Chain rule for the block coordinate embeddings

Gradients and Hessians of the restrictions `y ↦ f (pack (y - c) z)` and
`z ↦ f (pack y z)` of a function `f` on `PDE.Vec (n + n)` to the two coordinate blocks are the
corresponding blocks of the gradient and Hessian of `f`.  These are the spatial parts of the
transfer between the straightened variables `(Y, z)` and the absolute variables `(y, z)`.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology ContDiff

namespace HypoellipticAleksandrov.KineticAleksandrov

section CLM

variable (n : ℕ)

/-- The linear inclusion `y ↦ (y, 0)` of the diffused block. -/
def embedYCLM : PDE.Vec n →L[ℝ] PDE.Vec (n + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => spatialPack y 0
      map_add' := fun y y' => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
      map_smul' := fun c y => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp }

/-- The linear inclusion `z ↦ (0, z)` of the transported block. -/
def embedZCLM : PDE.Vec n →L[ℝ] PDE.Vec (n + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => spatialPack 0 z
      map_add' := fun z z' => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
      map_smul' := fun c z => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp }

variable {n}

@[simp] theorem embedYCLM_apply y : embedYCLM n y = spatialPack y 0 :=
  rfl

@[simp] theorem embedZCLM_apply z : embedZCLM n z = spatialPack 0 z :=
  rfl

theorem embedYCLM_basisVec i :
    embedYCLM n (PDE.basisVec i) = PDE.basisVec (Fin.castAdd n i) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp
  · simp only [embedYCLM_apply, PDE.basisVec_apply]
    have hne : ¬ j.addNat n = Fin.castAdd n i := by
      grind
    simp [hne]

theorem embedZCLM_basisVec i :
    embedZCLM n (PDE.basisVec i) = PDE.basisVec (Fin.natAdd n i) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have hne : ¬ Fin.castAdd n j = i.addNat n := by
      grind
    simp [hne]
  simp

end CLM

section Slices

variable {n : ℕ}

theorem hasFDerivAt_pack_right w z :
    HasFDerivAt (fun z' => spatialPack w z') (embedZCLM n) z := by
  have h := (embedZCLM n).hasFDerivAt (x := z) |>.add_const (spatialPack w 0)
  convert h using 1
  funext z'
  rw [embedZCLM_apply, ← spatialPack_add, add_zero, zero_add]

/-- Gradient of a restriction along an affine block embedding. -/
theorem classicalGradient_comp_block
    {f} {ι}
    {E : PDE.Vec n →L[ℝ] PDE.Vec (n + n)} {y} (hι : HasFDerivAt ι E y)
    (hf : DifferentiableAt ℝ f (ι y)) {e : Fin n → Fin (n + n)}
    (he : ∀ i, E (PDE.basisVec i) = PDE.basisVec (e i)) :
    PDE.classicalGradient (fun y' => f (ι y')) y =
      fun i => PDE.classicalGradient f (ι y) (e i) := by
  funext i
  simp [PDE.classicalGradient_apply]
  rw [show fderiv ℝ (fun y' => f (ι y')) y = (fderiv ℝ f (ι y)).comp E from (hf.hasFDerivAt.comp y hι).fderiv]
  simp [he]

/-- Hessian of a restriction along an affine block embedding. -/
theorem hessian_comp_block
    {f} {ι}
    {E : PDE.Vec n →L[ℝ] PDE.Vec (n + n)} {y} (hι : ∀ y', HasFDerivAt ι E y')
    (hf : ContDiffAt ℝ 2 f (ι y)) {e : Fin n → Fin (n + n)}
    (he : ∀ i, E (PDE.basisVec i) = PDE.basisVec (e i)) i j :
    (fderiv ℝ (fun y' => PDE.classicalGradient (fun w => f (ι w)) y') y (PDE.basisVec i)) j =
      (fderiv ℝ (PDE.classicalGradient f) (ι y) (PDE.basisVec (e i))) (e j) := by
  set P : PDE.Vec (n + n) →L[ℝ] PDE.Vec n :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)
    with hP
  have heq : (PDE.classicalGradient (fun w => f (ι w))) =ᶠ[𝓝 y]
      fun y' => P (PDE.classicalGradient f (ι y')) := by
    filter_upwards [(hι y).continuousAt.eventually (hf.eventually (by simp)) |>.mono fun y' h => h.differentiableAt (by norm_num)] with y' hy'
    rw [classicalGradient_comp_block (hι y') hy' he]
    rfl
  have hfin :=
    (P.hasFDerivAt.comp y (((show DifferentiableAt ℝ (PDE.classicalGradient f) (ι y) from by
        refine differentiableAt_pi.2 fun i => ?_
        exact ((hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt).comp y (hι y))).congr_of_eventuallyEq heq
  rw [hfin.fderiv]
  simp [*]

end Slices

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Chain rule: straightened operator versus the viscous transported operator

For a curve `g` and a function `ũ` of the straightened variables `(σ, (Y, z))`, the pullback
`u(σ, y, z) = ũ(σ, (y - g(σ), z))` is a function of the absolute kinetic variables.  The main
result `viscousTransportedOperator_straightenedPullback` is the pointwise identity
`L_ε u (σ, y, z) = (∂σ + a : D² + β · ∇) ũ (σ, (Y, z))` for the straightened block
coefficient `a = diag(B, ε I)` and the drift `β = (-g', b(g + Y))`.  The time derivative of the
pullback produces the term `-g'(σ) · ∇_Y ũ`; the spatial derivatives are the corresponding
blocks of the gradient and the Hessian of `ũ`.  The identity needs joint differentiability of
`ũ` at the point and `C²` regularity of its spatial slice, and nothing else.
-/

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter
open scoped Topology ContDiff

namespace HypoellipticAleksandrov.KineticAleksandrov

variable {n : ℕ}

/-- The pullback `u(σ, y, z) = ũ(σ, (y - g(σ), z))` of a function of the straightened variables
to the absolute kinetic variables. -/
def straightenedPullback (g : ℝ → PDE.Vec n) (ũ : TimeVelocity (n + n) → ℝ) :
    KineticPoint n → ℝ :=
  fun p => ũ (p.time, spatialPack (p.position - g p.time) p.velocity)

/-- The straightened point `(σ, (y - g(σ), z))` of an absolute kinetic point. -/
def straightenedPoint (g : ℝ → PDE.Vec n) (p : KineticPoint n) : TimeVelocity (n + n) :=
  (p.time, spatialPack (p.position - g p.time) p.velocity)

theorem continuous_spatialPack :
    Continuous (fun q : PDE.Vec n × PDE.Vec n => spatialPack q.1 q.2) :=
  (contDiff_spatialPack (m := 0) contDiff_fst contDiff_snd).continuous

theorem continuous_straightenedPoint {g : ℝ → PDE.Vec n} (hg : Continuous g) :
    Continuous (straightenedPoint g) :=
  continuous_time.prodMk (continuous_spatialPack.comp
    ((continuous_position.sub (hg.comp continuous_time)).prodMk continuous_velocity))

section Blocks

section
variable (a b : PDE.Vec n)

theorem vecDot_spatialPack_right w :
    PDE.vecDot w (spatialPack a b) = PDE.vecDot (spatialY w) a + PDE.vecDot (spatialZ w) b := by
  rw [vecDot_eq_spatial]
  simp

theorem vecDot_spatialPack_left w :
    PDE.vecDot (spatialPack a b) w = PDE.vecDot a (spatialY w) + PDE.vecDot b (spatialZ w) := by
  simp [PDE.vecDot_comm, vecDot_spatialPack_right]

end

/-- Contraction with the block matrix `diag(A, ε I)` splits along the blocks. -/
theorem matrixContraction_viscousBlockMatrix A ε H :
    matrixContraction (viscousBlockMatrix A ε) H =
      matrixContraction A (fun i j => H (Fin.castAdd n i) (Fin.castAdd n j)) +
        ε * ∑ i : Fin n, H (Fin.natAdd n i) (Fin.natAdd n i) := by
  simp only [matrixContraction, Fin.sum_univ_add, viscousBlockMatrix_castAdd_castAdd,
    viscousBlockMatrix_castAdd_addNat, viscousBlockMatrix_addNat_castAdd,
    viscousBlockMatrix_addNat_addNat, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Matrix.one_apply, Fin.natAdd_eq_addNat]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end Blocks

section Derivatives

variable {g : ℝ → PDE.Vec n} {ũ : TimeVelocity (n + n) → ℝ} {p : KineticPoint n}

/-- The velocity gradient of the pullback is the transported block of the spatial gradient. -/
theorem kineticVelocityGradient_straightenedPullback
    (h : DifferentiableAt ℝ (fun X => ũ (p.time, X)) (straightenedPoint g p).2) :
    kineticVelocityGradient (straightenedPullback g ũ) p =
      spatialZ (scalarSpatialGradient ũ (straightenedPoint g p)) := by
  have := classicalGradient_comp_block
    (hasFDerivAt_pack_right (p.position - g p.time) p.velocity) h
    embedZCLM_basisVec
  exact this

section
variable (h : ContDiffAt ℝ 2 (fun X => ũ (p.time, X)) (straightenedPoint g p).2)
include h

/-- The diffused Hessian of the pullback is the `YY` block of the spatial Hessian. -/
theorem diffusedHessian_straightenedPullback i j :
    diffusedHessian (straightenedPullback g ũ) p i j =
      scalarSpatialHessian ũ (straightenedPoint g p) (Fin.castAdd n i) (Fin.castAdd n j) := by
  have := hessian_comp_block
    (f := fun X => ũ (p.time, X)) (ι := fun y' => spatialPack (y' - g p.time) p.velocity)
    (fun y' => by
        have h := (embedYCLM n).hasFDerivAt (x := y') |>.add_const (spatialPack (-g p.time) p.velocity)
        convert h using 1
        funext y'
        rw [embedYCLM_apply, ← spatialPack_add, sub_eq_add_neg, zero_add]) h embedYCLM_basisVec i j
  exact this

/-- The velocity Hessian of the pullback is the `zz` block of the spatial Hessian. -/
theorem kineticVelocityHessian_straightenedPullback i j :
    kineticVelocityHessian (straightenedPullback g ũ) p i j =
      scalarSpatialHessian ũ (straightenedPoint g p) (Fin.natAdd n i) (Fin.natAdd n j) := by
  have := hessian_comp_block
    (hasFDerivAt_pack_right (p.position - g p.time)) h embedZCLM_basisVec i j
  exact this

end

/-- The time derivative of the pullback: the straightened time derivative plus the drift
term `-g'(σ) · ∇_Y ũ` produced by the moving frame. -/
theorem kineticTimeDerivative_straightenedPullback
    (hg : DifferentiableAt ℝ g p.time) (hũ : DifferentiableAt ℝ ũ (straightenedPoint g p)) :
    kineticTimeDerivative (straightenedPullback g ũ) p =
      scalarTimeDerivative ũ (straightenedPoint g p) +
        PDE.vecDot (-deriv g p.time)
          (spatialY (scalarSpatialGradient ũ (straightenedPoint g p))) := by
  set X := (straightenedPoint g p).2 with hX
  set L := fderiv ℝ ũ (straightenedPoint g p) with hL
  have hL' := hũ.hasFDerivAt
  -- the curve `r ↦ (r, (y - g r, z))`
  have hcurve : HasDerivAt (fun r : ℝ => (r, spatialPack (p.position - g r) p.velocity))
      (1, spatialPack (-deriv g p.time) 0) p.time :=
    HasDerivAt.prodMk (hasDerivAt_id p.time) (by
      have hfun : (fun r : ℝ => spatialPack (p.position - g r) p.velocity) =
          fun r : ℝ => embedYCLM n (p.position - g r) + spatialPack 0 p.velocity := by
        funext r
        rw [embedYCLM_apply, ← spatialPack_add, add_zero, zero_add]
      rw [hfun]
      exact HasDerivAt.add_const _ ((embedYCLM n).hasFDerivAt.comp_hasDerivAt p.time
        (hg.hasDerivAt.const_sub p.position)))
  have h1 : kineticTimeDerivative (straightenedPullback g ũ) p =
      L (1, spatialPack (-deriv g p.time) 0) := (hL'.comp_hasDerivAt p.time hcurve).deriv
  -- split the derivative into its time part and its spatial part
  have hsplit : L (1, spatialPack (-deriv g p.time) 0) =
      L (1, 0) + L (0, spatialPack (-deriv g p.time) 0) := by
    rw [← map_add]
    simp
  have htime : L (1, 0) = scalarTimeDerivative ũ (straightenedPoint g p) := by
    have h := hL'.comp_hasDerivAt p.time
      (HasDerivAt.prodMk (hasDerivAt_id p.time) (hasDerivAt_const p.time X))
    exact h.deriv.symm
  have hspace : L (0, spatialPack (-deriv g p.time) 0) =
      PDE.vecDot (-deriv g p.time)
        (spatialY (scalarSpatialGradient ũ (straightenedPoint g p))) := by
    have hslice : HasFDerivAt (fun X' => ũ (p.time, X')) (L.comp (ContinuousLinearMap.inr ℝ ℝ
        (PDE.Vec (n + n)))) X :=
      hL'.comp X (hasFDerivAt_prodMk_right p.time X)
    have h3 := PDE.fderiv_apply_eq_vecDot_classicalGradient (fun X' => ũ (p.time, X')) X
      (spatialPack (-deriv g p.time) 0)
    rw [hslice.fderiv] at h3
    change L (0, spatialPack (-deriv g p.time) 0) = _ at h3
    rw [h3]
    show PDE.vecDot (scalarSpatialGradient ũ (straightenedPoint g p)) _ = _
    rw [vecDot_spatialPack_right, PDE.vecDot_comm]
    simp [PDE.vecDot]
  rw [h1, hsplit, htime, hspace]

end Derivatives

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Classical solutions: straightened variables versus absolute variables

Chain-rule transfer.  A classical solution
`ũ` of the straightened problem, with drift `-g'(σ) · ∇_Y`, pulls back along
`Y = y - g(σ)` to a classical solution `u(σ, y, z) = ũ(σ, (y - g(σ), z))` of the absolute
problem in the sense of the comparison theorems and of `IsClassicalViscousTerminalSolution`.

* `isClassicalViscousTerminalSolution_straightenedPullback`: the straightened problem on the
  whole past cylinder `{σ ≤ τ, Y ∈ closure Ω}` (all `z`) gives `IsClassicalViscousTerminalSolution`
  for the moving domain `g + Ω`; at `ε = 0` this is `IsClassicalTerminalSolution`.
* `straightenedPullback_of_dirichlet`: the finite-slab Dirichlet problem on an arbitrary open
  spatial base `D` of `(Y, z)` (for instance the truncation ellipsoid) gives, in absolute
  variables, continuity, slice regularity, joint smoothness, `L_ε u = 0` and the terminal and
  lateral values on the corresponding absolute cylinder, which are the hypotheses of
  `bounded_comparison` and `two_barriers`.

Interior smoothness of `ũ` is a hypothesis of the transfer; it is what the weak formulation and
the Hörmander theorem supply for the Dirichlet solution, and it is exactly the regularity
demanded by the classical-solution predicates.
-/

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter
open scoped Topology ContDiff

namespace HypoellipticAleksandrov.KineticAleksandrov

variable {n : ℕ}

/-- Membership of a point in the frontier of the moving domain. -/
theorem mem_frontier_movingDomain_iff {Ω} {γ} {σ}
    {y : PDE.Vec n} : y ∈ frontier (movingDomain Ω γ σ) ↔ y - γ σ ∈ frontier Ω := by
  have h : movingDomain Ω γ σ = Homeomorph.subRight (γ σ) ⁻¹' Ω := by
    rw [movingDomain, ← PDE.preimage_subRight_eq_translateSet]
    rfl
  rw [h, ← Homeomorph.preimage_frontier]
  rfl

/-- A smooth curve is continuous and piecewise `C¹` (with a single piece). -/
theorem isContinuousPiecewiseC1_of_contDiff {g : ℝ → PDE.Vec n}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : IsContinuousPiecewiseC1 g := by
  refine ⟨hg.continuous, fun a b hab => ⟨0, ![a, b], ?_, rfl, rfl, fun i => ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact (hg.contDiffOn (s := Set.Icc _ _)).of_le
      (WithTop.coe_le_coe.mpr le_top)

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set Filter HypoellipticAleksandrov.Parabolic
open scoped Topology

/-!
# Joint first differentiability of scalar C1,2 solutions

Continuous time and spatial partial derivatives give joint first differentiability.
No second time or mixed derivative is required.
-/

section
variable {d : ℕ} {U : Set (TimeVelocity d)} {u : TimeVelocity d → ℝ} (hU : IsOpen U)
  (hu : IsScalarC12On u U) {z : TimeVelocity d} (hz : z ∈ U)
include hU hu hz

/-- The joint first derivative of an anisotropic scalar C1,2 function. -/
theorem scalarC12_hasFDerivAt :
    HasFDerivAt u
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (scalarTimeDerivative u z)).coprod
        (fderiv ℝ (fun y => u (z.1, y)) z.2)) z := by
  let T t x :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (scalarTimeDerivative u (t, x))
  let S t x := fderiv ℝ (fun y => u (t, y)) x
  have hT : ContinuousOn (fun q => T q.1 q.2) U := by
    apply continuousOn_clm_apply.mpr
    intro w
    exact continuousOn_const.mul hu.continuousOn_scalarTimeDerivative
  have hS : ContinuousOn (fun q => S q.1 q.2) U := by
    apply continuousOn_clm_apply.mpr
    intro w
    have he : (fun q : TimeVelocity d => S q.1 q.2 w) =
        fun q => PDE.vecDot (scalarSpatialGradient u q) w := by
      funext q
      exact PDE.fderiv_apply_eq_vecDot_classicalGradient _ _ _
    rw [he]
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hu.continuousOn_scalarSpatialGradient).mul
        continuousOn_const
  refine (hasStrictFDerivAt_uncurry_coprod
    (f := fun t x => u (t, x)) (f₁ := T) (f₂ := S) ?_ (by
      filter_upwards [hU.mem_nhds hz] with q hq
      exact ((hu.spatialSlice_contDiffAt hq).differentiableAt (by norm_num)).hasFDerivAt)
    (hT.continuousAt (hU.mem_nhds hz)) (hS.continuousAt (hU.mem_nhds hz))).hasFDerivAt
  filter_upwards [hU.mem_nhds hz] with q hq
  exact (hu.timeSlice_hasDerivAt hq).hasFDerivAt

/-- An anisotropic scalar C1,2 function on an open set is jointly differentiable. -/
theorem scalarC12_differentiableAt : DifferentiableAt ℝ u z :=
  (scalarC12_hasFDerivAt hU hu hz).differentiableAt

end

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Directional jets of the pulled back anisotropic Dirichlet solution -/

open Set Filter HypoellipticAleksandrov.Parabolic
open scoped Topology

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- The straightening map on packed evolution coordinates. -/
def truncationPoint (g : ℝ → PDE.Vec n) (x : EvolutionVec n) : TimeVelocity (n + n) :=
  (timeCoord n x, spatialPack (diffusedCoord n x - g (timeCoord n x)) (transportedCoord n x))

/-- The straightening map is smooth when its curve is smooth. -/
theorem contDiff_truncationPoint {g : ℝ → PDE.Vec n}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (truncationPoint g) :=
  (timeCoord n).contDiff.prodMk (contDiff_spatialPack
    ((diffusedCoord n).contDiff.sub (hg.comp (timeCoord n).contDiff))
    (transportedCoord n).contDiff)

/-- A packed spatial line straightens to a line in the scalar spatial slice. -/
theorem truncationPoint_spatial_line g x w
    (hw : timeCoord n w = 0) (t : ℝ) :
    truncationPoint g (x + t • w) =
      ((truncationPoint g x).1, (truncationPoint g x).2 +
        t • spatialPack (diffusedCoord n w) (transportedCoord n w)) := by
  unfold truncationPoint
  simp only [map_add, map_smul, hw, smul_zero, add_zero]
  congr 1
  rw [show diffusedCoord n x + t • diffusedCoord n w - g (timeCoord n x) =
    diffusedCoord n x - g (timeCoord n x) + t • diffusedCoord n w by abel]
  rw [spatialPack_add, spatialPack_smul]

section
variable {g : ℝ → PDE.Vec n} {u : TimeVelocity (n + n) → ℝ} {U : Set (TimeVelocity (n + n))}
  (hu : IsScalarC12On u U) {x w : EvolutionVec n} (hx : truncationPoint g x ∈ U)
  (hw : timeCoord n w = 0)
include hu hx hw

/-- A scalar C1,2 function pulls back with the expected first spatial line derivative. -/
theorem truncation_hasLineDerivAt_spatial :
    HasLineDerivAt ℝ (u ∘ truncationPoint g)
      (PDE.vecDot (scalarSpatialGradient u (truncationPoint g x))
        (spatialPack (diffusedCoord n w) (transportedCoord n w))) x w := by
  have h := ((hu.spatialSlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasLineDerivAt (spatialPack (diffusedCoord n w) (transportedCoord n w))
  rw [PDE.fderiv_apply_eq_vecDot_classicalGradient] at h
  unfold HasLineDerivAt at h ⊢
  simpa only [Function.comp_def, truncationPoint_spatial_line g x w hw,
    scalarSpatialGradient] using! h

/-- Spatial line derivatives of gradient entries are scalar Hessian entries. -/
theorem truncation_gradient_hasLineDerivAt
    i j
    (hdir : spatialPack (diffusedCoord n w) (transportedCoord n w) = PDE.basisVec i) :
    HasLineDerivAt ℝ (fun y => scalarSpatialGradient u (truncationPoint g y) j)
      (scalarSpatialHessian u (truncationPoint g x) i j) x w := by
  have hc2 := hu.spatialSlice_contDiffAt hx
  have hd :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hd.clm_apply (differentiableAt_const (PDE.basisVec j))).hasFDerivAt
    |>.hasLineDerivAt (PDE.basisVec i)
  have he : fderiv ℝ (fun y => fderiv ℝ
      (fun y => u ((truncationPoint g x).1, y)) y (PDE.basisVec j))
      (truncationPoint g x).2 (PDE.basisVec i) =
      scalarSpatialHessian u (truncationPoint g x) i j := by
    have hz : fderiv ℝ (fun _ => PDE.basisVec j)
        (truncationPoint g x).2 = 0 := (hasFDerivAt_const (PDE.basisVec j) _).fderiv
    rw [fderiv_clm_apply hd (differentiableAt_const (PDE.basisVec j))]
    erw [hz]
    simpa only [ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using! (scalarSpatialHessian_eq_secondFDeriv hc2 i j).symm
  rw [he] at h
  unfold HasLineDerivAt at h ⊢
  simpa only [truncationPoint_spatial_line g x w hw, hdir,
    scalarSpatialGradient, PDE.classicalGradient] using! h

end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# Weak transfer of the actual straightened Dirichlet solution

Only the anisotropic regularity supplied by the Dirichlet predicate is used.
The time chain rule and spatial integration by parts yield the regularized kinetic
weak equation. No interior smoothness or weak equation is assumed as a premise.
-/

open Set Filter MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped Topology MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov
open Evolution

/-- The actual classical Dirichlet solution pulls back to a
weak regularized kinetic solution, using its supplied slice C1,2 regularity. -/
theorem weakRegularized_of_straightened_dirichlet
    (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b) (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ) (hB_smooth : IsSmoothFullKineticCoefficient B) (hB_symm : IsSymmetricFullKineticCoefficient B) (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b) (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    a τ r R (haτ : a < τ) (hr : 0 < r) (hR : 0 < R)
    g (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    ε (hε : 0 < ε) (F : BoundedBorel (EvolutionAmbientState n))
    u
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u) :
    IsKineticWeakRegularizedSolution B b ε
      {p : KineticPoint n | a < p.time ∧ p.time < τ ∧
        spatialPack (p.position - g p.time) p.velocity ∈
          openEllipsoid (straightenedEllipsoidMatrix n r R)}
      (fun p => u (p.time, spatialPack (p.position - g p.time) p.velocity))
      (fun _ => 0) := by
  let D := openEllipsoid (straightenedEllipsoidMatrix n r R)
  let W := scalarParabolicOpenCylinder a τ D
  let Q := truncationPoint g
  let U := Q ⁻¹' W
  let w := u ∘ Q
  let T (x : EvolutionVec n) := scalarTimeDerivative u (Q x) +
    PDE.vecDot (-deriv g (timeCoord n x)) (spatialY (scalarSpatialGradient u (Q x)))
  let V (i : Fin n) (x : EvolutionVec n) :=
    scalarSpatialGradient u (Q x) (Fin.castAdd n i)
  let Z (i : Fin n) (x : EvolutionVec n) :=
    scalarSpatialGradient u (Q x) (Fin.natAdd n i)
  let H (i j : Fin n) (x : EvolutionVec n) :=
    scalarSpatialHessian u (Q x) (Fin.castAdd n i) (Fin.castAdd n j)
  let K (i : Fin n) (x : EvolutionVec n) :=
    scalarSpatialHessian u (Q x) (Fin.natAdd n i) (Fin.natAdd n i)
  have hD : IsOpen D := by
    have he : D = {x : PDE.Vec (n + n) |
        PDE.vecNormSq (spatialY x) / r ^ 2 + PDE.vecNormSq (spatialZ x) / R ^ 2 < 1} := by
      ext x
      exact (straightenedEllipsoid_characterization n r R hr hR).2 x
    rw [he]
    exact isOpen_lt
      (((PDE.continuous_vecNormSq.comp (contDiff_spatialY (m := 0)).continuous).div_const _).add
        ((PDE.continuous_vecNormSq.comp (contDiff_spatialZ (m := 0)).continuous).div_const _))
      continuous_const
  have hW : IsOpen W := isOpen_Ioo.prod hD
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_truncationPoint hg
  have hU : IsOpen U := hW.preimage hQ.continuous
  have huc : IsScalarC12On u W := hu.2.1
  have hw : ContinuousOn w U := huc.continuousOn.comp hQ.continuous.continuousOn
    (fun x hx => hx)
  have ht0 : ContinuousOn (fun x => scalarTimeDerivative u (Q x)) U :=
    huc.continuousOn_scalarTimeDerivative.comp hQ.continuous.continuousOn (fun x hx => hx)
  have hg0 : ContinuousOn (fun x => scalarSpatialGradient u (Q x)) U :=
    huc.continuousOn_scalarSpatialGradient.comp hQ.continuous.continuousOn (fun x hx => hx)
  have hh0 : ContinuousOn (fun x => scalarSpatialHessian u (Q x)) U :=
    huc.continuousOn_scalarSpatialHessian.comp hQ.continuous.continuousOn (fun x hx => hx)
  have hT : ContinuousOn T U := by
    apply ht0.add
    unfold PDE.vecDot
    apply continuousOn_finsetSum
    intro i _
    exact ((continuous_apply i).comp
      (((hg.continuous_deriv (by simp)).comp (timeCoord n).continuous).neg)).continuousOn.mul
      ((continuous_apply (Fin.castAdd n i)).comp_continuousOn hg0)
  have hV : ∀ i, ContinuousOn (V i) U := fun i => (continuous_apply _).comp_continuousOn hg0
  have hZ : ∀ i, ContinuousOn (Z i) U := fun i => (continuous_apply _).comp_continuousOn hg0
  have hentry (i j : Fin (n + n)) :
      ContinuousOn (fun x => scalarSpatialHessian u (Q x) i j) U :=
    (show Continuous (fun A : PDE.Mat (n + n) => A i j) from
      (continuous_apply j).comp (continuous_apply i)).comp_continuousOn hh0
  have hH : ∀ i j, ContinuousOn (H i j) U := fun i j => hentry _ _
  have hK : ∀ i, ContinuousOn (K i) U := fun i => hentry _ _
  have hdirV (i : Fin n) : spatialPack (diffusedCoord n (basisV i))
      (transportedCoord n (basisV i)) = PDE.basisVec (Fin.castAdd n i) := by
    simpa only [basisV, diffusedCoord_packPoint, transportedCoord_packPoint,
      PDE.basisVec, embedYCLM_apply, embedZCLM_apply] using embedYCLM_basisVec (n := n) i
  have hdirZ (i : Fin n) : spatialPack (diffusedCoord n (basisZ i))
      (transportedCoord n (basisZ i)) = PDE.basisVec (Fin.natAdd n i) := by
    simpa only [basisZ, diffusedCoord_packPoint, transportedCoord_packPoint,
      PDE.basisVec, embedYCLM_apply, embedZCLM_apply] using embedZCLM_basisVec (n := n) i
  have hdT : ∀ x ∈ U, HasLineDerivAt ℝ w (T x) x basisT := fun x hx =>
    (by
      have hdu := scalarC12_differentiableAt hW huc hx
      have hd :=
        hdu.comp x ((contDiff_truncationPoint hg).differentiable (by simp) x)
      have he : u ∘ truncationPoint g = straightenedPullback g u ∘ evolutionHomeomorph n := rfl
      have h := hd.hasFDerivAt.hasLineDerivAt basisT
      rw [he, ← kineticTimeDerivative_comp (he ▸ hd),
        kineticTimeDerivative_straightenedPullback
          ((hg.differentiable (by simp)) (timeCoord n x)) hdu] at h
      simpa only [← he] using! h)
  have hdV : ∀ i x, x ∈ U → HasLineDerivAt ℝ w (V i x) x (basisV i) := by
    intro i x hx
    have h := truncation_hasLineDerivAt_spatial (w := basisV i) huc hx (by simp [basisV])
    simpa only [hdirV, PDE.vecDot_basisVec_right] using! h
  have hdZ : ∀ i x, x ∈ U → HasLineDerivAt ℝ w (Z i x) x (basisZ i) := by
    intro i x hx
    have h := truncation_hasLineDerivAt_spatial (w := basisZ i) huc hx (by simp [basisZ])
    simpa only [hdirZ, PDE.vecDot_basisVec_right] using! h
  have hdH : ∀ i j x, x ∈ U → HasLineDerivAt ℝ (V i) (H i j x) x (basisV j) := by
    intro i j x hx
    have h := truncation_gradient_hasLineDerivAt (w := basisV j) huc hx (by simp [basisV])
      (Fin.castAdd n j) (Fin.castAdd n i) (hdirV j)
    have hsymm := scalarSpatialHessian_isSymm_of_c12 huc hx
    have he : scalarSpatialHessian u (Q x) (Fin.castAdd n j) (Fin.castAdd n i) =
        H i j x := congrFun (congrFun hsymm (Fin.castAdd n i)) (Fin.castAdd n j)
    change HasLineDerivAt ℝ (V i)
      (scalarSpatialHessian u (Q x) (Fin.castAdd n j) (Fin.castAdd n i)) x (basisV j) at h
    rw [he] at h
    exact h
  have hdK : ∀ i x, x ∈ U → HasLineDerivAt ℝ (Z i) (K i x) x (basisZ i) :=
    fun i x hx => truncation_gradient_hasLineDerivAt (w := basisZ i) huc hx (by simp [basisZ])
      (Fin.natAdd n i) (Fin.natAdd n i) (hdirZ i)
  have heq : ∀ x ∈ U, T x +
      (∑ i, ∑ j, B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j * H i j x) +
      (∑ i, b (diffusedCoord n x) i * Z i x) + ε * ∑ i, K i x = 0 := by
    intro x hx
    have h := hu.2.2.1 (Q x) hx
    simp only [scalarParabolicZeroOrderOperator, zero_mul, add_zero] at h
    rw [scalarParabolicOperator_apply] at h
    have ha : straightenedCoefficient B g ε (Q x).1 (Q x).2 =
        viscousBlockMatrix (B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x)) ε := by
      simp [Q, truncationPoint, straightenedCoefficient]
    have hb : straightenedDrift b g (Q x).1 (Q x).2 =
        spatialPack (-deriv g (timeCoord n x)) (b (diffusedCoord n x)) := by
      simp [Q, truncationPoint, straightenedDrift]
    rw [ha, hb, matrixContraction_viscousBlockMatrix, vecDot_spatialPack_left] at h
    dsimp only [T, H, Z, K]
    simp only [matrixContraction, PDE.vecDot, spatialZ, Fin.natAdd_eq_addNat] at h ⊢
    linarith
  apply (isWeakRegularizedSolution_comp_iff B b ε _ _ (fun _ => 0)).mp
  have hUeq : evolutionHomeomorph n ⁻¹'
      {p : KineticPoint n | a < p.time ∧ p.time < τ ∧
        spatialPack (p.position - g p.time) p.velocity ∈ D} = U := by
    ext x
    simp only [U, Q, W, D, truncationPoint, Set.mem_preimage, Set.mem_ofPred_eq,
      mem_scalarParabolicOpenCylinder_iff, time_evolutionHomeomorph,
      position_evolutionHomeomorph, velocity_evolutionHomeomorph]
  rw [hUeq]
  change IsWeakRegularizedSolution B b ε U w (fun _ => 0)
  refine ⟨hw.locallyIntegrableOn hU.measurableSet, fun ψ hψ hc hs => ?_⟩
  rw [integral_regularizedAdjoint_of_jets B b ε hB_smooth hb_smooth
    w T V Z H K hw hT hV hZ hH hK hdT hdV hdZ hdH hdK ψ hψ hc hs]
  have hz : (fun x => (T x +
      (∑ i, ∑ j, B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j * H i j x) +
      (∑ i, b (diffusedCoord n x) i * Z i x) + ε * ∑ i, K i x) * ψ x) =ᵐ[volume.restrict U]
        fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [heq x hx, zero_mul]
  simp only [zero_mul, integral_zero]
  exact integral_eq_zero_of_ae hz

end HypoellipticAleksandrov.KineticAleksandrov
