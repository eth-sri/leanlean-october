module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedTransferCalculus
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletData
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Finset
open HypoellipticAleksandrov

section
open HypoellipticAleksandrov.Parabolic Filter
open scoped Topology ContDiff
variable {n : ℕ}

/-- The pullback `u(σ, y, z) = ũ(σ, (y - g(σ), z))` of a function of the straightened variables
to the absolute kinetic variables. -/
def straightenedPullback (g : ℝ → Vec n) (ũ : TimeVelocity (n + n) → ℝ) :
    KineticPoint n → ℝ :=
  fun p => ũ (p.time, spatialPack (p.position - g p.time) p.velocity)

/-- The straightened point `(σ, (y - g(σ), z))` of an absolute kinetic point. -/
def straightenedPoint (g : ℝ → Vec n) (p : KineticPoint n) : TimeVelocity (n + n) :=
  (p.time, spatialPack (p.position - g p.time) p.velocity)

theorem continuous_spatialPack :
    Continuous (fun q : Vec n × Vec n => spatialPack q.1 q.2) :=
  (contDiff_spatialPack (m := 0) contDiff_fst contDiff_snd).continuous

theorem continuous_straightenedPoint {g : ℝ → Vec n} (hg : Continuous g) :
    Continuous (straightenedPoint g) :=
  continuous_time.prodMk (continuous_spatialPack.comp
    ((continuous_position.sub (hg.comp continuous_time)).prodMk continuous_velocity))

section Blocks

theorem vecDot_spatialPack_right (a b : Vec n) (w : Vec (n + n)) :
    vecDot w (spatialPack a b) = vecDot (spatialY w) a + vecDot (spatialZ w) b := by
  rw [vecDot_eq_spatial]
  simp

theorem vecDot_spatialPack_left (a b : Vec n) (w : Vec (n + n)) :
    vecDot (spatialPack a b) w = vecDot a (spatialY w) + vecDot b (spatialZ w) := by
  rw [vecDot_comm, vecDot_spatialPack_right, vecDot_comm, vecDot_comm b]

/-- Contraction with the block matrix `diag(A, ε I)` splits along the blocks. -/
theorem matrixContraction_viscousBlockMatrix (A : Mat n) (ε : ℝ) (H : Mat (n + n)) :
    matrixContraction (viscousBlockMatrix A ε) H =
      matrixContraction A (fun i j => H (Fin.castAdd n i) (Fin.castAdd n j)) +
        ε * ∑ i : Fin n, H (Fin.natAdd n i) (Fin.natAdd n i) := by
  simp only [matrixContraction, Fin.sum_univ_add, viscousBlockMatrix_castAdd_castAdd,
    viscousBlockMatrix_castAdd_addNat, viscousBlockMatrix_addNat_castAdd,
    viscousBlockMatrix_addNat_addNat, zero_mul, sum_const_zero, add_zero, zero_add,
    Matrix.one_apply, Fin.natAdd_eq_addNat]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end Blocks

section Derivatives

variable {g : ℝ → Vec n} {ũ : TimeVelocity (n + n) → ℝ} {p : KineticPoint n}

/-- The velocity gradient of the pullback is the transported block of the spatial gradient. -/
theorem kineticVelocityGradient_straightenedPullback
    (h : DifferentiableAt ℝ (fun X => ũ (p.time, X)) (straightenedPoint g p).2) :
    kineticVelocityGradient (straightenedPullback g ũ) p =
      spatialZ (scalarSpatialGradient ũ (straightenedPoint g p)) := by
  have := classicalGradient_comp_block
    (f := fun X => ũ (p.time, X)) (ι := fun z' => spatialPack (p.position - g p.time) z')
    (hasFDerivAt_pack_right (p.position - g p.time) p.velocity) h (e := Fin.natAdd n)
    (fun i => embedZCLM_basisVec i)
  exact this

/-- The diffused Hessian of the pullback is the `YY` block of the spatial Hessian. -/
theorem diffusedHessian_straightenedPullback
    (h : ContDiffAt ℝ 2 (fun X => ũ (p.time, X)) (straightenedPoint g p).2) (i j : Fin n) :
    diffusedHessian (straightenedPullback g ũ) p i j =
      scalarSpatialHessian ũ (straightenedPoint g p) (Fin.castAdd n i) (Fin.castAdd n j) := by
  have := hessian_comp_block
    (f := fun X => ũ (p.time, X)) (ι := fun y' => spatialPack (y' - g p.time) p.velocity)
    (fun y' => hasFDerivAt_pack_left (g p.time) p.velocity y') (y := p.position) h
    (e := Fin.castAdd n) (fun i => embedYCLM_basisVec i) i j
  exact this

/-- The velocity Hessian of the pullback is the `zz` block of the spatial Hessian. -/
theorem kineticVelocityHessian_straightenedPullback
    (h : ContDiffAt ℝ 2 (fun X => ũ (p.time, X)) (straightenedPoint g p).2) (i j : Fin n) :
    kineticVelocityHessian (straightenedPullback g ũ) p i j =
      scalarSpatialHessian ũ (straightenedPoint g p) (Fin.natAdd n i) (Fin.natAdd n j) := by
  have := hessian_comp_block
    (f := fun X => ũ (p.time, X)) (ι := fun z' => spatialPack (p.position - g p.time) z')
    (fun z' => hasFDerivAt_pack_right (p.position - g p.time) z') (y := p.velocity) h
    (e := Fin.natAdd n) (fun i => embedZCLM_basisVec i) i j
  exact this

/-- The time derivative of the pullback: the straightened time derivative plus the drift
term `-g'(σ) · ∇_Y ũ` produced by the moving frame. -/
theorem kineticTimeDerivative_straightenedPullback
    (hg : DifferentiableAt ℝ g p.time) (hũ : DifferentiableAt ℝ ũ (straightenedPoint g p)) :
    kineticTimeDerivative (straightenedPullback g ũ) p =
      scalarTimeDerivative ũ (straightenedPoint g p) +
        vecDot (-deriv g p.time)
          (spatialY (scalarSpatialGradient ũ (straightenedPoint g p))) := by
  set X := (straightenedPoint g p).2 with hX
  set L := fderiv ℝ ũ (straightenedPoint g p) with hL
  have hL' := hũ.hasFDerivAt
  -- the curve `r ↦ (r, (y - g r, z))`
  have hcurve1 : HasDerivAt (fun r : ℝ => p.position - g r) (-deriv g p.time) p.time :=
    hg.hasDerivAt.const_sub p.position
  have hcurve2 : HasDerivAt (fun r : ℝ => spatialPack (p.position - g r) p.velocity)
      (spatialPack (-deriv g p.time) 0) p.time := by
    have h : HasDerivAt (fun r : ℝ => embedYCLM n (p.position - g r) + spatialPack 0 p.velocity)
        (embedYCLM n (-deriv g p.time)) p.time :=
      HasDerivAt.add_const _ ((embedYCLM n).hasFDerivAt.comp_hasDerivAt p.time hcurve1)
    have hfun : (fun r : ℝ => spatialPack (p.position - g r) p.velocity) =
        fun r : ℝ => embedYCLM n (p.position - g r) + spatialPack 0 p.velocity := by
      funext r
      rw [embedYCLM_apply, ← spatialPack_add, add_zero, zero_add]
    rw [hfun]
    exact h
  have hcurve :=
    HasDerivAt.prodMk (hasDerivAt_id p.time) hcurve2
  have hcomp := hL'.comp_hasDerivAt p.time hcurve
  have h1 : kineticTimeDerivative (straightenedPullback g ũ) p =
      L (1, spatialPack (-deriv g p.time) 0) := by
    have : (fun r : ℝ => straightenedPullback g ũ ⟨r, p.position, p.velocity⟩) =
        ũ ∘ (fun r : ℝ => (r, spatialPack (p.position - g r) p.velocity)) := rfl
    unfold kineticTimeDerivative
    rw [this]
    exact hcomp.deriv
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
      vecDot (-deriv g p.time)
        (spatialY (scalarSpatialGradient ũ (straightenedPoint g p))) := by
    have hslice :=
      hL'.comp X (hasFDerivAt_prodMk_right p.time X)
    have h2 : fderiv ℝ (fun X' => ũ (p.time, X')) X = L.comp (ContinuousLinearMap.inr ℝ ℝ
        (Vec (n + n))) := hslice.fderiv
    have h3 := fderiv_apply_eq_vecDot_classicalGradient (fun X' => ũ (p.time, X')) X
      (spatialPack (-deriv g p.time) 0)
    rw [h2] at h3
    change L (0, spatialPack (-deriv g p.time) 0) = _ at h3
    rw [h3]
    show vecDot (scalarSpatialGradient ũ (straightenedPoint g p)) _ = _
    rw [vecDot_spatialPack_right, vecDot_comm]
    simp [vecDot]
  rw [h1, hsplit, htime, hspace]

end Derivatives

section Operator

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n} {ε : ℝ}
  {g : ℝ → Vec n} {ũ : TimeVelocity (n + n) → ℝ} {p : KineticPoint n}

/-- The straightened coefficient at the straightened point of `p` is the block matrix of the
original coefficient at `p`. -/
theorem straightenedCoefficient_straightenedPoint (B : FullKineticCoefficient n)
    (g : ℝ → Vec n) (ε : ℝ) (p : KineticPoint n) :
    straightenedCoefficient B g ε (straightenedPoint g p).1 (straightenedPoint g p).2 =
      viscousBlockMatrix (B p.time p.position p.velocity) ε := by
  simp [straightenedCoefficient, straightenedPoint]

/-- The straightened drift at the straightened point of `p`. -/
theorem straightenedDrift_straightenedPoint (b : Vec n → Vec n) (g : ℝ → Vec n)
    (p : KineticPoint n) :
    straightenedDrift b g (straightenedPoint g p).1 (straightenedPoint g p).2 =
      spatialPack (-deriv g p.time) (b p.position) := by
  simp [straightenedDrift, straightenedPoint]

/-- **Chain-rule transfer of the operator.**  At a point where `ũ` is jointly differentiable and
its spatial slice is `C²`, the viscous transported operator `L_ε` of the pullback
`u(σ, y, z) = ũ(σ, (y - g(σ), z))` equals the straightened scalar operator
`∂σ + diag(B, ε I) : D² + (-g', b(g + Y)) · ∇` of `ũ` at `(σ, (y - g(σ), z))`. -/
theorem viscousTransportedOperator_straightenedPullback
    (hg : DifferentiableAt ℝ g p.time) (hũ : DifferentiableAt ℝ ũ (straightenedPoint g p))
    (hslice : ContDiffAt ℝ 2 (fun X => ũ (p.time, X)) (straightenedPoint g p).2) :
    viscousTransportedOperator B b ε (straightenedPullback g ũ) p =
      scalarParabolicOperator (straightenedCoefficient B g ε) (straightenedDrift b g) ũ
        (straightenedPoint g p) := by
  have hdiff : DifferentiableAt ℝ (fun X => ũ (p.time, X)) (straightenedPoint g p).2 :=
    hslice.differentiableAt (by norm_num)
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply,
    scalarParabolicOperator_apply, kineticTimeDerivative_straightenedPullback hg hũ,
    kineticVelocityGradient_straightenedPullback hdiff,
    straightenedCoefficient_straightenedPoint, straightenedDrift_straightenedPoint,
    matrixContraction_viscousBlockMatrix, vecDot_spatialPack_left]
  have hH : (fun i j => scalarSpatialHessian ũ (straightenedPoint g p) (Fin.castAdd n i)
      (Fin.castAdd n j)) = diffusedHessian (straightenedPullback g ũ) p := by
    funext i j
    exact (diffusedHessian_straightenedPullback hslice i j).symm
  have hV : ∑ i, kineticVelocityHessian (straightenedPullback g ũ) p i i =
      ∑ i : Fin n, scalarSpatialHessian ũ (straightenedPoint g p) (Fin.natAdd n i)
        (Fin.natAdd n i) :=
    sum_congr rfl fun i _ => kineticVelocityHessian_straightenedPullback hslice i i
  rw [hH, hV]
  simp
  ring

end Operator

section Regularity

variable {g : ℝ → Vec n} {ũ : TimeVelocity (n + n) → ℝ} {p : KineticPoint n}

/-- Joint differentiability of `ũ` at the straightened point and differentiability of `g` give
differentiability of the time slice of the pullback. -/
theorem differentiableAt_time_straightenedPullback (hg : DifferentiableAt ℝ g p.time)
    (hũ : DifferentiableAt ℝ ũ (straightenedPoint g p)) :
    DifferentiableAt ℝ (fun r => straightenedPullback g ũ ⟨r, p.position, p.velocity⟩) p.time := by
  have hc : DifferentiableAt ℝ (fun r : ℝ => spatialPack (p.position - g r) p.velocity)
      p.time := by
    have h : DifferentiableAt ℝ (fun r : ℝ => embedYCLM n (p.position - g r) +
        spatialPack 0 p.velocity) p.time :=
      ((embedYCLM n).differentiableAt.comp p.time (hg.const_sub p.position)).add_const _
    have hfun : (fun r : ℝ => spatialPack (p.position - g r) p.velocity) =
        fun r : ℝ => embedYCLM n (p.position - g r) + spatialPack 0 p.velocity := by
      funext r
      rw [embedYCLM_apply, ← spatialPack_add, add_zero, zero_add]
    rwa [hfun]
  exact DifferentiableAt.comp (g := ũ) (f := fun r : ℝ => (r, spatialPack (p.position - g r)
    p.velocity)) p.time hũ (differentiableAt_id.prodMk hc)

/-- `C²` regularity of the spatial slice of `ũ` at the straightened point gives `C²` regularity
of the diffused slice of the pullback. -/
theorem contDiffAt_position_straightenedPullback
    (hslice : ContDiffAt ℝ 2 (fun X => ũ (p.time, X)) (straightenedPoint g p).2) :
    ContDiffAt ℝ 2 (fun y => straightenedPullback g ũ ⟨p.time, y, p.velocity⟩) p.position :=
  ContDiffAt.comp (g := fun X => ũ (p.time, X))
    (f := fun y : Vec n => spatialPack (y - g p.time) p.velocity) p.position hslice
    (contDiff_spatialPack (contDiff_id.sub contDiff_const) contDiff_const).contDiffAt

/-- `C²` regularity of the spatial slice of `ũ` at the straightened point gives `C²` regularity
of the transported slice of the pullback. -/
theorem contDiffAt_velocity_straightenedPullback
    (hslice : ContDiffAt ℝ 2 (fun X => ũ (p.time, X)) (straightenedPoint g p).2) :
    ContDiffAt ℝ 2 (fun z => straightenedPullback g ũ ⟨p.time, p.position, z⟩) p.velocity :=
  ContDiffAt.comp (g := fun X => ũ (p.time, X))
    (f := fun z : Vec n => spatialPack (p.position - g p.time) z) p.velocity hslice
    (contDiff_spatialPack contDiff_const contDiff_id).contDiffAt

/-- The pullback is slice regular wherever `ũ` is jointly differentiable with a `C²` spatial
slice.  This is the regularity hypothesis of the comparison theorems. -/
theorem isSliceRegularAt_straightenedPullback (hg : DifferentiableAt ℝ g p.time)
    (hũ : DifferentiableAt ℝ ũ (straightenedPoint g p))
    (hslice : ContDiffAt ℝ 2 (fun X => ũ (p.time, X)) (straightenedPoint g p).2) :
    IsSliceRegularAt (straightenedPullback g ũ) p :=
  ⟨differentiableAt_time_straightenedPullback hg hũ,
    contDiffAt_position_straightenedPullback hslice,
    contDiffAt_velocity_straightenedPullback hslice⟩

end Regularity
end

section
open HypoellipticAleksandrov.Parabolic Set Filter
open scoped Topology ContDiff
variable {n : ℕ}

/-- Membership of a point in the frontier of the moving domain. -/
theorem mem_frontier_movingDomain_iff {Ω : Set (Vec n)} {γ : ℝ → Vec n} {σ : ℝ}
    {y : Vec n} : y ∈ frontier (movingDomain Ω γ σ) ↔ y - γ σ ∈ frontier Ω := by
  have h : movingDomain Ω γ σ = (Homeomorph.subRight (γ σ)) ⁻¹' Ω := by
    rw [movingDomain, ← preimage_subRight_eq_translateSet]
    rfl
  rw [h, ← Homeomorph.preimage_frontier]
  rfl

section Dirichlet

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n} {ε : ℝ}
  {g : ℝ → Vec n} {ũ : TimeVelocity (n + n) → ℝ} {D : Set (Vec (n + n))}

end Dirichlet

section Past

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n} {ε : ℝ}
  {g : ℝ → Vec n} {ũ : TimeVelocity (n + n) → ℝ}

end Past

/-- A smooth curve is continuous and piecewise `C¹` (with a single piece). -/
theorem isContinuousPiecewiseC1_of_contDiff {g : ℝ → Vec n}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : IsContinuousPiecewiseC1 g := by
  refine ⟨hg.continuous, fun a b hab => ⟨0, ![a, b], ?_, rfl, rfl, fun i => ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact (hg.contDiffOn (s := Icc _ _)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
end

section
open Set
open scoped CompactlySupported ContDiff
variable {n : ℕ} (Ω : Set (Vec n)) (γ : ℝ → Vec n) (τ : ℝ)

/-- Smooth compactly supported functions on the ambient state with support in the terminal
fiber, as a real vector space of functions. -/
def terminalProbeSubmodule : Submodule ℝ (EvolutionAmbientState n → ℝ) where
  carrier := {F | ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
    tsupport F ⊆ evolutionStateSet Ω γ τ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun {F G} hF hG =>
    ⟨hF.1.add hG.1, hF.2.1.add hG.2.1,
      (tsupport_add F G).trans (union_subset hF.2.2 hG.2.2)⟩
  smul_mem' := fun c F hF =>
    ⟨contDiff_const.smul hF.1, hF.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) F).trans hF.2.2⟩

variable {Ω γ τ}

/-- A probe vanishes outside the terminal fiber. -/
theorem terminalProbe_apply_eq_zero (F : terminalProbeSubmodule Ω γ τ)
    {q : EvolutionAmbientState n} (hq : q ∉ evolutionStateSet Ω γ τ) : F.1 q = 0 := by
  by_contra h
  exact hq (F.2.2.2 (subset_tsupport _ h))

/-- The bounded Borel datum underlying a probe. -/
def terminalProbeDatum (F : terminalProbeSubmodule Ω γ τ) :
    BoundedBorel (EvolutionAmbientState n) :=
  ⟨F.1, F.2.1.continuous.measurable, by
    obtain ⟨C, hC⟩ := F.2.2.1.exists_bound_of_continuous F.2.1.continuous
    exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩⟩

/-- The datum of a probe is a smooth compactly supported terminal datum. -/
theorem terminalProbeDatum_isSmoothCompact (F : terminalProbeSubmodule Ω γ τ) :
    IsSmoothCompactTerminalDatum Ω γ τ (terminalProbeDatum F) := F.2

/-- Every smooth compactly supported terminal datum is the datum of a probe. -/
def terminalProbeOfDatum (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) : terminalProbeSubmodule Ω γ τ :=
  ⟨F.1, hF⟩

theorem terminalProbeDatum_ofDatum (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    terminalProbeDatum (terminalProbeOfDatum F hF) = F :=
  BoundedBorel.ext fun _ => rfl

/-- The restriction of a smooth compactly supported function with support in `U` to the
subtype `U` has compact support. -/
theorem hasCompactSupport_comp_subtype_val {E : Type*} [TopologicalSpace E] {U : Set E}
    {F : E → ℝ} (hF : HasCompactSupport F) (hFU : tsupport F ⊆ U) :
    HasCompactSupport (fun x : U => F x) := by
  have hK : IsCompact ((Subtype.val : U → E) ⁻¹' tsupport F) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr hFU]
    exact hF
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  exact closure_minimal (fun x hx => subset_tsupport F hx)
    ((isClosed_tsupport F).preimage continuous_subtype_val)

/-- The restriction of a probe to the terminal fiber, as a compactly supported continuous
function on the open state fiber. -/
def terminalProbeCc (F : terminalProbeSubmodule Ω γ τ) :
    C_c(EvolutionState Ω γ τ, ℝ) where
  toFun x := F.1 x.1
  continuous_toFun := F.2.1.continuous.comp continuous_subtype_val
  hasCompactSupport' := hasCompactSupport_comp_subtype_val F.2.2.1 F.2.2.2

/-- Restriction of probes to the terminal fiber, as a linear map. -/
def terminalProbeCcLinear :
    terminalProbeSubmodule Ω γ τ →ₗ[ℝ] C_c(EvolutionState Ω γ τ, ℝ) where
  toFun := terminalProbeCc
  map_add' F G := by ext x; rfl
  map_smul' c F := by ext x; rfl

/-- A probe is bounded by `c` everywhere iff its restriction to the fiber is. -/
theorem terminalProbe_abs_le {F : terminalProbeSubmodule Ω γ τ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EvolutionState Ω γ τ, |terminalProbeCc F x| ≤ c) (q : EvolutionAmbientState n) :
    |F.1 q| ≤ c := by
  by_cases hq : q ∈ evolutionStateSet Ω γ τ
  · exact h ⟨q, hq⟩
  · rw [terminalProbe_apply_eq_zero F hq]; simpa using hc

/-- A probe is nonnegative everywhere iff its restriction to the fiber is. -/
theorem terminalProbe_nonneg {F : terminalProbeSubmodule Ω γ τ}
    (h : ∀ x : EvolutionState Ω γ τ, 0 ≤ terminalProbeCc F x) (q : EvolutionAmbientState n) :
    0 ≤ F.1 q := by
  by_cases hq : q ∈ evolutionStateSet Ω γ τ
  · exact h ⟨q, hq⟩
  · rw [terminalProbe_apply_eq_zero F hq]

/-- Squares of probes are probes, and restrict to the pointwise square. -/
theorem exists_terminalProbe_sq (F : terminalProbeSubmodule Ω γ τ) :
    ∃ G : terminalProbeSubmodule Ω γ τ,
      terminalProbeCcLinear G = terminalProbeCcLinear F * terminalProbeCcLinear F := by
  refine ⟨⟨F.1 * F.1, F.2.1.mul F.2.1, F.2.2.1.mul_left,
    (tsupport_mul_subset_left (f := F.1) (g := F.1)).trans F.2.2.2⟩, ?_⟩
  ext x
  rfl

/-- Smooth probes are uniformly dense among compactly supported continuous tests on the open
fiber (the terminal functional in the `C_c` form). -/
theorem exists_terminalProbe_close (hΩ : IsOpen Ω) (f : C_c(EvolutionState Ω γ τ, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : terminalProbeSubmodule Ω γ τ, ∀ x, |terminalProbeCcLinear F x - f x| ≤ ε := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_terminal_test_close_of_isOpen hΩ γ τ f ε hε
  exact ⟨terminalProbeOfDatum F hF, hFf⟩
end

section
open HypoellipticAleksandrov.Parabolic Set
/-- Premise stating the conclusion of
`exists_classical_terminalSolution` (classical terminal solution for every smooth compactly
supported terminal datum, with the global bound by every uniform bound on the datum, and
uniqueness on the past closed cylinder).  It supplies the existence half of the statement below and
is discharged by that theorem. -/
def ClassicalTerminalExistence {n : ℕ} (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n) : Prop :=
  ∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
    IsSmoothCompactTerminalDatum Ω γ τ F →
    ∃ u : KineticPoint n → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ C : ℝ, 0 ≤ C → (∀ q, |F q| ≤ C) →
        ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ))

section Outside

variable {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
  {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ}

/-- Sums of classical terminal solutions solve the problem for the summed data. -/
theorem IsClassicalTerminalSolution.add (hΩ : IsOpen Ω) (hγ : Continuous γ)
    {F G : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b τ G v) :
    IsClassicalTerminalSolution Ω γ B b τ (F + G) (fun q => u q + v q) := by
  have hu' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  have hv' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ G v).2 hv
  refine ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ (F + G) _).1 ?_)
  obtain ⟨⟨C₁, hC₁0, hC₁⟩, hc₁, hs₁, hop₁, ht₁, hl₁⟩ := hu'
  obtain ⟨⟨C₂, hC₂0, hC₂⟩, hc₂, hs₂, hop₂, ht₂, hl₂⟩ := hv'
  refine ⟨⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun p hp => ?_⟩, hc₁.add hc₂, hs₁.add hs₂, ?_, ?_, ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hC₁ p hp) (hC₂ p hp))
  · intro p hp
    have h1 := IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C₁, hC₁0, hC₁⟩, hc₁, hs₁, hop₁, ht₁, hl₁⟩ hp
    have h2 := IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C₂, hC₂0, hC₂⟩, hc₂, hs₂, hop₂, ht₂, hl₂⟩ hp
    rw [viscousTransportedOperator_add h1 h2, hop₁ p hp, hop₂ p hp]
    simp
  · intro p hp
    simp
    rw [ht₁ p hp, ht₂ p hp]
  · intro p hp
    show u p + v p = 0
    rw [hl₁ p hp, hl₂ p hp]
    simp

/-- Real multiples of classical terminal solutions solve the problem for the scaled data. -/
theorem IsClassicalTerminalSolution.smul (hΩ : IsOpen Ω) (hγ : Continuous γ) (c : ℝ)
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) :
    IsClassicalTerminalSolution Ω γ B b τ (c • F) (fun q => c * u q) := by
  have hu' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  refine ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ (c • F) _).1 ?_)
  obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ := hu'
  refine ⟨⟨|c| * C, mul_nonneg (abs_nonneg c) hC0, fun p hp => ?_⟩,
    continuousOn_const.mul hc, contDiffOn_const.mul hs, ?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC p hp) (abs_nonneg c)
  · intro p hp
    have h1 := IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ hp
    rw [viscousTransportedOperator_const_mul c h1, hop p hp]
    simp
  · intro p hp
    simp only [BoundedBorel.smul_apply, smul_eq_mul]
    rw [ht p hp]
  · intro p hp
    show c * u p = 0
    rw [hl p hp]
    simp

/-- Two classical terminal solutions with the same datum agree on the past closed cylinder. -/
theorem IsClassicalTerminalSolution.eqOn_of_lam {lam Lam : ℝ} (hΩ : IsOpen Ω)
    (hγ : Continuous γ) (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} (hb : HasEuclideanLipschitzDrift Lb b)
    {F : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b τ F v) :
    EqOn u v (evolutionPastClosedCylinder Ω γ τ) := fun _ hp =>
  classical_unique hΩ hγ hlam hB hb le_rfl zero_le_one
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu)
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F v).2 hv) _ hp

/-- A fixed-time source state at an earlier time lies in the past closed cylinder. -/
theorem mk_mem_evolutionPastClosedCylinder {σ : ℝ} (hστ : σ ≤ τ)
    (p : EvolutionState Ω γ σ) :
    (⟨σ, p.1.1, p.1.2⟩ : KineticPoint n) ∈ evolutionPastClosedCylinder Ω γ τ :=
  ⟨hστ, subset_closure p.2.1⟩

end Outside

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

/-- The point value of the terminal evolution at the source state `p` is well defined:
there is exactly one real number which is the value at `(σ, p)` of some classical terminal
solution with datum `F`. -/
theorem exists_unique_terminalValue
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃! x : ℝ, ∃ u : KineticPoint n → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      u ⟨σ, p.1.1, p.1.2⟩ = x := by
  obtain ⟨u, hu, -, -⟩ := hEx τ F hF
  refine ⟨u ⟨σ, p.1.1, p.1.2⟩, ⟨u, hu, rfl⟩, ?_⟩
  rintro x ⟨v, hv, rfl⟩
  exact IsClassicalTerminalSolution.eqOn_of_lam
    (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hlam hB_ell hb_lipschitz hv hu
    (mk_mem_evolutionPastClosedCylinder hστ p)

/-- The unique real value `S σ τ hστ p F hF` of the terminal evolution at the source
state `p`, chosen from the `∃!` statement `exists_unique_terminalValue`. -/
def terminalValue
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) : ℝ :=
  (exists_unique_terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF).choose

local notation "S" => terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The chosen value is the value of some classical terminal solution. -/
theorem terminalValue_spec
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u : KineticPoint n → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      u ⟨σ, p.1.1, p.1.2⟩ = S σ τ hστ p F hF :=
  (exists_unique_terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    σ τ hστ p F hF).choose_spec.1

/-- The chosen value equals the value of every classical terminal solution. -/
theorem terminalValue_eq_of_solution
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F)
    (u : KineticPoint n → ℝ)
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) :
    S σ τ hστ p F hF = u ⟨σ, p.1.1, p.1.2⟩ :=
  ((exists_unique_terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    σ τ hστ p F hF).choose_spec.2 _ ⟨u, hu, rfl⟩).symm

end EvolutionData
end

end HypoellipticAleksandrov.KineticAleksandrov
