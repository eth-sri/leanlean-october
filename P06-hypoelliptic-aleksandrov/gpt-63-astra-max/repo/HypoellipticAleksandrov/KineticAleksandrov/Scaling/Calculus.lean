module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonGrowth
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Realization

/-!
# Kinetic affine changes of variables

A `KineticAffineScaling` is the source's affine change of variables of the transported
kinetic space `(σ, y, z)` (companion paper, (2.10)):
`σ = σ₀ + a τ`, `y = y₀ + c Y`, `z = z₀ + (a τ) w + e Z`, with `a, c, e > 0`.

* The source kinetic scaling `r ↦ (a, c, e) = (r², r, r³)`, `w = b(v_*)` is
  `KineticAffineScaling.ofRadius` (in `Scaling.Instances`).
* The ellipticity normalization `σ̂ = λ^(1/3) σ`, `v̂ = λ^(-1/3) v`, `ẑ = z` is
  `KineticAffineScaling.ofLambda` (in `Scaling.Instances`).

This file records the coordinate maps (hat to original), their inverses, the rescaled
coefficient and drift, and the compatibility of the moving domains.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory Set
open HypoellipticAleksandrov

/-- The affine change of variables `σ = σ₀ + a τ`, `y = y₀ + c Y`,
`z = z₀ + (a τ) w + e Z` (hat variables `(τ, Y, Z)` to original variables `(σ, y, z)`). -/
structure KineticAffineScaling (d : ℕ) where
  /-- Time scale `a` (the source's `r²`). -/
  a : ℝ
  /-- Diffused-coordinate scale `c` (the source's `r`). -/
  c : ℝ
  /-- Transported-coordinate scale `e` (the source's `r³`). -/
  e : ℝ
  /-- Time origin `σ₀`. -/
  σ₀ : ℝ
  /-- Diffused-coordinate origin `y₀`. -/
  y₀ : PDE.Vec d
  /-- Transported-coordinate origin `z₀`. -/
  z₀ : PDE.Vec d
  /-- Constant transport velocity subtracted from the drift (the source's `b(v_*)`). -/
  w : PDE.Vec d
  a_pos : 0 < a
  c_pos : 0 < c
  e_pos : 0 < e

namespace KineticAffineScaling

variable {d : ℕ} (Φ : KineticAffineScaling d)

/-! ### Coordinate maps, hat to original -/

/-- Original time from hat time. -/
def time (τ : ℝ) : ℝ := Φ.σ₀ + Φ.a * τ

/-- Original diffused coordinate from the hat one. -/
def position (Y : PDE.Vec d) : PDE.Vec d := Φ.y₀ + Φ.c • Y

/-- Original transported coordinate from the hat one, at hat time `τ`. -/
def transport (τ : ℝ) (Z : PDE.Vec d) : PDE.Vec d :=
  Φ.z₀ + (Φ.a * τ) • Φ.w + Φ.e • Z

/-- Hat time from original time. -/
def timeInv (σ : ℝ) : ℝ := (σ - Φ.σ₀) / Φ.a

/-- Hat diffused coordinate from the original one. -/
def positionInv (y : PDE.Vec d) : PDE.Vec d := Φ.c⁻¹ • (y - Φ.y₀)

/-- Hat transported coordinate from the original one, at hat time `τ`. -/
def transportInv (τ : ℝ) (z : PDE.Vec d) : PDE.Vec d :=
  Φ.e⁻¹ • (z - Φ.z₀ - (Φ.a * τ) • Φ.w)

theorem time_timeInv σ : Φ.time (Φ.timeInv σ) = σ := by
  unfold time timeInv
  rw [mul_div_cancel₀ _ Φ.a_pos.ne']
  ring

theorem timeInv_time τ : Φ.timeInv (Φ.time τ) = τ := by
  unfold time timeInv
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ Φ.a_pos.ne']

theorem position_positionInv y : Φ.position (Φ.positionInv y) = y := by
  unfold position positionInv
  rw [smul_smul, mul_inv_cancel₀ Φ.c_pos.ne', one_smul]
  abel

theorem positionInv_position Y : Φ.positionInv (Φ.position Y) = Y := by
  unfold position positionInv
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ Φ.c_pos.ne', one_smul]

theorem transport_transportInv τ z :
    Φ.transport τ (Φ.transportInv τ z) = z := by
  unfold transport transportInv
  rw [smul_smul, mul_inv_cancel₀ Φ.e_pos.ne', one_smul]
  abel

theorem transportInv_transport τ Z :
    Φ.transportInv τ (Φ.transport τ Z) = Z := by
  unfold transport transportInv
  have : Φ.z₀ + (Φ.a * τ) • Φ.w + Φ.e • Z - Φ.z₀ - (Φ.a * τ) • Φ.w = Φ.e • Z := by abel
  rw [this, smul_smul, inv_mul_cancel₀ Φ.e_pos.ne', one_smul]

theorem continuous_position : Continuous Φ.position := by
  unfold position
  fun_prop

theorem continuous_positionInv : Continuous Φ.positionInv := by
  unfold positionInv
  fun_prop

theorem continuous_transport τ : Continuous (Φ.transport τ) := by
  unfold transport
  fun_prop

theorem continuous_transportInv τ : Continuous (Φ.transportInv τ) := by
  unfold transportInv
  fun_prop

/-- The change of the diffused coordinate as a homeomorphism. -/
def positionHomeo : PDE.Vec d ≃ₜ PDE.Vec d where
  toFun := Φ.position
  invFun := Φ.positionInv
  left_inv := Φ.positionInv_position
  right_inv := Φ.position_positionInv
  continuous_toFun := Φ.continuous_position
  continuous_invFun := Φ.continuous_positionInv

/-- The change of the ambient fixed-time state `(y, z)`, hat to original, at hat time `τ`. -/
def ambientHomeo (τ : ℝ) : EvolutionAmbientState d ≃ₜ EvolutionAmbientState d where
  toFun x := (Φ.position x.1, Φ.transport τ x.2)
  invFun x := (Φ.positionInv x.1, Φ.transportInv τ x.2)
  left_inv x := by
    simp only [Φ.positionInv_position, Φ.transportInv_transport]
  right_inv x := by
    simp only [Φ.position_positionInv, Φ.transport_transportInv]
  continuous_toFun := (Φ.continuous_position.comp continuous_fst).prodMk
    ((Φ.continuous_transport τ).comp continuous_snd)
  continuous_invFun := (Φ.continuous_positionInv.comp continuous_fst).prodMk
    ((Φ.continuous_transportInv τ).comp continuous_snd)

/-- The ambient change of variables as a measurable equivalence. -/
def ambientEquiv (τ : ℝ) : EvolutionAmbientState d ≃ᵐ EvolutionAmbientState d :=
  (Φ.ambientHomeo τ).toMeasurableEquiv

@[simp] theorem ambientEquiv_apply τ x :
    Φ.ambientEquiv τ x = (Φ.position x.1, Φ.transport τ x.2) := rfl

@[simp] theorem ambientEquiv_symm_apply τ x :
    (Φ.ambientEquiv τ).symm x = (Φ.positionInv x.1, Φ.transportInv τ x.2) := rfl

/-! ### The change of variables on kinetic points -/

/-- The change of variables on kinetic points `(τ, Y, Z) ↦ (σ, y, z)`. -/
def point (p : KineticPoint d) : KineticPoint d :=
  ⟨Φ.time p.time, Φ.position p.position, Φ.transport p.time p.velocity⟩

/-- The inverse change of variables on kinetic points. -/
def pointInv (p : KineticPoint d) : KineticPoint d :=
  ⟨Φ.timeInv p.time, Φ.positionInv p.position,
    Φ.transportInv (Φ.timeInv p.time) p.velocity⟩

@[simp] theorem point_time p : (Φ.point p).time = Φ.time p.time := rfl

@[simp] theorem point_position p :
    (Φ.point p).position = Φ.position p.position := rfl

theorem point_pointInv p : Φ.point (Φ.pointInv p) = p := by
  simp [point, pointInv, Φ.time_timeInv, Φ.position_positionInv, Φ.transport_transportInv]

theorem pointInv_point p : Φ.pointInv (Φ.point p) = p := by
  simp [point, pointInv, Φ.timeInv_time, Φ.positionInv_position, Φ.transportInv_transport]

/-- The change of variables on raw coordinates `(σ, (y, z))`. -/
def raw (q : ℝ × (PDE.Vec d × PDE.Vec d)) : ℝ × (PDE.Vec d × PDE.Vec d) :=
  (Φ.time q.1, (Φ.position q.2.1, Φ.transport q.1 q.2.2))

/-- The inverse change of variables on raw coordinates. -/
def rawInv (q : ℝ × (PDE.Vec d × PDE.Vec d)) : ℝ × (PDE.Vec d × PDE.Vec d) :=
  (Φ.timeInv q.1, (Φ.positionInv q.2.1, Φ.transportInv (Φ.timeInv q.1) q.2.2))

theorem raw_rawInv q : Φ.raw (Φ.rawInv q) = q := by
  simp [raw, rawInv, Φ.time_timeInv, Φ.position_positionInv, Φ.transport_transportInv]

theorem contDiff_raw : ContDiff ℝ (⊤ : ℕ∞) Φ.raw := by
  unfold raw time position transport
  fun_prop

theorem contDiff_rawInv : ContDiff ℝ (⊤ : ℕ∞) Φ.rawInv := by
  unfold rawInv timeInv positionInv transportInv
  fun_prop

theorem continuous_point : Continuous Φ.point := by
  exact (KineticPoint.homeomorphProd d).symm.continuous.comp
    (Φ.contDiff_raw.continuous.comp (KineticPoint.homeomorphProd d).continuous)

theorem continuous_pointInv : Continuous Φ.pointInv := by
  exact (KineticPoint.homeomorphProd d).symm.continuous.comp
    (Φ.contDiff_rawInv.continuous.comp (KineticPoint.homeomorphProd d).continuous)

/-! ### Rescaled coefficient and drift -/

/-- The rescaled coefficient `B̂(τ, Y, Z) = (a / c²) B(σ, y, z)`. -/
def coefficient (B : FullKineticCoefficient d) : FullKineticCoefficient d :=
  fun τ Y Z => (Φ.a / Φ.c ^ 2) • B (Φ.time τ) (Φ.position Y) (Φ.transport τ Z)

/-- The rescaled drift `b̂(Y) = (a / e) (b(y₀ + c Y) - w)`. -/
def drift (b : PDE.Vec d → PDE.Vec d) : PDE.Vec d → PDE.Vec d :=
  fun Y => (Φ.a / Φ.e) • (b (Φ.position Y) - Φ.w)

/-! ### Compatibility of the moving domains -/

/-- The hat moving domains are the preimages of the original ones:
`movingDomain Ω̂ γ̂ τ = {Y | y₀ + c Y ∈ movingDomain Ω γ (σ₀ + a τ)}`. -/
def MapsDomain (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d)
    (Ω' : Set (PDE.Vec d)) (γ' : ℝ → PDE.Vec d) : Prop :=
  ∀ τ, movingDomain Ω' γ' τ = Φ.position ⁻¹' movingDomain Ω γ (Φ.time τ)

variable {Ω Ω' : Set (PDE.Vec d)} {γ γ' : ℝ → PDE.Vec d}

variable {Φ}

section
variable (h : Φ.MapsDomain Ω γ Ω' γ')
include h

theorem MapsDomain.mem_iff τ Y :
    Y ∈ movingDomain Ω' γ' τ ↔ Φ.position Y ∈ movingDomain Ω γ (Φ.time τ) := by
  rw [h]
  rfl

theorem MapsDomain.stateSet_mem_iff τ
    x :
    x ∈ evolutionStateSet Ω' γ' τ ↔
      Φ.ambientEquiv τ x ∈ evolutionStateSet Ω γ (Φ.time τ) := by
  simp [evolutionStateSet, mem_prod, mem_univ, and_true, h.mem_iff, ambientEquiv_apply]

theorem MapsDomain.closure_eq τ :
    closure (movingDomain Ω' γ' τ) = Φ.position ⁻¹' closure (movingDomain Ω γ (Φ.time τ)) := by
  rw [h]
  exact (Φ.positionHomeo.preimage_closure _).symm

theorem MapsDomain.frontier_eq τ :
    frontier (movingDomain Ω' γ' τ) =
      Φ.position ⁻¹' frontier (movingDomain Ω γ (Φ.time τ)) := by
  rw [h]
  exact (Φ.positionHomeo.preimage_frontier _).symm

end

end KineticAffineScaling

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# Moving cylinders under an affine change of variables

For compatible moving domains (`MapsDomain`), every cylinder, terminal face and lateral
frontier of the hat data is the preimage of the corresponding original set under the change
of variables on kinetic points (resp. raw coordinates).
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory Set
open HypoellipticAleksandrov

namespace KineticAffineScaling

variable {d : ℕ} (Φ : KineticAffineScaling d)

section
variable {x y : ℝ}

theorem time_lt_iff : Φ.time x < Φ.time y ↔ x < y := by
  unfold time
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by linarith) Φ.a_pos.le
  · intro h
    nlinarith [Φ.a_pos]

theorem time_le_iff : Φ.time x ≤ Φ.time y ↔ x ≤ y := by
  unfold time
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by linarith) Φ.a_pos
  · intro h
    nlinarith [Φ.a_pos]

theorem time_inj : Φ.time x = Φ.time y ↔ x = y := by
  constructor
  · intro h
    exact le_antisymm (Φ.time_le_iff.1 h.le) (Φ.time_le_iff.1 h.ge)
  · intro h
    rw [h]

end

variable {Ω Ω' : Set (PDE.Vec d)} {γ γ' : ℝ → PDE.Vec d}

/-- Membership in a moving domain, in terms of the subtraction of the curve. -/
theorem mem_movingDomain_iff {y} {σ} :
    y ∈ movingDomain Ω γ σ ↔ y - γ σ ∈ Ω := by
  rw [movingDomain, ← PDE.preimage_subRight_eq_translateSet]
  rfl

variable {Φ}

variable (h : Φ.MapsDomain Ω γ Ω' γ')
include h

theorem MapsDomain.mem_openCylinder_iff τ p :
    p ∈ evolutionPastOpenCylinder Ω' γ' τ ↔
      Φ.point p ∈ evolutionPastOpenCylinder Ω γ (Φ.time τ) := by
  simp [evolutionPastOpenCylinder, mem_ofPred_eq, point_time, point_position, Φ.time_lt_iff,
    h.mem_iff]

theorem MapsDomain.mem_closedCylinder_iff τ p :
    p ∈ evolutionPastClosedCylinder Ω' γ' τ ↔
      Φ.point p ∈ evolutionPastClosedCylinder Ω γ (Φ.time τ) := by
  simp [evolutionPastClosedCylinder, mem_ofPred_eq, point_time, point_position, Φ.time_le_iff,
    h.closure_eq, mem_preimage]

theorem MapsDomain.mem_terminalClosure_iff τ p :
    p ∈ evolutionTerminalClosure Ω' γ' τ ↔
      Φ.point p ∈ evolutionTerminalClosure Ω γ (Φ.time τ) := by
  simp [evolutionTerminalClosure, mem_ofPred_eq, point_time, point_position, Φ.time_inj,
    h.closure_eq, mem_preimage]

theorem MapsDomain.mem_lateralFrontier_iff τ p :
    p ∈ evolutionLateralFrontier Ω' γ' τ ↔
      Φ.point p ∈ evolutionLateralFrontier Ω γ (Φ.time τ) := by
  simp [evolutionLateralFrontier, mem_ofPred_eq, point_time, point_position, Φ.time_le_iff,
    h.frontier_eq, mem_preimage]

theorem MapsDomain.mem_interiorRaw_iff τ q :
    q ∈ evolutionPastInteriorRaw Ω' γ' τ ↔
      Φ.raw q ∈ evolutionPastInteriorRaw Ω γ (Φ.time τ) := by
  simp [evolutionPastInteriorRaw, mem_ofPred_eq, raw, Φ.time_lt_iff, h.mem_iff]

end KineticAffineScaling

end HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-!
# The scaled transported operator (companion paper, (2.11))

For a kinetic affine scaling `Φ` and a function `u` that is `C²` near `Φ p`, the transported
forward operator of the rescaled data applied to `u ∘ Φ` is `a` times the original operator
applied to `u`:
`L̂ (u ∘ Φ) p = a · L u (Φ p)`.  For the source scaling `a = r²` this is
`L u = r⁻² (∂_τ + B_r : D_Y² + b_r · ∇_Z) U`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Scaling

open MeasureTheory Set Filter
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped Topology

variable {d : ℕ}

/-- The raw coordinates `(σ, (y, z))` of a kinetic point. -/
def rawPoint (p : KineticPoint d) : ℝ × (PDE.Vec d × PDE.Vec d) :=
  (p.time, (p.position, p.velocity))

/-- Hessian scaling for an affine change of the slice variable. -/
theorem sliceHessian_affine {g} {y₀} {c : ℝ} {Y : PDE.Vec d}
    (hg : ContDiffAt ℝ 2 g (y₀ + c • Y)) :
    sliceHessian (fun y => g (y₀ + c • y)) Y = c ^ 2 • sliceHessian g (y₀ + c • Y) := by
  set A : PDE.Vec d → PDE.Vec d := fun y => y₀ + c • y with hAdef
  have hAcd : ContDiff ℝ (⊤ : ℕ∞) A := by
    rw [hAdef]
    fun_prop
  have hA : ∀ y, HasFDerivAt A (c • ContinuousLinearMap.id ℝ (PDE.Vec d)) y := by
    intro y
    exact ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul c).const_add y₀
  have hgA : ContDiffAt ℝ 2 (fun y => g (A y)) Y :=
    hg.comp Y (hAcd.contDiffAt.of_le (by norm_cast))
  have hev : ∀ᶠ y in 𝓝 Y, fderiv ℝ (fun y => g (A y)) y = c • fderiv ℝ g (A y) := by
    filter_upwards [(hA Y).continuousAt.tendsto.eventually (hg.eventually (by
      norm_cast))] with y hy
    change fderiv ℝ (g ∘ A) y = _
    rw [fderiv_comp y (hy.differentiableAt (by norm_num)) (hA y).differentiableAt,
      (hA y).fderiv]
    ext v
    simp
  have hc :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp Y (hA Y)
  ext i j
  change _ = c ^ 2 * sliceHessian g (A Y) i j
  rw [sliceHessian_apply_eq_sndFDeriv hgA, sliceHessian_apply_eq_sndFDeriv hg,
    ((hc.const_smul c).congr_of_eventuallyEq hev).fderiv]
  simp
  ring

section
variable {u : KineticPoint d → ℝ} {p : KineticPoint d}
  (hu : DifferentiableAt ℝ (rawLift u) (rawPoint p))
include hu

/-- Time derivative at a point of differentiability of the raw lift. -/
theorem kineticTimeDerivative_eq_fderiv :
    kineticTimeDerivative u p = fderiv ℝ (rawLift u) (rawPoint p) (1, (0, 0)) := by
  exact (hu.hasFDerivAt.comp_hasDerivAt p.time
    ((hasDerivAt_id p.time).prodMk (hasDerivAt_const p.time (p.position, p.velocity)))).deriv

/-- The velocity slice is differentiable, with the derivative of the raw lift. -/
theorem hasFDerivAt_velocitySlice :
    HasFDerivAt (fun v => u ⟨p.time, p.position, v⟩)
      ((fderiv ℝ (rawLift u) (rawPoint p)).comp
        ((0 : PDE.Vec d →L[ℝ] ℝ).prod ((0 : PDE.Vec d →L[ℝ] PDE.Vec d).prod
          (ContinuousLinearMap.id ℝ (PDE.Vec d))))) p.velocity := by
  have hι : HasFDerivAt (fun v => (p.time, (p.position, v)))
      ((0 : PDE.Vec d →L[ℝ] ℝ).prod ((0 : PDE.Vec d →L[ℝ] PDE.Vec d).prod
        (ContinuousLinearMap.id ℝ (PDE.Vec d)))) p.velocity :=
    (hasFDerivAt_const p.time p.velocity).prodMk
      ((hasFDerivAt_const p.position p.velocity).prodMk (hasFDerivAt_id p.velocity))
  exact hu.hasFDerivAt.comp p.velocity hι

/-- The velocity slice has the directional derivative of the raw lift. -/
theorem fderiv_velocitySlice x :
    fderiv ℝ (fun v : PDE.Vec d => u ⟨p.time, p.position, v⟩) p.velocity x =
      fderiv ℝ (rawLift u) (rawPoint p) (0, (0, x)) := by
  rw [(hasFDerivAt_velocitySlice hu).fderiv]
  simp

/-- The dot product with the velocity gradient is a directional derivative. -/
theorem vecDot_kineticVelocityGradient (x : PDE.Vec d) :
    PDE.vecDot x (kineticVelocityGradient u p) =
      fderiv ℝ (rawLift u) (rawPoint p) (0, (0, x)) := by
  rw [← fderiv_velocitySlice hu x, PDE.fderiv_apply_eq_vecDot_classicalGradient]
  rw [PDE.vecDot_comm]
  rfl

end

theorem vecDot_sub_left (x y z : PDE.Vec d) :
    PDE.vecDot (x - y) z = PDE.vecDot x z - PDE.vecDot y z := by
  simp [PDE.vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem vecDot_smul_left c (x z : PDE.Vec d) :
    PDE.vecDot (c • x) z = c * PDE.vecDot x z := by
  simp [PDE.vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem vecDot_kineticVelocityGradient_eq_fderiv u p
    x :
    PDE.vecDot x (kineticVelocityGradient u p) =
      fderiv ℝ (fun v : PDE.Vec d => u ⟨p.time, p.position, v⟩) p.velocity x := by
  rw [PDE.vecDot_comm]
  exact (PDE.fderiv_apply_eq_vecDot_classicalGradient _ _ _).symm

namespace KineticAffineScaling

variable (Φ : KineticAffineScaling d) {u : KineticPoint d → ℝ} {p : KineticPoint d}

section
variable (hu : DifferentiableAt ℝ (rawLift u) (rawPoint (Φ.point p)))
include hu

/-- The time derivative of `u ∘ Φ`: `a (∂_σ u + w · ∇_z u)`, as a directional derivative. -/
theorem kineticTimeDerivative_comp_point :
    kineticTimeDerivative (fun p => u (Φ.point p)) p =
      fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (Φ.a, (0, Φ.a • Φ.w)) := by
  have hid := by
    simpa using HasDerivAt.const_mul Φ.a (hasDerivAt_id p.time)
  have h23 : HasDerivAt (fun r => (Φ.y₀ + Φ.c • p.position,
      Φ.z₀ + (Φ.a * r) • Φ.w + Φ.e • p.velocity)) (0, Φ.a • Φ.w) p.time := (hasDerivAt_const _ _).prodMk
        (((HasDerivAt.smul_const hid Φ.w).const_add Φ.z₀).add_const (Φ.e • p.velocity))
  exact (hu.hasFDerivAt.comp_hasDerivAt p.time ((hid.const_add Φ.σ₀).prodMk h23)).deriv

/-- The velocity gradient of `u ∘ Φ` scales by `e`, tested against any vector. -/
theorem vecDot_kineticVelocityGradient_comp_point x :
    PDE.vecDot x (kineticVelocityGradient (fun p => u (Φ.point p)) p) =
      Φ.e * PDE.vecDot x (kineticVelocityGradient u (Φ.point p)) := by
  have hT : HasFDerivAt (Φ.transport p.time)
      (Φ.e • ContinuousLinearMap.id ℝ (PDE.Vec d)) p.velocity := ((hasFDerivAt_id (𝕜 := ℝ) p.velocity).const_smul Φ.e).const_add _
  rw [vecDot_kineticVelocityGradient_eq_fderiv]
  have hfun : (fun v => (fun p => u (Φ.point p)) ⟨p.time, p.position, v⟩) =
      (u ⟨(Φ.point p).time, (Φ.point p).position, ·⟩) ∘
        Φ.transport p.time := rfl
  rw [hfun, ((hasFDerivAt_velocitySlice hu).comp p.velocity hT).fderiv, vecDot_kineticVelocityGradient hu x]
  simp

end

/-- **Scaled operator** (companion paper, (2.11)): the transported forward operator of the
rescaled data on `u ∘ Φ` is `a` times the original operator on `u`, at every point where
`u` is `C²`. -/
theorem transportedForwardOperator_comp_point B
    b
    (hu : ContDiffAt ℝ 2 (rawLift u) (rawPoint (Φ.point p))) :
    transportedForwardOperator (Φ.coefficient B) (Φ.drift b) (fun p => u (Φ.point p)) p =
      Φ.a * transportedForwardOperator B b u (Φ.point p) := by
  have hd :=
    hu.differentiableAt (by norm_num)
  have hlin : fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (Φ.a, (0, Φ.a • Φ.w)) =
      Φ.a * fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (1, (0, 0)) +
        Φ.a * fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (0, (0, Φ.w)) := by
    have : (Φ.a, (0, Φ.a • Φ.w)) =
        Φ.a • ((1, (0, 0)) : ℝ × (PDE.Vec d × PDE.Vec d)) +
          Φ.a • ((0, (0, Φ.w)) : ℝ × (PDE.Vec d × PDE.Vec d)) := by simp
    rw [this, map_add, map_smul, map_smul]
    rfl
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply,
    kineticTimeDerivative_comp_point Φ hd, hlin, kineticTimeDerivative_eq_fderiv hd,
    show diffusedHessian (fun p => u (Φ.point p)) p = Φ.c ^ 2 • diffusedHessian u (Φ.point p) from by
        rw [diffusedHessian_eq_sliceHessian, diffusedHessian_eq_sliceHessian]
        refine sliceHessian_affine (g := fun y => u ⟨(Φ.point p).time, y,
          (Φ.point p).velocity⟩) ?_
        have hι : ContDiff ℝ (⊤ : ℕ∞) (fun y : PDE.Vec d => (Φ.time p.time, (y,
            Φ.transport p.time p.velocity))) := by
          fun_prop
        exact ContDiffAt.comp (g := rawLift u) (Φ.y₀ + Φ.c • p.position) hu
          (hι.contDiffAt.of_le (by norm_cast))]
  have hcoef : fullKineticCoefficientAt (Φ.coefficient B) p =
      (Φ.a / Φ.c ^ 2) • fullKineticCoefficientAt B (Φ.point p) := rfl
  rw [hcoef, matrixContraction_smul_left, matrixContraction_smul_right]
  have hdrift : Φ.drift b p.position =
      (Φ.a / Φ.e) • (b (Φ.point p).position - Φ.w) := rfl
  rw [hdrift, vecDot_smul_left, vecDot_sub_left,
    vecDot_kineticVelocityGradient_comp_point Φ hd,
    vecDot_kineticVelocityGradient_comp_point Φ hd, vecDot_kineticVelocityGradient hd Φ.w]
  have hc := Φ.c_pos.ne'
  have he := Φ.e_pos.ne'
  field_simp
  ring

end KineticAffineScaling

end HypoellipticAleksandrov.KineticAleksandrov.Scaling
