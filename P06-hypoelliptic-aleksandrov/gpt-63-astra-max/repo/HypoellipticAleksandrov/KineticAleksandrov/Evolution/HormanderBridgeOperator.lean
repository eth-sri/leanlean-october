module

public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import HypoellipticAleksandrov.KineticAleksandrov.HormanderBridge
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Smooth positive square root of a smooth positive-definite matrix field

This module proves the standard fact used in the Hörmander bracket check
Proposition 2.1: if `B : E → Mat d` is smooth (entrywise) with every `B p`
positive definite, then `p ↦ CFC.sqrt (B p)` is smooth (entrywise).

The proof is the inverse function theorem for the squaring map `A ↦ A * A` at the
positive-definite matrix `β₀ = √(B p₀)`.  Its derivative `X ↦ β₀ X + X β₀` is injective
(trace argument), hence a continuous linear equivalence in finite dimension.  The local
inverse agrees with `CFC.sqrt ∘ B` near `p₀` because `CFC.sqrt` is continuous on
positive-semidefinite matrices.
-/

@[expose] public noncomputable section

open scoped MatrixOrder Matrix.Norms.L2Operator Matrix

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {d : ℕ}

/-- The Sylvester map `X ↦ β X + X β`, the derivative of squaring at `β`. -/
def sylvester (β : PDE.Mat d) : PDE.Mat d →ₗ[ℝ] PDE.Mat d :=
  LinearMap.mulLeft ℝ β + LinearMap.mulRight ℝ β

theorem sylvester_apply (β X : PDE.Mat d) : sylvester β X = β * X + X * β := rfl

/-- The Sylvester map of a positive-definite matrix is injective. -/
theorem sylvester_injective {β : PDE.Mat d} (hβ : β.PosDef) :
    Function.Injective (sylvester β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  rw [sylvester_apply] at hX
  have h1 := hβ.posSemidef.conjTranspose_mul_mul_same X
  have htr : (Xᴴ * β * X).trace + (X * β * Xᴴ).trace = 0 := by
    have : (Xᴴ * (β * X + X * β)).trace = 0 := by rw [hX]; simp
    rw [mul_add, Matrix.trace_add] at this
    rw [Matrix.trace_mul_cycle X β Xᴴ]
    rw [← Matrix.mul_assoc] at this
    rw [← Matrix.mul_assoc] at this
    exact this
  have hXy : ∀ y, X.mulVec y = 0 := by
    intro y
    by_contra hy
    have hpos := hβ.dotProduct_mulVec_pos hy
    have h3 : star (X.mulVec y) ⬝ᵥ β.mulVec (X.mulVec y) = 0 := by
      have : star y ⬝ᵥ (Xᴴ * β * X).mulVec y = 0 := by rw [h1.trace_eq_zero_iff.1
        (le_antisymm (by linarith [(hβ.posSemidef.mul_mul_conjTranspose_same X).trace_nonneg]) h1.trace_nonneg)]; simp
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose] at this
      exact this
    linarith
  ext i j
  have := congrFun (hXy (Pi.single j 1)) i
  simpa using this

/-- The positive square root of a positive-definite matrix is positive definite. -/
theorem posDef_sqrt {B : PDE.Mat d} (hB : B.PosDef) : (CFC.sqrt B).PosDef := by
  rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).posDef_iff_mulVec_injective]
  intro x y hxy
  apply hB.mulVec_injective
  simpa [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg] using
    congrArg ((CFC.sqrt B).mulVec) hxy

section
variable {β : PDE.Mat d}

/-- The derivative of squaring at a positive-definite matrix, as a continuous linear
equivalence (finite-dimensional, from injectivity). -/
def sylvesterEquiv (hβ : β.PosDef) : PDE.Mat d ≃L[ℝ] PDE.Mat d :=
  (LinearEquiv.ofInjectiveEndo (sylvester β) (sylvester_injective hβ)).toContinuousLinearEquiv

section
variable (hβ : β.PosDef)

theorem hasFDerivAt_matrix_sq :
    HasFDerivAt (fun A : PDE.Mat d => A * A)
      ((sylvesterEquiv hβ) : PDE.Mat d →L[ℝ] PDE.Mat d) β := by
  refine ((hasFDerivAt_id (𝕜 := ℝ) β).mul' (hasFDerivAt_id β)).congr_fderiv ?_
  ext X : 1
  rfl

end

end

open Filter Topology in
/-- Smoothness of `p ↦ √(B p)` at a point, for a smooth positive-definite field `B`,
in the (`L²`-operator) normed structure on matrices. -/
theorem contDiffAt_sqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → PDE.Mat d) (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hpd : ∀ p, (B p).PosDef) (p₀ : E) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p => CFC.sqrt (B p)) p₀ := by
  set β₀ := CFC.sqrt (B p₀) with hβ₀
  have hβpd : β₀.PosDef := posDef_sqrt (hpd p₀)
  have hsq : β₀ * β₀ = B p₀ := CFC.sqrt_mul_sqrt_self _ (hpd p₀).posSemidef.nonneg
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun A : PDE.Mat d => A * A) β₀ :=
    (contDiff_id.mul contDiff_id).contDiffAt
  have hf' := hasFDerivAt_matrix_sq hβpd
  have hstrict := hf.hasStrictFDerivAt' hf' (by simp)
  set g := hf.localInverse hf' (by simp) with hg
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g (β₀ * β₀) := hf.to_localInverse hf' (by simp)
  rw [hsq] at hg_cd
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => g (B p)) p₀ :=
    hg_cd.comp p₀ hB.contDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun p => CFC.sqrt (B p)) p₀ := by
    have h1 : ContinuousOn (fun p => CFC.sqrt (B p)) Set.univ :=
      (CFC.continuousOn_sqrt (A := PDE.Mat d)).comp hB.continuous.continuousOn
        (fun p _ => (hpd p).posSemidef.nonneg)
    exact h1.continuousAt Filter.univ_mem
  have hev := hstrict.eventually_left_inverse
  have hev2 := hcont.eventually hev
  filter_upwards [hev2] with p hp
  have h2 : g (B p) = CFC.sqrt (B p) := by
    have h3 := hp
    change g (CFC.sqrt (B p) * CFC.sqrt (B p)) = CFC.sqrt (B p) at h3
    rwa [CFC.sqrt_mul_sqrt_self _ (hpd p).posSemidef.nonneg] at h3
  exact h2.symm

/-- Entrywise smoothness is smoothness for the `L²`-operator normed structure. -/
def matrixCLE (d : ℕ) : (Fin d → Fin d → ℝ) ≃L[ℝ] PDE.Mat d :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E → PDE.Mat d)

theorem contDiff_matrix_iff :
    ContDiff ℝ (⊤ : ℕ∞) B ↔ ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p => B p i j) := by
  constructor
  · intro h i j
    exact contDiff_pi.1 (contDiff_pi.1 ((matrixCLE d).symm.contDiff.comp h) i) j
  · intro h
    exact (matrixCLE d).contDiff.comp (contDiff_pi.2 fun i => contDiff_pi.2 (h i))

/-- **Smooth positive square root.**  If `B : E → Mat d` is entrywise smooth and every
`B p` is positive definite, then every entry of `p ↦ CFC.sqrt (B p)` is smooth. -/
theorem contDiff_sqrt_entry (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p => B p i j))
    (hpd : ∀ p, (B p).PosDef) i j :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => CFC.sqrt (B p) i j) :=
      ((contDiff_matrix_iff (fun p => CFC.sqrt (B p))).1
        (contDiff_iff_contDiffAt.2 (contDiffAt_sqrt_comp B ((contDiff_matrix_iff B).2 hB) hpd))) i j

end

/-- A matrix with `lam • 1 ≤ A` for `0 < lam` is positive definite. -/
theorem posDef_of_smul_one_le {lam : ℝ} (hlam : 0 < lam) {A}
    (h : lam • (1 : PDE.Mat d) ≤ A) : A.PosDef := by
  have := (Matrix.PosDef.one.smul hlam).add_posSemidef (Matrix.le_iff.1 h)
  simpa using this

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# Coordinates for the transported evolution operator

The transported operator `Lop = ∂_σ + B(σ,v,z) : D_v² + b(v) · ∇_z` lives on `ℝ^{1+2d}`.
This module fixes the coordinate convention used by the Hörmander bracket check.

A point of `EvolutionVec n = PDE.Vec (n + n + 1)` is read as `(σ, v, z)`:

* index `0` is the time coordinate `σ`;
* indices `succ (castAdd n i)` are the diffused coordinates `v_i` (the `position` field of a
  `KineticPoint`, the `y` variable of `transportedForwardOperator`);
* indices `succ (natAdd n l)` are the transported coordinates `z_l` (the `velocity` field of a
  `KineticPoint`).

`packPoint s v z` assembles a point, and `timeCoord`, `diffusedCoord`, `transportedCoord` are
the (continuous linear) coordinate projections.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-- The ambient dimension `1 + 2d` of the transported evolution problem (written
`d + d + 1`, so that `Fin.cons` and `Fin.append` apply). -/
abbrev EvolutionDim (n : ℕ) : ℕ := n + n + 1

/-- The Euclidean carrier `ℝ^{1+2d}` of the transported evolution problem. -/
abbrev EvolutionVec (n : ℕ) : Type := PDE.Vec (EvolutionDim n)

variable {n : ℕ}

/-- Assemble a point `(σ, v, z)` of `ℝ^{1+2d}`: time `σ`, diffused coordinate `v`,
transported coordinate `z`. -/
def packPoint (s : ℝ) (v z : PDE.Vec n) : EvolutionVec n :=
  Fin.cons s (Fin.append v z)

variable (n) in
/-- The time coordinate `σ`. -/
def timeCoord : EvolutionVec n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (EvolutionDim n) => ℝ) 0

variable (n) in
/-- The diffused coordinate `v ∈ ℝ^d` (the `y` variable of the transported operator). -/
def diffusedCoord : EvolutionVec n →L[ℝ] PDE.Vec n :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (EvolutionDim n) => ℝ)
      (Fin.succ (Fin.castAdd n i))

variable (n) in
/-- The transported coordinate `z ∈ ℝ^d`. -/
def transportedCoord : EvolutionVec n →L[ℝ] PDE.Vec n :=
  ContinuousLinearMap.pi fun l =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (EvolutionDim n) => ℝ)
      (Fin.succ (Fin.natAdd n l))

@[simp] theorem diffusedCoord_apply x i :
    diffusedCoord n x i = x (Fin.succ (Fin.castAdd n i)) := rfl

@[simp] theorem transportedCoord_apply x l :
    transportedCoord n x l = x (Fin.succ (Fin.natAdd n l)) := rfl

section
variable (s : ℝ) (v z : PDE.Vec n)

@[simp] theorem packPoint_zero_apply : packPoint s v z 0 = s := rfl

@[simp] theorem packPoint_diffused_apply i :
    packPoint s v z (Fin.succ (Fin.castAdd n i)) = v i := by
  simp only [packPoint, Fin.cons_succ, Fin.append_left]

@[simp] theorem packPoint_transported_apply l :
    packPoint s v z (Fin.succ (Fin.natAdd n l)) = z l := by
  simp only [packPoint, Fin.cons_succ, Fin.append_right]

@[simp] theorem timeCoord_packPoint :
    timeCoord n (packPoint s v z) = s := rfl

@[simp] theorem diffusedCoord_packPoint :
    diffusedCoord n (packPoint s v z) = v := by
  ext i
  rw [diffusedCoord_apply, packPoint_diffused_apply]

@[simp] theorem transportedCoord_packPoint :
    transportedCoord n (packPoint s v z) = z := by
  ext l
  rw [transportedCoord_apply, packPoint_transported_apply]

end

/-- Two points are equal iff their three coordinate blocks are equal. -/
theorem ext_coords {x y} (ht : timeCoord n x = timeCoord n y)
    (hv : diffusedCoord n x = diffusedCoord n y)
    (hz : transportedCoord n x = transportedCoord n y) : x = y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ht
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · exact congrFun hv a
    · exact congrFun hz b

/-- Every point is the pack of its coordinates. -/
@[simp] theorem packPoint_coords x :
    packPoint (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) = x :=
  ext_coords (by simp) (by simp) (by simp)

theorem packPoint_add s s' (v v' z z' : PDE.Vec n) :
    packPoint (s + s') (v + v') (z + z') = packPoint s v z + packPoint s' v' z' :=
  ext_coords (by simp) (by simp) (by simp)

theorem packPoint_smul c s (v z : PDE.Vec n) :
    packPoint (c * s) (c • v) (c • z) = c • packPoint s v z :=
  ext_coords (by simp) (by simp) (by simp)

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# The Hörmander vector fields of the transported operator

For the transported operator `Lop = ∂_σ + B(σ,v,z) : D_v² + b(v) · ∇_z` with `β = B^{1/2}` the
smooth positive square root, the source (Proposition 2.1) puts

* `X_i = ∑_j β_ij ∂_{v_j}`, `i = 1, …, d`;
* `c_k = ∑_{i,j} β_ij ∂_{v_j} β_ik`;
* `X_0 = ∂_σ + b(v) · ∇_z - ∑_k c_k ∂_{v_k}`,

so that `Lop = X_0 + ∑_i X_i²`.  For the regularised operator `L_ε = Lop + ε Δ_z`
(Proposition 2.1) one adds the constant fields `Y_l = √ε ∂_{z_l}`.

This module defines these fields as maps `ℝ^{1+2d} → ℝ^{1+2d}` in the coordinates of
`BracketCoord`, with the generator ordering expected by the Hörmander carriers
(`X 0` is the drift, `X i.succ` are the squared fields), and proves smoothness.
-/

open scoped MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- The matrix `β(x) = B(σ,v,z)^{1/2}` at the point `x = (σ, v, z)` (positive square root
of the coefficient matrix). -/
def sqrtCoeffAt (B : FullKineticCoefficient n) (x : EvolutionVec n) : PDE.Mat n :=
  CFC.sqrt (B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x))

/-- The diffusion field `X_i = ∑_j β_ij ∂_{v_j}`. -/
def diffusionField (B : FullKineticCoefficient n) (i : Fin n) (x : EvolutionVec n) :
    EvolutionVec n :=
  packPoint 0 (fun j => sqrtCoeffAt B x i j) 0

/-- The drift correction `c_k = ∑_{i,j} β_ij ∂_{v_j} β_ik`. -/
def driftCorrection (B : FullKineticCoefficient n) (k : Fin n) (x : EvolutionVec n) : ℝ :=
  ∑ i, ∑ j, sqrtCoeffAt B x i j *
    fderiv ℝ (fun y => sqrtCoeffAt B y i k) x (packPoint 0 (Pi.single j 1) 0)

/-- The drift field `X_0 = ∂_σ + b(v) · ∇_z - ∑_k c_k ∂_{v_k}`. -/
def driftField (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
    (x : EvolutionVec n) : EvolutionVec n :=
  packPoint 1 (fun k => - driftCorrection B k x) (b (diffusedCoord n x))

/-- The constant regularising field `Y_l = √ε ∂_{z_l}` of `L_ε = Lop + ε Δ_z`. -/
def regularizingField (ε : ℝ) (l : Fin n) (_x : EvolutionVec n) : EvolutionVec n :=
  packPoint 0 0 (Pi.single l (Real.sqrt ε))

/-- The Hörmander generators of `Lop = X_0 + ∑ X_i²`: `X 0` is the drift `X_0` and
`X i.succ = X_i`.  (`k = d`, so this is a `Fin (d + 1)`-indexed family.) -/
def transportedFields (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) :
    Fin (n + 1) → EvolutionVec n → EvolutionVec n :=
  Fin.cons (driftField B b) (diffusionField B)

/-- The Hörmander generators of `L_ε = Lop + ε Δ_z = X_0 + ∑ X_i² + ∑ Y_l²`: `X 0` is the
drift `X_0`, then the `d` fields `X_i`, then the `d` fields `Y_l = √ε ∂_{z_l}`. -/
def regularizedFields (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) (ε : ℝ) :
    Fin (n + n + 1) → EvolutionVec n → EvolutionVec n :=
  Fin.cons (driftField B b) (Fin.append (diffusionField B) (regularizingField ε))

/-! ## Smoothness -/

theorem contDiff_packPoint {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m} {f} {g h : E → PDE.Vec n}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hh : ContDiff ℝ m h) :
    ContDiff ℝ m (fun x => packPoint (f x) (g x) (h x)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hf
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa using contDiff_pi.1 hg a
    · simpa only [packPoint_transported_apply] using contDiff_pi.1 hh b

/-- The coefficient matrix, read in packed coordinates, is entrywise smooth. -/
theorem contDiff_coeffAt_entry {B}
    (hB : IsSmoothFullKineticCoefficient B) i j :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x =>
        B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j) :=
          (hB i j).comp ((timeCoord n).contDiff.prodMk
            ((diffusedCoord n).contDiff.prodMk (transportedCoord n).contDiff))

/-- The positive square root `β` of the coefficient is entrywise smooth in packed
coordinates, under the standing ellipticity hypotheses. -/
theorem contDiff_sqrtCoeffAt_entry {lam Lam} {B}
    (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j) :=
  contDiff_sqrt_entry
    (fun x : EvolutionVec n => B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x))
    (fun i j => contDiff_coeffAt_entry hB i j)
    (fun _ => posDef_of_smul_one_le hlam (hell _ _ _).1) i j

section
variable {B : FullKineticCoefficient n}

section
variable (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
include hβ

/-- The drift corrections `c_k` are smooth, as soon as `β` is entrywise smooth. -/
theorem contDiff_driftCorrection (k : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => driftCorrection B k x) := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact (hβ i j).mul (((hβ i k).fderiv_right (by simp)).clm_apply contDiff_const)

theorem contDiff_diffusionField (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (diffusionField B i) :=
  contDiff_packPoint contDiff_const (contDiff_pi.2 (hβ i)) contDiff_const

end

theorem contDiff_driftField {b}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (driftField B b) :=
  contDiff_packPoint contDiff_const
    (contDiff_pi.2 fun k => (contDiff_driftCorrection hβ k).neg)
    (hb.comp (diffusedCoord n).contDiff)

end

theorem contDiff_regularizingField ε (l : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizingField ε l) :=
  contDiff_const

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# Spanning for the regularised operator `L_ε`

For `ε > 0` the Lie algebra generated by `X_0, X_1, …, X_d, Y_1, …, Y_d` already spans at
every point of `ℝ^{1+2d}` by the generators themselves (no commutator is needed): the `X_i`
span the velocity block because `β` is invertible, the `Y_l = √ε ∂_{z_l}` span the transported
block, and `X_0` has time component `1` (Proposition 2.1).

This module also records the block-spanning lemmas shared with the `ε = 0` bracket check.
-/

open scoped MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- A subspace containing the three coordinate blocks of `ℝ^{1+2d}` is everything. -/
theorem eq_top_of_blocks {W : Submodule ℝ (EvolutionVec n)}
    (ht : packPoint 1 0 0 ∈ W) (hv : ∀ u, packPoint 0 u 0 ∈ W)
    (hz : ∀ w, packPoint 0 0 w ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have h : y = packPoint (timeCoord n y) 0 0 + packPoint 0 (diffusedCoord n y) 0 +
      packPoint 0 0 (transportedCoord n y) := by
    conv_lhs => rw [← packPoint_coords y]
    rw [← packPoint_add, ← packPoint_add]
    simp
  rw [h]
  refine W.add_mem (W.add_mem ?_ (hv _)) (hz _)
  have := W.smul_mem (timeCoord n y) ht
  have e : timeCoord n y • packPoint 1 (0 : PDE.Vec n) 0 =
      packPoint (timeCoord n y) 0 0 := by
    rw [← packPoint_smul]
    simp
  rwa [e] at this

/-- The positive square root `β(x)` of the coefficient matrix is positive definite. -/
theorem posDef_sqrtCoeffAt {lam Lam} {B}
    (hlam : 0 < lam) (hell : HasEverywhereLoewnerBounds lam Lam B) (x : EvolutionVec n) :
    (sqrtCoeffAt B x).PosDef :=
  posDef_sqrt (posDef_of_smul_one_le hlam (hell _ _ _).1)

/-- The rows of an invertible (positive-definite) matrix span `ℝ^d`. -/
theorem exists_row_combination {β : PDE.Mat n} (hβ : β.PosDef) (u : PDE.Vec n) :
    ∃ a : PDE.Vec n, ∀ j, ∑ i, a i * β i j = u j := by
  refine ⟨Matrix.vecMul u β⁻¹, fun j => ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul u β⁻¹) β = u := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul β ((Matrix.isUnit_iff_isUnit_det β).1 hβ.isUnit), Matrix.vecMul_one]
  have := congrFun h j
  exact this

/-- If all `X_i(x)` lie in `W` and `β(x)` is invertible, the whole velocity block lies in `W`. -/
theorem packPoint_diffused_mem {B} {x}
    (hβ : (sqrtCoeffAt B x).PosDef) {W : Submodule ℝ (EvolutionVec n)}
    (hX : ∀ i, diffusionField B i x ∈ W) u : packPoint 0 u 0 ∈ W := by
  obtain ⟨a, ha⟩ := exists_row_combination hβ u
  have e : packPoint 0 u 0 = ∑ i, a i • diffusionField B i x := by
    refine ext_coords ?_ ?_ ?_
    · simp [diffusionField]
    · simp [diffusionField]
      ext j
      simp [ha]
    · simp [diffusionField]
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (hX i)

/-- The `ε > 0` regularising fields fill the transported block. -/
theorem packPoint_transported_mem_of_regularizing {ε} (hε : 0 < ε) {x}
    {W : Submodule ℝ (EvolutionVec n)} (hY : ∀ l, regularizingField ε l x ∈ W)
    w : packPoint 0 0 w ∈ W := by
  have e : packPoint 0 0 w = ∑ l, (w l / Real.sqrt ε) • regularizingField ε l x := by
    refine ext_coords ?_ ?_ ?_
    · simp [regularizingField]
    · simp [regularizingField]
    · simp [regularizingField]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
      field_simp
  rw [e]
  exact W.sum_mem fun l _ => W.smul_mem _ (hY l)

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# The bracket condition for `Lop` (`ε = 0`)

For `Lop = X_0 + ∑ X_i²` the Lie algebra generated by `X_0, X_1, …, X_d` spans `ℝ^{1+2d}` at
every point (Proposition 2.1): the `X_i` span the velocity directions, the
transported components of the brackets `[X_i, X_0]` are `Db(v) β_i`, which span the transported
directions by the drift coercivity `ξ · Db(v) ξ ≥ m |ξ|²`, `m > 0`, and modulo these directions
`X_0` supplies `∂_σ`.  The argument holds also when `B` depends on `z`.
-/

open scoped MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : EvolutionVec n →L[ℝ] F)

/-- A coordinate projection of the derivative of a field is the derivative of the projected
field. -/
theorem coord_fderiv_comp {W} {g}
    {x} (hW : DifferentiableAt ℝ W x)
    (h : ∀ y, L (W y) = g y) (w : EvolutionVec n) :
    L (fderiv ℝ W x w) = fderiv ℝ g x w := by
  have h1 := L.hasFDerivAt.comp x hW.hasFDerivAt
  have h2 : (L ∘ W) = g := funext h
  rw [h2] at h1
  rw [h1.fderiv]
  rfl

/-- A coordinate projection of the derivative of a field with constant coordinate vanishes. -/
theorem coord_fderiv_const {W} {x}
    (hW : DifferentiableAt ℝ W x) c (h : ∀ y, L (W y) = c) (w : EvolutionVec n) :
    L (fderiv ℝ W x w) = 0 := by
  rw [coord_fderiv_comp L hW h w]
  simp

end

/-- A drift with `m ≤ ξ · Db(v) ξ` for unit `ξ`, `m > 0`, has surjective derivative. -/
theorem fderiv_surjective_of_coercive {m} {b} (hm : 0 < m)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) (y : PDE.Vec n) :
    Function.Surjective (fderiv ℝ b y) := by
  suffices hinj : Function.Injective (fderiv ℝ b y).toLinearMap from
    LinearMap.injective_iff_surjective.1 hinj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  change (fderiv ℝ b y) ξ = 0 at hξ
  by_contra hne
  have hpos :=
    lt_of_le_of_ne (PDE.vecNormSq_nonneg ξ) (fun h => hne (PDE.vecNormSq_eq_zero h.symm))
  set c := Real.sqrt (PDE.vecNormSq ξ) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 hpos
  have hcsq : c ^ 2 = PDE.vecNormSq ξ := Real.sq_sqrt hpos.le
  have h := hcoerc y (c⁻¹ • ξ) (by
    have : PDE.vecNormSq (c⁻¹ • ξ) = 1 := by
      have e : PDE.vecNormSq (c⁻¹ • ξ) = (c⁻¹) ^ 2 * PDE.vecNormSq ξ := by
        simp only [PDE.vecNormSq, PDE.vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        ring
      rw [e, ← hcsq]
      field_simp
    simp [PDE.vecEuclideanNorm, this])
  have hz : (fderiv ℝ b y) (c⁻¹ • ξ) = 0 := by
    rw [map_smul, hξ, smul_zero]
  rw [hz] at h
  simp [PDE.vecDot] at h
  linarith

section Bracket

variable {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n}

section
variable (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
include hβ

private theorem differentiableAt_diffusionField i
    x : DifferentiableAt ℝ (diffusionField B i) x :=
  ((contDiff_diffusionField hβ i).differentiable (by simp)) x

section
variable (hb : ContDiff ℝ (⊤ : ℕ∞) b)
include hb

private theorem differentiableAt_driftField x :
    DifferentiableAt ℝ (driftField B b) x :=
  ((contDiff_driftField hβ hb).differentiable (by simp)) x

/-- The transported component of the bracket `[X_i, X_0]` is `Db(v) β_i`, where `β_i` is the
`i`-th row of `β` (equal to its `i`-th column by symmetry). -/
theorem transportedCoord_lieBracket i x :
    transportedCoord n
        (VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x) =
      fderiv ℝ b (diffusedCoord n x) (fun j => sqrtCoeffAt B x i j) := by
  unfold VectorField.lieBracket
  rw [map_sub]
  have h1 : transportedCoord n (fderiv ℝ (driftField B b) x (diffusionField B i x)) =
      fderiv ℝ b (diffusedCoord n x) (sqrtCoeffAt B x i) := by
    rw [coord_fderiv_comp (transportedCoord n) (differentiableAt_driftField hβ hb x)
      (g := fun y => b (diffusedCoord n y)) (fun y => by simp [driftField])]
    have hd : HasFDerivAt (fun y => b (diffusedCoord n y))
        ((fderiv ℝ b (diffusedCoord n x)).comp (diffusedCoord n)) x :=
      (hb.differentiable (by simp) _).hasFDerivAt.comp x (diffusedCoord n).hasFDerivAt
    rw [hd.fderiv]
    simp [diffusionField]
  rw [h1, (coord_fderiv_const (transportedCoord n) (differentiableAt_diffusionField hβ i x) 0
    (fun y => by simp [diffusionField]) _), sub_zero]

/-- The time component of the bracket `[X_i, X_0]` vanishes. -/
theorem timeCoord_lieBracket i x :
    timeCoord n (VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x) = 0 := by
  unfold VectorField.lieBracket
  rw [map_sub]
  rw [coord_fderiv_const (timeCoord n) (differentiableAt_driftField hβ hb x) 1
    (fun y => rfl) _, coord_fderiv_const (timeCoord n) (differentiableAt_diffusionField hβ i x) 0
    (fun y => rfl) _, sub_zero]

end

end

/-- **Bracket (Lie-algebra spanning) condition for `Lop`.**  Under the standing hypotheses
(`B` smooth with `lam • 1 ≤ B`, `0 < lam`; `b` smooth with `ξ · Db(v) ξ ≥ m` for unit `ξ`,
`0 < m`), the Lie algebra generated by `X_0, X_1, …, X_d` spans `ℝ^{1+2d}` at every point.
Valid also when `B` depends on `z`. -/
theorem lieAlgebraSpansOn_transportedFields {lam Lam m} (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) (hm : 0 < m) (hcoerc : HasUnitDirectionDriftCoercivity m b) :
    LieAlgebraSpansOn (Set.univ : Set (EvolutionVec n)) (transportedFields B b) := by
  intro x _
  have hβ := contDiff_sqrtCoeffAt_entry hlam hB hell
  set W := Submodule.span ℝ
    (Set.range (LieWord.eval (transportedFields B b) · x)) with hW
  have hX : ∀ i, diffusionField B i x ∈ W := fun i =>
    Submodule.subset_span ⟨LieWord.generator i.succ, rfl⟩
  have hBr : ∀ i, VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x ∈ W :=
    fun i => Submodule.subset_span
      ⟨LieWord.bracket (LieWord.generator i.succ) (LieWord.generator 0),
        rfl⟩
  have hv := packPoint_diffused_mem (posDef_sqrtCoeffAt hlam hell x) hX
  have hz : ∀ w, packPoint 0 0 w ∈ W := by
    intro w
    obtain ⟨ξ, hξ⟩ := fderiv_surjective_of_coercive hm hcoerc (diffusedCoord n x) w
    obtain ⟨a, ha⟩ := exists_row_combination (posDef_sqrtCoeffAt hlam hell x) ξ
    set S := ∑ i, a i • VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x
      with hS
    have e : packPoint 0 0 w = S - packPoint 0 (diffusedCoord n S) 0 := by
      refine ext_coords ?_ ?_ ?_
      · simp only [hS, map_sub, map_sum, map_smul, timeCoord_lieBracket hβ hb,
          timeCoord_packPoint, smul_zero, Finset.sum_const_zero, sub_zero]
      · simp
      · simp [hS, map_sub, map_sum, map_smul, transportedCoord_lieBracket hβ hb,
          transportedCoord_packPoint, sub_zero, transportedCoord_packPoint]
        rw [← hξ]
        have hξ' : ξ = ∑ i, a i • (sqrtCoeffAt B x i) := by
          funext j
          simp [ha]
        rw [hξ', map_sum]
        simp
    rw [e]
    exact W.sub_mem (W.sum_mem fun i _ => W.smul_mem _ (hBr i)) (hv _)
  refine eq_top_of_blocks ?_ hv hz
  have e : packPoint 1 0 0 = driftField B b x -
      packPoint 0 (- driftCorrection B · x) 0 - packPoint 0 0 (b (diffusedCoord n x)) := by
    refine ext_coords ?_ ?_ ?_ <;> simp [driftField]
  rw [e]
  exact W.sub_mem (W.sub_mem
    (Submodule.subset_span ⟨LieWord.generator 0, rfl⟩) (hv _)) (hz _)

end Bracket

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# The sum-of-squares identity `Lop = X_0 + ∑ X_i²`

For `u` of class `C²` at `x`, the first-order operators `X_0, X_i` (and `Y_l`) satisfy, in the
packed coordinates `x = (σ, v, z)`,

`X_0 u + ∑_i X_i (X_i u) = ∂_σ u + B(σ,v,z) : D_v² u + b(v) · ∇_z u`

(Proposition 2.1), and, adding the constant fields `Y_l = √ε ∂_{z_l}`,
`X_0 u + ∑ X_i² u + ∑ Y_l² u = Lop u + ε Δ_z u` (Proposition 2.1).
No `z`-derivative falls on `β` in `X_i`, so the identity holds also when `B` depends on `z`.
-/

open scoped MatrixOrder Matrix

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- The unit time direction `∂_σ`. -/
def basisT : EvolutionVec n := packPoint 1 0 0

/-- The unit diffused direction `∂_{v_j}`. -/
def basisV (j : Fin n) : EvolutionVec n := packPoint 0 (Pi.single j 1) 0

/-- The unit transported direction `∂_{z_l}`. -/
def basisZ (l : Fin n) : EvolutionVec n := packPoint 0 0 (Pi.single l 1)

section Algebra

variable {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n}

/-- The transported operator `Lop = ∂_σ + B(σ,v,z) : D_v² + b(v) · ∇_z` in packed
coordinates (`B_ij ∂_{v_i} ∂_{v_j} u`, with the same index convention as
`transportedForwardOperator`). -/
def transportedOperator (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
    (u : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  fderiv ℝ u x basisT +
    ∑ i, ∑ j, B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j *
      fderiv ℝ (fun y => fderiv ℝ u y (basisV j)) x (basisV i) +
    ∑ l, b (diffusedCoord n x) l * fderiv ℝ u x (basisZ l)

/-- The regularised operator `L_ε = Lop + ε Δ_z` in packed coordinates. -/
def regularizedOperator (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) (ε : ℝ)
    (u : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  transportedOperator B b u x +
    ε * ∑ l, fderiv ℝ (fun y => fderiv ℝ u y (basisZ l)) x (basisZ l)

end Algebra

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# The coordinate bridge between packed space and `KineticPoint`

The transported operator lives on the packed space `ℝ^{1+2d} = EvolutionVec n` (the Hörmander
bracket files), while the project's `transportedForwardOperator` lives on `KineticPoint n`,
read as `(σ, y, z)` = `(time, position, velocity)`.  `KineticPoint n` carries no vector-space
structure, so the bridge is:

* `evolutionProdCLE n : EvolutionVec n ≃L[ℝ] ℝ × (PDE.Vec n × PDE.Vec n)`, the continuous linear
  equivalence unpacking `(σ, v, z)`;
* `evolutionHomeomorph n : EvolutionVec n ≃ₜ KineticPoint n`, `x ↦ ⟨σ, v, z⟩`, its composite
  with the project's `KineticPoint.homeomorphProd`;
* `evolutionMeasurableEquiv n`, the measurable equivalence of `evolutionHomeomorph n`, which is
  measure preserving for Lebesgue measure on `EvolutionVec n` and the `KineticPoint` volume of
  `Geometry/KineticPointMeasure.lean` (`measurePreserving_evolutionHomeomorph`).
-/

open MeasureTheory
open HypoellipticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

variable (n) in
/-- The linear equivalence unpacking `(σ, v, z) ∈ ℝ^{1+2d}` into `ℝ × (ℝ^d × ℝ^d)`. -/
def evolutionProdLinearEquiv : EvolutionVec n ≃ₗ[ℝ] ℝ × (PDE.Vec n × PDE.Vec n) where
  toFun x := (timeCoord n x, (diffusedCoord n x, transportedCoord n x))
  invFun a := packPoint a.1 a.2.1 a.2.2
  map_add' x y := by simp
  map_smul' c x := by simp
  left_inv x := packPoint_coords x
  right_inv a := by simp

variable (n) in
/-- The continuous linear equivalence unpacking `(σ, v, z) ∈ ℝ^{1+2d}` into
`ℝ × (ℝ^d × ℝ^d)` (time, diffused, transported). -/
def evolutionProdCLE : EvolutionVec n ≃L[ℝ] ℝ × (PDE.Vec n × PDE.Vec n) :=
  (evolutionProdLinearEquiv n).toContinuousLinearEquiv

@[simp] theorem evolutionProdCLE_symm_apply a :
    (evolutionProdCLE n).symm a = packPoint a.1 a.2.1 a.2.2 := rfl

variable (n) in
/-- The homeomorphism `ℝ^{1+2d} ≃ₜ KineticPoint n`, `(σ, v, z) ↦ ⟨σ, v, z⟩`: the position
field of the kinetic point is the diffused coordinate `v` and its velocity field is the
transported coordinate `z`. -/
def evolutionHomeomorph : EvolutionVec n ≃ₜ KineticPoint n :=
  (evolutionProdCLE n).toHomeomorph.trans (KineticPoint.homeomorphProd n).symm

theorem evolutionHomeomorph_apply x :
    evolutionHomeomorph n x = ⟨timeCoord n x, diffusedCoord n x, transportedCoord n x⟩ := rfl

@[simp] theorem time_evolutionHomeomorph x :
    (evolutionHomeomorph n x).time = timeCoord n x := rfl

@[simp] theorem position_evolutionHomeomorph x :
    (evolutionHomeomorph n x).position = diffusedCoord n x := rfl

@[simp] theorem velocity_evolutionHomeomorph x :
    (evolutionHomeomorph n x).velocity = transportedCoord n x := rfl

variable (n) in
/-- The measurable equivalence `ℝ^{1+2d} ≃ᵐ ℝ × (ℝ^d × ℝ^d)` along the packing. -/
def evolutionProdMeasurableEquiv : EvolutionVec n ≃ᵐ ℝ × (PDE.Vec n × PDE.Vec n) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + n + 1) => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n + n) => ℝ) finSumFinEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ))))

theorem evolutionProdMeasurableEquiv_apply x :
    evolutionProdMeasurableEquiv n x = evolutionProdCLE n x := rfl

/-- Lebesgue measure on `ℝ^{1+2d}` is product Lebesgue measure on `ℝ × (ℝ^d × ℝ^d)`. -/
theorem measurePreserving_evolutionProdMeasurableEquiv :
    MeasurePreserving (evolutionProdMeasurableEquiv n) volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).trans ((MeasurePreserving.id volume).prod (((volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm).trans
        (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))))

variable (n) in
/-- The measurable equivalence `ℝ^{1+2d} ≃ᵐ KineticPoint n` of `evolutionHomeomorph`. -/
def evolutionMeasurableEquiv : EvolutionVec n ≃ᵐ KineticPoint n :=
  (evolutionHomeomorph n).toMeasurableEquiv

/-- **Measure preservation.**  Lebesgue measure on `ℝ^{1+2d}` is carried by `(σ, v, z) ↦ ⟨σ, v, z⟩`
to the `KineticPoint` volume of `Geometry/KineticPointMeasure.lean`. -/
theorem measurePreserving_evolutionHomeomorph :
    MeasurePreserving (evolutionHomeomorph n) volume volume :=
      (measurePreserving_evolutionProdMeasurableEquiv (n := n)).trans ((KineticPoint.measurePreserving_equivProd n).symm
        (KineticPoint.homeomorphProd n).toMeasurableEquiv)

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# The packed operators and the project's `transportedForwardOperator`

For `u : KineticPoint n → ℝ` write `U = u ∘ evolutionHomeomorph n` for its packed pullback
`(σ, v, z) ↦ u ⟨σ, v, z⟩`.  If `U` is `C²` at `x`, then
`transportedOperator B b U x = transportedForwardOperator B b u (e x)` and
`regularizedOperator B b ε U x = transportedForwardOperator B b u (e x)
  + ε ∑_l kineticVelocityHessian u (e x) l l`.
The proof rewrites each of the `kinetic…` derivative surfaces (time derivative, position and
velocity gradients, the position and velocity Hessians) along an affine slice of the packed space.
-/

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-! ### Slices of the packed space -/

variable (n) in
/-- The time step `s ↦ s ∂_σ`. -/
def stepT : ℝ →L[ℝ] EvolutionVec n := (ContinuousLinearMap.id ℝ ℝ).smulRight basisT

variable (n) in
/-- The embedding `w ↦ (0, w, 0)` of the diffused block. -/
def embedDiffused : PDE.Vec n →L[ℝ] EvolutionVec n :=
  ((evolutionProdCLE n).symm : ℝ × (PDE.Vec n × PDE.Vec n) →L[ℝ] EvolutionVec n).comp
    ((ContinuousLinearMap.inr ℝ ℝ (PDE.Vec n × PDE.Vec n)).comp
      (ContinuousLinearMap.inl ℝ (PDE.Vec n) (PDE.Vec n)))

variable (n) in
/-- The embedding `w ↦ (0, 0, w)` of the transported block. -/
def embedTransported : PDE.Vec n →L[ℝ] EvolutionVec n :=
  ((evolutionProdCLE n).symm : ℝ × (PDE.Vec n × PDE.Vec n) →L[ℝ] EvolutionVec n).comp
    ((ContinuousLinearMap.inr ℝ ℝ (PDE.Vec n × PDE.Vec n)).comp
      (ContinuousLinearMap.inr ℝ (PDE.Vec n) (PDE.Vec n)))

@[simp] theorem stepT_apply s : stepT n s = packPoint s 0 0 := by
  refine ext_coords ?_ ?_ ?_
  · simp [stepT, basisT]
  · simp only [stepT, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul,
      basisT, diffusedCoord_packPoint, diffusedCoord_packPoint]
    simp
  · simp only [stepT, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul,
      basisT, transportedCoord_packPoint]
    simp

theorem add_stepT x s :
    x + stepT n s = packPoint (timeCoord n x + s) (diffusedCoord n x) (transportedCoord n x) := by
  rw [stepT_apply]
  refine ext_coords ?_ ?_ ?_ <;> simp

theorem add_embedDiffused x w :
    x + embedDiffused n w =
      packPoint (timeCoord n x) (diffusedCoord n x + w) (transportedCoord n x) := by
  rw [embedDiffused]
  refine ext_coords ?_ ?_ ?_ <;> simp

theorem add_embedTransported x w :
    x + embedTransported n w =
      packPoint (timeCoord n x) (diffusedCoord n x) (transportedCoord n x + w) := by
  rw [embedTransported]
  refine ext_coords ?_ ?_ ?_ <;> simp

section
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (ι : F →L[ℝ] E) (a : E) (p : F) {V : E → ℝ}

/-- Derivative of a function along an affine slice `y ↦ a + ι (y - p)`. -/
theorem fderiv_comp_affine
    (hV : DifferentiableAt ℝ V a) :
    fderiv ℝ (fun y => V (a + ι (y - p))) p = (fderiv ℝ V a).comp ι := by
  have hV' : HasFDerivAt V (fderiv ℝ V a) (a + ι (p - p)) := by simpa using hV.hasFDerivAt
  refine (hV'.comp p ?_).fderiv
  have := (ι.hasFDerivAt).comp p ((hasFDerivAt_id p).sub_const p)
  simpa using this.const_add a

section
variable (hV : ContDiffAt ℝ 2 V a)
include hV

/-- Smoothness along an affine slice. -/
theorem contDiffAt_comp_affine : ContDiffAt ℝ 2 (fun y => V (a + ι (y - p))) p := by
  have haff : ContDiff ℝ 2 (fun y => a + ι (y - p)) := by fun_prop
  have hV' : ContDiffAt ℝ 2 V ((fun y => a + ι (y - p)) p) := by simpa using hV
  exact hV'.comp p haff.contDiffAt

/-- Second derivative along an affine slice. -/
theorem fderiv_fderiv_comp_affine v w :
    fderiv ℝ (fun y => fderiv ℝ (fun x' => V (a + ι (x' - p))) y w) p v =
      fderiv ℝ (fun z => fderiv ℝ V z (ι w)) a (ι v) := by
  have haff : Filter.Tendsto (fun y => a + ι (y - p)) (nhds p) (nhds a) := by
    have hc : ContinuousAt (fun y => a + ι (y - p)) p := by fun_prop
    have := hc.tendsto
    rwa [show a + ι (p - p) = a by simp] at this
  have hslice : ∀ y, (fun x' => V (a + ι (x' - p))) =
      fun x' => V (a + ι (y - p) + ι (x' - y)) := by
    intro y
    funext x'
    congr 1
    rw [add_assoc, ← map_add]
    congr 2
    abel
  have heq : (fun y => fderiv ℝ (fun x' => V (a + ι (x' - p))) y w) =ᶠ[nhds p]
      fun y => fderiv ℝ V (a + ι (y - p)) (ι w) := by
    filter_upwards [haff.eventually
      (hV.eventually (by simp))] with y hy
    rw [hslice, fderiv_comp_affine ι (a + ι (y - p)) y
      (hy.differentiableAt (by norm_num))]
    rfl
  rw [heq.fderiv_eq]
  have hg : DifferentiableAt ℝ (fderiv ℝ V · (ι w)) a :=
    ((hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have := fderiv_comp_affine ι a p hg
  rw [show (fun y => fderiv ℝ V (a + ι (y - p)) (ι w)) =
      fun y => (fderiv ℝ V · (ι w)) (a + ι (y - p)) from rfl, this]
  rfl

end

end

/-! ### The `kinetic…` derivative surfaces along the bridge -/

section Surfaces

variable {u : KineticPoint n → ℝ} {x : EvolutionVec n}

theorem slice_time x r :
    u ⟨r, diffusedCoord n x, transportedCoord n x⟩ =
      (u ∘ evolutionHomeomorph n) (x + stepT n (r - timeCoord n x)) := by
  rw [add_stepT, Function.comp_apply, evolutionHomeomorph_apply]
  simp

theorem slice_position x y :
    u ⟨timeCoord n x, y, transportedCoord n x⟩ =
      (u ∘ evolutionHomeomorph n) (x + embedDiffused n (y - diffusedCoord n x)) := by
  rw [add_embedDiffused, Function.comp_apply, evolutionHomeomorph_apply]
  simp

theorem slice_velocity x y :
    u ⟨timeCoord n x, diffusedCoord n x, y⟩ =
      (u ∘ evolutionHomeomorph n) (x + embedTransported n (y - transportedCoord n x)) := by
  rw [add_embedTransported, Function.comp_apply, evolutionHomeomorph_apply]
  simp

section
variable (hU : DifferentiableAt ℝ (u ∘ evolutionHomeomorph n) x)
include hU

/-- The kinetic time derivative is `∂_σ` of the packed pullback. -/
theorem kineticTimeDerivative_comp :
    kineticTimeDerivative u (evolutionHomeomorph n x) =
      fderiv ℝ (u ∘ evolutionHomeomorph n) x basisT := by
  unfold kineticTimeDerivative
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph]
  rw [show (u ⟨·, diffusedCoord n x, transportedCoord n x⟩) =
      fun r => (u ∘ evolutionHomeomorph n) (x + stepT n (r - timeCoord n x)) from
        funext (slice_time x), ← fderiv_apply_one_eq_deriv,
    fderiv_comp_affine (stepT n) x (timeCoord n x) hU]
  simp [basisT]

/-- The kinetic position gradient is the `∂_{v_j}` gradient of the packed pullback. -/
theorem kineticPositionGradient_comp
    j :
    kineticPositionGradient u (evolutionHomeomorph n x) j =
      fderiv ℝ (u ∘ evolutionHomeomorph n) x (basisV j) := by
  unfold kineticPositionGradient
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph, PDE.classicalGradient_apply]
  rw [show (u ⟨timeCoord n x, ·, transportedCoord n x⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedDiffused n (y - diffusedCoord n x)) from
        funext (slice_position x), fderiv_comp_affine (embedDiffused n) x _ hU]
  rfl

/-- The kinetic velocity gradient is the `∂_{z_l}` gradient of the packed pullback. -/
theorem kineticVelocityGradient_comp
    l :
    kineticVelocityGradient u (evolutionHomeomorph n x) l =
      fderiv ℝ (u ∘ evolutionHomeomorph n) x (basisZ l) := by
  unfold kineticVelocityGradient
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph, PDE.classicalGradient_apply]
  rw [show (u ⟨timeCoord n x, diffusedCoord n x, ·⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedTransported n (y - transportedCoord n x))
        from funext (slice_velocity x), fderiv_comp_affine (embedTransported n) x _ hU]
  rfl

end

/-- Entries of a gradient-valued function along a slice are derivatives of its entries. -/
theorem fderiv_classicalGradient_apply {f} {p}
    (hf : ContDiffAt ℝ 2 f p) v (j : Fin n) :
    fderiv ℝ (fun y => PDE.classicalGradient f y) p v j =
      fderiv ℝ (fun y => fderiv ℝ f y (PDE.basisVec j)) p v := by
  have := fderiv_pi (𝕜 := ℝ) (φ := fun j' y => fderiv ℝ f y (PDE.basisVec j')) (fun j' =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num))
  have h2 : (fun y => PDE.classicalGradient f y) = fun y j' => fderiv ℝ f y (PDE.basisVec j') :=
    rfl
  rw [h2, this]
  rfl

section
variable (hU : ContDiffAt ℝ 2 (u ∘ evolutionHomeomorph n) x)
include hU

/-- The position Hessian of the kinetic pullback is the `∂_{v_i} ∂_{v_j}` Hessian. -/
theorem diffusedHessian_comp i j :
    diffusedHessian u (evolutionHomeomorph n x) i j =
      fderiv ℝ (fun y => fderiv ℝ (u ∘ evolutionHomeomorph n) y (basisV j)) x (basisV i) := by
  have hS : (u ⟨timeCoord n x, ·, transportedCoord n x⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedDiffused n (y - diffusedCoord n x)) :=
    funext (slice_position x)
  have hSc := contDiffAt_comp_affine (embedDiffused n) x (diffusedCoord n x) hU
  rw [← hS] at hSc
  rw [diffusedHessian_apply]
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph, kineticPositionGradient]
  rw [fderiv_classicalGradient_apply hSc]
  rw [hS]
  have := fderiv_fderiv_comp_affine (embedDiffused n) x (diffusedCoord n x) hU
    (PDE.basisVec i) (PDE.basisVec j)
  exact this

/-- The velocity Hessian of the kinetic pullback is the `∂_{z_i} ∂_{z_j}` Hessian. -/
theorem kineticVelocityHessian_comp
    i j :
    kineticVelocityHessian u (evolutionHomeomorph n x) i j =
      fderiv ℝ (fun y => fderiv ℝ (u ∘ evolutionHomeomorph n) y (basisZ j)) x (basisZ i) := by
  have hS : (u ⟨timeCoord n x, diffusedCoord n x, ·⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedTransported n (y - transportedCoord n x)) :=
    funext (slice_velocity x)
  have hSc := contDiffAt_comp_affine (embedTransported n) x (transportedCoord n x) hU
  rw [← hS] at hSc
  unfold kineticVelocityHessian
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph]
  rw [fderiv_classicalGradient_apply hSc, hS]
  exact fderiv_fderiv_comp_affine (embedTransported n) x (transportedCoord n x) hU
    (PDE.basisVec i) (PDE.basisVec j)

end

end Surfaces

/-! ### The operators -/

variable {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n}

/-- **Coordinate bridge for `Lop`.**  For `u : KineticPoint n → ℝ` whose packed pullback
`u ∘ evolutionHomeomorph n` is `C²` at `x`, the packed operator `transportedOperator` of the
Hörmander bracket files agrees with the project's `transportedForwardOperator` at the kinetic
point `⟨σ, v, z⟩` of `x`. -/
theorem transportedOperator_comp {u} {x}
    (hU : ContDiffAt ℝ 2 (u ∘ evolutionHomeomorph n) x) :
    transportedOperator B b (u ∘ evolutionHomeomorph n) x =
      transportedForwardOperator B b u (evolutionHomeomorph n x) := by
  have hd :=
    hU.differentiableAt (by norm_num)
  rw [transportedForwardOperator_apply, kineticTimeDerivative_comp hd, transportedOperator]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [diffusedHessian_comp hU i j]
    rfl
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [kineticVelocityGradient_comp hd l]
    rfl

/-- **Coordinate bridge for `L_ε = Lop + ε Δ_z`.** -/
theorem regularizedOperator_comp {u} {x} ε
    (hU : ContDiffAt ℝ 2 (u ∘ evolutionHomeomorph n) x) :
    regularizedOperator B b ε (u ∘ evolutionHomeomorph n) x =
      transportedForwardOperator B b u (evolutionHomeomorph n x) +
        ε * ∑ l, kineticVelocityHessian u (evolutionHomeomorph n x) l l := by
  rw [regularizedOperator, transportedOperator_comp hU]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [kineticVelocityHessian_comp hU l l]

end HypoellipticAleksandrov.KineticAleksandrov.Evolution
