module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import PDEFoundation.Ambient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution
open PDE Matrix

section
/-- The ambient dimension `1 + 2d` of the transported evolution problem (written
`d + d + 1`, so that `Fin.cons` and `Fin.append` apply). -/
abbrev EvolutionDim (n : ℕ) : ℕ := n + n + 1

/-- The Euclidean carrier `ℝ^{1+2d}` of the transported evolution problem. -/
abbrev EvolutionVec (n : ℕ) : Type := Vec (EvolutionDim n)

variable {n : ℕ}

/-- Assemble a point `(σ, v, z)` of `ℝ^{1+2d}`: time `σ`, diffused coordinate `v`,
transported coordinate `z`. -/
def packPoint (s : ℝ) (v z : Vec n) : EvolutionVec n :=
  Fin.cons s (Fin.append v z)

variable (n) in
/-- The time coordinate `σ`. -/
def timeCoord : EvolutionVec n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (EvolutionDim n) => ℝ) 0

variable (n) in
/-- The diffused coordinate `v ∈ ℝ^d` (the `y` variable of the transported operator). -/
def diffusedCoord : EvolutionVec n →L[ℝ] Vec n :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (EvolutionDim n) => ℝ)
      (Fin.succ (Fin.castAdd n i))

variable (n) in
/-- The transported coordinate `z ∈ ℝ^d`. -/
def transportedCoord : EvolutionVec n →L[ℝ] Vec n :=
  ContinuousLinearMap.pi fun l =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (EvolutionDim n) => ℝ)
      (Fin.succ (Fin.natAdd n l))

section
variable (x : EvolutionVec n)

@[simp] theorem timeCoord_apply : timeCoord n x = x 0 := rfl

@[simp] theorem diffusedCoord_apply (i : Fin n) :
    diffusedCoord n x i = x (Fin.succ (Fin.castAdd n i)) := rfl

@[simp] theorem transportedCoord_apply (l : Fin n) :
    transportedCoord n x l = x (Fin.succ (Fin.natAdd n l)) := rfl

end

section
variable (s : ℝ) (v z : Vec n)

@[simp] theorem packPoint_zero_apply : packPoint s v z 0 = s := by
  simp only [packPoint, Fin.cons_zero]

@[simp] theorem packPoint_diffused_apply (i : Fin n) :
    packPoint s v z (Fin.succ (Fin.castAdd n i)) = v i := by
  simp only [packPoint, Fin.cons_succ, Fin.append_left]

@[simp] theorem packPoint_transported_apply (l : Fin n) :
    packPoint s v z (Fin.succ (Fin.natAdd n l)) = z l := by
  simp only [packPoint, Fin.cons_succ, Fin.append_right]

@[simp] theorem timeCoord_packPoint :
    timeCoord n (packPoint s v z) = s := by
  rw [timeCoord_apply, packPoint_zero_apply]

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
theorem ext_coords {x y : EvolutionVec n} (ht : timeCoord n x = timeCoord n y)
    (hv : diffusedCoord n x = diffusedCoord n y)
    (hz : transportedCoord n x = transportedCoord n y) : x = y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ht
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa using congrFun hv a
    · simpa using congrFun hz b

/-- Every point is the pack of its coordinates. -/
@[simp] theorem packPoint_coords (x : EvolutionVec n) :
    packPoint (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) = x :=
  ext_coords (by simp) (by simp) (by simp)

theorem packPoint_add (s s' : ℝ) (v v' z z' : Vec n) :
    packPoint (s + s') (v + v') (z + z') = packPoint s v z + packPoint s' v' z' :=
  ext_coords (by simp) (by simp) (by simp)

theorem packPoint_smul (c s : ℝ) (v z : Vec n) :
    packPoint (c * s) (c • v) (c • z) = c • packPoint s v z :=
  ext_coords (by simp) (by simp) (by simp)

/-- A point splits as time part, diffused part and transported part. -/
theorem packPoint_eq_add (s : ℝ) (v z : Vec n) :
    packPoint s v z = packPoint s 0 0 + packPoint 0 v 0 + packPoint 0 0 z := by
  rw [← packPoint_add, ← packPoint_add]
  simp
end

section
open scoped MatrixOrder Matrix.Norms.L2Operator Matrix
variable {d : ℕ}

/-- The Sylvester map `X ↦ β X + X β`, the derivative of squaring at `β`. -/
def sylvester (β : Mat d) : Mat d →ₗ[ℝ] Mat d :=
  LinearMap.mulLeft ℝ β + LinearMap.mulRight ℝ β

theorem sylvester_apply (β X : Mat d) : sylvester β X = β * X + X * β := rfl

/-- The Sylvester map of a positive-definite matrix is injective. -/
theorem sylvester_injective {β : Mat d} (hβ : β.PosDef) :
    Function.Injective (sylvester β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  rw [sylvester_apply] at hX
  have h1 := hβ.posSemidef.conjTranspose_mul_mul_same X
  have h2 := hβ.posSemidef.mul_mul_conjTranspose_same X
  have htr : (Xᴴ * β * X).trace + (X * β * Xᴴ).trace = 0 := by
    have : (Xᴴ * (β * X + X * β)).trace = 0 := by rw [hX]; simp
    rw [mul_add, trace_add] at this
    rw [trace_mul_cycle X β Xᴴ]
    rw [← mul_assoc Xᴴ β X] at this
    rw [← mul_assoc Xᴴ X β] at this
    exact this
  have h0 : (Xᴴ * β * X).trace = 0 :=
    le_antisymm (by linarith [h2.trace_nonneg]) h1.trace_nonneg
  have hM := (h1.trace_eq_zero_iff).1 h0
  have hXy : ∀ y : Fin d → ℝ, X.mulVec y = 0 := by
    intro y
    by_contra hy
    have hpos := hβ.dotProduct_mulVec_pos hy
    have h3 : star (X.mulVec y) ⬝ᵥ β.mulVec (X.mulVec y) = 0 := by
      have : star y ⬝ᵥ (Xᴴ * β * X).mulVec y = 0 := by rw [hM]; simp
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose] at this
      simpa [dotProduct_mulVec] using this
    linarith
  ext i j
  have := congrFun (hXy (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

/-- The positive square root of a positive-definite matrix is positive definite. -/
theorem posDef_sqrt {B : Mat d} (hB : B.PosDef) : (CFC.sqrt B).PosDef := by
  have hpsd :=
    nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)
  rw [hpsd.posDef_iff_mulVec_injective]
  intro x y hxy
  apply hB.mulVec_injective
  have h := congrArg (fun z => (CFC.sqrt B).mulVec z) hxy
  simpa only [mulVec_mulVec, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg] using h

/-- The derivative of squaring at a positive-definite matrix, as a continuous linear
equivalence (finite-dimensional, from injectivity). -/
def sylvesterEquiv {β : Mat d} (hβ : β.PosDef) : Mat d ≃L[ℝ] Mat d :=
  (LinearEquiv.ofInjectiveEndo (sylvester β) (sylvester_injective hβ)).toContinuousLinearEquiv

theorem sylvesterEquiv_apply {β : Mat d} (hβ : β.PosDef) (X : Mat d) :
    sylvesterEquiv hβ X = β * X + X * β := rfl

theorem hasFDerivAt_matrix_sq {β : Mat d} (hβ : β.PosDef) :
    HasFDerivAt (fun A : Mat d => A * A)
      ((sylvesterEquiv hβ : Mat d ≃L[ℝ] Mat d) : Mat d →L[ℝ] Mat d) β := by
  have h :=
    (hasFDerivAt_id (𝕜 := ℝ) β).mul' (hasFDerivAt_id (𝕜 := ℝ) β)
  refine h.congr_fderiv ?_
  ext X : 1
  simp [sylvesterEquiv_apply]

open Filter Topology in
/-- Smoothness of `p ↦ √(B p)` at a point, for a smooth positive-definite field `B`,
in the (`L²`-operator) normed structure on matrices. -/
theorem contDiffAt_sqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → Mat d) (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hpd : ∀ p, (B p).PosDef) (p₀ : E) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p => CFC.sqrt (B p)) p₀ := by
  set β₀ := CFC.sqrt (B p₀) with hβ₀
  have hβpd : β₀.PosDef := posDef_sqrt (hpd p₀)
  have hsq : β₀ * β₀ = B p₀ := CFC.sqrt_mul_sqrt_self _ (hpd p₀).posSemidef.nonneg
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun A : Mat d => A * A) β₀ :=
    (contDiff_id.mul contDiff_id).contDiffAt
  have hf' := hasFDerivAt_matrix_sq hβpd
  have hstrict := hf.hasStrictFDerivAt' hf' (by simp)
  set g := hf.localInverse hf' (by simp) with hg
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g (β₀ * β₀) := hf.to_localInverse hf' (by simp)
  rw [hsq] at hg_cd
  have hcomp :=
    hg_cd.comp p₀ hB.contDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun p => CFC.sqrt (B p)) p₀ := by
    have h1 : ContinuousOn (fun p => CFC.sqrt (B p)) Set.univ :=
      (CFC.continuousOn_sqrt (A := Mat d)).comp hB.continuous.continuousOn
        (fun p _ => (hpd p).posSemidef.nonneg)
    exact h1.continuousAt univ_mem
  have hev := hstrict.eventually_left_inverse
  have hev2 := hcont.eventually hev
  filter_upwards [hev2] with p hp
  have h2 : g (B p) = CFC.sqrt (B p) := by
    have h3 := hp
    change g (CFC.sqrt (B p) * CFC.sqrt (B p)) = CFC.sqrt (B p) at h3
    rwa [CFC.sqrt_mul_sqrt_self _ (hpd p).posSemidef.nonneg] at h3
  exact h2.symm

/-- Entrywise smoothness is smoothness for the `L²`-operator normed structure. -/
def matrixCLE (d : ℕ) : (Fin d → Fin d → ℝ) ≃L[ℝ] Mat d :=
  (ofLinearEquiv ℝ).toContinuousLinearEquiv

theorem contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → Mat d) :
    ContDiff ℝ (⊤ : ℕ∞) B ↔ ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p => B p i j) := by
  constructor
  · intro h i j
    have h1 :=
      (matrixCLE d).symm.contDiff.comp h
    have h2 := contDiff_pi.1 h1 i
    exact contDiff_pi.1 h2 j
  · intro h
    have h1 :=
      contDiff_pi.2 fun i => contDiff_pi.2 fun j => h i j
    exact (matrixCLE d).contDiff.comp h1

/-- **Smooth positive square root.**  If `B : E → Mat d` is entrywise smooth and every
`B p` is positive definite, then every entry of `p ↦ CFC.sqrt (B p)` is smooth. -/
theorem contDiff_sqrt_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → Mat d) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p => B p i j))
    (hpd : ∀ p, (B p).PosDef) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => CFC.sqrt (B p) i j) := by
  have h := (contDiff_matrix_iff (fun p => CFC.sqrt (B p))).1
    (contDiff_iff_contDiffAt.2 (contDiffAt_sqrt_comp B ((contDiff_matrix_iff B).2 hB) hpd))
  exact h i j

/-- A matrix with `lam • 1 ≤ A` for `0 < lam` is positive definite. -/
theorem posDef_of_smul_one_le {lam : ℝ} (hlam : 0 < lam) {A : Mat d}
    (h : lam • (1 : Mat d) ≤ A) : A.PosDef := by
  have h1 : (lam • (1 : Mat d)).PosDef := PosDef.one.smul hlam
  have h2 : (A - lam • (1 : Mat d)).PosSemidef := le_iff.1 h
  have := h1.add_posSemidef h2
  simpa using this
end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution
