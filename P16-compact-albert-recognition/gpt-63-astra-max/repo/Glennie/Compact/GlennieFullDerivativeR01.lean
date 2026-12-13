/- Joint differential via the three cyclic restrictions. -/
module
public import Glennie.Compactness
public import Glennie.NativeGenerationEndpointR01
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Glennie.Covariance
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section
namespace Glennie.Compact.GlennieScalarPotentialR01
open OperationalPhi
noncomputable section
/-- The commutator of the two native quadratic operators, applied to z. -/
def commU (x y z : Albert) : Albert := U x (U y z) - U y (U x z)

/-- The unhalved Jordan triple product. The name uses the factor-two
convention; it does not double the element `jordan x y` used below. -/
def doubledTriple (a z b : Albert) : Albert :=
  (2 : ℝ) • (jordan a (jordan z b) + jordan (jordan a z) b - jordan (jordan a b) z)

/-- Native/introductory G8, with p = x circle y and the unhalved triple product. -/
def glennieVector (x y z : Albert) : Albert :=
  doubledTriple (commU x y z) z (jordan x y) - commU x y (U z (jordan x y))

/-- The commutator of the self-adjoint U operators is skew-adjoint for raw B. -/
theorem commU_pairing (x y a b : Albert) :
    inner (commU x y a) b = -inner a (commU x y b) := by
  simp only [commU, inner_sub_left, inner_sub_right, ← U_pairing_selfadjoint]
  ring

end
end Glennie.Compact.GlennieScalarPotentialR01

namespace Glennie.Compact.GlennieFullDerivativeR01

open Glennie
open Glennie.Compact.GlennieScalarPotentialR01

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The ordinary native product space, with its existing product topology. -/
abbrev NativeTriple := Albert × (Albert × Albert)

/-- The literal native scalar on three independently variable Albert inputs. -/
def phiTriple (p : NativeTriple) : ℝ := phi p.1 p.2.1 p.2.2

theorem phi_cyclic (x y z : Albert) : phi y z x = phi x y z := by
  rw [phi_swap_first_two z y x, phi_swap_first_third x y z, neg_neg]

section StableFullDerivative
set_option backward.isDefEq.respectTransparency false
attribute [local instance 20000] Glennie.nativeRealSMulComm Glennie.nativeRealContinuousAdd Glennie.nativeRealContinuousSMul
/-- Three continuous linear trace pairings, with the actual cyclic G8 values. -/
def fullDerivative (x y z : Albert) : NativeTriple →L[ℝ] ℝ :=
  (nativeInnerContinuous (glennieVector y z x)).coprod
    ((nativeInnerContinuous (glennieVector z x y)).coprod
      (nativeInnerContinuous (glennieVector x y z)))
end StableFullDerivative

/-- Pair the product rule with the trace, moving the direction to the right. -/
private theorem third (x y z : Albert) : HasFDerivAt (fun w => phi x y w)
    (nativeInnerContinuous (glennieVector x y z)) z := by
  have d : DifferentiableAt ℝ (fun w => phi x y w) z := by
    simp only [phi,U,← nativeInnerContinuous_apply,← jordanContinuous_apply]; fun_prop
  refine d.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [phi,U,← nativeInnerContinuous_apply,← jordanContinuous_apply]
  simp (disch := fun_prop) only [fderiv_fun_sub,fderiv_fun_const_smul,fderiv_fun_id,
    nativeInnerContinuous.fderiv_of_bilinear,jordanContinuous.fderiv_of_bilinear]
  simp only [eval_clm,ContinuousLinearMap.id_apply,fderiv_const_apply]
  simp only [← U.eq_def,← commU.eq_def]
  rw [commU_pairing x y h, inner_comm h]
  simp only [glennieVector,U,doubledTriple,  jordan_zero_right, zero_add, jordan_add_left,
    jordan_comm h (jordan z _), jordan_comm h (jordan x y), jordan_comm h z,
    jordan_comm (jordan z h) (jordan x y), inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,inner_smul_left,inner_smul_right,← inner_jordan_associative]
  ring

theorem hasFDerivAt_phiTriple (x y z : Albert) :
    HasFDerivAt phiTriple (fullDerivative x y z) (x,y,z) := by
  have diff : Differentiable ℝ phiTriple := by
    unfold phiTriple phi U
    simp only [← jordanContinuous_apply, ← nativeInnerContinuous_apply]
    fun_prop
  have d := (diff (x,y,z)).hasFDerivAt
  have a := d.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (y,z))
  have t := d.comp (y,z) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (y,z))
  have b := t.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y z)
  have c := t.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) y z)
  simp only [Function.comp_def,phiTriple] at a b c
  have e := third y z x
  simp_rw [phi_cyclic _ y z] at e
  have f := third z x y
  simp_rw [← phi_cyclic z x] at f
  refine d.congr_fderiv ?_
  unfold fullDerivative
  rw [← a.unique e,← b.unique f,← c.unique (third x y z),
    ContinuousLinearMap.coprod_comp_inl_inr,ContinuousLinearMap.coprod_comp_inl_inr]

theorem eq_top_of_fderiv_phiTriple_ne_zero
    (K : Submodule ℝ Albert) (h1 : (1 : Albert) ∈ K)
    (hJ : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
    (x y z : Albert) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hd : fderiv ℝ phiTriple (x, y, z) ≠ 0) : K = ⊤ := by
  by_contra hK
  apply hd
  have van (a b c : Albert) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
      glennieVector a b c = 0 := by
    have m : glennieVector a b c ∈ K := by
      unfold glennieVector doubledTriple commU U
      with_reducible repeat' first | assumption | apply hJ | apply K.smul_mem | apply K.sub_mem | apply K.add_mem
    have d := (third a b c).comp (⟨c,hc⟩ : K) K.subtypeL.hasFDerivAt
    have e : ((fun w => phi a b w) ∘ K.subtypeL) = fun _ => 0 := by
      funext u
      simp only [Function.comp_apply,Submodule.subtypeL_apply]
      by_contra ne
      exact hK (NativeGenerationEndpointR01.eq_top_of_phi_ne_zero K h1 hJ a b u ha hb u.2 ne)
    rw [e] at d
    have h := DFunLike.congr_fun (d.unique (hasFDerivAt_const _ _)) (⟨_,m⟩ : K)
    exact (inner_self_eq_zero _).mp h
  rw [(hasFDerivAt_phiTriple _ _ _).fderiv,fullDerivative,van _ _ _ hy hz hx,
    van _ _ _ hz hx hy,van _ _ _ hx hy hz]
  apply ContinuousLinearMap.ext; simp [ContinuousLinearMap.coprod_apply]
end
end Glennie.Compact.GlennieFullDerivativeR01
