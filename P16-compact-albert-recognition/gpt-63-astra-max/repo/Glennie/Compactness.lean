/- Compactness of the actual native automorphism maps.
The maximum theorem does not assert diagonalization; explicit rotations are
needed to show that a maximizing point has vanishing off-diagonal entries. -/
module
public import Glennie.Hilbert
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.Quaternion
public import Glennie.Automorphism
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace Glennie
noncomputable section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def jordanContinuous : Albert →L[ℝ] Albert →L[ℝ] Albert :=
  jordanLinear.toContinuousBilinearMap

@[simp] theorem jordanContinuous_apply (x y : Albert) :
    jordanContinuous x y = jordan x y := rfl

section StableNativePairing
set_option backward.isDefEq.respectTransparency false
theorem nativeRealSMulComm : SMulCommClass ℝ ℝ ℝ := inferInstance
theorem nativeRealContinuousAdd : ContinuousAdd ℝ := inferInstance
theorem nativeRealContinuousSMul : ContinuousConstSMul ℝ ℝ := inferInstance
attribute [local instance 20000] nativeRealSMulComm nativeRealContinuousAdd nativeRealContinuousSMul
def nativeInnerLinear : Albert →ₗ[ℝ] Albert →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := inner x
      map_add' y z := inner_add_right x y z
      map_smul' r y := inner_smul_right r x y }
  map_add' x y := by ext z; exact inner_add_left x y z
  map_smul' r x := by ext y; exact inner_smul_left r x y

theorem nativeInnerRight_cont (x : Albert) : Continuous (fun y => inner x y) :=
  (nativeInnerLinear x).continuous_of_finiteDimensional
def nativeInnerRight (x : Albert) : Albert →L[ℝ] ℝ where
  toLinearMap := nativeInnerLinear x
  cont := nativeInnerRight_cont x
theorem nativeInnerRight_add (x y : Albert) :
    nativeInnerRight (x + y) = nativeInnerRight x + nativeInnerRight y :=
  ContinuousLinearMap.ext (fun z => inner_add_left x y z)
theorem nativeInnerRight_smul (r : ℝ) (x : Albert) :
    nativeInnerRight (r • x) = r • nativeInnerRight x :=
  ContinuousLinearMap.ext (fun y => inner_smul_left r x y)
def nativeInnerRightLinear : Albert →ₗ[ℝ] (Albert →L[ℝ] ℝ) where
  toFun := nativeInnerRight
  map_add' := nativeInnerRight_add
  map_smul' := nativeInnerRight_smul
theorem nativeInnerRightLinear_cont : Continuous nativeInnerRightLinear :=
  nativeInnerRightLinear.continuous_of_finiteDimensional
def nativeInnerContinuous : Albert →L[ℝ] Albert →L[ℝ] ℝ where
  toLinearMap := nativeInnerRightLinear
  cont := nativeInnerRightLinear_cont
end StableNativePairing

theorem nativeInnerContinuous_apply (x y) : nativeInnerContinuous x y = inner x y := rfl

/- Evaluate the chain-rule maps without distributing through their arguments. -/
open ContinuousLinearMap in
attribute [eval_clm] add_apply sub_apply smul_apply zero_apply precompL_apply precompR compL_apply
  comp_apply map_zero add_zero zero_add jordanContinuous_apply nativeInnerContinuous_apply

def diagonalEnergy (x : Albert) : ℝ := x.d0^2 + x.d1^2 + x.d2^2

theorem norm_eq_of_maps (f : Albert →ₗ[ℝ] Albert)
    (ht : ∀ x, trace (f x) = trace x)
    (hj : ∀ x y, f (jordan x y) = jordan (f x) (f y)) (a) : ‖f a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [native_norm_sq,native_norm_sq,inner,← hj,ht]; rfl

def mkAuto (f : Albert → Albert) (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) (ht : ∀ x, trace (f x) = trace x)
    (hj : ∀ x y, f (jordan x y) = jordan (f x) (f y)) : CompactAutomorphism := by
  let l : Albert →ₗ[ℝ] Albert := ⟨⟨f,ha⟩,hs⟩
  have i := (LinearIsometry.mk l (norm_eq_of_maps l ht hj)).injective
  exact ⟨LinearEquiv.ofBijective l ⟨i,LinearMap.injective_iff_surjective.mp i⟩,hj,ht⟩

/-- Closed equations cut out the automorphisms in the operator unit ball:
the equations force an isometry, hence surjectivity in finite dimension. -/
theorem exists_diagonalEnergy_maximum (x : Albert) :
    ∃ g : CompactAutomorphism, ∀ h : CompactAutomorphism,
      diagonalEnergy (h.equiv x) ≤ diagonalEnergy (g.equiv x) := by
  let S := {f : Albert →L[ℝ] Albert | (∀ a b, f (jordan a b) = jordan (f a) (f b)) ∧
    ∀ a, trace (f a) = trace a}
  have closed : IsClosed S := by
    have ht : Continuous Glennie.trace := nativeTraceLinear.continuous_of_finiteDimensional
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter <;> repeat' (apply isClosed_iInter; intro)
    all_goals apply isClosed_eq
    all_goals try simp only [← jordanContinuous_apply]
    all_goals fun_prop
  have compact : IsCompact S := by
    let := FiniteDimensional.proper ℝ (Albert →L[ℝ] Albert)
    refine IsCompact.of_isClosed_subset (s := Metric.closedBall 0 1) (isCompact_closedBall _ _) closed ?_
    intro f h
    refine (mem_closedBall_zero_iff (a := f) (r := 1)).mpr ?_
    exact f.opNorm_le_bound zero_le_one (fun a => by rw [one_mul]; exact (norm_eq_of_maps f.toLinearMap h.2 h.1 a).le)
  have hc : Continuous (fun f : Albert →L[ℝ] Albert => diagonalEnergy (f x)) := by
    change Continuous fun f : Albert →L[ℝ] Albert =>
      let a := Albert.coordinateLinearEquiv.toContinuousLinearEquiv (f x)
      a.1^2 + a.2.1^2 + a.2.2.1^2
    fun_prop
  obtain ⟨f,h,m⟩ := compact.exists_isMaxOn
    ⟨ContinuousLinearMap.id ℝ Albert, fun _ _ => rfl,fun _ => rfl⟩ hc.continuousOn
  refine ⟨mkAuto f (map_add f) (map_smul f) h.2 h.1,fun g => ?_⟩
  exact m (show g.equiv.toContinuousLinearEquiv.toContinuousLinearMap ∈ S from ⟨g.map_jordan,g.map_trace⟩)
end
end Glennie
