module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PDEFoundation.Measure.IntervalJensen
public import PDEFoundation.Measure.SegmentDouble

/-!
# Integral means on native vector domains

The compatibility definitions of zero mean and integral average are kept
separate.  `MeanZeroOn` remains meaningful without dividing by the volume;
results using `integralAverage` state positive finite volume explicitly when
that condition matters.
-/

@[expose] public noncomputable section

namespace PDE

open MeasureTheory
open scoped ENNReal Pointwise

/-!
# Classical gradients in the native ambient space

The inherited norm on `PDE.Vec d` is the finite-product supremum norm. This
file packages the coordinate gradient of a classically differentiable scalar
function as a native vector and relates directional derivatives to the
explicit Euclidean dot product. Quantitative PDE estimates should use the
resulting Euclidean Cauchy--Schwarz inequality, not the operator norm induced
by the inherited product norm.
-/

section
variable {d : ℕ}

/-- The coordinate gradient of a scalar function, expressed in the native
vector carrier. -/
def classicalGradient
    (f : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => (fderiv ℝ f x) (basisVec i)

@[simp]
theorem classicalGradient_apply
    f x (i : Fin d) :
    classicalGradient f x i =
      (fderiv ℝ f x) (basisVec i) :=
  rfl

/-- A continuous linear functional on native vectors is reconstructed from
its values on the coordinate basis. -/
theorem ContinuousLinearMap.apply_eq_vecDot_basisValues (L : Vec d →L[ℝ] ℝ) v :
    L v = vecDot (fun i => L (basisVec i)) v := by
  calc
    L v = L (∑ i : Fin d, v i • basisVec i) := by
      rw [sum_smul_basisVec]
    _ = ∑ i : Fin d, v i * L (basisVec i) := by
      simp
    _ = ∑ i : Fin d, L (basisVec i) * v i := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = vecDot (fun i => L (basisVec i)) v := rfl

/-- Directional derivatives are Euclidean dot products with the coordinate
gradient. -/
theorem fderiv_apply_eq_vecDot_classicalGradient
    f (x v : Vec d) :
    (fderiv ℝ f x) v = vecDot (classicalGradient f x) v :=
  PDE.ContinuousLinearMap.apply_eq_vecDot_basisValues
    (fderiv ℝ f x) v

end

end PDE

/-!
# Weak first derivatives on native vector domains

The raw integration-by-parts predicates remain compatible with LIH. A bundled
test-function facade packages smoothness, compact support, and support
containment for later PDE proofs.
-/

namespace PDE

/-- A smooth compactly supported test function whose topological support lies
inside `U`. -/
structure WeakTestFunction {d : ℕ} (U : Set (Vec d)) where
  toFun : Vec d → ℝ
  contDiff : ContDiff ℝ (⊤ : ℕ∞) toFun
  hasCompactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ U

instance {d : ℕ} {U : Set (Vec d)} :
    CoeFun (WeakTestFunction U) (fun _ => Vec d → ℝ) where
  coe φ := φ.toFun

section
variable {d : ℕ}

/-- The classical `i`th derivative of a bundled test function. -/
def WeakTestFunction.partialDeriv {U : Set (Vec d)}
    (φ : WeakTestFunction U) (i : Fin d) (x : Vec d) : ℝ :=
  (fderiv ℝ φ.toFun x) (basisVec i)

/-- `gi` is the `i`th weak derivative of `u` on `U`. -/
def HasWeakPartialDerivOn (U : Set (Vec d)) (i : Fin d)
    (u gi : Vec d → ℝ) : Prop :=
  ∀ φ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume =
      -∫ x in U, gi x * φ x ∂MeasureTheory.volume

/-- `Du` is a coordinate weak gradient of `u` on `U`. -/
def HasWeakGradientOn
    (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasWeakPartialDerivOn U i u (fun x => Du x i)

theorem hasWeakPartialDerivOn_iff_forall_testFunction {U} {i : Fin d}
    {u gi} :
    HasWeakPartialDerivOn U i u gi ↔
      ∀ φ : WeakTestFunction U,
        ∫ x in U, u x * φ.partialDeriv i x ∂MeasureTheory.volume =
          -∫ x in U, gi x * φ x ∂MeasureTheory.volume := by
  constructor
  · intro h φ
    exact h φ.toFun φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  · intro h φ hφSmooth hφCompact hφSupport
    exact h
      { toFun := φ
        contDiff := hφSmooth
        hasCompactSupport := hφCompact
        tsupport_subset := hφSupport }

end

namespace HasWeakPartialDerivOn

/-- Weak partial derivatives that are locally integrable are unique a.e. on an
open set. -/
theorem ae_eq {d} {U} (hU : IsOpen U)
    {i : Fin d} {u gi hi}
    (hgiLoc : MeasureTheory.LocallyIntegrableOn gi U MeasureTheory.volume)
    (hhiLoc : MeasureTheory.LocallyIntegrableOn hi U MeasureTheory.volume)
    (hgi : HasWeakPartialDerivOn U i u gi)
    (hhi : HasWeakPartialDerivOn U i u hi) :
    gi =ᵐ[volumeOn U] hi := by
  have hdiffZero :
      ∀ᵐ x ∂MeasureTheory.volume, x ∈ U → gi x - hi x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgiLoc.sub hhiLoc) ?_
    intro φ hφSmooth hφCompact hφSub
    have hφCont := hφSmooth.continuous
    have hgiφK := (hgiLoc.integrableOn_compact_subset hφSub hφCompact.isCompact).smul_continuousOn hφCont.continuousOn hφCompact.isCompact
    have hhiφK := (hhiLoc.integrableOn_compact_subset hφSub hφCompact.isCompact).smul_continuousOn hφCont.continuousOn hφCompact.isCompact
    have hgiφZero :
        ∀ x ∈ U \ tsupport φ, gi x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    have hhiφZero :
        ∀ x ∈ U \ tsupport φ, hi x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    have hgiInt := by
      simpa [MeasureTheory.IntegrableOn, volumeOn] using
        hgiφK.of_forall_sdiff_eq_zero hU.measurableSet hgiφZero
    have hhiInt := by
      simpa [MeasureTheory.IntegrableOn, volumeOn] using
        hhiφK.of_forall_sdiff_eq_zero hU.measurableSet hhiφZero
    have hsetEq :
        ∫ x in U, gi x * φ x ∂MeasureTheory.volume =
          ∫ x in U, hi x * φ x ∂MeasureTheory.volume := by
      apply neg_injective
      rw [← hgi φ hφSmooth hφCompact hφSub, ← hhi φ hφSmooth hφCompact hφSub]
    have hsetZero := by
      calc
        ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume =
            ∫ x in U, (gi x * φ x - hi x * φ x)
              ∂MeasureTheory.volume := by
                apply MeasureTheory.setIntegral_congr_fun hU.measurableSet
                intro x hx
                ring
        _ = ∫ x in U, gi x * φ x ∂MeasureTheory.volume -
              ∫ x in U, hi x * φ x ∂MeasureTheory.volume := by
                rw [MeasureTheory.integral_sub hgiInt hhiInt]
        _ = 0 := by rw [hsetEq, sub_self]
    have hzeroOut :
        ∀ x, x ∉ U → φ x * (gi x - hi x) = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hφSub hx'))]
    calc
      ∫ x, φ x • (gi x - hi x) ∂MeasureTheory.volume =
          ∫ x, φ x * (gi x - hi x) ∂MeasureTheory.volume := rfl
      _ = ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume := by
            rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
              hzeroOut]
      _ = 0 := hsetZero
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hU.measurableSet]
  filter_upwards [hdiffZero] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

end HasWeakPartialDerivOn

section
variable {d : ℕ}

theorem HasWeakPartialDerivOn.restrict
    {U V} (_hVOpen : IsOpen V) (hVU : V ⊆ U)
    {i : Fin d} {u gi}
    (h : HasWeakPartialDerivOn U i u gi) :
    HasWeakPartialDerivOn V i u gi := by
  intro φ hφSmooth hφCompact hφSupport
  have hValueZero :
      ∀ x, x ∉ V → u x * (fderiv ℝ φ x) (basisVec i) = 0 := by
    intro x hx
    rw [Filter.EventuallyEq.fderiv_eq
      ((isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem (fun hx' => hx (hφSupport hx')) |>.mono
        fun y hy => image_eq_zero_of_notMem_tsupport hy)]
    simp
  have hGradZero :
      ∀ x, x ∉ V → gi x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hφSupport hx'))]
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        hValueZero,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hGradZero,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hValueZero x (fun hx' => hx (hVU hx'))),
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hGradZero x (fun hx' => hx (hVU hx'))),
    h φ hφSmooth hφCompact (hφSupport.trans hVU)]

theorem HasWeakPartialDerivOn.of_contDiff
    {U} {i : Fin d} {f}
    (hf : ContDiff ℝ 1 f) :
    HasWeakPartialDerivOn U i f
      (fun x => (fderiv ℝ f x) (basisVec i)) := by
  intro φ hφSmooth hφSupport hφSubset
  let ei := basisVec i
  have hfDiff := hf.differentiable (by simp)
  have hφDiff :=
    hφSmooth.differentiable (by simp)
  have hfCont := hfDiff.continuous
  have hφCont := hφDiff.continuous
  have hfderivfCont :
      Continuous (fun x => (fderiv ℝ f x) ei) := by fun_prop
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((hfderivfCont.mul hφCont).integrable_of_hasCompactSupport
          hφSupport.mul_left)
        ((hfCont.mul ((hφSmooth.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (hφSupport.fderiv_apply (𝕜 := ℝ) ei).mul_left)
        ((hfCont.mul hφCont).integrable_of_hasCompactSupport
          hφSupport.mul_left)
        (fun x _ => hfDiff x) (fun x _ => hφDiff x)
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hφSubset hx'))]
  · intro x hx
    rw [Filter.EventuallyEq.fderiv_eq
      ((isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem (fun hx' => hx (hφSubset hx')) |>.mono
        fun y hy => image_eq_zero_of_notMem_tsupport hy)]
    simp

theorem HasWeakGradientOn.of_contDiff
    {U} {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) :
    HasWeakGradientOn U f
      (fun x i => (fderiv ℝ f x) (basisVec i)) := fun i => HasWeakPartialDerivOn.of_contDiff hf

end

end PDE
