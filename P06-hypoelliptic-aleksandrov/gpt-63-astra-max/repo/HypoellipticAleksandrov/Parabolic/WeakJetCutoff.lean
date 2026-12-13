module

public import HypoellipticAleksandrov.Parabolic.LocalClassical
public import HypoellipticAleksandrov.Parabolic.MixedTimeVelocityWeakDerivativeCommutation
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Topology.Separation.Regular

/-!
# Compact cutoff gluing for local parabolic data

This module turns scalar and coefficient data given on an open neighbourhood
of a compact set into literal global data by multiplication with a smooth
cutoff. It also records the pointwise locality of the parabolic operator. No
ellipticity or parabolic estimate is asserted here.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter Function Set
open scoped ContDiff Manifold Topology

section
variable {d : ℕ}

/-- A smooth cutoff which is identically one in a neighbourhood of the compact
set `K` and has topological support inside the open set `U`. -/
theorem exists_smooth_cutoff_tsupport_subset {K U}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ b : TimeVelocity d → ℝ,
      ContDiff ℝ ∞ b ∧
      (∀ᶠ z in 𝓝ˢ K, b z = 1) ∧
      tsupport b ⊆ U := by
  obtain ⟨L, _hLcompact, hLclosed, hKinterior, hLU⟩ :=
    exists_compact_closed_between hK hU hKU
  obtain ⟨b, hbOne, hbZero, _hbRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, TimeVelocity d)) hK.isClosed
      hKinterior
  refine ⟨b, b.contMDiff.contDiff, hbOne, ?_⟩
  refine (closure_minimal ?_ hLclosed).trans hLU
  intro z hz
  by_contra hzL
  exact (mem_support.mp hz) (hbZero z hzL)

/-- Multiplication by a globally smooth cutoff whose topological support lies
inside `U` turns a `C²` function on the open set `U` into a literal globally
`C²` function. -/
theorem contDiff_cutoff_mul_of_tsupport_subset {U} {b q : TimeVelocity d → ℝ}
    (hU : IsOpen U) (hb : ContDiff ℝ 2 b) (hbU : tsupport b ⊆ U)
    (hq : ContDiffOn ℝ 2 q U) :
    ContDiff ℝ 2 (fun z => b z * q z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact hb.contDiffAt.mul (hq.contDiffAt (hU.mem_nhds hz))
  · have hconst : ContDiffAt ℝ 2 (fun _ => (0 : ℝ)) z :=
      contDiffAt_const
    apply hconst.congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp (fun hzSupport => hz (hbU hzSupport)))] with y hy
    simp_all

/-- Multiplication by a globally smooth cutoff whose topological support lies
inside `U` turns a continuous scalar function on `U` into a literal globally
continuous scalar function. -/
theorem continuous_cutoff_mul_of_tsupport_subset {U} {b F : TimeVelocity d → ℝ}
    (hU : IsOpen U) (hb : ContDiff ℝ 2 b) (hbU : tsupport b ⊆ U)
    (hF : ContinuousOn F U) :
    Continuous (fun z => b z * F z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact hb.continuous.continuousAt.mul (hF.continuousAt (hU.mem_nhds hz))
  · have hconst : ContinuousAt (fun _ => (0 : ℝ)) z :=
      continuousAt_const
    apply hconst.congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp (fun hzSupport => hz (hbU hzSupport)))] with y hy
    simp_all

/-- The literal curried coefficient field obtained by gluing `B` to the
constant field `lam I` with the cutoff `b`. -/
def cutoffExtendCoefficient
    (b : TimeVelocity d → ℝ) (B : CoefficientField d) (lam : ℝ) :
    CoefficientField d :=
  fun t v => b (t, v) • B t v + (1 - b (t, v)) • (lam • (1 : PDE.Mat d))

/-- The cutoff-glued coefficient field is globally continuous when the
original coefficient is continuous only on the open set containing the
cutoff's topological support. -/
theorem continuous_coefficientAt_cutoffExtendCoefficient {U} {b : TimeVelocity d → ℝ}
    {B} {lam}
    (hU : IsOpen U) (hb : ContDiff ℝ 2 b) (hbU : tsupport b ⊆ U)
    (hB : ContinuousOn (coefficientAt B) U) :
    Continuous (coefficientAt (cutoffExtendCoefficient b B lam)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact (hb.continuous.continuousAt.smul (hB.continuousAt (hU.mem_nhds hz))).add
        ((continuousAt_const.sub hb.continuous.continuousAt).smul continuousAt_const)
  · have hconst : ContinuousAt
        (fun _ => lam • (1 : PDE.Mat d)) z :=
      continuousAt_const
    apply hconst.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hzSupport => hz (hbU hzSupport))] with y hy
    simp [coefficientAt, cutoffExtendCoefficient, *]

/-- On the neighbourhood where the cutoff is one, the literal coefficient
extension agrees with the original curried coefficient field. -/
theorem coefficientAt_cutoffExtendCoefficient_eventuallyEq {K} {b : TimeVelocity d → ℝ}
    {B} {lam}
    (hbOne : ∀ᶠ z in 𝓝ˢ K, b z = 1) :
    coefficientAt (cutoffExtendCoefficient b B lam) =ᶠ[𝓝ˢ K] coefficientAt B := by
  filter_upwards [hbOne] with z hz
  simp [coefficientAt, cutoffExtendCoefficient, hz]

/-- On the neighbourhood where the cutoff is one, the literal scalar product
agrees with the original local function. -/
theorem cutoff_mul_eventuallyEq {K} {b q : TimeVelocity d → ℝ}
    (hbOne : ∀ᶠ z in 𝓝ˢ K, b z = 1) :
    (fun z => b z * q z) =ᶠ[𝓝ˢ K] q := by
  filter_upwards [hbOne] with z hz
  simp [hz]

section
variable {q q' : TimeVelocity d → ℝ} {z : TimeVelocity d} (hqq' : q =ᶠ[𝓝 z] q')
include hqq'

/-- Eventual equality of scalar functions at a point gives equality of their
time derivatives there. No separate differentiability hypothesis is needed:
`fderiv` itself is local. -/
theorem timeDerivative_congr_of_eventuallyEq :
    timeDerivative q z = timeDerivative q' z := by
  unfold timeDerivative
  rw [hqq'.fderiv_eq]

/-- Eventual equality of scalar functions at a point gives equality of their
velocity Hessians there. No separate differentiability hypothesis is needed:
the iterated `fderiv` is local. -/
theorem velocityHessian_congr_of_eventuallyEq :
    velocityHessian q z = velocityHessian q' z := by
  ext i j
  unfold velocityHessian
  rw [hqq'.fderiv.fderiv_eq]

end

end

end HypoellipticAleksandrov.Parabolic

/-!
# Smooth compact multipliers for parabolic weak jets

This file records raw distributional product rules on time--velocity space and
uses them to multiply a selected `ParabolicW12Function` jet by a smooth,
compactly supported scalar.  The stored velocity Hessian remains ordered: its
`(i,j)` entry differentiates the selected `i`-gradient in direction `j`.
-/

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory
open scoped ENNReal Topology

section
variable {d : ℕ}

private theorem weak_product_rule {U}
    {u du b}
    {D : (TimeVelocity d → ℝ) → TimeVelocity d → ℝ}
    (hu : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z in U, u z * D φ z ∂volume) = -∫ z in U, du z * φ z ∂volume)
    (hDmul : ∀ f g, ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) g → ∀ z, D (f * g) z = f z * D g z + g z * D f z)
    (hDcont : ∀ f, ContDiff ℝ (⊤ : ℕ∞) f →
      Continuous (D f))
    (hDcompact : ∀ f, HasCompactSupport f →
      HasCompactSupport (D f))
    (hDtsupport : ∀ f, tsupport (D f) ⊆ tsupport f)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (huLoc : LocallyIntegrableOn u U volume)
    (hduLoc : LocallyIntegrableOn du U volume) :
    ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z in U, (b z * u z) * D φ z ∂volume) =
        -∫ z in U, (b z * du z + u z * D b z) * φ z ∂volume := by
  intro φ hφ hφCompact hφSub
  let μU : Measure (TimeVelocity d) := timeVelocityVolumeOn U
  let dφ : TimeVelocity d → ℝ := D φ
  let db : TimeVelocity d → ℝ := D b
  let φb : TimeVelocity d → ℝ := b * φ
  have hbCont : Continuous b := hb.continuous
  have hφCont : Continuous φ := hφ.continuous
  have hdφCont : Continuous dφ := hDcont φ hφ
  have hdbCont : Continuous db := hDcont b hb
  have hdφCompact : HasCompactSupport dφ := hDcompact φ hφCompact
  have hdφSub : tsupport dφ ⊆ U := (hDtsupport φ).trans hφSub
  have hφbSmooth := hb.mul hφ
  have hφbCompact : HasCompactSupport φb := by
    simpa only [φb] using hφCompact.mul_left (f := b)
  have hdφbCont : Continuous (D φb) := hDcont φb hφbSmooth
  have hdφbCompact : HasCompactSupport (D φb) := hDcompact φb hφbCompact
  have hφbSub : tsupport φb ⊆ U :=
    (tsupport_mul_subset_right (f := b) (g := φ)).trans hφSub
  have hdφbSub : tsupport (D φb) ⊆ U := (hDtsupport φb).trans hφbSub
  have hbdφCont := hbCont.mul hdφCont
  have hbdφCompact := by
    simpa only [Pi.mul_def] using hdφCompact.mul_left (f := b)
  have hbdφSub : tsupport (fun z => b z * dφ z) ⊆ U :=
    (tsupport_mul_subset_right.trans hdφSub)
  have hφdbCont : Continuous (fun z => φ z * db z) := hφCont.mul hdbCont
  have hφdbCompact := by
    simpa only [Pi.mul_def] using hφCompact.mul_right (f' := db)
  have hφdbSub : tsupport (fun z => φ z * db z) ⊆ U :=
    tsupport_mul_subset_left.trans hφSub
  have huBdφ := by
    simpa only [μU] using
      integrable_restrict_mul_of_locallyIntegrableOn huLoc hbdφCont hbdφCompact hbdφSub
  have huφdb := by
    simpa only [μU] using
      integrable_restrict_mul_of_locallyIntegrableOn huLoc hφdbCont hφdbCompact hφdbSub
  have huDφb := by
    simpa only [μU] using
      integrable_restrict_mul_of_locallyIntegrableOn huLoc hdφbCont hdφbCompact hdφbSub
  have hduφb := by
    simpa only [μU, φb] using
      integrable_restrict_mul_of_locallyIntegrableOn hduLoc
        (hbCont.mul hφCont) hφbCompact hφbSub
  have huDbφ : Integrable (fun z => (u z * db z) * φ z) μU := by
    simpa only [μU, mul_assoc, mul_left_comm, mul_comm] using
      integrable_restrict_mul_of_locallyIntegrableOn huLoc hφdbCont hφdbCompact hφdbSub
  have hproduct : ∀ z, D φb z = b z * dφ z + φ z * db z := by
    intro z
    simpa only [φb, dφ, db, Pi.mul_apply] using hDmul b φ hb hφ z
  have hleft :
      (∫ z, (b z * u z) * dφ z ∂μU) =
        ∫ z, u z * (b z * dφ z) ∂μU := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring
  have hsplit := by
    calc
      (∫ z, u z * (b z * dφ z) ∂μU) =
          ∫ z, u z * D φb z - u z * (φ z * db z) ∂μU := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          change u z * (b z * dφ z) =
            u z * D φb z - u z * (φ z * db z)
          rw [hproduct z]
          ring
      _ = (∫ z, u z * D φb z ∂μU) - ∫ z, u z * (φ z * db z) ∂μU := by
        rw [integral_sub huDφb huφdb]
  have hright :
      -(∫ z, du z * φb z ∂μU) - ∫ z, u z * (φ z * db z) ∂μU =
        -∫ z, (b z * du z + u z * db z) * φ z ∂μU := by
    have hsum :
        (∫ z, (b z * du z + u z * db z) * φ z ∂μU) =
          (∫ z, du z * φb z ∂μU) + ∫ z, (u z * db z) * φ z ∂μU := by
      calc
        (∫ z, (b z * du z + u z * db z) * φ z ∂μU) =
            ∫ z, du z * φb z + (u z * db z) * φ z ∂μU := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z => by
            simp only [φb, Pi.mul_apply]
            ring
        _ = (∫ z, du z * φb z ∂μU) + ∫ z, (u z * db z) * φ z ∂μU := by
          rw [integral_add hduφb huDbφ]
    have huTerm :
        (∫ z, u z * (φ z * db z) ∂μU) =
          ∫ z, (u z * db z) * φ z ∂μU := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by ring
    rw [huTerm, hsum]
    ring
  change (∫ z, (b z * u z) * dφ z ∂μU) =
    -∫ z, (b z * du z + u z * db z) * φ z ∂μU
  calc
    (∫ z, (b z * u z) * dφ z ∂μU) =
        ∫ z, u z * (b z * dφ z) ∂μU := hleft
    _ = (∫ z, u z * D φb z ∂μU) - ∫ z, u z * (φ z * db z) ∂μU := hsplit
    _ = -(∫ z, du z * φb z ∂μU) - ∫ z, u z * (φ z * db z) ∂μU := by rw [(hu φb hφbSmooth hφbCompact hφbSub)]
    _ = -∫ z, (b z * du z + u z * db z) * φ z ∂μU := hright

private theorem timeDerivative_mul f g
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : TimeVelocity d) :
    timeDerivative (f * g) z = f z * timeDerivative g z + g z * timeDerivative f z := by
  unfold timeDerivative
  rw [fderiv_mul (hf.contDiffAt.differentiableAt (by simp))
    (hg.contDiffAt.differentiableAt (by simp))]
  rfl

end

namespace HasWeakTimeDerivOn

/-- Smooth scalar multiplication obeys the raw weak time-derivative product rule. -/
theorem mul_contDiff {d} {U} {u du b : TimeVelocity d → ℝ}
    (hu : HasWeakTimeDerivOn U u du) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (huLoc : LocallyIntegrableOn u U volume)
    (hduLoc : LocallyIntegrableOn du U volume) :
    HasWeakTimeDerivOn U (fun z => b z * u z)
      (fun z => b z * du z + u z * timeDerivative b z) := weak_product_rule hu timeDerivative_mul
    (fun f ↦ timeDerivative_continuous_of_smooth)
    (fun f ↦ timeDerivative_compact) timeDerivative_tsupport hb huLoc hduLoc

end HasWeakTimeDerivOn

namespace HasWeakVelocityPartialDerivOn

/-- Smooth scalar multiplication obeys the raw weak velocity product rule. -/
theorem mul_contDiff {d} {U} {i : Fin d}
    {u dui b}
    (hu : HasWeakVelocityPartialDerivOn U i u dui) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (huLoc : LocallyIntegrableOn u U volume)
    (hduiLoc : LocallyIntegrableOn dui U volume) :
    HasWeakVelocityPartialDerivOn U i (fun z => b z * u z)
      (fun z => b z * dui z + u z * velocityGradient b z i) := weak_product_rule hu
    (fun f g hf hg z => by
        unfold velocityGradient
        rw [fderiv_mul (hf.contDiffAt.differentiableAt (by simp))
          (hg.contDiffAt.differentiableAt (by simp))]
        rfl)
    (fun f ↦ velocityGradient_continuous_of_smooth)
    (fun f ↦ HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_hasCompactSupport) velocityGradient_tsupport hb huLoc hduiLoc

end HasWeakVelocityPartialDerivOn

section
variable {d : ℕ} {f : TimeVelocity d → ℝ} {i j : Fin d}

private theorem velocityHessian_continuous (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fun z => velocityHessian f z i j) := by
  exact (((contDiff_infty_iff_fderiv.mp hf).2).continuous_fderiv (by simp)).clm_apply continuous_const |>.clm_apply
    continuous_const

theorem velocityHessian_hasCompactSupport (hf : HasCompactSupport f) :
    HasCompactSupport (fun z => velocityHessian f z i j) := by
  have hsecond := (hf.fderiv ℝ).fderiv ℝ
  exact hsecond.comp_left
    (g := fun H =>
      H (0, Pi.single i 1) (0, Pi.single j 1)) rfl

end

private theorem velocityGradient_velocityGradient {d} {b}
    {i j} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (z : TimeVelocity d) :
    velocityGradient (fun y => velocityGradient b y i) z j =
      HypoellipticAleksandrov.Parabolic.velocityHessian b z i j := by
  have hraw : velocityGradient (velocityGradient b · i) z j =
      HypoellipticAleksandrov.Parabolic.velocityHessian b z j i := by
    unfold velocityGradient HypoellipticAleksandrov.Parabolic.velocityHessian
    rw [fderiv_clm_apply ((contDiff_infty_iff_fderiv.mp hb).2.contDiffAt.differentiableAt (by simp)) (differentiableAt_const _)]
    simp
  exact hraw.trans ((velocityHessian_isSymm
    (hb.of_le (WithTop.coe_le_coe.mpr le_top)) z).apply i j)

namespace ParabolicW12Function

section
variable {d : ℕ} {U : Set (TimeVelocity d)} {p : ℝ≥0∞}

/-- Multiply a raw parabolic weak jet by a globally smooth compactly supported scalar. -/
def mulContDiffHasCompactSupport
    (w : ParabolicW12Function d U p) (hp : 1 ≤ p) {b : TimeVelocity d → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbCompact : HasCompactSupport b) :
    ParabolicW12Function d U p where
  toFun := fun z => b z * w.toFun z
  timeDeriv := fun z => b z * w.timeDeriv z + w.toFun z * timeDerivative b z
  velocityGrad := fun z i => b z * w.velocityGrad z i + w.toFun z * velocityGradient b z i
  velocityHessian := fun z i j =>
    b z * w.velocityHessian z i j + velocityGradient b z j * w.velocityGrad z i +
      w.velocityGrad z j * velocityGradient b z i + w.toFun z *
        HypoellipticAleksandrov.Parabolic.velocityHessian b z i j
  memLp := by
    have hbTop : ParabolicMemLpOn U ∞ b :=
      (hb.continuous.memLp_of_hasCompactSupport hbCompact).restrict U
    simpa only [mul_comm] using w.memLp.mul' hbTop
  timeDeriv_memLp := by
    have hbTop : ParabolicMemLpOn U ∞ b :=
      (hb.continuous.memLp_of_hasCompactSupport hbCompact).restrict U
    have hdbTop : ParabolicMemLpOn U ∞ (timeDerivative b) :=
      ((timeDerivative_continuous_of_smooth hb).memLp_of_hasCompactSupport
        (timeDerivative_compact hbCompact)).restrict U
    exact (by
      have hfirst : ParabolicMemLpOn U p (fun z => b z * w.timeDeriv z) :=
        by simpa only [mul_comm] using w.timeDeriv_memLp.mul' hbTop
      have hsecond : ParabolicMemLpOn U p (fun z => w.toFun z * timeDerivative b z) :=
        by simpa only [mul_comm] using w.memLp.mul' hdbTop
      exact hfirst.add hsecond)
  velocityGrad_memLp := by
    intro i
    have hbTop : ParabolicMemLpOn U ∞ b :=
      (hb.continuous.memLp_of_hasCompactSupport hbCompact).restrict U
    have hdbTop : ParabolicMemLpOn U ∞ (fun z => velocityGradient b z i) :=
      ((velocityGradient_continuous_of_smooth hb).memLp_of_hasCompactSupport
        (HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_hasCompactSupport hbCompact)).restrict U
    have hfirst : ParabolicMemLpOn U p (fun z => b z * w.velocityGrad z i) :=
      by simpa only [mul_comm] using (w.velocityGrad_memLp i).mul' hbTop
    have hsecond : ParabolicMemLpOn U p
        (fun z => w.toFun z * velocityGradient b z i) :=
      by simpa only [mul_comm] using w.memLp.mul' hdbTop
    exact hfirst.add hsecond
  velocityHessian_memLp := by
    intro i j
    have hbTop : ParabolicMemLpOn U ∞ b :=
      (hb.continuous.memLp_of_hasCompactSupport hbCompact).restrict U
    have hdbiTop : ParabolicMemLpOn U ∞ (fun z => velocityGradient b z i) :=
      ((velocityGradient_continuous_of_smooth hb).memLp_of_hasCompactSupport
        (HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_hasCompactSupport hbCompact)).restrict U
    have hdbjTop : ParabolicMemLpOn U ∞ (fun z => velocityGradient b z j) :=
      ((velocityGradient_continuous_of_smooth hb).memLp_of_hasCompactSupport
        (HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_hasCompactSupport hbCompact)).restrict U
    have hddbijTop : ParabolicMemLpOn U ∞
        (fun z => HypoellipticAleksandrov.Parabolic.velocityHessian b z i j) :=
      ((velocityHessian_continuous hb).memLp_of_hasCompactSupport
        (velocityHessian_hasCompactSupport hbCompact)).restrict U
    have hfirst : ParabolicMemLpOn U p (fun z => b z * w.velocityHessian z i j) :=
      by simpa only [mul_comm] using (w.velocityHessian_memLp i j).mul' hbTop
    have hsecond : ParabolicMemLpOn U p
        (fun z => velocityGradient b z j * w.velocityGrad z i) :=
      by simpa only [mul_comm] using (w.velocityGrad_memLp i).mul' hdbjTop
    have hthird : ParabolicMemLpOn U p
        (fun z => w.velocityGrad z j * velocityGradient b z i) :=
      by simpa only [mul_comm] using (w.velocityGrad_memLp j).mul' hdbiTop
    have hfourth : ParabolicMemLpOn U p
        (fun z => w.toFun z * HypoellipticAleksandrov.Parabolic.velocityHessian b z i j) :=
      by simpa only [mul_comm] using w.memLp.mul' hddbijTop
    exact ((hfirst.add hsecond).add hthird).add hfourth
  hasWeakTimeDeriv := by
    exact w.hasWeakTimeDeriv.mul_contDiff hb
      (w.memLp.locallyIntegrableOn hp) (w.timeDeriv_memLp.locallyIntegrableOn hp)
  hasWeakVelocityPartialDeriv := by
    intro i
    exact (w.hasWeakVelocityPartialDeriv i).mul_contDiff hb
      (w.memLp.locallyIntegrableOn hp) ((w.velocityGrad_memLp i).locallyIntegrableOn hp)
  hasWeakVelocitySecondPartialDeriv := by
    intro i j
    let dbi : TimeVelocity d → ℝ := fun z => velocityGradient b z i
    have hdbi : ContDiff ℝ (⊤ : ℕ∞) dbi := HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_contDiff_infty hb
    have hfirst := (w.hasWeakVelocitySecondPartialDeriv i j).mul_contDiff hb
      ((w.velocityGrad_memLp i).locallyIntegrableOn hp)
      ((w.velocityHessian_memLp i j).locallyIntegrableOn hp)
    have hsecond := (w.hasWeakVelocityPartialDeriv j).mul_contDiff hdbi
      (w.memLp.locallyIntegrableOn hp)
      ((w.velocityGrad_memLp j).locallyIntegrableOn hp)
    have hbTop : ParabolicMemLpOn U ∞ b :=
      (hb.continuous.memLp_of_hasCompactSupport hbCompact).restrict U
    have hdbiTop : ParabolicMemLpOn U ∞ dbi := by
      simpa only [dbi] using
        ((velocityGradient_continuous_of_smooth (i := i) hb).memLp_of_hasCompactSupport
          (HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_hasCompactSupport (i := i) hbCompact)).restrict U
    have hdbjTop : ParabolicMemLpOn U ∞ (fun z => velocityGradient b z j) :=
      ((velocityGradient_continuous_of_smooth (i := j) hb).memLp_of_hasCompactSupport
        (HypoellipticAleksandrov.Parabolic.ParabolicW12Function.velocityGradient_hasCompactSupport (i := j) hbCompact)).restrict U
    have hddTop : ParabolicMemLpOn U ∞
        (fun z => HypoellipticAleksandrov.Parabolic.velocityHessian b z i j) :=
      ((velocityHessian_continuous (i := i) (j := j) hb).memLp_of_hasCompactSupport
        (velocityHessian_hasCompactSupport (i := i) (j := j) hbCompact)).restrict U
    have hleftValue : ParabolicMemLpOn U p (fun z => b z * w.velocityGrad z i) :=
      by simpa only [mul_comm] using (w.velocityGrad_memLp i).mul' hbTop
    have hleftDeriv : ParabolicMemLpOn U p
        (fun z => b z * w.velocityHessian z i j + w.velocityGrad z i * velocityGradient b z j) := by
      have hA : ParabolicMemLpOn U p (fun z => b z * w.velocityHessian z i j) :=
        by simpa only [mul_comm] using (w.velocityHessian_memLp i j).mul' hbTop
      have hB : ParabolicMemLpOn U p (fun z => w.velocityGrad z i * velocityGradient b z j) :=
        by simpa only [mul_comm] using (w.velocityGrad_memLp i).mul' hdbjTop
      exact hA.add hB
    have hrightValue : ParabolicMemLpOn U p (fun z => dbi z * w.toFun z) :=
      by simpa only [mul_comm] using w.memLp.mul' hdbiTop
    have hrightDeriv : ParabolicMemLpOn U p
        (fun z => dbi z * w.velocityGrad z j + w.toFun z * velocityGradient dbi z j) := by
      have hA : ParabolicMemLpOn U p (fun z => dbi z * w.velocityGrad z j) :=
        by simpa only [mul_comm] using (w.velocityGrad_memLp j).mul' hdbiTop
      have hB : ParabolicMemLpOn U p
          (fun z => w.toFun z * velocityGradient dbi z j) := by
        have hEq : (fun z => velocityGradient dbi z j) =
            fun z => HypoellipticAleksandrov.Parabolic.velocityHessian b z i j := by
          funext z
          simpa only [dbi] using velocityGradient_velocityGradient hb z
        change ParabolicMemLpOn U p
          (fun z => w.toFun z * (fun z => velocityGradient dbi z j) z)
        rw [hEq]
        simpa only [mul_comm] using (w.memLp.mul' (r := p) hddTop)
      exact hA.add hB
    have hsum := hfirst.add hsecond
      (hleftValue.locallyIntegrableOn hp) (hleftDeriv.locallyIntegrableOn hp)
      (hrightValue.locallyIntegrableOn hp) (hrightDeriv.locallyIntegrableOn hp)
    convert hsum using 1 <;> funext z
    · simp only [dbi]
      ring
    · rw [show velocityGradient dbi z j =
        HypoellipticAleksandrov.Parabolic.velocityHessian b z i j by
          simpa only [dbi] using velocityGradient_velocityGradient hb z]
      simp only [dbi]
      ring

section
variable (w : ParabolicW12Function d U p) (hp : 1 ≤ p) {b : TimeVelocity d → ℝ}
  (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbCompact : HasCompactSupport b)

@[simp] theorem mulContDiffHasCompactSupport_toFun :
    (w.mulContDiffHasCompactSupport hp hb hbCompact).toFun = fun z => b z * w.toFun z := rfl

@[simp] theorem mulContDiffHasCompactSupport_timeDeriv :
    (w.mulContDiffHasCompactSupport hp hb hbCompact).timeDeriv =
      fun z => b z * w.timeDeriv z + w.toFun z * timeDerivative b z := rfl

@[simp] theorem mulContDiffHasCompactSupport_velocityGrad :
    (w.mulContDiffHasCompactSupport hp hb hbCompact).velocityGrad =
      fun z i => b z * w.velocityGrad z i + w.toFun z * velocityGradient b z i := rfl

@[simp] theorem mulContDiffHasCompactSupport_velocityHessian :
    (w.mulContDiffHasCompactSupport hp hb hbCompact).velocityHessian =
      fun z i j => b z * w.velocityHessian z i j + velocityGradient b z j * w.velocityGrad z i +
        w.velocityGrad z j * velocityGradient b z i + w.toFun z *
          HypoellipticAleksandrov.Parabolic.velocityHessian b z i j := rfl

end

end

end ParabolicW12Function

end HypoellipticAleksandrov.Parabolic

namespace HypoellipticAleksandrov.Parabolic

open Filter Function Set
open scoped ContDiff ENNReal Topology

/-!
# Compact cutoff localization for selected parabolic weak jets

This module combines the smooth cutoff construction with the compactly
supported weak-jet product and records locality of every selected jet component
on the cutoff plateau.
-/

/-- A cutoff supported in a relatively compact set has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_of_isCompact_closure
    {d} {V} {b : TimeVelocity d → ℝ}
    (hbV : tsupport b ⊆ V) (hVCompact : IsCompact (closure V)) :
    HasCompactSupport b := IsCompact.of_isClosed_subset hVCompact (isClosed_tsupport (f := b))
    (hbV.trans subset_closure)

/-- A relatively compact smooth cutoff localizes a selected weak jet while
preserving all four selected representatives near the plateau compact set. -/
theorem exists_smooth_compact_cutoff_mul_eventuallyEq_jet
    {d} {K V} {p}
    (hK : IsCompact K) (hV : IsOpen V)
    (hVCompact : IsCompact (closure V)) (hKV : K ⊆ V)
    (w : ParabolicW12Function d V p) hp :
    ∃ (b : TimeVelocity d → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
        (hbCompact : HasCompactSupport b),
      (∀ᶠ z in 𝓝ˢ K, b z = 1) ∧
      tsupport b ⊆ V ∧
      (w.mulContDiffHasCompactSupport hp hb hbCompact).toFun
        =ᶠ[𝓝ˢ K] w.toFun ∧
      (w.mulContDiffHasCompactSupport hp hb hbCompact).timeDeriv
        =ᶠ[𝓝ˢ K] w.timeDeriv ∧
      (w.mulContDiffHasCompactSupport hp hb hbCompact).velocityGrad
        =ᶠ[𝓝ˢ K] w.velocityGrad ∧
      (w.mulContDiffHasCompactSupport hp hb hbCompact).velocityHessian
        =ᶠ[𝓝ˢ K] w.velocityHessian := by
  obtain ⟨b, hb, hbOne, hbV⟩ := exists_smooth_cutoff_tsupport_subset hK hV hKV
  obtain ⟨O, hOOpen, hKO, hbO⟩ := eventually_nhdsSet_iff_exists.mp hbOne
  refine ⟨b, hb, (hasCompactSupport_of_tsupport_subset_of_isCompact_closure hbV hVCompact), hbOne, hbV, cutoff_mul_eventuallyEq hbOne, ?_, ?_, ?_⟩
  · filter_upwards [hOOpen.mem_nhdsSet.mpr hKO] with z hzO
    have hbz : b =ᶠ[𝓝 z] fun _ : TimeVelocity d => (1 : ℝ) :=
      (show ∀ᶠ y in 𝓝 z, y ∈ O from hOOpen.mem_nhds hzO).mono
        fun y hy => hbO y hy
    have hdb : timeDerivative b z = 0 := by
      unfold timeDerivative
      rw [hbz.fderiv_eq]
      simp
    simp [hdb, hbO z hzO]
  · filter_upwards [hOOpen.mem_nhdsSet.mpr hKO] with z hzO
    have hbz : b =ᶠ[𝓝 z] fun _ : TimeVelocity d => (1 : ℝ) :=
      (show ∀ᶠ y in 𝓝 z, y ∈ O from hOOpen.mem_nhds hzO).mono
        fun y hy => hbO y hy
    have hgrad : velocityGradient b z = 0 := by
      funext i
      unfold velocityGradient
      rw [hbz.fderiv_eq]
      simp
    simp [hgrad, hbO z hzO]
  · filter_upwards [hOOpen.mem_nhdsSet.mpr hKO] with z hzO
    have hbz : b =ᶠ[𝓝 z] fun _ : TimeVelocity d => (1 : ℝ) :=
      (show ∀ᶠ y in 𝓝 z, y ∈ O from hOOpen.mem_nhds hzO).mono
        fun y hy => hbO y hy
    have hhess : velocityHessian b z = 0 := by
      ext i j
      unfold velocityHessian
      rw [hbz.fderiv.fderiv_eq, fderiv_fun_const]
      simp
    have hgrad : velocityGradient b z = 0 := by
      funext i
      unfold velocityGradient
      rw [hbz.fderiv_eq]
      simp
    simp [hgrad, hhess, hbO z hzO]
    funext i j
    rfl

end HypoellipticAleksandrov.Parabolic
