/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.AnnularEnergyConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public noncomputable section

namespace DOZZ

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-!
# DOZZ.GFF.LocalSchur

The local square-integrability estimate for the pinned kernel yields the Schur bound for its
covariance form on compactly supported functions.
-/

/-- The covariance `gffCov` is the product integral against its kernel `gffKernel`. -/
theorem gffCov_eq_integral_gffKernel (f g : TestFn) :
    gffCov f g = ∫ p : ℂ × ℂ, f p.1 * gffKernel p.1 p.2 * g p.2 := by
  let Fv : GaussianFields.Vec 2 × GaussianFields.Vec 2 → ℝ := fun p =>
    testFnVec f p.1 * gffKernelVec p.1 p.2 * testFnVec g p.2
  have hcomp : (fun p => f p.1 * gffKernel p.1 p.2 * g p.2) = Fv ∘ complexPairToVecTwo := by
    funext p
    change f p.1 * gffKernel p.1 p.2 * g p.2 =
      Fv (complexToVecTwo _, complexToVecTwo _)
    simp [Fv, gffKernelVec, testFnVec_complexToVecTwo]
  refine Eq.trans (by
    calc
      gffCov f g = testFnLogPairing f g + testFnPotential f * testMass g +
          testMass f * testFnPotential g := gffCov_eq_equatorLogEnergy f g
      _ = ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2, Fv p ∂((volume : Measure (GaussianFields.Vec 2)).prod
        (volume : Measure (GaussianFields.Vec 2))) := by
        symm
        exact integral_gffKernelVec_pair f g) ?_
  refine Eq.trans (volume_preserving_complexPairToVecTwo.integral_comp'
    (f := complexPairToVecTwo) (g := Fv)).symm ?_
  refine Eq.trans ?_ rfl
  apply integral_congr_ae
  filter_upwards with p
  exact (congrFun hcomp p).symm

/-- A square-integrable real function belongs to `L²`. -/
theorem memLp_two_of_integrable_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hsq : Integrable (‖f ·‖ ^ 2) μ) : MemLp f 2 μ := (integrable_norm_rpow_iff hf (by norm_num) (by simp)).mp (by simpa using hsq)

/-- Cauchy--Schwarz for a product integral, in the exact `L²` form used by the local kernel
operator. -/
theorem abs_integral_mul_le_l2 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {K F : α → ℝ} (hK : MemLp K 2 μ) (hF : MemLp F 2 μ) :
    |∫ x, K x * F x ∂μ| ≤
      (∫ x, ‖K x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x, ‖F x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hconj := Real.HolderConjugate.two_two
  have hK' : MemLp K (ENNReal.ofReal 2) μ := by simpa using hK
  refine le_trans (norm_integral_le_integral_norm (fun x => K x * F x)) ?_
  simpa using integral_mul_norm_le_Lp_mul_Lq hconj hK' (by simpa using hF)

/-- Tensor products of two test functions lie in `L²` on a finite product ball. -/
theorem memLp_testFnTensor_two_on_ball (R : ℝ) (f g : TestFn) :
    MemLp (fun p => f p.1 * g p.2) 2
      (volume.restrict (ball 0 R) |>.prod
        (volume.restrict (ball 0 R))) := by
  let B : Set ℂ := ball 0 R
  let μB : Measure ℂ := volume.restrict B
  have : IsFiniteMeasure μB := (MeasureTheory.isFiniteMeasure_restrict).2 measure_ball_lt_top.ne
  have hf4 : MemLp f 4 volume :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hg4 : MemLp g 4 volume :=
    g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  have hfB : MemLp f 4 μB := hf4.mono_measure Measure.restrict_le_self
  have hgB : MemLp g 4 μB := hg4.mono_measure Measure.restrict_le_self
  have hfProd := hfB.comp_fst μB
  have hgProd := hgB.comp_snd μB
  have htriple : ENNReal.HolderTriple 4 4 2 := by
    have hreal : (4 : ℝ).HolderTriple 4 2 := by
      constructor <;> norm_num
    simpa using hreal.ennrealOfReal
  have hF : MemLp (fun p => f p.1 * g p.2) 2 (μB.prod μB) := by
    have := htriple
    exact hfProd.mul hgProd
  assumption

/-- The square `L²` integral of a tensor product factors over the two coordinates. -/
theorem integral_sq_testFnTensor_on_ball (R : ℝ) (f g : TestFn) :
    ∫ p : ℂ × ℂ, ‖f p.1 * g p.2‖ ^ 2 ∂
        (volume.restrict (ball 0 R) |>.prod
          (volume.restrict (ball 0 R))) =
      (∫ x in ball 0 R, ‖f x‖ ^ 2) *
        (∫ y in ball 0 R, ‖g y‖ ^ 2) := by
  rw [Measure.prod_restrict]
  refine Eq.trans ?_ (setIntegral_prod_mul (‖f ·‖ ^ 2)
    (‖g ·‖ ^ 2) _ _)
  apply integral_congr_ae
  filter_upwards with p
  rw [norm_mul, mul_pow]

/-- The pinned covariance on a compactly supported test is bounded by the local `L²` norm, with
the Hilbert--Schmidt constant given by the square-integrable kernel on the ball. -/
theorem abs_gffCov_self_le_localL2 (R : ℝ) (f : TestFn)
    (hsupp : Function.support f ⊆ ball 0 R) :
    |gffCov f f| ≤
      (∫ p : ℂ × ℂ in ball 0 R ×ˢ ball 0 R,
        ‖gffKernel p.1 p.2‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x in ball 0 R, ‖f x‖ ^ 2) := by
  let B : Set ℂ := ball 0 R
  let S : Set (ℂ × ℂ) := B ×ˢ B
  let μ : Measure (ℂ × ℂ) := volume.prod volume
  let μB : Measure (ℂ × ℂ) :=
    (volume.restrict B).prod (volume.restrict B)
  let K : ℂ × ℂ → ℝ := fun p => gffKernel p.1 p.2
  let F : ℂ × ℂ → ℝ := fun p => f p.1 * f p.2
  let H : ℂ × ℂ → ℝ := fun p => f p.1 * gffKernel p.1 p.2 * f p.2
  have hS : MeasurableSet S := measurableSet_ball.prod measurableSet_ball
  have hH_eq_indicator : H = S.indicator H := by
    funext p
    by_cases hp : p ∈ S
    · simp [hp]
    · by_cases hfirst : p.1 ∈ B
      · have hsecond : p.2 ∉ B := by
          intro hsecond
          exact hp ⟨hfirst, hsecond⟩
        have hzero : f p.2 = 0 := by
          by_contra hne
          apply hsecond
          exact hsupp (by assumption)
        simp [S, hfirst, hsecond, hzero, H]
      · have hzero : f p.1 = 0 := by
          by_contra hne
          apply hfirst
          exact hsupp (by assumption)
        simp [S, hfirst, hzero, H]
  have hKsqOn : IntegrableOn (‖K ·‖ ^ 2) S μ := by
    simpa [K, B, S, μ, Real.norm_eq_abs] using
      (integrable_gffKernel_sq_on_pair_ball R)
  have hKmeas : Measurable K := by
    fun_prop [gffKernel, normPlus]
  have hK : MemLp K 2 μB := memLp_two_of_integrable_norm_sq
    hKmeas.aestronglyMeasurable (by
      change Integrable (‖K ·‖ ^ 2)
        ((volume.restrict B).prod (volume.restrict B))
      rw [Measure.prod_restrict]
      exact hKsqOn)
  have hF : MemLp F 2 μB := by
    exact memLp_testFnTensor_two_on_ball R f f
  have hfactor := integral_sq_testFnTensor_on_ball R f f
  have hCS := abs_integral_mul_le_l2 μB hK hF
  let a : ℝ := ∫ x in B, ‖f x‖ ^ 2
  have ha : 0 ≤ a := by
    exact integral_nonneg fun x => sq_nonneg _
  refine le_of_le_of_eq (b := (∫ p, ‖K p‖ ^ 2 ∂μB) ^ (1 / 2 : ℝ) *
    (∫ p, ‖F p‖ ^ 2 ∂μB) ^ (1 / 2 : ℝ)) ?_ ?_
  · refine le_of_eq_of_le ?_ hCS
    rw [show gffCov f f = ∫ p, K p * F p ∂μB by
      rw [gffCov_eq_integral_gffKernel f f]
      trans ∫ p in S, K p * F p ∂μ
      · trans ∫ p, S.indicator H p ∂μ
        · apply integral_congr_ae
          filter_upwards with p
          exact congrFun hH_eq_indicator p
        refine Eq.trans (integral_indicator hS) ?_
        apply setIntegral_congr_ae hS
        filter_upwards with p hp
        ring
      rw [← Measure.prod_restrict]]
  trans (∫ p : ℂ × ℂ in B ×ˢ B, ‖gffKernel p.1 p.2‖ ^ 2) ^
    (1 / 2 : ℝ) * a
  · conv_lhs => arg 2; arg 1; equals a * a => assumption
    rw [show (a * a) ^ (1 / 2 : ℝ) = a by
      rw [← Real.sqrt_eq_rpow, ← sq, Real.sqrt_sq_eq_abs, abs_of_nonneg ha]]
    congr 2
    change ∫ p, ‖K p‖ ^ 2 ∂
        (volume.restrict B).prod (volume.restrict B) =
      ∫ p in S, ‖gffKernel p.1 p.2‖ ^ 2 ∂μ
    rw [Measure.prod_restrict]
  rfl

/-!
# DOZZ.GFF.LocalEnergyBound

The G4 map is bounded in local `L²` by the square-integrable covariance kernel. This is the
continuity estimate used when comparing Fourier approximations to a test function.
-/

/-- On tests supported in a fixed ball, the G4 map's squared norm is controlled by the local
`L²` norm and the `L²` norm of the covariance kernel on the product ball. -/
theorem norm_sq_equatorKernelLimitMap_le_localL2 (R : ℝ) (f : TestFn)
    (hsupp : Function.support f ⊆ ball 0 R) :
    ‖equatorKernelLimitMap f‖ ^ 2 ≤
      (∫ p : ℂ × ℂ in ball 0 R ×ˢ ball 0 R,
        ‖gffKernel p.1 p.2‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x in ball 0 R, ‖f x‖ ^ 2) := by
  have hnorm : ‖equatorKernelLimitMap f‖ ^ 2 = gffCov f f := by
    refine Eq.trans ?_ (inner_equatorKernelLimitMap_eq_gffCov f f)
    symm
    exact inner_self_eq_norm_sq_to_K _
  exact hnorm ▸ (le_abs_self _).trans (abs_gffCov_self_le_localL2 R f hsupp)

/-!
# DOZZ.GFF.TorusModeTests

Compactly supported real sine and cosine modes for the concrete periodic boxes used in G5.
-/

/-- A smooth cutoff which equals one on the ball of radius `R + 1` and vanishes outside the ball
of radius `R + 2`. -/
def localTorusCutoff (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℂ) where
  rIn := R + 1
  rOut := R + 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

theorem localTorusCutoff_eq_one (R : ℝ) (hR : 0 < R) {z : ℂ}
    (hz : z ∈ closedBall 0 (R + 1)) : localTorusCutoff R hR z = 1 := by
  apply (localTorusCutoff R hR).one_of_mem_closedBall
  assumption

theorem localTorusCutoff_tsupport (R : ℝ) (hR : 0 < R) :
    tsupport (localTorusCutoff R hR) = closedBall 0 (R + 2) := (localTorusCutoff R hR).tsupport_eq

/-- The physical phase of the `k`th Fourier mode on a square of side `L`. -/
def torusModePhase (L : ℝ) (k : Fin 2 → ℤ) (z : ℂ) : ℝ :=
  (2 * Real.pi / L) * ((k 0 : ℝ) * z.re + (k 1 : ℝ) * z.im)

theorem torusModePhase_contDiff (L : ℝ) (k : Fin 2 → ℤ) :
    ContDiff ℝ ⊤ (torusModePhase L k) := by
  have hre : ContDiff ℝ ⊤ (fun z : ℂ => z.re) := by
    exact Complex.reCLM.contDiff
  have him : ContDiff ℝ ⊤ (fun z : ℂ => z.im) := by
    exact Complex.imCLM.contDiff
  unfold torusModePhase
  fun_prop

def localTorusCosFunction (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) : ℂ → ℝ :=
  (localTorusCutoff R hR) * fun z => Real.cos (torusModePhase L k z)

def localTorusSinFunction (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) : ℂ → ℝ :=
  (localTorusCutoff R hR) * fun z => Real.sin (torusModePhase L k z)

theorem localTorusCosFunction_hasCompactSupport (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) : HasCompactSupport (localTorusCosFunction R L hR k) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 2))
  calc
    _ ⊆
        tsupport (localTorusCosFunction R L hR k) := subset_tsupport _
    _ ⊆ tsupport (localTorusCutoff R hR) := tsupport_mul_subset_left
    _ = closedBall 0 (R + 2) := localTorusCutoff_tsupport R hR

theorem localTorusSinFunction_hasCompactSupport (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) : HasCompactSupport (localTorusSinFunction R L hR k) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 2))
  calc
    _ ⊆
        tsupport (localTorusSinFunction R L hR k) := subset_tsupport _
    _ ⊆ tsupport (localTorusCutoff R hR) := tsupport_mul_subset_left
    _ = closedBall 0 (R + 2) := localTorusCutoff_tsupport R hR

/-- The cosine mode, multiplied by the local compact cutoff. -/
def localTorusCosTest (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) : TestFn :=
  TestFunction.mk (localTorusCosFunction R L hR k)
    ((localTorusCutoff R hR).contDiff.mul (by
      exact ((torusModePhase_contDiff L k).cos).of_le (by simp)))
    (localTorusCosFunction_hasCompactSupport R L hR k)
    (by simp)

/-- The sine mode, multiplied by the local compact cutoff. -/
def localTorusSinTest (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) : TestFn :=
  TestFunction.mk (localTorusSinFunction R L hR k)
    ((localTorusCutoff R hR).contDiff.mul (by
      exact ((torusModePhase_contDiff L k).sin).of_le (by simp)))
    (localTorusSinFunction_hasCompactSupport R L hR k)
    (by simp)

@[simp]
theorem localTorusCosTest_apply (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) (z : ℂ) :
    localTorusCosTest R L hR k z =
      localTorusCutoff R hR z * Real.cos (torusModePhase L k z) := rfl

@[simp]
theorem localTorusSinTest_apply (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) (z : ℂ) :
    localTorusSinTest R L hR k z =
      localTorusCutoff R hR z * Real.sin (torusModePhase L k z) := rfl

theorem localTorusCosTest_support_subset (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) :
    Function.support (localTorusCosTest R L hR k) ⊆ ball 0 (R + 3) := by
  calc
    Function.support (localTorusCosTest R L hR k) ⊆
        tsupport (localTorusCosFunction R L hR k) := subset_tsupport _
    _ ⊆ tsupport (localTorusCutoff R hR) := tsupport_mul_subset_left
    _ = closedBall 0 (R + 2) := localTorusCutoff_tsupport R hR
  exact closedBall_subset_ball (by linarith)

theorem localTorusSinTest_support_subset (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) :
    Function.support (localTorusSinTest R L hR k) ⊆ ball 0 (R + 3) := by
  calc
    Function.support (localTorusSinTest R L hR k) ⊆
        tsupport (localTorusSinFunction R L hR k) := subset_tsupport _
    _ ⊆ tsupport (localTorusCutoff R hR) := tsupport_mul_subset_left
    _ = closedBall 0 (R + 2) := localTorusCutoff_tsupport R hR
  exact closedBall_subset_ball (by linarith)

theorem localTorusCosTest_abs_le_one (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ)
    (z : ℂ) : |localTorusCosTest R L hR k z| ≤ 1 := by
  rw [localTorusCosTest_apply, abs_mul]
  refine le_of_le_of_eq (mul_le_mul (by
    rw [abs_le]
    have h0 :=
      (localTorusCutoff R hR).nonneg' z
    exact ⟨by linarith, (localTorusCutoff R hR).le_one⟩) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one) ?_
  norm_num

theorem localTorusSinTest_abs_le_one (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ)
    (z : ℂ) : |localTorusSinTest R L hR k z| ≤ 1 := by
  rw [localTorusSinTest_apply, abs_mul]
  refine le_of_le_of_eq (mul_le_mul (by
    rw [abs_le]
    have h0 :=
      (localTorusCutoff R hR).nonneg' z
    exact ⟨by linarith, (localTorusCutoff R hR).le_one⟩) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one) ?_
  norm_num

theorem localTorusCosTest_integral_sq_le_volume (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) :
    ∫ z in ball 0 (R + 3), ‖localTorusCosTest R L hR k z‖ ^ 2 ≤
      (volume (ball (0 : ℂ) (R + 3))).toReal := by
  let B : Set ℂ := ball 0 (R + 3)
  let μ : Measure ℂ := volume.restrict B
  have hBlt : volume B < ⊤ := by
    exact measure_ball_lt_top
  have hμfin : IsFiniteMeasure μ := (MeasureTheory.isFiniteMeasure_restrict).2 hBlt.ne
  have hconst : Integrable (fun _ => (1 : ℝ)) μ :=
    (integrable_const_iff_isFiniteMeasure (by norm_num)).2 hμfin
  have h := integral_mono_ae ((localTorusCosTest R L hR k).continuous.memLp_of_hasCompactSupport
    (localTorusCosTest R L hR k).hasCompactSupport |>.mono_measure Measure.restrict_le_self).integrable_sq hconst (ae_of_all _ fun z => by
    have habs := localTorusCosTest_abs_le_one R L hR k z
    simpa using habs)
  refine le_of_le_of_eq (b := ∫ z, 1 ∂μ) ?_ ?_
  · refine le_of_eq_of_le ?_ h
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      exact sq_abs _
  simp [integral_const, μ, B, Measure.real_def]

theorem localTorusSinTest_integral_sq_le_volume (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) :
    ∫ z in ball 0 (R + 3), ‖localTorusSinTest R L hR k z‖ ^ 2 ≤
      (volume (ball (0 : ℂ) (R + 3))).toReal := by
  let B : Set ℂ := ball 0 (R + 3)
  let μ : Measure ℂ := volume.restrict B
  have hBlt : volume B < ⊤ := by
    exact measure_ball_lt_top
  have hμfin : IsFiniteMeasure μ := (MeasureTheory.isFiniteMeasure_restrict).2 hBlt.ne
  have hconst : Integrable (fun _ => (1 : ℝ)) μ :=
    (integrable_const_iff_isFiniteMeasure (by norm_num)).2 hμfin
  have h := integral_mono_ae ((localTorusSinTest R L hR k).continuous.memLp_of_hasCompactSupport
    (localTorusSinTest R L hR k).hasCompactSupport |>.mono_measure Measure.restrict_le_self).integrable_sq hconst (ae_of_all _ fun z => by
    have habs := localTorusSinTest_abs_le_one R L hR k z
    simpa using habs)
  refine le_of_le_of_eq (b := ∫ z, 1 ∂μ) ?_ ?_
  · refine le_of_eq_of_le ?_ h
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      exact sq_abs _
  simp [integral_const, μ, B, Measure.real_def]

end DOZZ

namespace DOZZ

open MeasureTheory
open scoped ENNReal InnerProductSpace Topology lp

/-!
# DOZZ.GFF.TorusFourierSobolev

Fourier coefficient weights for the concrete two dimensional torus Sobolev space. The square
inverse weights are summable, which is the numerical core of the G5 Hilbert--Schmidt estimate.
-/

/-- The inhomogeneous squared frequency weight for the unit two-torus. -/
def torusSobolevWeight (k : Fin 2 → ℤ) : ℝ :=
  1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2

private def intOneDimWeight (n : ℤ) : ℝ := 1 / (1 + |(n : ℝ)|) ^ 2

private theorem summable_intOneDimWeight : Summable intOneDimWeight := by
  apply Summable.of_nonneg_of_le (fun n => by unfold intOneDimWeight; positivity)
    (fun n => ?_) ((Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr (by norm_num))
  have hbound : |(n : ℝ) + 1 / 2| ≤ 1 + |(n : ℝ)| := by
    grind
  have hpow : |(n : ℝ) + 1 / 2| ^ (2 : ℝ) ≤ (1 + |(n : ℝ)|) ^ (2 : ℝ) := by
    gcongr
  have hbig : 0 < (1 + |(n : ℝ)|) ^ (2 : ℝ) := by positivity
  simpa [intOneDimWeight, one_div] using (inv_le_inv₀ hbig (Real.rpow_pos_of_pos (by
    apply abs_pos.mpr
    intro hn
    have hn' : (2 * n + 1) = 0 := by exact_mod_cast (by linarith : (2 : ℝ) * n + 1 = 0)
    omega) _)).2 hpow

private theorem pair_weight_le_product (m n : ℤ) :
    (1 + (m : ℝ) ^ 2 + (n : ℝ) ^ 2)⁻¹ ≤
      2 * (1 + |(m : ℝ)|)⁻¹ * (1 + |(n : ℝ)|)⁻¹ := by
  have hm : 0 ≤ |(m : ℝ)| := abs_nonneg _
  have hn : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hcore : (1 + |(m : ℝ)|) * (1 + |(n : ℝ)|) ≤
      2 * (1 + m ^ 2 + n ^ 2) := by
    have hma : |(m : ℝ)| ^ 2 = m ^ 2 := sq_abs _
    have hna : |(n : ℝ)| ^ 2 = n ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|(m : ℝ)| - 1 / 2),
      sq_nonneg (|(n : ℝ)| - 1 / 2), sq_nonneg (|(m : ℝ)| - |(n : ℝ)|)]
  have hden : 0 < 1 + (m : ℝ) ^ 2 + n ^ 2 := by positivity
  have hden' : 0 < (1 + |(m : ℝ)|) * (1 + |(n : ℝ)|) := by positivity
  let prodDen := (1 + |(m : ℝ)|) * (1 + |(n : ℝ)|)
  have hdenHalf : 0 < prodDen / 2 := by positivity
  have hhalf : prodDen / 2 ≤
      1 + m ^ 2 + n ^ 2 := by
    linarith
  refine le_of_le_of_eq (by
    have h := (inv_le_inv₀ hden hdenHalf).2 hhalf
    calc
      (1 + (m : ℝ) ^ 2 + n ^ 2)⁻¹ ≤
          (prodDen / 2)⁻¹ := h
      _ = 2 / prodDen := by ring) ?_
  grind

private theorem summable_pair_weight_inv_sq :
    Summable (fun p : ℤ × ℤ => (1 + p.1 ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ^ 2) := by
  have hq := summable_intOneDimWeight
  have hweight_nonneg (n : ℤ) : 0 ≤ intOneDimWeight n := by
    unfold intOneDimWeight
    positivity
  refine Summable.of_nonneg_of_le
    (f := fun p : ℤ × ℤ => 4 * (intOneDimWeight p.1 * intOneDimWeight p.2))
    (g := fun p : ℤ × ℤ => (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ^ 2)
    (fun p => sq_nonneg _) (fun p => ?_) ?_
  · have h := pair_weight_le_product p.1 p.2
    have hnonneg : 0 ≤ (1 + (p.1 : ℝ) ^ 2 + p.2 ^ 2)⁻¹ := by positivity
    refine le_of_le_of_eq ((sq_le_sq₀ hnonneg ?_).mpr h) ?_
    · positivity
    simp only [intOneDimWeight]
    grind
  · exact (hq.mul_of_nonneg hq hweight_nonneg hweight_nonneg).mul_left 4

private def finTwoIntEquiv : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun k := (k 0, k 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv k := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    cases p
    rfl

/-- The reciprocal square weights of the two dimensional Fourier modes are summable. -/
theorem summable_torusSobolevWeight_inv_sq :
    Summable (fun k => (torusSobolevWeight k)⁻¹ ^ 2) := by
  refine (finTwoIntEquiv.summable_iff.mpr summable_pair_weight_inv_sq).congr ?_
  intro k
  rfl

end DOZZ

namespace DOZZ

open MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-!
# DOZZ.GFF.TorusModeHS

The concrete cutoff trigonometric modes have uniformly bounded covariance energy on each local
box. The reciprocal H² weights make their energy sum finite.
-/

/-- The local Schur constant for the cutoff trigonometric family on the support ball. -/
def localTorusModeEnergyConstant (R : ℝ) : ℝ :=
  (∫ p : ℂ × ℂ in ball (0 : ℂ) (R + 3) ×ˢ ball (0 : ℂ) (R + 3),
    ‖gffKernel p.1 p.2‖ ^ 2) ^ (1 / 2 : ℝ) *
      (volume (ball (0 : ℂ) (R + 3))).toReal

theorem norm_sq_equatorKernelLimitMap_localTorusCosTest_le (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) :
    ‖equatorKernelLimitMap (localTorusCosTest R L hR k)‖ ^ 2 ≤
      localTorusModeEnergyConstant (R := R) := by
  have henergy := norm_sq_equatorKernelLimitMap_le_localL2 _
    _ (localTorusCosTest_support_subset R L hR k)
  have hL2 := localTorusCosTest_integral_sq_le_volume R L hR k
  unfold localTorusModeEnergyConstant
  have hK : 0 ≤ (∫ p : ℂ × ℂ in ball 0 (R + 3) ×ˢ ball 0 (R + 3),
      ‖gffKernel p.1 p.2‖ ^ 2) ^ (1 / 2 : ℝ) := by positivity
  nlinarith

theorem norm_sq_equatorKernelLimitMap_localTorusSinTest_le (R L : ℝ) (hR : 0 < R)
    (k : Fin 2 → ℤ) :
    ‖equatorKernelLimitMap (localTorusSinTest R L hR k)‖ ^ 2 ≤
      localTorusModeEnergyConstant (R := R) := by
  have henergy := norm_sq_equatorKernelLimitMap_le_localL2 _
    _ (localTorusSinTest_support_subset R L hR k)
  have hL2 := localTorusSinTest_integral_sq_le_volume R L hR k
  unfold localTorusModeEnergyConstant
  have hK : 0 ≤ (∫ p : ℂ × ℂ in ball 0 (R + 3) ×ˢ ball 0 (R + 3),
      ‖gffKernel p.1 p.2‖ ^ 2) ^ (1 / 2 : ℝ) := by positivity
  nlinarith

theorem norm_sq_equatorKernelLimitMap_smul_localTorusCosTest_le
    (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) (c : ℝ) :
    ‖equatorKernelLimitMap (c • localTorusCosTest R L hR k)‖ ^ 2 ≤
      c ^ 2 * localTorusModeEnergyConstant R := by
  rw [map_smul, norm_smul]
  calc
    (|c| * ‖equatorKernelLimitMap (localTorusCosTest R L hR k)‖) ^ 2 =
        c ^ 2 * ‖equatorKernelLimitMap (localTorusCosTest R L hR k)‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (norm_sq_equatorKernelLimitMap_localTorusCosTest_le R L hR k) (sq_nonneg c)

theorem norm_sq_equatorKernelLimitMap_smul_localTorusSinTest_le
    (R L : ℝ) (hR : 0 < R) (k : Fin 2 → ℤ) (c : ℝ) :
    ‖equatorKernelLimitMap (c • localTorusSinTest R L hR k)‖ ^ 2 ≤
      c ^ 2 * localTorusModeEnergyConstant R := by
  rw [map_smul, norm_smul]
  calc
    (|c| * ‖equatorKernelLimitMap (localTorusSinTest R L hR k)‖) ^ 2 =
        c ^ 2 * ‖equatorKernelLimitMap (localTorusSinTest R L hR k)‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (norm_sq_equatorKernelLimitMap_localTorusSinTest_le R L hR k) (sq_nonneg c)

theorem summable_localTorusCosHSEnergy (R L : ℝ) (hR : 0 < R) :
    Summable fun k =>
      ‖equatorKernelLimitMap
        ((torusSobolevWeight k)⁻¹ • localTorusCosTest R L hR k)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    (summable_torusSobolevWeight_inv_sq.mul_left (localTorusModeEnergyConstant R))
  simpa [mul_comm] using norm_sq_equatorKernelLimitMap_smul_localTorusCosTest_le
    R L hR k (torusSobolevWeight k)⁻¹

theorem summable_localTorusSinHSEnergy (R L : ℝ) (hR : 0 < R) :
    Summable fun k =>
      ‖equatorKernelLimitMap
        ((torusSobolevWeight k)⁻¹ • localTorusSinTest R L hR k)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    (summable_torusSobolevWeight_inv_sq.mul_left (localTorusModeEnergyConstant R))
  simpa [mul_comm] using norm_sq_equatorKernelLimitMap_smul_localTorusSinTest_le
    R L hR k (torusSobolevWeight k)⁻¹

end DOZZ

section

/-!
# DOZZ.GFF.TorusFourierEmbedding

Periodize a compactly supported test on a concrete square and expose its Fourier expansion through
Mathlib's unit-torus Hilbert basis.
-/

noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology lp

namespace DOZZ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The unit two-torus used for the local Fourier coordinates. -/
abbrev GFFUnitTorus2 := UnitAddTorus (Fin 2)

local instance : IsProbabilityMeasure (volume : Measure GFFUnitTorus2) := by
  infer_instance

/-- Choose the representative in `(-1/2,1/2]²` and scale it to the physical square. -/
def torusBoxPoint (L : ℝ) (x : GFFUnitTorus2) : ℂ :=
  let y := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 => (-1 / 2 : ℝ)) x).1
  ⟨L * y 0, L * y 1⟩

/-- The periodization of a test function on the square of side `L`. -/
def torusPeriodizationFunction (L : ℝ) (f : TestFn) : GFFUnitTorus2 → ℂ :=
  fun x => (f (torusBoxPoint L x) : ℂ)

theorem measurable_torusBoxPoint (L : ℝ) : Measurable (torusBoxPoint L) := by
  let e := UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 2 => (-1 / 2 : ℝ))
  let yMap : GFFUnitTorus2 → Fin 2 → ℝ := fun x => (e x).1
  have hy : Measurable yMap := measurable_subtype_coe.comp e.measurable
  have hpair : Measurable (fun x => (L * yMap x 0, L * yMap x 1)) := by fun_prop
  change Measurable (fun x => Complex.equivRealProdCLM.symm
    (L * yMap x 0, L * yMap x 1))
  fun_prop

theorem measurable_torusPeriodizationFunction (L : ℝ) (f : TestFn) :
    Measurable (torusPeriodizationFunction L f) := by
  exact (Complex.measurable_ofReal.comp f.continuous.measurable).comp
    (measurable_torusBoxPoint L)

theorem memLp_torusPeriodizationFunction (L : ℝ) (f : TestFn) :
    MemLp (torusPeriodizationFunction L f) 2 volume := by
  let BCF : ℂ →ᵇ ℝ := f
  have hbound : ∀ x : GFFUnitTorus2,
      ‖torusPeriodizationFunction L f x‖ ≤ ‖BCF‖ := by
    intro x
    simp only [torusPeriodizationFunction, Complex.norm_real]
    exact BCF.norm_coe_le_norm _
  exact MemLp.of_bound (measurable_torusPeriodizationFunction L f).aestronglyMeasurable
    _ (Filter.Eventually.of_forall hbound)

/-- The periodized test as an element of the complex `L²` space on the unit two-torus. -/
def torusPeriodizationLp (L : ℝ) (f : TestFn) :
    Lp ℂ 2 (volume : Measure GFFUnitTorus2) :=
  (memLp_torusPeriodizationFunction L f).toLp (torusPeriodizationFunction L f)

/-- Fourier partial sums of a periodized test converge in `L²` on the concrete unit torus. -/
theorem hasSum_torusPeriodization_fourier (L : ℝ) (f : TestFn) :
    HasSum (fun k =>
      UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k •
        UnitAddTorus.mFourierLp 2 k)
      (torusPeriodizationLp L f) :=
  UnitAddTorus.hasSum_mFourier_series_L2 _

/-- The Fourier coefficient of the periodized test is its integral over the representative unit
square. This is the concrete chart formula used for coefficient estimates. -/
theorem torusPeriodizationCoeff_eq_boxIntegral (L : ℝ) (f : TestFn)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k =
      ∫ (x : Fin 2 → ℝ) in
        {x | ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)},
        UnitAddTorus.mFourier (-k) (fun i => x i) •
          torusPeriodizationFunction L f (fun i => x i) := by
  rw [← UnitAddTorus.integral_preimage
    (fun t => UnitAddTorus.mFourier (-k) t • torusPeriodizationFunction L f t)
    (fun _ : Fin 2 => -1 / 2)]
  apply integral_congr_ae
  filter_upwards [(memLp_torusPeriodizationFunction L f).coeFn_toLp] with t ht
  rw [show torusPeriodizationLp L f t = torusPeriodizationFunction L f t by
    assumption]

/-- On the representative square, the periodization evaluates the original test at the scaled
physical point. -/
theorem torusPeriodizationFunction_rep (L : ℝ) (f : TestFn)
    (x : {x : Fin 2 → ℝ // ∀ i, x i ∈ Set.Ioc (-1 / 2)
      ((-1 / 2) + 1)}) :
    torusPeriodizationFunction L f (fun i => x.1 i) =
      (f (Complex.equivRealProdCLM.symm
        (L * x.1 0, L * x.1 1)) : ℝ) := by
  let e := UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 2 => (-1 / 2 : ℝ))
  have he : e (fun i => x.1 i) = x := e.apply_symm_apply x
  have hpoint : Complex.equivRealProdCLM.symm
      (L * x.1 0, L * x.1 1) = ⟨L * x.1 0, L * x.1 1⟩ := by
    rw [Complex.equivRealProdCLM_symm_apply, Complex.ext_iff]
    constructor <;> simp
  simp [torusPeriodizationFunction, torusBoxPoint, e, he, hpoint]

/-- The continuous real-part map on the complex Fourier `L²` space. -/
def torusFourierRealPartCLM :
    Lp ℂ 2 (volume : Measure GFFUnitTorus2) →L[ℝ]
      Lp ℝ 2 (volume : Measure GFFUnitTorus2) :=
  Complex.reCLM.compLpL 2 (volume : Measure GFFUnitTorus2)

/-- Taking real parts preserves the `L²` Fourier expansion of a real test function. -/
theorem hasSum_torusPeriodization_realFourier (L : ℝ) (f : TestFn) :
    HasSum (fun k =>
      torusFourierRealPartCLM
        (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k •
          UnitAddTorus.mFourierLp 2 k))
      (torusFourierRealPartCLM (torusPeriodizationLp L f)) := (hasSum_torusPeriodization_fourier L f).mapL torusFourierRealPartCLM

/-- A directional derivative of a compactly supported test function, again as a test function. -/
def directionalDerivativeTest (f : TestFn) (v : ℂ) : TestFn := by
  have hfOn : ContDiffOn ℝ (↑(⊤ : ENat)) f Set.univ := f.contDiff.contDiffOn
  have hfderivOn : ContDiffOn ℝ (↑(⊤ : ENat)) (fderiv ℝ f) Set.univ := by
    exact hfOn.fderiv_of_isOpen isOpen_univ (by simp)
  have hfderiv : ContDiff ℝ (↑(⊤ : ENat)) (fderiv ℝ f) := by
    exact contDiffOn_univ.mp hfderivOn
  have hdir : ContDiff ℝ (↑(⊤ : ENat)) (fun z : ℂ => (fderiv ℝ f z) v) := by
    exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfderiv
  have hsupport : HasCompactSupport (fun z : ℂ => (fderiv ℝ f z) v) :=
    f.hasCompactSupport.fderiv_apply ℝ v
  exact TestFunction.mk (fun z => (fderiv ℝ f z) v) hdir hsupport (by simp)

@[simp]
theorem directionalDerivativeTest_apply (f : TestFn) (v z : ℂ) :
    directionalDerivativeTest f v z = (fderiv ℝ f z) v := rfl

end DOZZ

end

end

section

/-!
# DOZZ.GFF.TorusPeriodizationCLM

The concrete torus periodization is a continuous linear map from compactly supported tests to
the torus `L²` space. Its norm is controlled by the zeroth test-function seminorm.
-/

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology lp

namespace DOZZ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure GFFUnitTorus2) := by infer_instance

/-- Pull a bounded real function back along the measurable representative of the torus box. -/
def torusBCFFunction (L : ℝ) (f : ℂ →ᵇ ℝ) : GFFUnitTorus2 → ℂ :=
  fun x => (f (torusBoxPoint L x) : ℂ)

theorem measurable_torusBCFFunction (L : ℝ) (f : ℂ →ᵇ ℝ) :
    Measurable (torusBCFFunction L f) := by
  exact (Complex.measurable_ofReal.comp f.continuous.measurable).comp
    (measurable_torusBoxPoint L)

theorem memLp_torusBCFFunction (L : ℝ) (f : ℂ →ᵇ ℝ) :
    MemLp (torusBCFFunction L f) 2 volume := by
  have hbound (x : GFFUnitTorus2) : ‖torusBCFFunction L f x‖ ≤ ‖f‖ := by
    simp only [torusBCFFunction, Complex.norm_real]
    exact f.norm_coe_le_norm _
  exact MemLp.of_bound (measurable_torusBCFFunction L f).aestronglyMeasurable
    _ (Filter.Eventually.of_forall hbound)

/-- Send a bounded real function on the physical plane to its complex-valued torus `L²`
periodization. -/
def torusBCFToLp (L : ℝ) :
    (ℂ →ᵇ ℝ) →ₗ[ℝ] Lp ℂ 2 (volume : Measure GFFUnitTorus2) where
  toFun f := (memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)
  map_add' f g := by
    apply Lp.ext
    have hadd :
        ⇑((memLp_torusBCFFunction L f).toLp (torusBCFFunction L f) +
          (memLp_torusBCFFunction L g).toLp (torusBCFFunction L g)) =ᵐ[
            (volume : Measure GFFUnitTorus2)]
          (↑((memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)) +
            ↑((memLp_torusBCFFunction L g).toLp (torusBCFFunction L g))) :=
      Lp.coeFn_add _ _
    filter_upwards [(memLp_torusBCFFunction L (f + g)).coeFn_toLp,
      (memLp_torusBCFFunction L f).coeFn_toLp,
      (memLp_torusBCFFunction L g).coeFn_toLp, hadd] with x hsum hf hg hadd
    calc
      (memLp_torusBCFFunction L (f + g)).toLp
          (torusBCFFunction L (f + g)) x = torusBCFFunction L (f + g) x := hsum
      _ = torusBCFFunction L f x + torusBCFFunction L g x := by
        simp [torusBCFFunction]
      _ = ((memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)) x +
          ((memLp_torusBCFFunction L g).toLp (torusBCFFunction L g)) x := by
        rw [← hf, ← hg]
      _ = ((memLp_torusBCFFunction L f).toLp (torusBCFFunction L f) +
          (memLp_torusBCFFunction L g).toLp (torusBCFFunction L g)) x := by
        exact hadd.symm
  map_smul' c f := by
    apply Lp.ext
    have hsmulLp :
        ⇑(c • (memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)) =ᵐ[
          (volume : Measure GFFUnitTorus2)]
        c • ↑((memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)) :=
      Lp.coeFn_smul c _
    filter_upwards [(memLp_torusBCFFunction L (c • f)).coeFn_toLp,
      (memLp_torusBCFFunction L f).coeFn_toLp, hsmulLp] with x hsmul hf hsmulLp
    calc
      (memLp_torusBCFFunction L (c • f)).toLp
          (torusBCFFunction L (c • f)) x = torusBCFFunction L (c • f) x := hsmul
      _ = c • torusBCFFunction L f x := by
        simp [torusBCFFunction]
      _ = c • ((memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)) x := by
        rw [← hf]
      _ = (c • (memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)) x := by
        exact hsmulLp.symm

theorem norm_torusBCFToLp_le (L : ℝ) (f : ℂ →ᵇ ℝ) :
    ‖torusBCFToLp L f‖ ≤ ‖f‖ := by
  change ‖(memLp_torusBCFFunction L f).toLp (torusBCFFunction L f)‖ ≤ _
  rw [Lp.norm_toLp]
  have hbound : ∀ᵐ x ∂(volume : Measure GFFUnitTorus2),
      ‖torusBCFFunction L f x‖ ≤ ‖f‖ :=
    Filter.Eventually.of_forall fun x => by
      simp only [torusBCFFunction, Complex.norm_real]
      exact f.norm_coe_le_norm (torusBoxPoint L x)
  have hnorm := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (measurable_torusBCFFunction L f).aestronglyMeasurable hbound
  conv at hnorm => rhs; lhs; lhs; simp
  exact le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top (by simpa using hnorm)) (ENNReal.toReal_ofReal (norm_nonneg _))

/-- The bounded-function periodization operator is continuous, with operator norm at most one. -/
def torusBCFToLpCLM (L : ℝ) :
    (ℂ →ᵇ ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure GFFUnitTorus2) :=
  (torusBCFToLp L).mkContinuous 1 (by
    intro f
    simpa using norm_torusBCFToLp_le L f)

/-- The periodization of a test, bundled as a continuous linear map. -/
def torusPeriodizationLpCLM (L : ℝ) :
    TestFn →L[ℝ] Lp ℂ 2 (volume : Measure GFFUnitTorus2) :=
  (torusBCFToLpCLM L).comp (TestFunction.toBoundedContinuousFunctionCLM ℝ)

@[simp]
theorem torusPeriodizationLpCLM_apply (L : ℝ) (f : TestFn) :
    torusPeriodizationLpCLM L f = torusPeriodizationLp L f := by
  rfl

end DOZZ

end

namespace DOZZ

open MeasureTheory Metric Set
open scoped FourierTransform InnerProductSpace Topology

/-!
# DOZZ.GFF.LocalFourierEstimates

Fourier integration by parts estimates for the scaled compactly supported tests in a torus box.
-/

/-- Rescale a compactly supported test from a physical box to the unit square. -/
def gffUnitBoxFunction (L : ℝ) (f : TestFn) : ℂ → ℝ :=
  fun z => f (L • z)

theorem gffUnitBoxFunction_contDiff (L : ℝ) (f : TestFn) :
    ContDiff ℝ (↑(⊤ : ENat)) (gffUnitBoxFunction L f) := by
  exact f.contDiff.comp (contDiff_const_smul L)

theorem gffUnitBoxFunction_hasCompactSupport (L : ℝ) (hL : L ≠ 0) (f : TestFn) :
    HasCompactSupport (gffUnitBoxFunction L f) := f.hasCompactSupport.comp_smul hL

/-- The derivative of a smooth compactly supported complex function in a fixed direction is
compactly supported and smooth. -/
def complexDirectionalDerivative (f : ℂ → ℂ) (v : ℂ) : ℂ → ℂ :=
  fun z => (fderiv ℝ f z) v

private theorem realInnerComplex_eq (z w : ℂ) :
    ⟪z, w⟫_ℝ = z.re * w.re + z.im * w.im := by
  simp [Complex.mul_re]
  ring

/-- Integration by parts for the Fourier integral in a fixed direction. -/
theorem fourier_complexDirectionalDerivative {f : ℂ → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ENat)) f) (hcompact : HasCompactSupport f) (v w : ℂ) :
    𝓕 (complexDirectionalDerivative f v) w =
      (2 * Real.pi * Complex.I * (innerSL ℝ) w v) * 𝓕 f w := by
  let df : ℂ → ℂ →L[ℝ] ℂ := fderiv ℝ f
  have hfOn : ContDiffOn ℝ (↑(⊤ : ENat)) f Set.univ := contDiffOn_univ.mpr hf
  have hdfOn : ContDiffOn ℝ (↑(⊤ : ENat)) (fderiv ℝ f) Set.univ :=
    hfOn.fderiv_of_isOpen isOpen_univ (by simp)
  have hdfcont := (contDiffOn_univ.mp hdfOn).continuous
  have hdfint : Integrable df := hdfcont.integrable_of_hasCompactSupport (hcompact.fderiv (𝕜 := ℝ))
  have happly := congrArg (· v) (congrFun (Real.fourier_fderiv (hf.continuous.integrable_of_hasCompactSupport hcompact) (hf.differentiable (by simp)) hdfint) w)
  rw [Real.fourier_continuousLinearMap_apply hdfint] at happly
  have hcoords : (innerSL ℝ) w v = w.re * v.re + w.im * v.im := by
    rw [innerSL_apply_apply, realInnerComplex_eq]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply,
    smul_eq_mul] at happly
  rw [hcoords] at happly
  rw [Complex.real_smul] at happly
  rw [hcoords]
  convert happly using 1
  · rfl
  · push_cast
    ring

/-- The real two-torus monomial is the ordinary Euclidean Fourier character on its representative
square. -/
private theorem unitTorus_mFourier_neg_eq_exp (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier (-k) (fun i => x i) =
      Complex.exp (-2 * Real.pi * Complex.I * k 0 * x 0) *
        Complex.exp (-2 * Real.pi * Complex.I * k 1 * x 1) := by
  rw [UnitAddTorus.mFourier_neg]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_coe_apply, map_mul]
  simp [← Complex.exp_conj, map_mul, map_ofNat]

/-- A test function restricted to the unit square and scaled from a physical box of side `L`. -/
def gffUnitBoxComplexFunction (L : ℝ) (f : TestFn) : ℂ → ℂ :=
  fun z => (gffUnitBoxFunction L f z : ℂ)

theorem gffUnitBoxComplexFunction_contDiff (L : ℝ) (f : TestFn) :
    ContDiff ℝ (↑(⊤ : ENat)) (gffUnitBoxComplexFunction L f) := by
  exact Complex.ofRealCLM.contDiff.comp (gffUnitBoxFunction_contDiff L f)

theorem gffUnitBoxComplexFunction_hasCompactSupport (L : ℝ) (hL : L ≠ 0)
    (f : TestFn) : HasCompactSupport (gffUnitBoxComplexFunction L f) := by
  apply (gffUnitBoxFunction_hasCompactSupport L hL f).mono
  intro z hz
  change (gffUnitBoxFunction L f z : ℂ) ≠ 0 at hz
  intro hzero
  apply hz
  exact_mod_cast hzero

/-- Scaling a physical directional derivative back to the unit box contributes the expected
factor `L⁻¹`. -/
theorem gffUnitBoxComplexFunction_directionalDerivative (L : ℝ) (hL : L ≠ 0)
    (f : TestFn) (v z : ℂ) :
    gffUnitBoxComplexFunction L (directionalDerivativeTest f v) z =
      (L : ℂ)⁻¹ * complexDirectionalDerivative
        (gffUnitBoxComplexFunction L f) v z := by
  have hderiv :
      fderiv ℝ (fun y => (f (L • y) : ℂ)) z =
        Complex.ofRealCLM.comp
          (L • fderiv ℝ f (L • z)) := by
    change fderiv ℝ (Complex.ofReal ∘ _) z = _
    rw [fderiv_comp]
    · rw [show fderiv ℝ Complex.ofReal (f (L • z)) = Complex.ofRealCLM from by
                change fderiv ℝ Complex.ofRealCLM _ = _
                exact ContinuousLinearMap.fderiv _,
        fderiv_comp_smul]
    · exact Complex.differentiable_ofReal.differentiableAt
    · exact (f.contDiff.differentiable (by simp)).differentiableAt.comp z
        (by fun_prop)
  change (fderiv ℝ f (L • z)) v =
    (L : ℂ)⁻¹ * (fderiv ℝ (gffUnitBoxComplexFunction L f) z) v
  conv_rhs => arg 2; arg 1; equals fderiv ℝ (fun y => (f _ : ℂ)) z => rfl
  rw [hderiv]
  simp_all

/-- A physical derivative rescaled by the box side so that it becomes a unit-box derivative. -/
def unitBoxDirectionalDerivativeTest (L : ℝ) (f : TestFn) (v : ℂ) : TestFn :=
  L • directionalDerivativeTest f v

theorem support_unitBoxDirectionalDerivativeTest_subset (L R : ℝ) (f : TestFn)
    (v : ℂ) (hf : Function.support f ⊆ ball 0 R) :
    Function.support (unitBoxDirectionalDerivativeTest L f v) ⊆
      ball 0 (R + 1) := by
  have htsupp := (closure_mono hf).trans closure_ball_subset_closedBall
  have hderiv : Function.support (directionalDerivativeTest f v) ⊆ tsupport f := by
    exact Set.Subset.trans (subset_tsupport _) (tsupport_fderiv_apply_subset ℝ v)
  intro z hz
  refine closedBall_subset_ball (by linarith) (htsupp (hderiv ?_))
  by_contra hn
  have hzero : directionalDerivativeTest f v z = 0 := by
    simpa using hn
  apply hz
  simp [unitBoxDirectionalDerivativeTest, hzero]

theorem gffUnitBoxComplexFunction_unitBoxDirectionalDerivativeTest
    (L : ℝ) (hL : L ≠ 0) (f : TestFn) (v z : ℂ) :
    gffUnitBoxComplexFunction L (unitBoxDirectionalDerivativeTest L f v) z =
      complexDirectionalDerivative (gffUnitBoxComplexFunction L f) v z := by
  rw [unitBoxDirectionalDerivativeTest]
  trans L * gffUnitBoxComplexFunction L (directionalDerivativeTest f v) z
  · simp [gffUnitBoxComplexFunction, gffUnitBoxFunction, Complex.real_smul]
  rw [gffUnitBoxComplexFunction_directionalDerivative L hL]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  field_simp

/-- If a physical test is supported in a ball strictly smaller than half the box width, its
scaled representative is supported inside the centered fundamental square. -/
theorem gffUnitBoxComplexFunction_support_subset_centeredBox
    (L R : ℝ) (hL : 0 < L) (hRL : R < L / 2)
    (f : TestFn) (hf : Function.support f ⊆ ball 0 R) :
    Function.support (gffUnitBoxComplexFunction L f) ⊆
      {z : ℂ | z.re ∈ Set.Ioc (-1 / 2) (1 / 2) ∧
        z.im ∈ Set.Ioc (-1 / 2) (1 / 2)} := by
  intro z hz
  have hval : gffUnitBoxFunction L f z ≠ 0 := by
    intro hzero
    apply hz
    simp [gffUnitBoxComplexFunction, hzero]
  have hscaled : L • z ∈ Function.support f := by
    exact_mod_cast hval
  have hnorm : ‖L • z‖ < R := by
    simpa using hf hscaled
  have hnormz : ‖z‖ < R / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL] at hnorm
    apply (lt_div_iff₀ hL).2
    simpa [mul_comm] using hnorm
  have hsmall : R / L < 1 / 2 := by
    apply (div_lt_iff₀ hL).2
    nlinarith [hRL]
  have hre := (Complex.abs_re_le_norm z).trans_lt (hnormz.trans hsmall)
  have him := (Complex.abs_im_le_norm z).trans_lt (hnormz.trans hsmall)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [abs_lt.mp hre]
  · linarith [abs_lt.mp hre]
  · linarith [abs_lt.mp him]
  · linarith [abs_lt.mp him]

private def centeredUnitBox : Set (Fin 2 → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)}

private theorem measurableSet_centeredUnitBox : MeasurableSet centeredUnitBox := by
  have hEq : centeredUnitBox =
      ⋂ i : Fin 2, {x : Fin 2 → ℝ | x i ∈ Set.Ioc (-1 / 2) (1 / 2)} := by
    ext x
    simp [centeredUnitBox]
    norm_num
  measurability

private theorem unitTorus_mFourier_neg_eq_exp_dot
    (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier (-k) (fun i => x i) =
      Complex.exp (-2 * Real.pi * Complex.I *
        (k 0 * x 0 + (k 1 : ℝ) * x 1)) := by
  rw [unitTorus_mFourier_neg_eq_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def unitTorusFourierFrequency (k : Fin 2 → ℤ) : ℂ :=
  (k 0 : ℂ) + (k 1 : ℂ) * Complex.I

theorem innerSL_unitTorusFourierFrequency
    (z : ℂ) (k : Fin 2 → ℤ) :
    (innerSL ℝ) z (unitTorusFourierFrequency k) =
      z.re * k 0 + z.im * k 1 := by
  rw [innerSL_apply_apply, realInnerComplex_eq]
  simp [unitTorusFourierFrequency, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

theorem unitTorusFourierFrequency_innerSL
    (k : Fin 2 → ℤ) (z : ℂ) :
    (innerSL ℝ) (unitTorusFourierFrequency k) z =
      z.re * k 0 + z.im * k 1 := by
  rw [innerSL_apply_apply, realInnerComplex_eq]
  simp [unitTorusFourierFrequency, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] ; ring

private def unitTorusFourierIntegrand
    (L : ℝ) (f : TestFn) (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
    ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1)) *
      gffUnitBoxComplexFunction L f (Complex.measurableEquivPi.symm x)

private theorem unitTorusFourierIntegrand_measurableEquivPi
    (L : ℝ) (f : TestFn) (k : Fin 2 → ℤ) (z : ℂ) :
      Complex.exp
        (↑(-2 * Real.pi * (innerSL ℝ) z (unitTorusFourierFrequency k)) *
          Complex.I) * gffUnitBoxComplexFunction L f z =
      unitTorusFourierIntegrand L f k (Complex.measurableEquivPi z) := by
  unfold unitTorusFourierIntegrand
  rw [Complex.measurableEquivPi.symm_apply_apply z]
  congr 1
  simp [innerSL_unitTorusFourierFrequency, Complex.measurableEquivPi_apply]
  ring_nf

private theorem support_unitTorusFourierIntegrand_subset_box
    (L R : ℝ) (hL : 0 < L) (hRL : R < L / 2) (f : TestFn)
    (hf : Function.support f ⊆ ball 0 R) (k : Fin 2 → ℤ) :
    Function.support (unitTorusFourierIntegrand L f k) ⊆ centeredUnitBox := by
  intro x hx
  have hscaled : gffUnitBoxComplexFunction L f
      (Complex.measurableEquivPi.symm x) ≠ 0 := by
    intro hzero
    apply hx
    have hzero' : gffUnitBoxComplexFunction L f
        (x 0 + x 1 * Complex.I) = 0 := hzero
    simp [unitTorusFourierIntegrand, hzero']
  rcases gffUnitBoxComplexFunction_support_subset_centeredBox L R hL hRL f hf hscaled with
    ⟨hre, him⟩
  intro i
  fin_cases i
  · change x 0 ∈ _
    constructor
    · simpa using hre.1
    · have hupper : x 0 ≤ 1 / 2 := by
        simpa using hre.2
      linarith
  · change x 1 ∈ _
    constructor
    · simpa using him.1
    · have hupper : x 1 ≤ 1 / 2 := by
        simpa using him.2
      linarith

/-- A torus Fourier coefficient of a test supported inside the fundamental box is the ordinary
Fourier transform of its scaled compactly supported extension. -/
theorem torusPeriodizationCoeff_eq_fourier
    (L R : ℝ) (hL : 0 < L) (hRL : R < L / 2) (f : TestFn)
    (hf : Function.support f ⊆ ball 0 R) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k =
      𝓕 (gffUnitBoxComplexFunction L f) (unitTorusFourierFrequency k) := by
  let H := unitTorusFourierIntegrand L f k
  have hbox := torusPeriodizationCoeff_eq_boxIntegral L f k
  calc
    UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k =
        ∫ x in centeredUnitBox,
          UnitAddTorus.mFourier (-k) (fun i => x i) •
            torusPeriodizationFunction L f (fun i => x i) := by
      assumption
    _ = ∫ x in centeredUnitBox, H x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_centeredUnitBox] with x hx
      simp only [H, unitTorusFourierIntegrand, smul_eq_mul, unitTorus_mFourier_neg_eq_exp_dot]
      congr 1
      rw [torusPeriodizationFunction_rep L f ⟨x, (by assumption)⟩]
      conv_lhs => rhs; rhs; equals L • Complex.measurableEquivPi.symm x =>
        rw [Complex.equivRealProdCLM_symm_apply, Complex.measurableEquivPi_symm_apply]
        apply Complex.ext
        · simp
        · simp
      rfl
    _ = ∫ x, H x := by
      symm
      /- A compactly supported function whose support lies in a measurable set has the same total
integral as its integral over that set. -/
      rw [← integral_indicator (μ := volume) measurableSet_centeredUnitBox]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ centeredUnitBox
      · simp [hx]
      · have hzero : H x = 0 := by
          by_contra hn
          exact hx ((support_unitTorusFourierIntegrand_subset_box L R hL hRL f hf k) hn)
        simp [hx, hzero]
    _ = 𝓕 (gffUnitBoxComplexFunction L f) (unitTorusFourierFrequency k) := by
      symm
      rw [Real.fourier_eq']
      refine Eq.trans ?_ ((Complex.volume_preserving_equiv_pi).integral_comp' H)
      apply integral_congr_ae
      filter_upwards [] with z
      simpa [H, Complex.measurableEquivPi] using
        unitTorusFourierIntegrand_measurableEquivPi L f k z

/-- Differentiating a test in a physical coordinate multiplies its unit-torus Fourier
coefficient by the corresponding frequency. -/
theorem torusPeriodizationCoeff_unitBoxDirectionalDerivative
    (L R : ℝ) (hL : 0 < L) (hRbox : R + 1 < L / 2) (f : TestFn)
    (hf : Function.support f ⊆ ball 0 R) (v : ℂ) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
        (torusPeriodizationLp L (unitBoxDirectionalDerivativeTest L f v)) k =
      (2 * Real.pi * Complex.I *
        (innerSL ℝ) (unitTorusFourierFrequency k) v) *
        UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k := by
  rw [torusPeriodizationCoeff_eq_fourier L (R + 1) hL hRbox
    (unitBoxDirectionalDerivativeTest L f v) (support_unitBoxDirectionalDerivativeTest_subset L R f v hf) k, show gffUnitBoxComplexFunction L (unitBoxDirectionalDerivativeTest L f v) =
      complexDirectionalDerivative (gffUnitBoxComplexFunction L f) v by
    funext z
    exact gffUnitBoxComplexFunction_unitBoxDirectionalDerivativeTest L
      (ne_of_gt hL) f v z, fourier_complexDirectionalDerivative
    (gffUnitBoxComplexFunction_contDiff L f)
    (gffUnitBoxComplexFunction_hasCompactSupport L (ne_of_gt hL) f)
    v (unitTorusFourierFrequency k),
    ← torusPeriodizationCoeff_eq_fourier L (R + 1) hL hRbox f (hf.trans (ball_subset_ball (by linarith))) k]

/-- Two unit-box derivatives multiply the torus coefficient by the squared frequency. -/
theorem torusPeriodizationCoeff_unitBoxDirectionalDerivative_twice
    (L R : ℝ) (hL : 0 < L) (hRbox : R + 2 < L / 2) (f : TestFn)
    (hf : Function.support f ⊆ ball 0 R) (v : ℂ) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
        (torusPeriodizationLp L
          (unitBoxDirectionalDerivativeTest L
            (unitBoxDirectionalDerivativeTest L f v) v)) k =
      (2 * Real.pi * Complex.I *
        (innerSL ℝ) (unitTorusFourierFrequency k) v) ^ 2 *
        UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k := by
  rw [torusPeriodizationCoeff_unitBoxDirectionalDerivative
    L _ hL (by linarith) _
    (support_unitBoxDirectionalDerivativeTest_subset L R f v hf) v k, torusPeriodizationCoeff_unitBoxDirectionalDerivative
    L R hL (by linarith) f hf v k]
  ring

end DOZZ

namespace DOZZ

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology lp

/-!
# DOZZ.GFF.TorusH2CoefficientCLM

The weighted Fourier coefficient map is a continuous linear map on the test-function space. The
weight is realized by applying the torus Laplacian before taking Fourier coefficients, so no
unbounded multiplier is applied to an arbitrary `L²` sequence.
-/

/-- The second derivative in one unit-box coordinate, written as a continuous linear operator on
test functions. -/
def unitBoxSecondDerivativeCLM (L : ℝ) (v : ℂ) :
    TestFn →L[ℝ] TestFn := by
  let D : TestFn →L[ℝ] TestFn := TestFunction.lineDerivCLM ℝ v
  exact L ^ 2 • (D.comp D)

theorem lineDerivCLM_eq_directionalDerivativeTest (f : TestFn) (v : ℂ) :
    TestFunction.lineDerivCLM ℝ v f = directionalDerivativeTest f v := by
  rfl

theorem unitBoxSecondDerivativeCLM_apply (L : ℝ) (v : ℂ) (f : TestFn) :
    unitBoxSecondDerivativeCLM L v f =
      unitBoxDirectionalDerivativeTest L
        (unitBoxDirectionalDerivativeTest L f v) v := by
  let D : TestFn →L[ℝ] TestFn := TestFunction.lineDerivCLM ℝ v
  have hunit (g : TestFn) : unitBoxDirectionalDerivativeTest L g v = L • D g := rfl
  change L ^ 2 • D (D f) = _
  simp [smul_smul, pow_two, map_smul, hunit]

/-- The unweighted Fourier coefficient isometrically represented in complex `ℓ²`. -/
def torusRawFourierCoeffCLM (L : ℝ) :
  TestFn →L[ℝ] lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) :=
  (ContinuousLinearMap.restrictScalars ℝ
      (((UnitAddTorus.mFourierBasis (d := Fin 2)).repr.toLinearIsometry).toContinuousLinearMap)).comp
    (torusPeriodizationLpCLM L)

@[simp]
theorem torusRawFourierCoeffCLM_apply (L : ℝ) (f : TestFn) (k : Fin 2 → ℤ) :
    torusRawFourierCoeffCLM L f k =
      UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k := by
  change ((UnitAddTorus.mFourierBasis (d := Fin 2)).repr
    (torusPeriodizationLpCLM L f)) k = _
  rw [torusPeriodizationLpCLM_apply, UnitAddTorus.mFourierBasis_repr]

/-- The weighted complex coefficient `((1 + |k|²) c_k)_k` of a test on the concrete unit torus.
It is continuous in the test-function topology because the weight is represented by the Laplacian.
-/
def torusH2WeightedFourierCoeffCLM (L : ℝ) :
    TestFn →L[ℝ] lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) := by
  let raw := torusRawFourierCoeffCLM L
  let c : ℝ := (4 * Real.pi ^ 2)⁻¹
  exact raw - c • (raw.comp (unitBoxSecondDerivativeCLM L 1)) -
    c • (raw.comp (unitBoxSecondDerivativeCLM L Complex.I))

theorem torusH2WeightedFourierCoeffCLM_apply (L R : ℝ) (hL : 0 < L)
    (hRbox : R + 2 < L / 2) (f : TestFn)
    (hf : Function.support f ⊆ ball 0 R) (k : Fin 2 → ℤ) :
    torusH2WeightedFourierCoeffCLM L f k = torusSobolevWeight k •
      UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k := by
  let c₀ := UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k
  have hD0 : (torusRawFourierCoeffCLM L
      (unitBoxSecondDerivativeCLM L 1 f)) k =
      ((2 * Real.pi * Complex.I * k 0) ^ 2) * c₀ := by
    rw [unitBoxSecondDerivativeCLM_apply, torusRawFourierCoeffCLM_apply]
    have hfreq := torusPeriodizationCoeff_unitBoxDirectionalDerivative_twice
      L R hL hRbox f hf 1 k
    have hinner : (innerSL ℝ) (unitTorusFourierFrequency k) 1 =
        k 0 := by
      simp [unitTorusFourierFrequency_innerSL]
    rw [hinner] at hfreq
    simpa [c₀] using hfreq
  let c := (4 * Real.pi ^ 2)⁻¹
  have hscalar (j : Fin 2) :
      (c * ((2 * Real.pi * Complex.I * k j) ^ 2)) =
        -(k j ^ 2) := by
    conv_lhs => rhs; equals -(4 * Real.pi ^ 2 * k j ^ 2 : ℝ) =>
      simp only [mul_pow, Complex.I_sq]
      push_cast
      ring
    dsimp [c]
    push_cast
    have hden : (4 * Real.pi ^ 2) ≠ 0 := by positivity
    field_simp [hden]
  have hscalar_mul (j : Fin 2) :
      c • (((2 * Real.pi * Complex.I * k j) ^ 2) * c₀) =
        -((k j : ℝ) ^ 2) • c₀ := by
    simp [Complex.real_smul, ← mul_assoc, hscalar]
  change (torusRawFourierCoeffCLM L f -
      (4 * Real.pi ^ 2)⁻¹ •
        torusRawFourierCoeffCLM L (unitBoxSecondDerivativeCLM L 1 f) -
      (4 * Real.pi ^ 2)⁻¹ •
        torusRawFourierCoeffCLM L (unitBoxSecondDerivativeCLM L Complex.I f)) k = _
  simp only [lp.coeFn_sub, lp.coeFn_smul]
  change (torusRawFourierCoeffCLM L f) k -
      (4 * Real.pi ^ 2)⁻¹ •
        (torusRawFourierCoeffCLM L (unitBoxSecondDerivativeCLM L 1 f)) k -
      (4 * Real.pi ^ 2)⁻¹ •
        (torusRawFourierCoeffCLM L (unitBoxSecondDerivativeCLM L Complex.I f)) k = _
  rw [torusRawFourierCoeffCLM_apply, hD0]
  conv_lhs => arg 2; arg 2; equals ((2 * Real.pi * Complex.I * k 1) ^ 2) * c₀ =>
    rw [unitBoxSecondDerivativeCLM_apply, torusRawFourierCoeffCLM_apply]
    have hfreq := torusPeriodizationCoeff_unitBoxDirectionalDerivative_twice
      L R hL hRbox f hf Complex.I k
    conv at hfreq => rhs; lhs; lhs; rhs; rhs; rw [unitTorusFourierFrequency_innerSL]; simp
    simpa [c₀] using hfreq
  rw [hscalar_mul, hscalar_mul 1]
  simp [c₀, torusSobolevWeight, sub_eq_add_neg, add_smul]

end DOZZ

namespace DOZZ

open MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction Distributions ENNReal InnerProductSpace Topology

/-!
# DOZZ.GFF.KernelLimitContinuity

The local Schur estimate makes the deterministic G4 kernel map continuous on every compact
support piece, hence continuous on the test-function inductive limit.
-/

abbrev GFFLocalTest (K : TopologicalSpace.Compacts ℂ) :=
  𝓓_{K}(ℂ, ℝ)

/-- The local L² norm of a compactly supported smooth function is controlled by its zeroth
compact-support seminorm on any ball. -/
theorem integral_sq_localTest_le_seminorm (K : TopologicalSpace.Compacts ℂ)
    (f : GFFLocalTest K) (R : ℝ) :
    (∫ z in ball (0 : ℂ) R, ‖f z‖ ^ 2) ≤
      (volume (ball (0 : ℂ) R)).toReal * ‖(f : ℂ →ᵇ ℝ)‖ ^ 2 := by
  let B : Set ℂ := ball 0 R
  let μ : Measure ℂ := volume.restrict B
  let C : ℝ := ‖(f : ℂ →ᵇ ℝ)‖
  have hfinite : volume B < ⊤ := by
    exact measure_ball_lt_top
  have hpoint (z : ℂ) : ‖f z‖ ^ 2 ≤ C ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      (BoundedContinuousFunction.norm_coe_le_norm (f : ℂ →ᵇ ℝ) z)
  have hfint : Integrable (‖f ·‖ ^ 2)
      μ := by
    simpa [Real.norm_eq_abs, sq_abs] using (f.continuous.memLp_of_hasCompactSupport f.compact_supp).integrable_sq
  have hconst : Integrable (fun _ => C ^ 2) μ := by
    by_cases hC : C ^ 2 = 0
    · simp [hC]
    · exact (integrable_const_iff_isFiniteMeasure hC).2
        (MeasureTheory.isFiniteMeasure_restrict.mpr hfinite.ne)
  refine le_of_le_of_eq (b := ∫ z in B, C ^ 2) ?_ ?_
  · exact integral_mono_ae hfint hconst (ae_of_all _ hpoint)
  trans (volume B).toReal * C ^ 2
  · simp [integral_const, B, Measure.real_def]
  rfl

/-- The G4 kernel map extends continuously from test functions into the noise Hilbert space. -/
def equatorKernelLimitMapCLM :
    TestFn →L[ℝ] GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 := by
  classical
  refine TestFunction.mkCLM ℝ equatorKernelLimitMap ?_ ?_ ?_
  · intro f g
    exact equatorKernelLimitMap.map_add f g
  · intro c f
    exact equatorKernelLimitMap.map_smul c f
  · intro K hK
    obtain ⟨R, hRpos, hKR⟩ := K.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
    let A : GFFLocalTest K → GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 := fun f =>
      equatorKernelLimitMap (TestFunction.ofSupportedIn hK f)
    have hAadd : ∀ f g, A (f + g) = A f + A g := by
      intro f g
      change equatorKernelLimitMap (TestFunction.ofSupportedIn hK (f + g)) =
        equatorKernelLimitMap (TestFunction.ofSupportedIn hK f) +
          equatorKernelLimitMap (TestFunction.ofSupportedIn hK g)
      have hsum : TestFunction.ofSupportedIn hK (f + g) =
          TestFunction.ofSupportedIn hK f + TestFunction.ofSupportedIn hK g := by
        ext z
        rfl
      rw [hsum]
      exact equatorKernelLimitMap.map_add
        (TestFunction.ofSupportedIn hK f) (TestFunction.ofSupportedIn hK g)
    have hAsmul : ∀ (c : ℝ) (f : GFFLocalTest K), A (c • f) = c • A f := by
      intro c f
      change equatorKernelLimitMap (TestFunction.ofSupportedIn hK (c • f)) =
        c • equatorKernelLimitMap (TestFunction.ofSupportedIn hK f)
      have hsmul : TestFunction.ofSupportedIn hK (c • f) =
          c • TestFunction.ofSupportedIn hK f := by
        ext z
        rfl
      rw [hsmul]
      exact equatorKernelLimitMap.map_smul c (TestFunction.ofSupportedIn hK f)
    have hbound : ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f,
        ‖A f‖ ≤ C * ((s.sup fun j =>
          ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ (↑(⊤ : ENat)) K j) f) := by
      let Q : ℝ := (∫ p : ℂ × ℂ in ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R,
        ‖gffKernel p.1 p.2‖ ^ 2) ^ (1 / 2 : ℝ)
      let V : ℝ := (volume (ball (0 : ℂ) R)).toReal
      let C : ℝ := Real.sqrt (Q * V)
      have hC : 0 ≤ C := by positivity
      refine ⟨{0}, C, hC, fun f => ?_⟩
      have hsupp : Function.support (TestFunction.ofSupportedIn hK f) ⊆ ball (0 : ℂ) R := by
        exact (subset_closure.trans (f.tsupport_subset.trans hKR))
      have hsq := norm_sq_equatorKernelLimitMap_le_localL2 R
        (TestFunction.ofSupportedIn hK f) hsupp
      have hL2 := integral_sq_localTest_le_seminorm K f R
      have hQ : 0 ≤ Q := by positivity
      have hest : ‖A f‖ ^ 2 ≤ Q * (V *
          ‖(f : ℂ →ᵇ ℝ)‖ ^ 2) := by
        dsimp [A, Q, V]
        exact hsq.trans (mul_le_mul_of_nonneg_left hL2 hQ)
      have hCsq : C ^ 2 = Q * V := by
        dsimp [C]
        have hV : 0 ≤ V := by dsimp [V]; positivity
        rw [Real.sq_sqrt (mul_nonneg hQ hV)]
      have hseminorm : ‖(f : ℂ →ᵇ ℝ)‖ =
          ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ (↑(⊤ : ENat)) K 0 f :=
        ContDiffMapSupportedIn.norm_toBoundedContinuousFunction ℝ f
      have hnonnegSemi : 0 ≤
          ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ (↑(⊤ : ENat)) K 0 f :=
        by rw [← hseminorm]; positivity
      have htarget : ‖A f‖ ≤ C *
          ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ (↑(⊤ : ENat)) K 0 f := by
        have hprod : 0 ≤ C * ‖(f : ℂ →ᵇ ℝ)‖ := mul_nonneg hC (norm_nonneg _)
        have hsqprod : ‖A f‖ ^ 2 ≤ (C * ‖(f : ℂ →ᵇ ℝ)‖) ^ 2 := by
          calc
            ‖A f‖ ^ 2 ≤ Q * (V * ‖(f : ℂ →ᵇ ℝ)‖ ^ 2) := hest
            _ = (Q * V) * ‖(f : ℂ →ᵇ ℝ)‖ ^ 2 := by ring
            _ = (C * ‖(f : ℂ →ᵇ ℝ)‖) ^ 2 := by rw [← hCsq]; ring
        have hnormle := (sq_le_sq₀ (norm_nonneg _) hprod).1 hsqprod
        rw [← hseminorm]
        exact hnormle
      simpa using htarget
    exact (ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ A hAadd hAsmul hbound).continuous

@[simp]
theorem equatorKernelLimitMapCLM_apply (f : TestFn) :
    equatorKernelLimitMapCLM f = equatorKernelLimitMap f := rfl

end DOZZ
