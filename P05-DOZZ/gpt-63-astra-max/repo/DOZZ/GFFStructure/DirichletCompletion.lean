/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.PoissonMixed
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Interior Dirichlet residuals

Compact interior tests can be integrated against the original harmonic family in L². These
Bochner integrals retain their samplewise formulas, centering and joint Gaussian carrier.
Subtracting them from the original pinned tests gives the actual interior Dirichlet residual,
with exact global mixed Green covariance, exact residual Green covariance, orthogonality to
interior harmonic averages and a bounded disk L² estimate. Global restriction completion and
supported samplewise distribution versions remain separate constructions.
-/

/-- A compact interior test localizes any continuous disk-valued family. -/
theorem continuous_testFn_smul_on_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (ρ : ℝ) (U : ℂ → E) (hU : ContinuousOn U (ball c ρ))
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) : Continuous (fun z => f z • U z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ ball c ρ
  · exact f.continuous.continuousAt.smul (hU.continuousAt (isOpen_ball.mem_nhds hz))
  · apply (show ContinuousAt (fun _ => (0 : E)) z from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hf h))] with w hw
    simp [hw, zero_smul]

/-- Compact interior weights make the disk L² family Bochner integrable. -/
theorem integrable_testFn_smul_on_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (ρ : ℝ) (U : ℂ → E) (hU : ContinuousOn U (ball c ρ))
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) : Integrable (fun z => f z • U z) :=
  (continuous_testFn_smul_on_disk c ρ U hU f hf).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

/-- Zero extension of the original harmonic coordinates into their probability-space L². -/
def poissonFamilyL2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℂ) (ρ : ℝ) (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (z : ℂ) : Lp ℝ 2 P := by
  classical
  exact if hz : z ∈ ball c ρ then (hV z hz).toLp (fun ω => V ω z) else 0

/-- Interior L² representatives retain the literal harmonic coordinates. -/
theorem poissonFamilyL2_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℂ) (ρ : ℝ) (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (z : ℂ) (hz : z ∈ ball c ρ) : poissonFamilyL2 P c ρ V hV z =ᵐ[P] fun ω => V ω z := by
  simp only [poissonFamilyL2,dite_eq_left hz]
  exact MemLp.coeFn_toLp _

/-- The centered harmonic test average is defined in the original L² carrier. -/
def poissonTestIntegralL2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℂ) (ρ : ℝ) (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (f : TestFn) : Lp ℝ 2 P := ∫ z, f z • poissonFamilyL2 P c ρ V hV z

/-- Samplewise Fubini retains the literal harmonic test integral. -/
theorem poissonTestIntegralL2_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℂ) (ρ : ℝ)
    (V : Ω → ℂ → ℝ) (hm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) :
    poissonTestIntegralL2 P c ρ V hV f =ᵐ[P] fun ω => ∫ z, f z*V ω z := by
  apply L2_integral_ae_eq_integral volume (fun z => f z • poissonFamilyL2 P c ρ V hV z)
    (integrable_testFn_smul_on_disk c ρ _ hU f hf) _
  · exact ((f.continuous.measurable.comp measurable_fst).mul
      (hm.comp measurable_swap)).aestronglyMeasurable
  · intro z
    by_cases hz : z ∈ ball c ρ
    · filter_upwards [Lp.coeFn_smul (f z) (poissonFamilyL2 P c ρ V hV z),
        poissonFamilyL2_ae_eq P c ρ V hV z hz] with ω hs he
      rw [hs,Pi.smul_apply,smul_eq_mul,he]
    · have hf0 : f z = 0 := by
        by_contra h
        exact hz (hf (subset_closure h))
      simp only [hf0, zero_smul, zero_mul]
      exact Lp.coeFn_zero ℝ 2 P

/-- All zero-extended harmonic L² coordinates are centered. -/
theorem poissonFamilyL2_integral_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℂ) (ρ : ℝ) (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0) (z : ℂ) :
    (∫ ω, poissonFamilyL2 P c ρ V hV z ω ∂P) = 0 := by
  by_cases hz : z ∈ ball c ρ
  · exact integral_congr_ae (poissonFamilyL2_ae_eq P c ρ V hV z hz) ▸ hmean z hz
  · simp only [poissonFamilyL2, dite_eq_right hz, integral_congr_ae (Lp.coeFn_zero ℝ 2 P)]
    simp

/-- Covariance of harmonic test averages is a genuine Bochner integral of coordinate covariances. -/
theorem poissonTestIntegralL2_covariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℂ) (ρ : ℝ)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) (W : Lp ℝ 2 P) :
    covariance (poissonTestIntegralL2 P c ρ V hV f) W P =
      ∫ z, f z*covariance (poissonFamilyL2 P c ρ V hV z) W P := by
  rw [poissonTestIntegralL2,covariance_L2_integral_left volume _
    (integrable_testFn_smul_on_disk c ρ _ hU f hf) W]
  · apply integral_congr_ae
    apply ae_of_all
    intro z
    exact covariance_L2_smul_left _ _ W
  · intro z
    rw [integral_mean_L2_smul,poissonFamilyL2_integral_zero P c ρ V hV hmean z,mul_zero]

/-- The zero-extended Green section needs no area restriction in its inner integral. -/
theorem integral_diskGreen_test_restrict_eq (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f : TestFn) :
    (∫ w in ball c ρ, diskGreenKernel c ρ hρ z w*f w) =
      ∫ w, diskGreenKernel c ρ hρ z w*f w := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  simp [diskGreenKernel, hw, and_false, false_and, zero_mul]

/-- The outer Green test potential is zero away from its disk. -/
theorem diskGreen_testPotential_eq_zero_of_notMem (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∉ ball c ρ) (f g : TestFn) :
    f z*(∫ w, diskGreenKernel c ρ hρ z w*g w) = 0 := by
  simp [diskGreenKernel, hz, false_and, zero_mul, integral_zero, mul_zero]

/-- Covariance is additive under subtraction in the L² carrier. -/
theorem covariance_L2_sub_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U V W : Lp ℝ 2 P) :
    covariance (⇑(U-V)) W P = covariance U W P-covariance V W P := by
  exact covariance_congr_ae (Lp.coeFn_sub U V) (ae_eq_refl _) ▸ covariance_sub_left (Lp.memLp U) (Lp.memLp V) (Lp.memLp W)

/-- The interior Dirichlet test residual, still on the given probability space. -/
def dirichletResidualL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P) (f : TestFn) : Lp ℝ 2 P :=
    exteriorPinnedTestL2 P X Xc hX hc R hR f-poissonTestIntegralL2 P c ρ V hV f

/-- Interior residuals have the exact Green covariance with every global original test. -/
theorem dirichletResidualL2_test_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f g : TestFn) (hf : tsupport f ⊆ ball c ρ) :
    covariance (dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV f)
      (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) P = diskGreenCovariance c ρ hρ f g := by
  /- Every compact interior harmonic test average has the exact global mixed Green correction. -/
  have poissonTestIntegralL2_test_covariance :
      covariance (poissonTestIntegralL2 P c ρ V hV f)
          (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) P =
        covariance (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) f)
          (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) P-diskGreenCovariance c ρ hρ f g := by
    have integrable_diskGreen_testPotential_global :
        Integrable (fun z => f z*(∫ w, diskGreenKernel c ρ hρ z w*g w)) := by
      apply (integrableOn_iff_integrable_of_support_subset (by
        intro z hz
        by_contra he
        exact hz (diskGreen_testPotential_eq_zero_of_notMem c z ρ hρ he f g))).mp
      unfold MeasureTheory.IntegrableOn
      simpa [integral_diskGreen_test_restrict_eq] using integrable_diskGreenPotential_test c ρ hρ f g
    let _ := hX.1
    rw [poissonTestIntegralL2_covariance P c ρ V hV hmean hU f hf]
    have he : (fun z => f z*covariance (poissonFamilyL2 P c ρ V hV z)
        (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) P) =
        fun z => f z*(∫ w, exteriorPinnedKernel R (by linarith) z w*g w)-
          f z*(∫ w, diskGreenKernel c ρ hρ z w*g w) := by
      funext z
      by_cases h0 : f z = 0
      · simp [h0, zero_mul]
      · have hz := hf (subset_closure h0)
        rw [covariance_congr_ae (poissonFamilyL2_ae_eq P c ρ V hV z hz)
          (exteriorPinnedTestL2_ae_eq P X Xc hX hc R (by linarith) g),
          exteriorPinned_poisson_rawLimit_test_covariance_sub_Green P X Xc hX hc c z R ρ ε
            hR hρ hε hpin hz (fun ω => V ω z) (hV z hz) (hlim z hz) g]
        ring
    rw [he]
    have hi : Integrable (fun z => f z*(∫ w, exteriorPinnedKernel R (by linarith) z w*g w)) :=
      (f.continuous.mul (continuous_exteriorPinned_testKernelPotential R (by linarith) g)).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_right
    rw [integral_sub hi (integrable_diskGreen_testPotential_global)]
    conv_lhs => rhs; equals diskGreenCovariance c ρ hρ f g =>
      symm
      simp only [diskGreenCovariance,integral_diskGreen_test_restrict_eq]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact diskGreen_testPotential_eq_zero_of_notMem c z ρ hρ hz f g
    rw [covariance_congr_ae (exteriorPinnedTestL2_ae_eq P X Xc hX hc R (by linarith) f)
      (exteriorPinnedTestL2_ae_eq P X Xc hX hc R (by linarith) g),
      (exteriorPinnedEvaluation_covariance P X Xc hX hc R hR f g).2]
  let _ := hX.1
  rw [dirichletResidualL2,covariance_L2_sub_left,
    poissonTestIntegralL2_test_covariance]
  ring

/-- The closed harmonic covariance is the pinned kernel with its Green part removed. -/
theorem poisson_covariance_eq_exteriorPinnedKernel_sub_Green (c z w : ℂ) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hpin : ‖c‖+ρ ≤ R)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (hzw : z ≠ w) :
    Real.log R+Real.log ρ-Real.log ‖ρ^2-(z-c)*star (w-c)‖ =
      exteriorPinnedKernel R hR z w-diskGreenKernel c ρ hρ z w := by
  have hn (v : ℂ) (hv : v ∈ ball c ρ) : ‖v‖ ≤ R := by
    have h := norm_add_le (v-c) c
    rw [sub_add_cancel] at h
    linarith [mem_ball_iff_norm.mp hv]
  conv_rhs => lhs; equals Real.log R - Real.log ‖z-w‖ =>
    simp only [exteriorPinnedKernel, max_eq_right (hn z hz), max_eq_right (hn w hw)]
    ring
  rw [diskGreenKernel_eq_log_parts c z w ρ hρ hz hw hzw]
  ring

/-- Against an interior test, each harmonic coordinate pairs equally with the original
field and with its harmonic test integral. -/
theorem poissonFamilyL2_covariance_test_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c z : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hz : z ∈ ball c ρ) (g : TestFn) (hg : tsupport g ⊆ ball c ρ) :
    covariance (poissonFamilyL2 P c ρ V hV z) (poissonTestIntegralL2 P c ρ V hV g) P =
      covariance (poissonFamilyL2 P c ρ V hV z)
        (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) P := by
  let _ := hX.1
  rw [covariance_congr_ae (poissonFamilyL2_ae_eq P c ρ V hV z hz)
        (exteriorPinnedTestL2_ae_eq P X Xc hX hc R (by linarith) g), exteriorPinned_poisson_rawLimit_test_covariance_sub_Green P X Xc hX hc c z R ρ ε
        hR hρ hε hpin hz (fun ω => V ω z) (hV z hz) (hlim z hz) g,
    covariance_comm, poissonTestIntegralL2_covariance P c ρ V hV hmean hU g hg]
  refine Eq.trans ?_ (integral_sub (integrable_exteriorPinned_testKernel_section R (by linarith) g z)
    (integrable_diskGreen_test_section c z R ρ (by linarith) hρ hpin hz g))
  apply integral_congr_ae
  filter_upwards [volume.ae_ne z] with w hwz
  by_cases h0 : g w = 0
  · simp [h0, mul_zero, zero_mul]
  · have hw := hg (subset_closure h0)
    rw [covariance_comm, covariance_congr_ae (poissonFamilyL2_ae_eq P c ρ V hV z hz)
      (poissonFamilyL2_ae_eq P c ρ V hV w hw),hcov z w hz hw,
      poisson_covariance_eq_exteriorPinnedKernel_sub_Green c z w R ρ (by linarith) hρ hpin hz hw hwz.symm]
    ring

/-- Subtracting a second L² argument commutes with covariance. -/
theorem covariance_L2_sub_right {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U V W : Lp ℝ 2 P) :
    covariance U (⇑(V-W)) P = covariance U V P-covariance U W P := by
  rw [covariance_comm,covariance_L2_sub_left,covariance_comm,covariance_comm W U]

/-- The literal interior residual has exactly the disk Green test covariance
`DOZZ.diskGreenCovariance`. -/
theorem dirichletResidualL2_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f g : TestFn) (hf : tsupport f ⊆ ball c ρ) (hg : tsupport g ⊆ ball c ρ) :
    covariance (dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV f)
      (dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV g) P = diskGreenCovariance c ρ hρ f g := by
  /- Interior residuals are orthogonal to all interior harmonic test averages. -/
  have dirichletResidualL2_harmonic_covariance_zero :
      covariance (dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV f)
        (poissonTestIntegralL2 P c ρ V hV g) P = 0 := by
    have poissonTestIntegralL2_covariance_integral_eq_test :
        covariance (poissonTestIntegralL2 P c ρ V hV g) (poissonTestIntegralL2 P c ρ V hV f) P =
          covariance (poissonTestIntegralL2 P c ρ V hV g)
            (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) f) P := by
      let _ := hX.1
      rw [poissonTestIntegralL2_covariance P c ρ V hV hmean hU g hg,
        poissonTestIntegralL2_covariance P c ρ V hV hmean hU g hg]
      apply integral_congr_ae
      apply ae_of_all
      intro z
      by_cases h0 : g z = 0
      · simp [h0,zero_mul]
      · dsimp only
        rw [poissonFamilyL2_covariance_test_eq_integral P X Xc hX hc c z R ρ ε hR hρ hε hpin
          V hV hmean hU hcov hlim (hg (subset_closure h0)) f hf]
    let _ := hX.1
    rw [dirichletResidualL2,covariance_L2_sub_left,
      covariance_comm,
      covariance_comm (poissonTestIntegralL2 P c ρ V hV f),
      poissonTestIntegralL2_covariance_integral_eq_test,sub_self]
  let _ := hX.1
  erw [covariance_L2_sub_right,
    dirichletResidualL2_test_covariance P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hlim f g hf,
    dirichletResidualL2_harmonic_covariance_zero,
    sub_zero]

/-- The residual test evaluations are centered. -/
theorem dirichletResidualL2_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) :
    (∫ ω, dirichletResidualL2 P X Xc hX hc c R ρ hR V hV f ω ∂P) = 0 := by
  let _ := hX.1
  rw [dirichletResidualL2, integral_eq_inner_one, inner_sub_left, ← integral_eq_inner_one,
    ← integral_eq_inner_one,
    integral_congr_ae (exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f),
    exteriorPinnedEvaluation_integral_zero P X Xc hX hc R hR f]
  conv_lhs => rhs; equals 0 =>
    apply integral_mean_L2_integral_eq_zero volume _ (integrable_testFn_smul_on_disk c ρ _ hU f hf)
    apply ae_of_all
    intro z
    rw [integral_mean_L2_smul,poissonFamilyL2_integral_zero P c ρ V hV hmean z,mul_zero]
  rw [sub_self]

/-- A single Gaussian L² carrier containing both the harmonic and original test coordinates. -/
def poissonTestFamilyL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P) :
    ({z : ℂ // z ∈ ball c ρ} ⊕ TestFn) → Lp ℝ 2 P :=
  Sum.elim (fun z => poissonFamilyL2 P c ρ V hV z.1)
    (exteriorPinnedTestL2 P X Xc hX hc R hR)

/-- The actual raw collar limits and all test representatives retain joint Gaussianity in L². -/
theorem poissonTestFamilyL2_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R hR ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0)) :
    IsGaussianProcess (fun t => ⇑(poissonTestFamilyL2 P X Xc hX hc c R ρ hR V hV t)) P := by
  /- All harmonic collar limits and pinned test evaluations are jointly Gaussian. -/
  have exteriorPinned_poisson_tests_isGaussianProcess :
      IsGaussianProcess (fun t : {z : ℂ // z ∈ ball c ρ} ⊕ TestFn =>
        Sum.elim (fun z => fun ω => V ω z.1)
          (fun f => (exteriorPinnedEvaluation X Xc R hR · f)) t) P := by
    let _ := hX.1
    let F : ℕ → ({z : ℂ // z ∈ ball c ρ} ⊕ TestFn) → TestFn :=
      fun k => Sum.elim (fun z => canonicalPoissonCollarTest c _ ρ ε hρ hε z.2 k) id
    apply isGaussianProcess_of_eLpNorm_sub (fun k t ω => exteriorPinnedEvaluation X Xc R hR ω (F k t))
      (Sum.elim (fun z => fun ω => V ω z.1)
        (fun f => fun ω => exteriorPinnedEvaluation X Xc R hR ω f))
    · intro k
      simpa only [Function.comp_def] using
        (exteriorPinnedEvaluation_isGaussianProcess P X Xc hX hc R hR).comp_right (F k)
    · intro t
      cases t with
      | inl z => exact hV _ z.2
      | inr f => exact exteriorPinnedEvaluation_memLp X Xc hX hc R hR f
    · intro t
      cases t with
      | inl z => exact hlim _ _
      | inr f =>
        simpa only [F, Sum.elim_inr, id_eq, sub_self, ← Pi.zero_def, eLpNorm_zero] using
          (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  apply (exteriorPinned_poisson_tests_isGaussianProcess).congr
  intro t
  cases t with
  | inl z => exact (poissonFamilyL2_ae_eq P c ρ V hV _ z.2).symm
  | inr f => exact (exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f).symm

/-- The harmonic integral of an interior test stays inside the original Gaussian Hilbert span. -/
theorem poissonTestIntegralL2_mem_gaussianHilbertSpan {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) :
    poissonTestIntegralL2 P c ρ V hV f ∈ gaussianHilbertSpan
      (poissonTestFamilyL2 P X Xc hX hc c R ρ hR V hV) := by
  let _ := hX.1
  apply integral_mem_closedHilbertSubmodule volume _ (Submodule.isClosed_topologicalClosure _) _
    (integrable_testFn_smul_on_disk c ρ _ hU f hf)
  apply ae_of_all
  intro z
  apply Submodule.smul_mem
  by_cases hz : z ∈ ball c ρ
  · exact mem_gaussianHilbertSpan (poissonTestFamilyL2 P X Xc hX hc c R ρ hR V hV) (Sum.inl ⟨z,hz⟩)
  · simp only [poissonFamilyL2,dite_eq_right hz]
    exact Submodule.zero_mem _

/-!
# Completion of the interior Dirichlet field

Compact smooth tests supported inside a disk are dense in its area L² space.
The actual residual of the exterior-pinned field and its Poisson harmonic part
therefore extends to a bounded map on all disk restrictions. Its values retain
the original Gaussian Hilbert span and vanish on exterior tests.
-/

/-- A test's actual disk restriction in area L². -/
def diskTestRestrictionL2 (c : ℂ) (ρ : ℝ) (f : TestFn) :
    Lp ℝ 2 (volume.restrict (ball c ρ)) :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

/-- The disk restriction representative retains the original test. -/
theorem diskTestRestrictionL2_ae_eq (c : ℂ) (ρ : ℝ) (f : TestFn) :
    diskTestRestrictionL2 c ρ f =ᵐ[volume.restrict (ball c ρ)] f := MemLp.coeFn_toLp _

/-- The norm squared of a disk restriction is the literal area integral. -/
theorem diskTestRestrictionL2_norm_sq (c : ℂ) (ρ : ℝ) (f : TestFn) :
    ‖diskTestRestrictionL2 c ρ f‖^2 = ∫ z in ball c ρ, f z^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [diskTestRestrictionL2_ae_eq c ρ f] with z hz
  simp [hz]

/-- Smooth compactly supported tests entirely inside a disk approximate each test restriction. -/
theorem exists_interior_test_restriction_approx (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f : TestFn) :
    ∃ g : ℕ → TestFn, (∀ n, tsupport (g n) ⊆ ball c ρ) ∧
      Tendsto (fun n => diskTestRestrictionL2 c ρ (g n)) atTop (𝓝 (diskTestRestrictionL2 c ρ f)) := by
  let d (j : ℕ) := ρ-ρ/(j+2)
  let b (j : ℕ) := (d j+ρ)/2
  have hd j : 0 < d j ∧ d j < b j ∧ b j < ρ := by
    have hj : 1 < (j : ℝ)+2 := by linarith
    have hp : 0 < ρ/(j+2) := div_pos hρ (by positivity)
    have hq : ρ/(j+2) < ρ := div_lt_self hρ hj
    dsimp only [d,b]
    constructor
    · linarith
    · constructor <;> linarith
  let B (j : ℕ) : ContDiffBump c := ⟨d j,b j,(hd j).1,(hd j).2.1⟩
  let g (j : ℕ) : TestFn := ⟨fun z => B j z*f z,(B j).contDiff.mul f.contDiff,
    (B j).hasCompactSupport.mul_right,subset_univ _⟩
  have hs j : tsupport (g j) ⊆ ball c ρ := by
    exact (tsupport_mul_subset_left).trans (by
      exact (B j).tsupport_eq ▸ closedBall_subset_ball (hd j).2.2)
  refine ⟨g,hs,?_⟩
  have hlim : Tendsto d atTop (𝓝 ρ) := by
    simpa only [d,sub_zero] using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)) :
      Tendsto (fun j : ℕ => ρ-ρ/(j+2)) atTop (𝓝 (ρ-0)))
  let μ := volume.restrict (ball c ρ)
  have hfi : MemLp f 2 μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hv : Tendsto (fun j => ∫ z, (g j z-f z)^2 ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ z, (0 : ℝ) ∂μ) = 0 by simp]
    apply tendsto_integral_of_dominated_convergence (fun z => (f z)^2)
    · fun_prop
    · exact hfi.integrable_sq
    · intro j
      apply ae_of_all
      intro z
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hb : (B j z-1)^2 ≤ 1 := by nlinarith [(B j).nonneg' z,(B j).le_one (x := z)]
      have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (f z))
      change (B j z*f z-f z)^2 ≤ _
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have he : ∀ᶠ j in atTop, ‖z-c‖ < d j := hlim.eventually (Ioi_mem_nhds (mem_ball_iff_norm.mp hz))
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with j hj
      have hB := (B j).one_of_mem_closedBall (mem_closedBall_iff_norm.mpr hj.le)
      change 0 = (B j z*f z-f z)^2
      grind
  have hn : Tendsto (fun j => ‖diskTestRestrictionL2 c ρ (g j)-diskTestRestrictionL2 c ρ f‖^2) atTop (𝓝 0) := by
    convert hv using 1
    funext j
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (diskTestRestrictionL2 c ρ (g j)) _,
      diskTestRestrictionL2_ae_eq c ρ _,diskTestRestrictionL2_ae_eq c ρ f] with z hsub hg hf
    rw [hsub,Pi.sub_apply,hg,hf]
    simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hn
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hh

/-- Compact interior test restrictions are dense in the full disk area L² space. -/
theorem dense_interior_diskTestRestrictions (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    Dense {u : Lp ℝ 2 (volume.restrict (ball c ρ)) |
      ∃ f : TestFn, tsupport f ⊆ ball c ρ ∧ u = diskTestRestrictionL2 c ρ f} := by
  let μ := volume.restrict (ball c ρ)
  have hglobal : Dense {u : Lp ℝ 2 μ | ∃ f : TestFn, u = diskTestRestrictionL2 c ρ f} := by
    apply (Lp.dense_hasCompactSupport_contDiff (by norm_num)).mono
    rintro u ⟨f,he,hf,hc⟩
    let g : TestFn := ⟨f,hc.of_le (by simp),hf,subset_univ _⟩
    refine ⟨g,?_⟩
    apply Lp.ext
    exact he.trans (diskTestRestrictionL2_ae_eq c ρ g).symm
  have hsub : {u : Lp ℝ 2 μ | ∃ f : TestFn, u = diskTestRestrictionL2 c ρ f} ⊆
      closure {u : Lp ℝ 2 μ | ∃ f : TestFn, tsupport f ⊆ ball c ρ ∧ u = diskTestRestrictionL2 c ρ f} := by
    rintro u ⟨f,rfl⟩
    obtain ⟨g,hs,ht⟩ := exists_interior_test_restriction_approx c ρ hρ f
    apply isClosed_closure.mem_of_tendsto ht
    exact Eventually.of_forall (fun n => subset_closure ⟨g n,hs n,rfl⟩)
  simpa using hglobal.mono hsub

/-- Compact tests whose entire support stays inside one disk form a real linear subspace. -/
def diskInteriorTestSpace (c : ℂ) (ρ : ℝ) : Submodule ℝ TestFn where
  carrier := {f | tsupport f ⊆ ball c ρ}
  zero_mem' := by
    change tsupport (0 : ℂ → ℝ) ⊆ ball c ρ
    rw [tsupport_zero]
    exact empty_subset _
  add_mem' := by
    intro f g hf hg
    change tsupport (fun z => f z+g z) ⊆ ball c ρ
    exact (tsupport_add f g).trans (union_subset hf hg)
  smul_mem' := by
    intro a f hf
    change tsupport (fun z => a • f z) ⊆ ball c ρ
    exact (tsupport_smul_subset_right (fun _ : ℂ => a) f).trans hf

/-- Restriction of a global test is linear as a map into disk area L². -/
def diskTestRestrictionLinearMap (c : ℂ) (ρ : ℝ) :
    TestFn →ₗ[ℝ] Lp ℝ 2 (volume.restrict (ball c ρ)) where
  toFun := diskTestRestrictionL2 c ρ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [diskTestRestrictionL2_ae_eq c ρ (f+g), diskTestRestrictionL2_ae_eq c ρ f,
      diskTestRestrictionL2_ae_eq c ρ g,Lp.coeFn_add (diskTestRestrictionL2 c ρ f) (diskTestRestrictionL2 c ρ g)] with z hfg hf hg ha
    rw [hfg,ha,Pi.add_apply,hf,hg]
    rfl
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [diskTestRestrictionL2_ae_eq c ρ (a • f), diskTestRestrictionL2_ae_eq c ρ f,
      Lp.coeFn_smul a (diskTestRestrictionL2 c ρ f)] with z haf hf ha
    simp only [RingHom.id_apply]
    rw [haf,ha,Pi.smul_apply,hf]
    rfl

/-- The interior test embedding into disk area L² has dense range. -/
theorem denseRange_diskInteriorTestRestriction (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    DenseRange ((diskTestRestrictionLinearMap c ρ).comp (diskInteriorTestSpace c ρ).subtype) := by
  have he : range ((diskTestRestrictionLinearMap c ρ).comp (diskInteriorTestSpace c ρ).subtype) =
      {u : Lp ℝ 2 _ | ∃ f : TestFn, tsupport f ⊆ ball c ρ ∧ u = diskTestRestrictionL2 c ρ f} := by
    ext u
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨f.1,f.2,rfl⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨⟨f,hf⟩,rfl⟩
  change Dense _
  exact he ▸ dense_interior_diskTestRestrictions c ρ hρ

/-- The original exterior-pinned test evaluations are linear in their actual L² carrier. -/
def exteriorPinnedTestL2LinearMap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) :
    TestFn →ₗ[ℝ] Lp ℝ 2 P where
  toFun := exteriorPinnedTestL2 P X Xc hX hc R hR
  map_add' f g := by
    apply Lp.ext
    filter_upwards [exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR (f+g),
      exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f,exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR g,
      Lp.coeFn_add (exteriorPinnedTestL2 P X Xc hX hc R hR f) (exteriorPinnedTestL2 P X Xc hX hc R hR g)] with ω hfg hf hg ha
    rw [hfg,ha,Pi.add_apply,hf,hg]
    simp only [exteriorPinnedEvaluation, map_add,FunLike.coe_add,Pi.add_apply]
    rw [integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)]
    ring
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR (a • f),
      exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f,Lp.coeFn_smul a (exteriorPinnedTestL2 P X Xc hX hc R hR f)] with ω haf hf ha
    simp only [RingHom.id_apply]
    rw [haf,ha,Pi.smul_apply,smul_eq_mul,hf]
    simp only [exteriorPinnedEvaluation,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    rw [integral_const_mul]
    ring

/-- Harmonic test integration is linear on the interior test subspace. -/
def poissonInteriorTestIntegralLinearMap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ : ℝ) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ)) :
    diskInteriorTestSpace c ρ →ₗ[ℝ] Lp ℝ 2 P where
  toFun := fun f => poissonTestIntegralL2 P c ρ V hV f.1
  map_add' f g := by
    simp only [poissonTestIntegralL2,Submodule.coe_add,FunLike.coe_add,Pi.add_apply,add_smul]
    exact integral_add (integrable_testFn_smul_on_disk c ρ _ hU f.1 f.2)
      (integrable_testFn_smul_on_disk c ρ _ hU g.1 g.2)
  map_smul' a f := by
    simp only [poissonTestIntegralL2,Submodule.coe_smul,FunLike.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [← integral_smul a]
    simp only [smul_smul]

/-- The actual interior residual is a linear map, before restriction completion. -/
def dirichletInteriorResidualLinearMap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ)) :
    diskInteriorTestSpace c ρ →ₗ[ℝ] Lp ℝ 2 P :=
  (exteriorPinnedTestL2LinearMap P X Xc hX hc R hR).comp (diskInteriorTestSpace c ρ).subtype-
    poissonInteriorTestIntegralLinearMap P c ρ V hV hU

/-- The genuine residual map completed to all disk area L² restrictions. -/
def dirichletCompletedL2Map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ)) :
    Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P :=
  (dirichletInteriorResidualLinearMap P X Xc hX hc c R ρ hR V hV hU).extendOfNorm
    ((diskTestRestrictionLinearMap c ρ).comp (diskInteriorTestSpace c ρ).subtype)

/-- An explicit finite residual completion bound from the genuine Green disk energy. -/
def diskGreenCompletionConstant (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) : ℝ :=
  Real.sqrt ((∫ p : ℂ × ℂ, ‖diskGreenKernel c ρ hρ p.1 p.2‖^2
    ∂((volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))))^(1/2 : ℝ))

/-- The actual interior residual map is bounded by the area L² norm of its test restriction. -/
theorem dirichletInteriorResidualLinearMap_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f : diskInteriorTestSpace c ρ) :
    ‖dirichletInteriorResidualLinearMap P X Xc hX hc c R ρ (by linarith) V hV hU f‖ ≤
      diskGreenCompletionConstant c ρ hρ*‖diskTestRestrictionL2 c ρ f.1‖ := by
  let K := (∫ p : ℂ × ℂ, ‖diskGreenKernel c ρ hρ p.1 p.2‖^2
    ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ)))^(1/2 : ℝ)
  /- The interior residual has the actual bounded Green L² estimate required for completion. -/
  have h :
      ‖dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV f.1‖^2 ≤
        (∫ p : ℂ × ℂ, ‖diskGreenKernel c ρ hρ p.1 p.2‖^2
          ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ)))^(1/2 : ℝ)*
        (∫ z in ball c ρ, ‖f.1 z‖^2) := by
    have dirichletResidualL2_norm_sq :
        ‖dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV f.1‖^2 = diskGreenCovariance c ρ hρ f.1 f.1 := by
      let _ := hX.1
      have h := dirichletResidualL2_covariance P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim f.1 f.1 f.2 f.2
      rw [covariance_L2_eq,dirichletResidualL2_integral_zero P X Xc hX hc c R ρ (by linarith) V hV hmean hU f.1 f.2,
        zero_mul,sub_zero,real_inner_self_eq_norm_sq] at h
      exact h
    exact dirichletResidualL2_norm_sq ▸ (le_abs_self _).trans (abs_diskGreenCovariance_self_le_diskL2 c ρ hρ f.1)
  conv at h => rhs; rhs; equals ‖diskTestRestrictionL2 c ρ f.1‖^2 =>
    simp [diskTestRestrictionL2_norm_sq, Real.norm_eq_abs, sq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)]
  exact h

/-- The bounded completion equals the actual residual on every compact interior test. -/
theorem dirichletCompletedL2Map_apply_interior {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) :
    dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU (diskTestRestrictionL2 c ρ f) =
      dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV f := LinearMap.extendOfNorm_eq (f := dirichletInteriorResidualLinearMap P X Xc hX hc c R ρ (by linarith) V hV hU)
    (e := (diskTestRestrictionLinearMap c ρ).comp (diskInteriorTestSpace c ρ).subtype)
    (denseRange_diskInteriorTestRestriction c ρ hρ)
    ⟨diskGreenCompletionConstant c ρ hρ,fun f => dirichletInteriorResidualLinearMap_bound
      P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim f⟩ ⟨f,hf⟩

/-- The full disk completion stays in the original closed Gaussian Hilbert span. -/
theorem dirichletCompletedL2Map_mem_gaussianHilbertSpan {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (u : Lp ℝ 2 (volume.restrict (ball c ρ))) :
    dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU u ∈
      gaussianHilbertSpan (poissonTestFamilyL2 P X Xc hX hc c R ρ (by linarith) V hV) := by
  let _ := hX.1
  refine (denseRange_diskInteriorTestRestriction c ρ hρ).induction ?_ ?_ u
  · have dirichletResidualL2_mem_gaussianHilbertSpan (hR : 0 < R) (V : Ω → ℂ → ℝ)
        (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
        (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ)) (f : TestFn)
        (hf : tsupport f ⊆ ball c ρ) :
        dirichletResidualL2 P X Xc hX hc c R ρ hR V hV f ∈ gaussianHilbertSpan
          (poissonTestFamilyL2 P X Xc hX hc c R ρ hR V hV) := Submodule.sub_mem _ (mem_gaussianHilbertSpan _ (Sum.inr f))
      (poissonTestIntegralL2_mem_gaussianHilbertSpan P X Xc hX hc c R ρ hR V hV hU f hf)
    rintro _ ⟨f,rfl⟩
    change dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU
      (diskTestRestrictionL2 c ρ f.1) ∈ _
    rw [dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin
      V hV hmean hU hcov hlim f.1 f.2]
    exact dirichletResidualL2_mem_gaussianHilbertSpan (by linarith) V hV hU _ f.2
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU).continuous

/-- A complete disk map is centered whenever its values on the dense interior tests are centered. -/
theorem integral_completed_disk_map_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P)
    (hT : ∀ f : TestFn, tsupport f ⊆ ball c ρ → (∫ ω, T (diskTestRestrictionL2 c ρ f) ω ∂P) = 0)
    (u : Lp ℝ 2 (volume.restrict (ball c ρ))) : (∫ ω, T u ω ∂P) = 0 := by
  refine (denseRange_diskInteriorTestRestriction c ρ hρ).induction ?_ ?_ u
  · rintro _ ⟨f,rfl⟩
    exact hT _ f.2
  · simp_rw [integral_eq_inner_one]
    exact isClosed_eq ((T.continuous).inner continuous_const) continuous_const

/-!
# Global Dirichlet covariance and independence

The disk area L² completion retains exact Green covariance on all global tests.
Density extends the mixed covariance with the given exterior-pinned realization,
so its global complement and all exterior test evaluations are orthogonal.
The jointly Gaussian Hilbert span turns these identities into independence.
-/

/-- Restriction preserves test subtraction. -/
theorem diskTestRestrictionL2_sub (c : ℂ) (ρ : ℝ) (f g : TestFn) :
    diskTestRestrictionL2 c ρ (f-g) = diskTestRestrictionL2 c ρ f-diskTestRestrictionL2 c ρ g :=
  (diskTestRestrictionLinearMap c ρ).map_sub f g

/-- Green pairing is linear under subtraction of the first test. -/
theorem diskGreenCovariance_sub_left (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g h : TestFn) :
    diskGreenCovariance c ρ hρ (f-g) h =
      diskGreenCovariance c ρ hρ f h-diskGreenCovariance c ρ hρ g h := by
  rw [sub_eq_add_neg,diskGreenCovariance_add_left,← neg_one_smul ℝ g,
    diskGreenCovariance_smul_left]
  ring

/-- The Green energy bound in norms of actual disk restrictions. -/
theorem abs_diskGreenCovariance_le_restriction_norms (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g : TestFn) :
    |diskGreenCovariance c ρ hρ f g| ≤
      diskGreenCompletionConstant c ρ hρ^2*‖diskTestRestrictionL2 c ρ f‖*‖diskTestRestrictionL2 c ρ g‖ := by
  have h := abs_diskGreenCovariance_le_diskL2 c ρ hρ f g
  conv at h => rhs; rhs; lhs; lhs; equals ‖diskTestRestrictionL2 c ρ f‖^2 =>
    simp [diskTestRestrictionL2_norm_sq, Real.norm_eq_abs, sq_abs]
  conv at h => rhs; rhs; lhs; rhs; equals ‖diskTestRestrictionL2 c ρ g‖^2 =>
    simp [diskTestRestrictionL2_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← mul_pow,
    ← Real.sqrt_eq_rpow ((‖diskTestRestrictionL2 c ρ f‖*‖diskTestRestrictionL2 c ρ g‖)^2),
    Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h
  conv_rhs => lhs; lhs; equals (∫ p : ℂ × ℂ, ‖diskGreenKernel c ρ hρ p.1 p.2‖^2
    ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ)))^(1/2 : ℝ) =>
    apply Real.sq_sqrt
    exact Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _
  rw [mul_assoc]
  exact h

/-- Literal Green pairings converge under L² convergence of one disk restriction. -/
theorem tendsto_diskGreenCovariance_of_restriction_left (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (f : ℕ → TestFn) (g h : TestFn)
    (hf : Tendsto (fun n => diskTestRestrictionL2 c ρ (f n)) atTop
      (𝓝 (diskTestRestrictionL2 c ρ g))) :
    Tendsto (fun n => diskGreenCovariance c ρ hρ (f n) h) atTop (𝓝 (diskGreenCovariance c ρ hρ g h)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : Tendsto (fun n => diskGreenCompletionConstant c ρ hρ^2*
      ‖diskTestRestrictionL2 c ρ (f n)-diskTestRestrictionL2 c ρ g‖*
        ‖diskTestRestrictionL2 c ρ h‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hf)).mul tendsto_const_nhds
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  rw [Real.norm_eq_abs,← diskGreenCovariance_sub_left]
  exact abs_diskGreenCovariance_le_restriction_norms c ρ hρ _ h

/-- A completed map retains every global mixed Green covariance from its dense interior tests. -/
theorem completed_disk_map_test_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P)
    (W : Lp ℝ 2 P) (g : TestFn)
    (hT : ∀ f : TestFn, tsupport f ⊆ ball c ρ →
      covariance (T (diskTestRestrictionL2 c ρ f)) W P = diskGreenCovariance c ρ hρ f g)
    (f : TestFn) : covariance (T (diskTestRestrictionL2 c ρ f)) W P =
      diskGreenCovariance c ρ hρ f g := by
  obtain ⟨a,ha,ht⟩ := exists_interior_test_restriction_approx c ρ hρ f
  exact tendsto_nhds_unique (tendsto_covariance_of_tendsto_L2 (T.continuous.tendsto _ |>.comp ht)
    (tendsto_const_nhds (x := W))) ((tendsto_diskGreenCovariance_of_restriction_left c ρ hρ a f g ht).congr (fun n => (hT (a n) (ha n)).symm))

/-- Green covariance between completed restrictions extends from the dense interior pairs. -/
theorem completed_disk_map_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P)
    (hT : ∀ f g : TestFn, tsupport f ⊆ ball c ρ → tsupport g ⊆ ball c ρ →
      covariance (T (diskTestRestrictionL2 c ρ f)) (T (diskTestRestrictionL2 c ρ g)) P =
        diskGreenCovariance c ρ hρ f g)
    (f g : TestFn) : covariance (T (diskTestRestrictionL2 c ρ f))
      (T (diskTestRestrictionL2 c ρ g)) P = diskGreenCovariance c ρ hρ f g := by
  have hfirst : ∀ f g : TestFn, tsupport g ⊆ ball c ρ →
      covariance (T (diskTestRestrictionL2 c ρ f)) (T (diskTestRestrictionL2 c ρ g)) P =
        diskGreenCovariance c ρ hρ f g := by
    intro f g hg
    exact completed_disk_map_test_covariance P c ρ hρ T _ g
      (fun a ha => hT a g ha hg) f
  rw [covariance_comm, diskGreenCovariance_symm c ρ hρ f g]
  exact completed_disk_map_test_covariance P c ρ hρ T _ f
    (fun a ha => by rw [covariance_comm,diskGreenCovariance_symm]; exact hfirst f a ha) g

/-- The actual completed field has the exact Green covariance with every global pinned test. -/
theorem dirichletCompletedL2Map_test_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f g : TestFn) : covariance (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU (diskTestRestrictionL2 c ρ f))
      (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) P = diskGreenCovariance c ρ hρ f g := by
  let _ := hX.1
  apply completed_disk_map_test_covariance P c ρ hρ (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU) (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) g _ f
  intro a ha
  exact dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim a ha ▸ dirichletResidualL2_test_covariance P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hlim a g ha

/-- The actual globally restricted Dirichlet family has the literal Green covariance
`DOZZ.diskGreenCovariance`. -/
theorem dirichletCompletedL2Map_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f g : TestFn) : covariance (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU (diskTestRestrictionL2 c ρ f))
      (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU (diskTestRestrictionL2 c ρ g)) P = diskGreenCovariance c ρ hρ f g := by
  let _ := hX.1
  apply completed_disk_map_covariance P c ρ hρ (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU) _ f g
  intro a b ha hb
  rw [dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim a ha,
    dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim b hb]
  exact dirichletResidualL2_covariance P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim a b ha hb

/-- Every actual completed disk variable is centered. -/
theorem dirichletCompletedL2Map_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (u : Lp ℝ 2 (volume.restrict (ball c ρ))) :
    (∫ ω, dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU u ω ∂P) = 0 := by
  let _ := hX.1
  apply integral_completed_disk_map_eq_zero P c ρ hρ (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU) _ u
  intro f hf
  exact dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim f hf ▸ dirichletResidualL2_integral_zero P X Xc hX hc c R ρ (by linarith) V hV hmean hU f hf

/-- Every completed Dirichlet test is orthogonal to every exterior pinned test. -/
theorem dirichletCompletedL2Map_exterior_covariance_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f g : TestFn) (hg : tsupport g ⊆ (closedBall c ρ)ᶜ) :
    covariance (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU (diskTestRestrictionL2 c ρ f)) (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) g) P = 0 := by
  rw [dirichletCompletedL2Map_test_covariance P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim]
  /- Exterior test restrictions have zero Green covariance with every global test. -/
  rw [diskGreenCovariance_symm]
  apply diskGreenCovariance_eq_zero_of_eqOn_zero
  intro z hz
  by_contra hne
  exact hg (subset_closure hne) (ball_subset_closedBall hz)

end DOZZ.Proofs
