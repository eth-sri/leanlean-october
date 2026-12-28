module

public import DOZZ.GFF.Energy
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.GaussianClosure
import DOZZ.GFF.AnnularEnergyConvergence
import DOZZ.GFF.Potential
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import DOZZ.GFFStructure.AnnularCircleEnergy
import DOZZ.GFFStructure.CirclePotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFF.RadialEnergy
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.Construction.BarrierCauchyCompatibility
public import DOZZ.GMC.FieldChaosConstantTrickConcave
import DOZZ.GMC.FiniteGaussianExponentialIntegrability
import DOZZ.GMC.FiniteGaussianTilt
import DOZZ.GMC.FieldGaussianCommonScalar
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.FieldChaosConstantTrick
import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Continuity
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import DOZZ.GMC.Moments.GaussianFDD

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

/-- The extended pinned energy is symmetric on compactly supported continuous densities. -/
theorem densityEnergy_comm {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    densityEnergy f g = densityEnergy g f := by
  have hi := integrable_densityEnergy hf hg hsf hsg
  unfold densityEnergy
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  exact (integral_integral_swap hi).trans (Eq.trans (by
grind [gffKernel_comm]) (integral_prod _ (integrable_densityEnergy hg hf hsg hsf)).symm)

/-- Subtraction in the second density slot is compatible with pinned energy. -/
theorem densityEnergy_sub_right {f g h : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (hsh : HasCompactSupport h) :
    densityEnergy f (fun z => g z - h z) = densityEnergy f g - densityEnergy f h := by
  unfold densityEnergy
  exact Eq.trans (by ring_nf) (integral_sub (integrable_densityEnergy hf hg hsf hsg) (integrable_densityEnergy hf hh hsf hsh))

/-- The energy of a difference expands by polarization. -/
theorem densityEnergy_sub_self_eq {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    densityEnergy (fun z => f z - g z) (fun z => f z - g z) =
      densityEnergy f f - 2 * densityEnergy f g + densityEnergy g g := by
  have hright₁ := densityEnergy_sub_right hf hf hg hsf hsf hsg
  have hright₂ := densityEnergy_sub_right hg hf hg hsg hsf hsg
  have hcomm := densityEnergy_comm hf hg hsf hsg
  calc
    _ =
        densityEnergy f (fun z => f z - g z) -
          densityEnergy g  fun z => f z - g z  :=   by
      have hh :=  hf.sub hg 
      have hsh :=  hsf.sub hsg 
      unfold densityEnergy
      exact Eq.trans (by grind) (integral_sub (integrable_densityEnergy hf hh hsf hsh) (integrable_densityEnergy hg hh hsg hsh))  
    _ =  densityEnergy f f - densityEnergy f g  -
          (densityEnergy g f - densityEnergy g g) := by grind
    _ = _ := by
      grind

/-- The pinned energy of a continuous compactly supported density is nonnegative. -/
theorem densityEnergy_self_nonneg {f : ℂ → ℝ} (hf : Continuous f)
    (hsf : HasCompactSupport f) : 0 ≤ densityEnergy f f := by
  obtain ⟨R, hR, hRsup⟩ := hsf.isBounded.exists_pos_norm_le
  let ε : ℕ → ℝ := fun n => 1 / (n + 2)
  have hε n : 0 < ε n := by positivity
  choose g hgs hge using fun n => exists_testFn_uniform_approx hf hR (closure_minimal (by
                                                                    intro z hz
                                                                    have hz'  := subset_tsupport f hz
                                                                    simp_all) isClosed_closedBall) (hε n)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    grind
  obtain ⟨M, hM⟩ := hsf.exists_bound_of_continuous hf
  have hM0  := (norm_nonneg _).trans (hM 0)
  have hbound n z : |g n z| ≤ M + 1 := by
    have hε1 : ε n ≤ 1 := by
      bound
    have hfM : |f z| ≤ M := by simp_all
    grind
  have hpoint z : Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hεlim)
      (by simpa using tendsto_const_nhds.add hεlim)
    · intro n
      grind
    · intro n
      grind
  have hnon n : 0 ≤ densityEnergy (g n) (g n) := by
    grind [densityEnergy_testFn, DOZZ.gffCov_self_nonneg]
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_densityEnergy_of_common_support (by linarith) (by linarith) (fun n => (g n).continuous.measurable) (fun n => (subset_tsupport _).trans (hgs n)) hbound hpoint)
  assumption

variable {Ω Ω' S : Type*} (x : ℂ) {ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace S] (P : Measure Ω) {P' : Measure Ω'} (ν : Measure S) {U : Set ℂ}
  [IsProbabilityMeasure P'] {X : Ω → Distr} [IsProbabilityMeasure ν] (a : ℝ) {dens : ℂ → ℝ}
  {m : ℕ} (hX : IsEquatorGFF P X) (r : ℝ) (f : TestFn) {M : Ω → Measure ℂ} {ε₀ : ℝ}
  {weight : Fin m → S → ℝ} (γ : ℝ) {Y : Ω → ℝ → ℂ → ℝ} {N : Ω → Measure ℂ} (g : TestFn)
  (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hweight : ∀ j, Measurable (weight j))

/-- Every circle energy gap `DOZZ.circleEnergyGap` is nonnegative. -/
theorem circleEnergyGap_nonneg :
    0 ≤ circleEnergyGap x r f := by
  let a : ℕ → ℂ → ℝ := (circleAnnularDensity x r)
  let kσ (z : ℂ) := ∫ w, gffKernel z w ∂circleMeasure x r
  have hsubnon n  :=
    densityEnergy_self_nonneg (f.continuous.sub (continuous_circleAnnularDensity x r n))
      (f.hasCompactSupport.sub (hasCompactSupport_circleAnnularDensity x r n))
  have hgaplim : Tendsto (fun n => _ +
      densityEnergy (a n) (a n)) atTop
      (𝓝 (densityEnergy f f - 2 * circleCross x r f + circleSelfEnergy x r)) := (tendsto_const_nhds.sub ((show Tendsto _ atTop
      _ by
      apply (show Tendsto (fun n => densityEnergy (a n) f) atTop
          _ by
          apply (show Tendsto
      (fun n => ∫ z, a n z * (∫ w, gffKernel z w * f w)) atTop
      _ by
              have h := tendsto_integral_circleAnnular_mul x r (continuous_testKernelPotential f)
              have htarget  := (circleCross_eq_integral_testKernel x r f).symm
              grind).congr'
          filter_upwards with n
          rw [densityEnergy, Measure.volume_eq_prod]
          calc
            _ =
                ∫ z, ∫ w, a n z * gffKernel z w * f w := by
              congr 1
              funext z
              rw [← integral_const_mul]
              ring_nf
            _ = _ := (integral_prod _ (integrable_densityEnergy
                                                  (continuous_circleAnnularDensity x r n) f.continuous
                                                  (hasCompactSupport_circleAnnularDensity x r n) f.hasCompactSupport)).symm).congr'
      filter_upwards with n
      exact densityEnergy_comm (continuous_circleAnnularDensity x r n) f.continuous
        (hasCompactSupport_circleAnnularDensity x r n) f.hasCompactSupport).const_mul 2)).add (by
      have h := ((show Tendsto (fun n => densityCircleGap x r (a n)) atTop (𝓝 0) by have hb : Tendsto (fun n : ℕ => 5 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
                                                                                      convert (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).comp
                                                                                        (tendsto_add_atTop_nat 2) using 1
                                                                                      grind
                                                                                    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hb.neg) hb
                                                                                    · intro n
                                                                                      grind [abs_densityCircleGap_circleAnnular_le]
                                                                                    · intro n
                                                                                      grind [abs_densityCircleGap_circleAnnular_le]).add ((show Tendsto (fun n => ∫ z, a n z * kσ z) atTop
        (𝓝 (circleSelfEnergy x r)) by exact tendsto_integral_circleAnnular_mul x r (continuous_circleKernelPotential x r)).const_mul 2)).sub_const (circleSelfEnergy x r)
      grind [densityCircleGap])
  have hlim : Tendsto
      (fun n => densityEnergy (fun z => f z - a n z) fun z => f z - a n z) atTop
      (𝓝 (circleEnergyGap x r f)) := by
    have hgap : densityEnergy f f - 2 * circleCross x r f + circleSelfEnergy x r =
        circleEnergyGap x r f := by
      rw [densityEnergy_testFn]
      rfl
    grind [densityEnergy_sub_self_eq, f.continuous, continuous_circleAnnularDensity, f.hasCompactSupport, hasCompactSupport_circleAnnularDensity]
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  assumption

/-- Scaling both covariance arguments scales their covariance by the square. -/
theorem gffCov_smul_self :
    gffCov (a • f) (a • g) = a ^ 2 * gffCov f g := by
  rw [← inner_equatorKernelLimitMap_eq_gffCov, ← inner_equatorKernelLimitMap_eq_gffCov, map_smul, map_smul, inner_smul_left, inner_smul_right]
  grind [starRingEnd_apply, star_trivial]

/-- The covariance form expands on sums. -/
theorem gffCov_sub_self :
    gffCov (f - g) (f - g) = gffCov f f - 2 * gffCov f g + gffCov g g := by
  rw [show f - g = f +  -g  by
    rfl, gffCov_add_self]
  have hleft : gffCov f (-g) = -gffCov f g := by
    simp [← inner_equatorKernelLimitMap_eq_gffCov]
  have hdiag : gffCov (-g) (-g) = gffCov g g := by
    simp [← inner_equatorKernelLimitMap_eq_gffCov]
  grind

/-- The cross energy is linear in a test. -/
theorem circleCross_add :
    circleCross x r (f + g) = circleCross x r f + circleCross x r g := by
  let k (z : ℂ) := ∫ w, gffKernel z w ∂circleMeasure x r
  have hk : Continuous k := continuous_circleKernelPotential ..
  have hfi : Integrable  fun z => f z * _  :=
    (f.continuous.mul hk).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hgi : Integrable  fun z => g z * _  :=
    (g.continuous.mul hk).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
  unfold circleCross
  rw [show (fun z => (f + g) z *  ∫ w, gffKernel z w ∂circleMeasure x r ) =
       fun z => f z *  ∫ w, gffKernel z w ∂circleMeasure x r  +
        g z *  ∫ w, gffKernel z w ∂circleMeasure x r   by grind, integral_add hfi hgi]

/-- The cross energy is homogeneous in a test. -/
theorem circleCross_smul :
    circleCross x r (a • f) = a * circleCross x r f := by
  let k (z : ℂ) := ∫ w, gffKernel z w ∂circleMeasure x r
  unfold circleCross
  rw [show (fun z => (a • f) z * k z) = fun z => a * (f z * k z) by
      funext z
      simp
      ring, integral_const_mul]

/-- The midpoint gap identity isolates the covariance energy of the difference. -/
theorem circleEnergyGap_midpoint :
    circleEnergyGap x r ((1 / 2 : ℝ) • (f + g)) =
      (circleEnergyGap x r f + circleEnergyGap x r g) / 2 -
        gffCov (f - g) (f - g) / 4 := by
  grind [circleEnergyGap, gffCov_smul_self, circleCross_smul, circleCross_add, gffCov_add_self, gffCov_sub_self]

/-- The covariance energy of a difference is controlled by the two circle gaps. -/
theorem gffCov_sub_le_circleEnergyGaps :
    gffCov (f - g) (f - g) ≤
      2 * (circleEnergyGap x r f + circleEnergyGap x r g) := by
  have h := circleEnergyGap_nonneg x r ((1 / 2 : ℝ) • (f + g))
  grind [circleEnergyGap_midpoint]

/-- The L² covariance energy of two test evaluations is their covariance energy `DOZZ.gffCov`. -/
theorem equatorGFF_testL2_sub_norm_sq [IsProbabilityMeasure P] :
    ‖(equatorGFF_test_memLp X hX f).toLp (fun ω => X ω f) -
      (equatorGFF_test_memLp X hX g).toLp (fun ω => X ω g)‖ ^ 2 =
        gffCov (f - g) (f - g) := by
  let Uf := (equatorGFF_test_memLp X hX f).toLp fun ω => X ω f
  let Ug := (equatorGFF_test_memLp X hX g).toLp fun ω => X ω g
  have hsubAE  := Lp.coeFn_sub Uf Ug
  have hdiff : (fun ω => Uf ω - Ug ω) =ᵐ[P]  fun ω => X ω (f - g)  := by
    filter_upwards [(equatorGFF_test_memLp X hX f).coeFn_toLp,
      (equatorGFF_test_memLp X hX g).coeFn_toLp] with ω hf hg
    grind
  have hae  :=
    hsubAE.trans hdiff
  have hinner := covariance_L2_eq (Uf - Ug) (Uf - Ug)
  rw [show  ∫ ω, (Uf - Ug) ω ∂P  = 0 by
      rw [integral_congr_ae hae]
      exact equatorGFF_test_integral X hX _, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hinner
  exact ((show ‖Uf - Ug‖ ^ 2 =
      covariance _ _ P by grind).trans (covariance_congr_ae
 
 
Filter.EventuallyEq.rfl hsubAE)).trans (((covariance_congr_ae hae hdiff).trans (by rw [← covariance_self (equatorGFF_test_memLp X hX (f - g)).aemeasurable])).trans (equatorGFF_test_variance X hX _))

/-- Any sequence of smooth tests with vanishing circle gap is Cauchy in the given GFF's L². -/
theorem equatorGFF_testL2_cauchy_of_circleEnergyGap [IsProbabilityMeasure P] {f : ℕ → TestFn} (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    CauchySeq (fun n => (equatorGFF_test_memLp X hX (f n)).toLp
      (fun ω => X ω (f n))) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hδ : 0 <  ε ^ 2 / 8  := by positivity
  obtain ⟨N, hN⟩ :=  eventually_atTop.mp (hf.eventually (gt_mem_nhds hδ)) 
  refine ⟨N, fun m hm n hn => ?_⟩
  have hqm := hN m hm
  have hqn := hN n hn
  have hnorm := equatorGFF_testL2_sub_norm_sq _ hX (f m) (f n)
  have hbound := gffCov_sub_le_circleEnergyGaps x r (f m) (f n)
  simpa only [dist_eq_norm] using  by nlinarith

/-- Countable version of the weighted union bound. It lets one sum all omitted integer
barriers even though the final cutoff only activates a finite initial segment. -/
theorem lintegral_mul_indicator_exists_le_tsum [Countable ι] (w : Ω → ℝ≥0∞) (bad : ι → Ω → Prop) (hbadMeas : ∀ i, AEMeasurable (fun ω => w ω *
      Set.indicator {ω | bad i ω} (fun _ => (1 : ℝ≥0∞)) ω) P) :
    ∫⁻ ω, w ω * Set.indicator {ω | ∃ i, bad i ω}
        (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      ∑' i, ∫⁻ ω, w ω * Set.indicator {ω | bad i ω}
        (fun _ => 1) ω ∂P := by
  calc
    _ ≤
      ∫⁻ ω, ∑' i, w ω * Set.indicator {ω | bad i ω}
          (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
            apply lintegral_mono
            intro ω
            by_cases hbad : ∃ i, bad i ω
            · obtain ⟨i, hi⟩ := hbad
              have hterm : w ω * Set.indicator {ω | bad i ω}
                  (fun _ => (1 : ℝ≥0∞)) ω = w ω := by simp [hi]
              have hexists : ∃ j, bad j ω := ⟨i, hi⟩
              exact Eq.trans_le (by simp [hexists]) (hterm.symm.trans_le (ENNReal.le_tsum
(f := fun j => w ω * Set.indicator {ω | bad j ω}
..) i))
            · simp [hbad]
    _ = _ := by
            rw [lintegral_tsum hbadMeas]

/-- The integrated cost of all omitted integer barriers tends to zero as the finite truncation
level grows. -/
theorem tendsto_compatible_mixed_double_root_barrier_tail_sum {g : ℝ} (hga : g < a) :
    Tendsto
      (fun N  => ∑' k ,
        ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * (k + N : ℕ) / 16))))
      atTop (𝓝 0) := by
  let c  := (a - g) ^ 2 / 16
  have htail := ENNReal.tendsto_sum_nat_add _ (show Summable  fun k : ℕ => Real.exp (-c * (k : ℝ))  by
      apply (show Summable  fun k : ℕ => Real.exp (-((a - g) ^ 2 * (k : ℝ) / 16))  by
          let c  := (a - g) ^ 2 / 16
          rw [← show (fun k : ℕ => Real.exp (-c * (k : ℝ))) =
              fun k : ℕ => Real.exp _ by
              funext k
              grind]
          have hc : 0 < c :=  by positivity 
          have hratio1 : Real.exp (-c) < 1 := by
            simp_all
          have hgeom := summable_geometric_of_lt_one (Real.exp_nonneg _) hratio1
          have hfun : (fun k : ℕ => Real.exp (-c * (k : ℝ))) =
              fun k => Real.exp (-c) ^ k := by
            funext k
            rw [show -c * (k : ℝ) = (k : ℝ) *  -c  by ring, Real.exp_nat_mul]
          grind).congr
      grind).tsum_ofReal_ne_top
  grind

/-- The thick-point event through log scale `r`: every integer coarse field scale between `k₀`
and the current cutoff scale stays below the linear barrier. -/
def admissibleGrowingBarrierSet {Ω : Type*}
    (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (k₀ : ℕ) (r : ℝ) : Set (Ω × ℂ) :=
  {q | ∀ k : ℕ, k₀ ≤ k → (k : ℝ) ≤ r →
    Y q.1 (Real.exp (-(k : ℝ))) q.2 ≤ a * (k : ℝ)}

include hY

/-- The growing-barrier event is jointly measurable in the sample and spatial point. -/
theorem admissibleGrowingBarrierSet_measurable (k₀ : ℕ) :
    MeasurableSet (admissibleGrowingBarrierSet Y a k₀ r) := by
  classical
  let B : ℕ → Set (Ω × ℂ) := fun k =>
    if hk : k₀ ≤ k ∧ k ≤ r then
      {q | Y q.1 (Real.exp (-k)) q.2 ≤ a * k}
    else Set.univ
  rw [show admissibleGrowingBarrierSet Y a k₀ r = ⋂ k, B k by aesop]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k₀ ≤ k ∧ (k : ℝ) ≤ r
  · have hset : MeasurableSet
        {q : Ω × ℂ | Y q.1 (Real.exp (-(k : ℝ))) q.2 ≤ a * (k : ℝ)} :=
      measurableSet_le (hY.measurableAtScale _) measurable_const
    measurability
  simp [B, hk]

/-- Every admissible Gaussian regularization is defined over a probability measure. -/
theorem admissibleLogRegularization_isProbabilityMeasure :
    IsProbabilityMeasure P := (hY.gaussian 1 (fun _ => (ε₀ / 2, 0)) (by
                            grind [hY.cutoffPositive])).1

/-- At each regularization scale, the variance is measurable in the spatial coordinate. -/
theorem admissibleLogRegularization_variance_measurable [IsProbabilityMeasure P] (ε : ℝ) :
    Measurable  fun x => gaussianVariance P  fun ω => Y ω ε x   := by
  have hvar : Measurable  fun x  => ∫ ω, Y ω ε x ^ 2 ∂P  :=
    (((hY.measurableAtScale ε).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  rw [show (fun x  => gaussianVariance ..) =
      fun x => ∫ ω, Y ω ε x ^ 2 ∂P by
      funext x
      grind [gaussianVariance, gaussianCovariance]]
  assumption

omit hY

include hX

/-- Equivalent circle-average witnesses give the same regularized random measure a.e. -/
theorem regularizedGMC_ae_eq_of_circleAverage {Xc Yc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (hYc : IsCircleAverage P X Yc) :
    ∀ᵐ ω ∂P, regularizedGMC P Xc γ r ω = regularizedGMC P Yc γ r ω := by
  classical
  let _ := hX.1
  have hcoord (x : ℂ) : _ =ᵐ[P] _ :=
    circleAverage_ae_eq X Xc Yc hX hXc hYc x r
  have hEvent : MeasurableSet {q : ℂ × Ω | Xc q.2 q.1 r = Yc q.2 q.1 r} := by
    apply measurableSet_eq_fun
    · exact (hXc.1 r).comp measurable_swap
    · exact (hYc.1 r).comp measurable_swap
  have hIter : ∀ᵐ x ∂volume, ∀ᵐ ω ∂P, _ = _ :=
    ae_of_all _ hcoord
  have hJoint  :=
    (Measure.ae_ae_comm hEvent).mp hIter
  have hVariance x :
       ∫ ω, Xc ω x r ^ 2 ∂P  = ∫ ω, Yc ω x r ^ 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [hcoord x] with ω hω
    grind
  let dX : Ω × ℂ → ℝ≥0∞ := fun q => ENNReal.ofReal
    (Real.exp (γ * Xc q.1 q.2 r - γ ^ 2 / 2 * ∫ ω, Xc ω q.2 r ^ 2 ∂P) *
      normPlus q.2 ^ (-4 : ℝ))
  let dY : Ω × ℂ → ℝ≥0∞ := fun q => ENNReal.ofReal
    (Real.exp (γ * Yc q.1 q.2 r - γ ^ 2 / 2 * ∫ ω, Yc ω q.2 r ^ 2 ∂P) *
      normPlus q.2 ^ (-4 : ℝ))
  have hDensity : ∀ᵐ ω ∂P, (fun x => dX (ω, x)) =ᵐ[volume]
      fun x => dY (ω, x) := by
    filter_upwards [hJoint] with ω hω
    filter_upwards [hω] with x hx
    simp only [dX, dY]
    simp_all
  filter_upwards [hDensity] with ω hω
  change volume.withDensity (fun x => dX (ω, x)) =
    volume.withDensity fun x => dY (ω, x)
  exact withDensity_congr_ae hω

/-- Two finite random measures with the circle-average GMC convergence property agree a.e. -/
theorem equatorGFF_GMC_unique_ae (hM : IsGMCOf P X γ M) (hN : IsGMCOf P X γ N) :
    ∀ᵐ ω ∂P, M ω = N ω := by
  classical
  obtain ⟨Xc, hXc, hXM⟩ := hM.2
  obtain ⟨Yc, hYc, hYN⟩ := hN.2
  obtain ⟨K, hKcompact, hKU, hKmono, hKcover, hKcofinal, f, hf, hdense⟩ :=
    exists_countable_dense_admissible_tests isOpen_univ
  have hTest nm : (fun ω => ∫ x, f nm x ∂M ω) =ᵐ[P] fun ω => ∫ x, f nm x ∂_ := tendstoInMeasure_ae_unique (by
                                                                                         apply TendstoInMeasure.congr (by
                                                                                             intro r
                                                                                             filter_upwards [regularizedGMC_ae_eq_of_circleAverage P hX r γ hXc hYc]
                                                                                               with ω hω
                                                                                             grind) (by simp) (hXM (f nm))) (hYN _)
  have hAll : ∀ᵐ ω ∂P, ∀ nm : ℕ × ℕ,
      ∫ x, f nm x ∂M ω = ∫ x, f nm x ∂N ω := by
    rw [ae_all_iff]
    assumption
  filter_upwards [hAll] with ω hω
  apply admissible_countable_tests_determine_chart_measures isOpen_univ ?_ ?_ ?_ ?_ hKcompact hKU hKcofinal f ?_ ?_ ?_
  · simp
  · simp
  · intro L hL hLU
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ L)) (hM.1 ω).measure_univ_lt_top
  · intro L hL hLU
    have hfinite := (hN.1 ω).measure_univ_lt_top
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ L)) hfinite
  · grind
  · assumption
  grind

omit hX

/-- A family of cutoff observables that is uniformly Cauchy in L¹ and converges in measure
coordinatewise converges uniformly in L¹ to those specified limits. -/
theorem tendsto_iSup_lintegral_abs_sub_of_uniform_l1_cauchy [IsFiniteMeasure P] (F : ℝ → ι → Ω → ℝ) (G : ι → Ω → ℝ) (hFmeas : ∀ r i, Measurable (F r i)) (hFG : ∀ i, TendstoInMeasure P (fun r => F r i) atTop (G i)) (hCauchy : ∀ ε , 0 < ε → ∃ R , ∀ r ≥ R, ∀ s ≥ R, ∀ i,
      ∫⁻ ω, ENNReal.ofReal |F r i ω - F s i ω| ∂P < ENNReal.ofReal ε) :
    Tendsto (fun r  => ⨆ i,
      ∫⁻ ω, ENNReal.ofReal |F r i ω - G i ω| ∂P) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro δ hδ
  let η : ℝ≥0∞ := min δ 1
  have hηpos  := lt_min hδ one_pos
  have hηtop : η ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have hηeq  := ENNReal.ofReal_toReal hηtop
  have hηrealpos  := ENNReal.toReal_pos hηpos.ne' hηtop
  obtain ⟨R, hR⟩ := hCauchy (η.toReal / 2) (by positivity)
  have hsmall : ENNReal.ofReal (η.toReal / 2) < η := by
    grind [ENNReal.ofReal_lt_ofReal_iff]
  have hEventually : ∀ᶠ r  in atTop,
      (⨆ i, ∫⁻ ω, ENNReal.ofReal |F r i ω - G i ω| ∂P) < δ := by
    filter_upwards [eventually_ge_atTop R] with r hr
    have hbound i :
        ∫⁻ ω, ENNReal.ofReal |F r i ω - G i ω| ∂P ≤
          ENNReal.ofReal (η.toReal / 2) := by
      apply lintegral_abs_sub_limit_le_of_uniform_l1_cauchy _ (fun t => hFmeas ..) (hFG i) R
      intro s hs
      exact (hR r hr s hs i).le
    have hsup  := iSup_le hbound
    grind
  filter_upwards [hEventually] with r hr
  gcongr

/-- The reference mass outside growing closed disks tends to zero. -/
theorem gmcReferenceMeasure_compl_closedBall_tendsto_zero :
    Tendsto (fun n : ℕ => gmcReferenceMeasure (Metric.closedBall 0 n)ᶜ)
      atTop (𝓝 0) := by
  let S (n : ℕ) := (Metric.closedBall (0 : ℂ) n)ᶜ
  have hmeas n : NullMeasurableSet (S n) gmcReferenceMeasure := by
    measurability
  simpa [Function.comp_def, S, show  ⋂ n, S n  = ∅ by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        exact False.elim ((Set.mem_iInter.mp hx n) (by grind [Metric.mem_closedBall.mpr, dist_zero_right]))
      simp] using  tendsto_measure_iInter_atTop hmeas (by
          intro n m hnm x hx hxclosed
          apply hx
          apply Metric.mem_closedBall.mpr
          exact (show dist .. ≤ n by assumption).trans (by gcongr)) (by
          refine ⟨0, ?_⟩
          apply ne_of_lt
          exact (measure_mono (Set.subset_univ _)).trans_lt
            (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)) 

/-- If the expected absolute successive increments of a real-valued random sequence are
summable, then the sequence converges almost surely. -/
theorem ae_tendsto_of_summable_lintegral_abs_increments {F : ℕ → Ω → ℝ} (hF : ∀ n, Measurable (F n)) (hsum : (∑' n, ∫⁻ ω, ENNReal.ofReal |F n.succ ω - F n ω| ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, ∃ L , Tendsto (fun n => F n ω) atTop (𝓝 L) := by
  let Q (n : ℕ) (ω : Ω) := ENNReal.ofReal |F n.succ ω - F n ω|
  have hQ n : Measurable (Q n) := by
    fun_prop
  have htotal :  ∫⁻ ω, ∑' n, Q n ω ∂P  ≠ ∞ := by
    rw [lintegral_tsum fun n => (hQ n).aemeasurable]
    assumption
  have hfinite  :=
    ae_lt_top' (by fun_prop) htotal
  filter_upwards [hfinite] with ω hω
  have hCauchy : CauchySeq  fun n => F n ω  := by
    grind [cauchySeq_of_edist_le_of_tsum_ne_top, edist_dist, Real.dist_eq]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  grind

/-- A summable expected-increment bound over countably many observables gives one common
full-measure set on which every observable's cutoff sequence converges. -/
theorem ae_forall_tendsto_of_summable_lintegral_abs_increments {F : ℕ → ℕ → Ω → ℝ} (hF : ∀ i n, Measurable (F i n)) (hsum : ∀ i, (∑' n, ∫⁻ ω,
      ENNReal.ofReal |F i n.succ ω - F i n ω| ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ i, ∃ L , Tendsto (fun n => F i n ω) atTop (𝓝 L) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_tendsto_of_summable_lintegral_abs_increments P (hF i)
  exact hsum i

/-- An almost surely finite measurable random measure has a measurable representative that is
finite for every outcome and agrees with the original random measure almost surely. -/
theorem exists_everywhere_finite_measure_version (hM : Measurable M) (hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (M ω)) :
    ∃ N : Ω → Measure ℂ,
      Measurable N ∧ (∀ ω, IsFiniteMeasure (N ω)) ∧ ∀ᵐ ω ∂P, N ω = M ω := by
  classical
  let good  := {ω | M ω Set.univ < ∞}
  have hEval : Measurable  fun ω => M ω Set.univ  :=
    (Measure.measurable_coe MeasurableSet.univ).comp hM
  let N (ω : Ω) := if ω ∈ good then M ω else 0
  refine ⟨N, Measurable.ite (by measurability) hM measurable_const, ?_, ?_⟩
  · intro ω
    by_cases hω : ω ∈ good
    · exact ⟨by grind⟩
    · simpa [N, hω] using ⟨by simp⟩
  · filter_upwards [hfinite] with ω hω
    grind [hω.measure_univ_lt_top]

/-- Compact-test convergence in measure is unchanged when the limiting random measure is modified
on a null set. -/
theorem tendstoInMeasure_integral_after_ae_measure_change {l : Filter ι} {F : ι → Ω → ℝ} {f : BoundedContinuousFunction ℂ ℝ} (hMN : ∀ᵐ ω ∂P, N ω = M ω) (hT : TendstoInMeasure P F l  fun ω => ∫ x, f x ∂M ω ) :
    TendstoInMeasure P F l  fun ω => ∫ x, f x ∂N ω  := by
  apply hT.congr_right
  filter_upwards [hMN] with ω hω
  grind

/-- Measurable fields with equal finite-dimensional laws have equal finite vectors of spatial
integrals against a finite reference measure, whenever the transformed sections are integrable. -/
theorem spatialIntegral_vector_law_of_fdd_finite [Nonempty S] [IsProbabilityMeasure P] {ν : FiniteMeasure S} {X : Ω → S → ℝ} {Y : Ω' → S → ℝ} {z : Fin m → S → ℝ → ℝ} (hX : Measurable (fun p : Ω × S => X p.1 p.2)) (hY : Measurable (fun p : Ω' × S => Y p.1 p.2)) (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2)) (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => z j x (X ω x)) ν) (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => z j x (Y ω x)) ν) (hFDD : ∀ n (xs : Fin n → S), P.map (fun ω i => X ω (xs i)) =
      P'.map (fun ω i => Y ω (xs i))) :
    P.map (fun ω j => ∫ x, z j x (X ω x) ∂ν) =
      P'.map (fun ω j => ∫ x, z j x (Y ω x) ∂ν) := by
  classical
  let V : Ω → Fin 0 → ℝ := fun _ => Fin.elim0
  let V' : Ω' → Fin 0 → ℝ := fun _ => Fin.elim0
  let z' : Fin m → S → ℝ → ℝ := fun j x t => (ν.mass : ℝ) * z j x t
  have hmeasure : (ν : _) = (ν.mass : _) • (ν.normalize : Measure S) :=
    congrArg _ ν.self_eq_mass_smul_normalize
  have hiX j : ∀ᵐ ω ∂P, Integrable (fun x => z' j x (X ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by measurability
    · filter_upwards [hintX j] with ω hω
      rw [hmeasure] at hω
      exact ((integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω).const_mul _
  have hiY j : ∀ᵐ ω ∂P', Integrable (fun x => z' j x (Y ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by measurability
    · filter_upwards [hintY j] with ω hω
      rw [hmeasure] at hω
      exact ((integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω).const_mul _
  have he := (chaosLawFDD_of_integrable (X := X) (Y := Y) (V := V) (V' := V') _ measurable_const measurable_const (0 : BoundedContinuousFunction ((Fin 0 → ℝ) × (Fin m → ℝ)) ℝ) z' hX hY (fun j => measurable_const.mul (hz j)) hiX hiY (by
      intro n xs
      let L (a : Fin n → ℝ) : (Fin 0 → ℝ) × (Fin n → ℝ) := (fun i => Fin.elim0 i, a)
      have hL : Measurable L := measurable_const.prodMk measurable_id
      simpa only [Measure.map_map hL (measurable_pi_iff.mpr (fun i => hX.comp (measurable_id.prodMk measurable_const)) : Measurable fun ω i => X ω ..), Measure.map_map hL (measurable_pi_iff.mpr (fun i => hY.comp (measurable_id.prodMk measurable_const)) : Measurable fun ω i => Y ω ..), Function.comp_def] using (congrArg (fun μ => μ.map L) (hFDD n xs)))).1
  have hmass (a : S → ℝ) : (∫ x, ν.mass * a x ∂ν.normalize) =
      ∫ x, a x ∂ν := by
    rw [hmeasure, integral_smul_nnreal_measure, integral_const_mul]
    rfl
  simp only [z', hmass] at he
  have hmX : Measurable (fun ω => (V ω, fun j => ∫ x, z j x (X ω x) ∂(ν : Measure S))) := by
    apply measurable_const.prodMk
    apply measurable_pi_iff.mpr
    intro j
    exact ((hz j).comp (measurable_snd.prodMk hX)).stronglyMeasurable.integral_prod_right'.measurable
  have hmY : Measurable (fun ω => (V' ω, fun j => ∫ x, z j x (Y ω x) ∂(ν : Measure S))) := by
    apply measurable_const.prodMk
    apply measurable_pi_iff.mpr
    intro j
    exact ((hz j).comp (measurable_snd.prodMk hY)).stronglyMeasurable.integral_prod_right'.measurable
  simpa only [Measure.map_map measurable_snd hmX, Measure.map_map measurable_snd hmY,
    Function.comp_def] using (congrArg (fun μ => μ.map Prod.snd) he)

include hweight

/-- If two jointly measurable Gaussian fields have the same finite-dimensional laws, then
finite lists of their weighted Wick integrals have the same law. This is the no-auxiliary-vector
form of `chaosLawFDD_of_integrable`, useful when the comparison field is a field plus an
independent scalar. -/
theorem chaosLawFDD_integral_map_eq [IsProbabilityMeasure P] {X : Ω → S → ℝ} {Y : Ω' → S → ℝ} {variance : S → ℝ≥0} (hX : Measurable (fun p : Ω × S => X p.1 p.2)) (hY : Measurable (fun p : Ω' × S => Y p.1 p.2)) (hvariance : Measurable variance) (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x))) ν) (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x))) ν) (hFDD : ∀ r (xs : Fin r → S),
      Measure.map (fun ω => fun i => X ω (xs i)) P =
        Measure.map (fun ω => fun i => Y ω (xs i)) P') :
    Measure.map (fun ω => fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x)) ∂ν) P =
    Measure.map (fun ω => fun j => ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x)) ∂ν) P' := by
  classical
  let v0 : Fin 0 → ℝ := Fin.elim0
  let V : Ω → Fin 0 → ℝ := fun _ => v0
  let V' : Ω' → Fin 0 → ℝ := fun _ => v0
  let z : Fin m → S → ℝ → ℝ := fun j x t =>
    weight j x * Real.exp (γ * t - γ ^ 2 / 2 * (variance x : ℝ))
  have hV : Measurable V := measurable_const
  have hV' : Measurable V' := measurable_const
  let LX (ω : Ω) := (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)
  let LY (ω : Ω') := (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)
  have hpair := (chaosLawFDD_of_integrable ν hV hV' (0 : BoundedContinuousFunction
      ((Fin 0 → ℝ) × (Fin m → ℝ)) ℝ) z hX hY (by fun_prop) (by assumption) (by assumption) (by
      intro r xs
      let lift (u : Fin r → ℝ) := (v0, u)
      have hlift : Measurable lift := by fun_prop
      have hleft : Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
          (Measure.map (fun ω => fun i => X ω (xs i)) P).map lift := by
        change Measure.map (lift ∘ _) P = _
        rw [← Measure.map_map hlift (by fun_prop)]
      have hright : Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P' =
          (Measure.map (fun ω => fun i => Y ω (xs i)) P').map lift := by
        change Measure.map (lift ∘ _) P' = _
        rw [← Measure.map_map hlift (by fun_prop)]
      simp_all)).1
  have hleft : Measure.map (fun ω => fun j => ∫ x, z j x (X ω x) ∂ν) P =
      (Measure.map LX P).map Prod.snd := by
    change Measure.map (Prod.snd ∘ LX) P = _
    rw [← Measure.map_map measurable_snd (by
        apply Measurable.prodMk hV
        apply measurable_pi_iff.2
        intro j
        exact ((show ∀ j, Measurable (fun p : Ω × S => z j p.2 (X p.1 p.2)) by fun_prop) j).stronglyMeasurable.integral_prod_right'.measurable)]
  have hright : Measure.map (fun ω => fun j => ∫ x, z j x (Y ω x) ∂ν) P' =
      (Measure.map LY P').map Prod.snd := by
    change Measure.map (Prod.snd ∘ LY) P' = _
    rw [← Measure.map_map measurable_snd (by
        apply Measurable.prodMk hV'
        apply measurable_pi_iff.2
        intro j
        exact ((show ∀ j, Measurable (fun p : Ω' × S => z j p.2 (Y p.1 p.2)) by fun_prop) j).stronglyMeasurable.integral_prod_right'.measurable)]
  grind

/-- A common independent Gaussian shift factors out of the Wick integrals in law. This no-auxiliary
vector version is the exact finite-cutoff scaling step: the fields need only agree in finite
dimensional law, while the normalizations differ by the scalar variance. -/
theorem chaosLawFDD_independent_scalar_shift [IsProbabilityMeasure P] {X : Ω → S → ℝ} {Y : Ω' → S → ℝ} {W : Ω' → ℝ} {varianceBase varianceTotal : S → ℝ≥0} {σ : ℝ} (hX : Measurable (fun p : Ω × S => X p.1 p.2)) (hY : Measurable (fun p : Ω' × S => Y p.1 p.2)) (hW : Measurable W) (hvarianceBase : Measurable varianceBase) (hvarianceTotal : Measurable varianceTotal) (hweight_nonneg : ∀ j x, 0 ≤ weight j x) (hweight_int : ∀ j, Integrable (weight j) ν) (hVariance : ∀ x, (varianceBase x) + σ = (varianceTotal x)) (hXlaw : ∀ x, HasLaw (fun ω => X ω x)
      (gaussianReal 0 (varianceTotal x)) P) (hYlaw : ∀ x, HasLaw (fun ω => Y ω x)
      (gaussianReal 0 (varianceBase x)) P') (hShiftLaw : ∀ x, HasLaw (fun ω => Y ω x + W ω)
      (gaussianReal 0 (varianceTotal x)) P') (hFDD : ∀ r (xs : Fin r → S),
      Measure.map (fun ω i => X ω (xs i)) P =
        Measure.map (fun ω i => Y ω (xs i) + W ω) P') :
    Measure.map (fun ω => fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (varianceTotal x)) ∂ν) P =
    Measure.map (fun ω => fun j => Real.exp (γ * W ω - γ ^ 2 / 2 * σ) *
      ∫ x, weight j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * (varianceBase x)) ∂ν) P' := by
  let Yshift : Ω' → S → ℝ := fun ω x => Y ω x + W ω
  let factor (ω : Ω') := Real.exp (γ * W ω - γ ^ 2 / 2 * σ)
  have hYshift : Measurable (fun p : Ω' × S => Yshift p.1 p.2) := by
    fun_prop
  have hLaw := chaosLawFDD_integral_map_eq _ ν γ hweight hX hYshift hvarianceTotal (fun j => ae_integrable_weighted_wick_sections ν γ hX hvarianceTotal (hweight j) hXlaw (hweight_nonneg j) (hweight_int j)) (fun j => ae_integrable_weighted_wick_sections ν γ hYshift hvarianceTotal (hweight j) hShiftLaw (hweight_nonneg j) (hweight_int j)) (by assumption)
  have hFactor ω j
      (hω : Integrable (fun x => weight j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * (varianceBase x))) ν) :
      (∫ x, weight j x * Real.exp
        (γ * Yshift ω x - γ ^ 2 / 2 * (varianceTotal x)) ∂ν) =
      factor ω * ∫ x, weight j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * (varianceBase x)) ∂ν := by
    calc
      _ =
          ∫ x, factor ω * (weight j x * Real.exp
            (γ * Y ω x - γ ^ 2 / 2 * (varianceBase x))) ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          have hexp : Real.exp (γ * (Y ω x + W ω) - γ ^ 2 / 2 *
              (varianceTotal x)) =
              Real.exp (γ * W ω - γ ^ 2 / 2 * σ) *
                Real.exp (γ * Y ω x - γ ^ 2 / 2 * (varianceBase x)) := by
            rw [← Real.exp_add]
            grind
          grind
      _ = _ := by
        rw [integral_const_mul]
  have hmapFactor : Measure.map (fun ω => fun j => ∫ x, weight j x *
      Real.exp (γ * Yshift ω x - γ ^ 2 / 2 * (varianceTotal x)) ∂ν) P' =
    Measure.map (fun ω => fun j => factor ω * ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (varianceBase x)) ∂ν) P' := by
    apply Measure.map_congr
    filter_upwards [ae_all_iff.2 fun j => ae_integrable_weighted_wick_sections ν γ hY hvarianceBase (hweight j) hYlaw (hweight_nonneg j) (hweight_int j)] with ω hω
    simp_all
  grind

omit hweight

/-- Complex inversion, including the convention `0⁻¹ = 0`, is a measurable equivalence. -/
def complexInvMeasurableEquiv : ℂ ≃ᵐ ℂ where
  toFun := fun x => x⁻¹
  invFun := fun x => x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  measurable_toFun := by
    change Measurable (fun x : ℂ => x⁻¹)
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : ℂ => x⁻¹)
    fun_prop

/-- The compactifying reference measure is preserved by the measurable inversion equivalence. -/
theorem complexInvMeasurableEquiv_measurePreserving :
    MeasurePreserving complexInvMeasurableEquiv gmcReferenceMeasure gmcReferenceMeasure :=
  ⟨complexInvMeasurableEquiv.measurable, gmcReferenceMeasure_map_complexInv⟩

/-- Every point is null for the compactifying reference measure. -/
theorem gmcReferenceMeasure_ae_ne (a : ℂ) :
    ∀ᵐ x ∂gmcReferenceMeasure, x ≠ a := by
  change ∀ᵐ x ∂volume.withDensity
    fun x : ℂ => ENNReal.ofReal (_ ^ (-4 : ℝ)), _
  rw [ae_iff]
  simp

/-- Inverting both test weights preserves the reference-measure kernel pairing. No
integrability assumption is needed: measurable equivalences also preserve the default value of
the Bochner integral when a section is not integrable. -/
theorem integral_integral_gffKernel_inversion {f g : ℂ → ℝ} :
     ∫ x, ∫ y, f x⁻¹ * gffKernel x y * g y⁻¹ ∂gmcReferenceMeasure
      ∂gmcReferenceMeasure  =
      ∫ x, ∫ y, f x * gffKernel x y * g y ∂gmcReferenceMeasure
        ∂gmcReferenceMeasure := by
  calc
    _ = ∫ x, ∫ y, f x * gffKernel x⁻¹ y⁻¹ * g y ∂gmcReferenceMeasure
        ∂gmcReferenceMeasure := by
      rw [← complexInvMeasurableEquiv_measurePreserving.integral_comp' _]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← complexInvMeasurableEquiv_measurePreserving.integral_comp' _]
      simp [complexInvMeasurableEquiv]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ by
          filter_upwards [gmcReferenceMeasure_ae_ne 0] with x hx
          filter_upwards [gmcReferenceMeasure_ae_ne 0, gmcReferenceMeasure_ae_ne x] with y hy hyx
          exact gffKernel_inv hx hy hyx.symm ] with x hx
      apply integral_congr_ae
      filter_upwards [hx] with y hy
      rw [hy]

end DOZZ.Proofs
