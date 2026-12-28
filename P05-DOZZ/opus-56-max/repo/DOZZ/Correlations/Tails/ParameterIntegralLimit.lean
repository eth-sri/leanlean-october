module

public import DOZZ.GFFStructure.DirichletCircleVersion
public import DOZZ.GFFStructure.DirichletCircleLimits
public import DOZZ.GFFStructure.MarkovCommonEvents
public import DOZZ.GFF.RadialEnergy
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFF.Potential
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.Analysis.Complex.JensenFormula
public import DOZZ.GFFStructure.HolderVersions
public import DOZZ.GFFStructure.OffCenterDecomposition
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import DOZZ.GFFStructure.AnnularWeakLimit
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Extend
public import DOZZ.GFF.AnnularEnergyConvergence
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import DOZZ.GFFStructure.HarmonicMoments
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.Floor
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.GMC.Assembly.CircleIntensity

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : Set ℂ}
  {F : ℝ → BoundedContinuousFunction ℂ ℝ} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {t : ℝ}
  (hFK : ∀ t, tsupport (F t : ℂ → ℝ) ⊆ K) {x : ℂ} {a : ℕ → ℕ → Ω → ℝ} {θ : Ω → ℝ}
  (hθ : Measurable θ) {b : ℕ → Ω → ℝ} {Lcoef : ℝ → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) {k : ℕ}

/-- Choosing a test from a finite family, even using the source outcome, preserves its limit.
No independence between the choice and the cutoff chaos is required. -/
theorem tendstoInMeasure_finite_selection {ι : Type*} [Fintype ι] (f : ℕ → Ω → ι → ℝ) (g : Ω → ι → ℝ) {choice : Ω → ι} (hcoord : ∀ i, TendstoInMeasure P (fun n ω => f n ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure P (fun n ω => f n ω (choice ω)) atTop (fun ω => g ω (choice ω)) := by
  have hv := tendstoInMeasure_pi_finite hcoord
  rw [tendstoInMeasure_iff_norm] at hv ⊢
  intro ε hε
  have hsubset n : {ω | ε ≤ ‖f n ω _ - g ..‖} ⊆
      {ω | ε ≤ ‖_ - g ω‖} := fun ω hω => hω.trans (norm_le_pi_norm _ (choice ω))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv ε hε)
    (fun _ => zero_le) fun n => measure_mono (hsubset n)

/-- A uniformly negligible probability approximation preserves the cutoff limit.
The approximants may be selected using the same outcome as the chaos. -/
theorem tendstoInMeasure_uniform_approximation (hconv : ∀ k, TendstoInMeasure P (a k) atTop (b k)) (happrox : ∀ ε , 0 < ε → ∃ e ,
      Tendsto e atTop (𝓝 0) ∧
      (∀ k n, P {ω | ε ≤ ‖f n ω - a k n ω‖} ≤ e k) ∧
       ∀ k, P {ω | ε ≤ ‖b k ω - g ω‖} ≤ e k ) :
    TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let t  := ε / 3
  obtain ⟨e, he, hleft, hright⟩ := happrox t (by positivity)
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hd : 0 < δ / 3 := ENNReal.div_pos_iff.mpr ⟨hδ.ne', by norm_num⟩
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp he) _ hd
  have hk  := hK K le_rfl
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_iff_norm.mp (hconv K)) t (by positivity))) _ hd
  refine ⟨N, fun n hn => ?_⟩
  exact ((measure_mono (by
      intro ω hω
      by_contra hnot
      have htriangle : ‖f n ω - g ω‖ ≤ ‖f n ω - a K n ω‖ +
          ‖a K n ω - b K ω‖ + ‖b K ω - g ω‖ := by
        have h1 := norm_add_le (f n ω - a K n ω) (a K n ω - b K ω)
        have h2 := norm_add_le (f n ω - b K ω) (b K ω - g ω)
        grind
      grind)).trans ((measure_union_le _ _).trans
(add_le_add (measure_union_le _ _) le_rfl))).trans ((add_le_add (add_le_add ((hleft K n).trans hk) (hN n hn)) ((hright K).trans hk)).trans_eq (by simp))

/-- Correlated selection from a countable test family preserves convergence in measure.
Finite truncation reduces the assertion to finite-coordinate convergence; the discarded
choice tail vanishes by continuity of the finite source measure. -/
theorem tendstoInMeasure_countable_selection [IsFiniteMeasure P] {f : ℕ → Ω → ℕ → ℝ} {g : Ω → ℕ → ℝ} {choice : Ω → ℕ} (hc : Measurable choice) (hcoord : ∀ i, TendstoInMeasure P (fun n ω => f n ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure P (fun n ω => f n ω (choice ω)) atTop (fun ω => g ω (choice ω)) := by
  let select : (k : ℕ) → Ω → Fin (k+1) :=
    fun k ω => ⟨min (choice ω) k, by simp⟩
  let a (k n : ℕ) (ω : Ω) := f n ω (select k ω)
  have hab k : TendstoInMeasure P (a k) atTop ((fun k ω => g ω (select k ω)) k) :=
    tendstoInMeasure_finite_selection P (fun n ω (i : Fin (k+1)) => f ..) (fun ω (i : Fin (k+1)) => g ..) fun i => hcoord i
  let S (k : ℕ) := {ω | k < choice ω}
  have hS k : MeasurableSet (S k) := measurableSet_lt measurable_const hc
  apply tendstoInMeasure_uniform_approximation P hab
  intro ε hε
  refine ⟨fun k => P _, by
      simpa only [Function.comp_def, show (⋂ k, S k) = ∅ by
          apply eq_empty_iff_forall_notMem.mpr
          intro ω hω
          exact (lt_irrefl (choice ω)) ((mem_iInter.mp hω) _), measure_empty] using (tendsto_measure_iInter_atTop (fun k => (hS k).nullMeasurableSet)
                                                                                      (by
                                                                                        intro i j hij ω hω
                                                                                        grind) (by simp)), ?_, ?_⟩
  · grind [measure_mono, norm_zero]
  grind [measure_mono, norm_zero]

/-- Uniform mean approximation by tests whose limits are already known suffices for a
random test. The test choice may depend on the same outcome as the random measure. -/
theorem tendstoInMeasure_L1_approximation (hconv : ∀ k, TendstoInMeasure P (a k) atTop (b k)) {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0)) (hleftmeas : ∀ k n, AEMeasurable (fun ω => ENNReal.ofReal ‖f n ω - a k n ω‖) P) (hrightmeas : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal ‖b k ω - g ω‖) P) (hleft : ∀ k n, ∫⁻ ω, ENNReal.ofReal ‖f n ω - a k n ω‖ ∂P ≤ c k) (hright : ∀ k, ∫⁻ ω, ENNReal.ofReal ‖b k ω - g ω‖ ∂P ≤ c k) :
    TendstoInMeasure P f atTop g := by
  apply tendstoInMeasure_uniform_approximation P hconv
  intro ε hε
  have hε0  := (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨fun k => c k / ENNReal.ofReal ε, ?_, ?_, ?_⟩
  · simpa using ENNReal.Tendsto.div_const hc (Or.inr hε0)
  · intro k n
    rw [show {ω | ε ≤ ‖f .. - a ..‖} =
        {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖f n ω - a k n ω‖} by simp]
    exact (meas_ge_le_lintegral_div (hleftmeas ..) hε0 ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (hleft ..) _)
  · intro k
    rw [show {ω | ε ≤ ‖b .. - g ω‖} =
        {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖b k ω - g ω‖} by simp]
    exact (meas_ge_le_lintegral_div (hrightmeas k) hε0 ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (hright k) _)

/-- A countable grid approximating a real parameter from below. -/
def parameterGrid (k : ℕ) (t : ℝ) : ℝ :=
  (Int.floor (((k : ℝ) + 1) * t) : ℝ) / ((k : ℝ) + 1)

include hθ hC in
/-- A random parameter can be substituted into deterministic cutoff limits when the
parameter approximation has a uniform integrable error envelope. Neither the parameter
nor the envelope is required to be independent of the random measures. -/
theorem tendstoInMeasure_random_parameter [IsFiniteMeasure P] {f : ℕ → Ω → ℝ → ℝ} {g : Ω → ℝ → ℝ} (hcoord : ∀ t, TendstoInMeasure P (fun n ω => f n ω t) atTop (fun ω => g ω t)) {L : ℕ → Ω → ℝ≥0∞} {Llim : Ω → ℝ≥0∞} (hL : ∀ n, ∫⁻ ω, L n ω ∂P ≤ C) (hLlim : ∫⁻ ω, Llim ω ∂P ≤ C) (hmeas : ∀ k n, AEMeasurable (fun ω => ENNReal.ofReal
      ‖f n ω (θ ω) - f n ω (parameterGrid k (θ ω))‖) P) (hmeaslim : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal
      ‖g ω (parameterGrid k (θ ω)) - g ω (θ ω)‖) P) (herror : ∀ k n ω, ENNReal.ofReal
      ‖f n ω (θ ω) - f n ω (parameterGrid k (θ ω))‖ ≤
        ENNReal.ofReal (1 / (k + 1)) * L n ω) (herrorlim : ∀ k ω, ENNReal.ofReal
      ‖g ω (parameterGrid k (θ ω)) - g ω (θ ω)‖ ≤
        ENNReal.ofReal (1 / (k + 1)) * Llim ω) :
    TendstoInMeasure P (fun n ω => f n ω (θ ω)) atTop (fun ω => g ω (θ ω)) := by
  let a (k n : ℕ) (ω : Ω) := f n ω (parameterGrid k (θ ω))
  let b : ℕ → Ω → ℝ := fun k ω => g ω (parameterGrid k (θ ω))
  have hab k : TendstoInMeasure P (a k) atTop (b k) := by
    let choice : Ω → ℕ := fun ω => Encodable.encode
      (Int.floor (((k : ℝ) + 1) * θ ω))
    let param (i : ℕ) := (((Encodable.decode (α := ℤ) i).getD 0 : ℤ) : ℝ) / ((k : ℝ) + 1)
    have hp ω : param (choice ω) = parameterGrid k (θ ω) := by
      change (((Encodable.decode (α := ℤ) (Encodable.encode
        _)).getD 0 : ℤ) : ℝ) / _ = _
      rw [Encodable.encodek]
      rfl
    have h := tendstoInMeasure_countable_selection (choice := choice) P (by fun_prop) fun i => hcoord (param i)
    grind
  have hi : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  apply tendstoInMeasure_L1_approximation (a := a) (b := b) P hab (by
      simpa only [ENNReal.ofReal_zero, zero_mul, Function.comp_def] using
        ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp hi) (Or.inr hC)) hmeas hmeaslim
  · intro k n
    exact (lintegral_mono (herror k n)).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul' <;> grind)
  · intro k
    exact (lintegral_mono (herrorlim k)).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr)

include hFK in
/-- Integrating a compact parameter family preserves its pointwise parameter error bound. -/
theorem parameter_integral_grid_error (hK : MeasurableSet K) (hLcoef : ∀ t, 0 ≤ Lcoef t) (hLip : ∀ t u, |t-u| ≤ 1 → ∀ x ∈ K, |F t x - F u x| ≤ Lcoef t * |t-u|) {μ : Measure ℂ} :
    ENNReal.ofReal ‖ ∫ x, F t x ∂μ  - ∫ x, F (parameterGrid k t) x ∂μ‖ ≤
      ENNReal.ofReal (1 / (k + 1)) * (ENNReal.ofReal (Lcoef t) * μ K) := by
  have hgrid : |t - parameterGrid k t| ≤ 1 / (k + 1) := by
      have hlo := Int.floor_le (((k : ℝ) + 1) * t)
      have hhi := Int.lt_floor_add_one (((k : ℝ) + 1) * t)
      rw [abs_of_nonneg (sub_nonneg.mpr (by
          dsimp [parameterGrid]
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)))]
      dsimp [parameterGrid]
      rw [show t - (Int.floor _ : ℝ) / ((k : ℝ) + 1) =
          (t * ((k : ℝ) + 1) - (Int.floor (((k : ℝ) + 1) * t) : ℝ)) / ((k : ℝ) + 1) by field_simp, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
  have hpoint x : ENNReal.ofReal |F t x - F (parameterGrid k t) x| ≤
      K.indicator (fun _ => ENNReal.ofReal (Lcoef t * (1 / (k + 1)))) x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal ((hLip t _ (hgrid.trans (by bound)) x hx).trans
        (mul_le_mul_of_nonneg_left hgrid (hLcoef t)))
    · rw [Set.indicator_of_notMem hx]
      have h1 := image_eq_zero_of_notMem_tsupport fun h => hx (hFK t h)
      have h2 := image_eq_zero_of_notMem_tsupport
        fun h => hx (hFK (parameterGrid k t) h)
      simp_all
  exact LE.le.trans (by
          exact DOZZ.Assembly.ofReal_abs_integral_sub_le_lintegral μ (by fun_prop) (by fun_prop)) ((lintegral_mono hpoint).trans_eq (by
     rw [lintegral_indicator hK, lintegral_const, Measure.restrict_apply_univ,
       ENNReal.ofReal_mul (hLcoef t)]
     ac_rfl))

include hθ hC

/-- Deterministic compact-test convergence passes to a correlated parameter family.
The required mixed first-moment bound is exactly on the parameter envelope times the
mass of the compact support. -/
theorem tendstoInMeasure_parameter_integral [IsFiniteMeasure P] {N : ℕ → Ω → Measure ℂ} {M : Ω → Measure ℂ} (hN : ∀ n, Measurable (N n)) (hM : Measurable M) (hK : IsCompact K) (hNfin : ∀ n ω, N n ω K < ⊤) (hMfin : ∀ ω, M ω K < ⊤) (hF : Measurable (fun p : ℝ × ℂ => F p.1 p.2)) (hFK : ∀ t, tsupport (F t) ⊆ K) (hconv : ∀ t, TendstoInMeasure P (fun n ω => ∫ x, F t x ∂N n ω)
      atTop (fun ω => ∫ x, F t x ∂M ω)) (hLcoef : ∀ t, 0 ≤ Lcoef t) (hLip : ∀ t u, |t-u| ≤ 1 → ∀ x ∈ K, |F t x - F u x| ≤ Lcoef t * |t-u|) (hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (Lcoef (θ ω)) * N n ω K ∂P ≤ C) (hboundlim : ∫⁻ ω, ENNReal.ofReal (Lcoef (θ ω)) * M ω K ∂P ≤ C) :
    TendstoInMeasure P (fun n ω => ∫ x, F (θ ω) x ∂N n ω)
      atTop (fun ω => ∫ x, F (θ ω) x ∂M ω) := by
  have hleft n  :=
    measurable_compact_parameter_integral hF hK hFK (hN n) (hNfin n)
  have hright  :=
    measurable_compact_parameter_integral hF hK hFK hM hMfin
  have hgrid k : Measurable  fun ω => parameterGrid k _  :=
    ((measurable_of_countable _).comp
      (Int.measurable_floor.comp (hθ.const_mul _))).div_const _
  apply tendstoInMeasure_random_parameter P hθ hC hconv hbound hboundlim
  · intro k n
    exact ((hleft n |>.comp (hθ.prodMk measurable_id)).sub
      (hleft n |>.comp ((hgrid k).prodMk measurable_id))).norm.ennreal_ofReal.aemeasurable
  · intro k
    exact ((hright.comp ((hgrid k).prodMk measurable_id)).sub
      (hright.comp (hθ.prodMk measurable_id))).norm.ennreal_ofReal.aemeasurable
  · intro k n ω
    exact parameter_integral_grid_error hFK hK.measurableSet hLcoef hLip
  · intro k ω
    rw [norm_sub_rev]
    exact parameter_integral_grid_error hFK hK.measurableSet hLcoef hLip

end DOZZ.Proofs
