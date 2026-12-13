module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ExitFourierContraction
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitComparison
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Reconstruction.FiberDisintegration
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import HypoellipticAleksandrov.KineticAleksandrov.Reconstruction.FiberInversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open MeasureTheory

section
open Set SectionTwo Parabolic
open scoped ENNReal
/-- The actual exit Fourier density-map is additive in finite physical measures. -/
theorem exitFourier_add {d : ℕ} (μ ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : Vec d) :
    exitFourier (μ + ν) ξ = exitFourier μ ξ + exitFourier ν ξ := by
  apply VectorMeasure.ext
  intro E hE
  rw [exitFourier_apply _ ξ E hE, _root_.add_apply,
    exitFourier_apply μ ξ E hE, exitFourier_apply ν ξ E hE, Measure.restrict_add,
    integral_add_measure (integrable_exitPhase μ ξ).integrableOn
      (integrable_exitPhase ν ξ).integrableOn]

/-- The short-strip Fourier estimate uses exactly the actual lateral loss and killed kernel. -/
theorem ballExit_fourier_short_strip_bound
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (H : {t : ℝ // P.1.time < t ∧ t < T.1}) (ξ : Vec d) :
    ((exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) ξ).variation univ).toReal ≤
      1 - (ballTransition hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩).real univ +
        ((fourierProjection (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
          (ballEvolutionQuery P ⟨H.1, H.2.1⟩) ξ).variation univ).toReal := by
  let β := (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩).restrict
    {Q | Q.velocity ∈ frontier (euclideanBall v₀ R)}
  let ζ := ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H
  let ν := fourierProjection (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (ballEvolutionQuery P ⟨H.1, H.2.1⟩) ξ
  have hs : exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) ξ =
      exitFourier (β.map (exitCoordinates P.1 v₀)) ξ +
        exitFourier (ζ.map (exitCoordinates P.1 v₀)) ξ := by
    unfold ballExit
    rw [ballExit_short_strip_measure_decomposition hH hLE hd hlam hLam B hB v₀ hR P T H,
      Measure.map_add _ _ (continuous_exitCoordinates P.1 v₀).measurable, exitFourier_add]
  have he : (exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) ξ).variation univ ≤
      β univ + ν.variation univ := by
    rw [hs]
    apply (Measure.le_iff.mp VectorMeasure.variation_add_le univ MeasurableSet.univ).trans
    apply add_le_add
    · have hb := exitFourier_totalVariation_le_mass (β.map (exitCoordinates P.1 v₀)) ξ
      rwa [Measure.map_apply (continuous_exitCoordinates P.1 v₀).measurable
        MeasurableSet.univ, preimage_univ] at hb
    · exact ballExitRestart_fourier_variation_le hH hLE hd hlam hLam B hB v₀ hR P T H ξ
  have hn := fourierProjection_totalVariation_le_one
    (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (ballEvolutionQuery P ⟨H.1, H.2.1⟩) ξ _ (fourierProjection_spec _ _ _)
  have hνfin := ne_of_lt (hn.trans_lt ENNReal.one_lt_top)
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top β univ, hνfin⟩) he
  rw [ENNReal.toReal_add (measure_ne_top β univ) hνfin] at hr
  change _ ≤ β.real univ + (ν.variation univ).toReal at hr
  dsimp only [β] at hr
  rw [ballExit_lateral_mass hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩] at hr
  exact hr
end

section
open Set SectionTwo Parabolic
/-- Combining loss and killed bounds only enlarges their structural prefactor. -/
theorem exitFourier_add_positive_bounds {A B X Y : ℝ} (hA : 0 ≤ A) (hY : 0 ≤ Y) :
    A * X + B * (X + Y) ≤ (A + B) * (X + Y) := by nlinarith

/-- Decreasing a nonnegative rate increases the corresponding exponential bound. -/
theorem exitFourier_exp_rate {a c x : ℝ} (hca : c ≤ a) (hx : 0 ≤ x) :
    Real.exp (-a * x) ≤ Real.exp (-c * x) :=
  Real.exp_le_exp.mpr (by
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hca hx))

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
include hH hLE hd hlam hLam

/-- The actual exit Fourier measure has both short-time exponentials, uniformly over all data. -/
theorem ballExit_fourier_two_exponentials :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
        (v₀ : Vec d) (R : ℝ) (hR : 0 < R)
        (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
        (H : {t : ℝ // P.1.time < t ∧ t < T.1}),
      P.1.velocity ∈ euclideanBall v₀ (3 * R / 4) →
      H.1 - P.1.time ≤ R ^ 2 / 8 → ∀ ξ : Vec d,
      ((exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) ξ).variation univ).toReal ≤
        C * (Real.exp (-c * R ^ 2 / (H.1 - P.1.time)) +
          Real.exp (-c * (H.1 - P.1.time) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) := by
  obtain ⟨Cs, cs, hCs, hcs, hloss⟩ :=
    ballKernel_short_time_loss hH hLE d hd lam Lam hlam hLam
  obtain ⟨Ck, ck, hCk, hck, hkilled⟩ :=
    ballKernel_short_time_fourier hH hLE d hd lam Lam hlam hLam
  let c := min cs ck
  refine ⟨Cs + Ck, c, add_pos hCs hCk, lt_min hcs hck, ?_⟩
  intro B hB v₀ R hR P T H hv hsmall ξ
  let x := R ^ 2 / (H.1 - P.1.time)
  let y := (H.1 - P.1.time) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ)
  have hh := sub_pos.mpr H.2.1
  have hx : 0 ≤ x := div_nonneg (sq_nonneg R) hh.le
  have hy : 0 ≤ y := mul_nonneg hh.le (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
  have hs := hloss B hB v₀ R hR P ⟨H.1, H.2.1⟩ hv hsmall
  have hk := hkilled B hB v₀ R hR P ⟨H.1, H.2.1⟩ hv hsmall ξ
    (ballEvolutionQuery P ⟨H.1, H.2.1⟩) rfl
  have es : -cs * R ^ 2 / (H.1 - P.1.time) = -cs * x := by dsimp only [x]; ring
  have ek : -ck * R ^ 2 / (H.1 - P.1.time) = -ck * x := by dsimp only [x]; ring
  have ey : -ck * (H.1 - P.1.time) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ) = -ck * y := by
    ring
  rw [es] at hs
  rw [ek, ey] at hk
  have hs' := hs.trans (mul_le_mul_of_nonneg_left
    (exitFourier_exp_rate (min_le_left cs ck) hx) hCs.le)
  have hk' := hk.trans (mul_le_mul_of_nonneg_left
    (add_le_add (exitFourier_exp_rate (min_le_right cs ck) hx)
      (exitFourier_exp_rate (min_le_right cs ck) hy)) hCk.le)
  have hb := (ballExit_fourier_short_strip_bound hH hLE hd hlam hLam B hB v₀ hR
    P T H ξ).trans (add_le_add hs' hk')
  have he := exitFourier_add_positive_bounds (B := Ck) (X := Real.exp (-c * x))
    hCs.le (Real.exp_pos (-c * y)).le
  have ee : -c * R ^ 2 / (H.1 - P.1.time) = -c * x := by dsimp only [x]; ring
  have ef : -c * (H.1 - P.1.time) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ) = -c * y := by
    ring
  rw [ee, ef]
  exact hb.trans he

/-- The actual exit measure retains time and velocity and has the source's optimized decay. -/
theorem ballExit_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
        (v₀ : Vec d) (R : ℝ) (hR : 0 < R)
        (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}),
      P.1.velocity ∈ euclideanBall v₀ (3 * R / 4) →
      T.1 - P.1.time = R ^ 2 / 8 →
      let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
      ∀ ξ : Vec d,
        ((exitFourier ν ξ).variation univ).toReal ≤
          C * Real.exp (-c * (R ^ 3 * vecEuclideanNorm ξ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, htwo⟩ :=
    ballExit_fourier_two_exponentials hH hLE d hd lam Lam hlam hLam
  let c := c₀ / 16
  let A := 2 * C₀ + 1
  have hc : 0 < c := div_pos hc₀ (by norm_num)
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hC₀]
  have hec : 1 ≤ Real.exp c := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hc.le
  have hCf : 2 * C₀ ≤ A * Real.exp c := by
    calc
      2 * C₀ ≤ A := by dsimp only [A]; linarith
      _ ≤ A * Real.exp c := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hec (zero_le_one.trans hA)
  refine ⟨A * Real.exp c, c, mul_pos (zero_lt_one.trans_le hA) (Real.exp_pos _), hc, ?_⟩
  intro B hB v₀ R hR P T hv htime
  dsimp only
  intro ξ
  let n := vecEuclideanNorm ξ
  let y := (R ^ 3 * n) ^ (1 / 3 : ℝ)
  have hn := vecEuclideanNorm_nonneg ξ
  by_cases hhigh : 1 ≤ R ^ 3 * n
  · let h := R ^ 2 / (16 * y)
    have hopt := exitFrequency_optimizing_step hR hn hhigh
    change 1 ≤ y ∧ 0 < h ∧ h < R ^ 2 / 8 ∧
      R ^ 2 / h = 16 * y ∧ h * n ^ (2 / 3 : ℝ) = y / 16 at hopt
    obtain ⟨hy, hh, hmax, hfirst, hsecond⟩ := hopt
    let H : {t : ℝ // P.1.time < t ∧ t < T.1} :=
      ⟨P.1.time + h, by constructor <;> linarith only [hh, hmax, htime]⟩
    have hdiff : H.1 - P.1.time = h := by dsimp only [H]; ring
    have hb := htwo B hB v₀ R hR P T H hv
      (by rw [hdiff]; exact hmax.le) ξ
    rw [hdiff] at hb
    have he := exitFrequency_exponential_pair hC₀.le hc₀.le (zero_le_one.trans hy)
      hfirst hsecond
    exact (hb.trans he).trans
      (mul_le_mul_of_nonneg_right hCf (Real.exp_pos (-(c₀ / 16) * y)).le)
  · have hy : y ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow
        (mul_nonneg (pow_nonneg hR.le _) hn) (le_of_not_ge hhigh)
        (by norm_num : 0 ≤ (1 / 3 : ℝ))
    have hb := ENNReal.toReal_mono ENNReal.one_ne_top
      (ballExit_fourier_totalVariation_le_one hH hLE hd hlam hLam B hB v₀ hR P T ξ)
    simp at hb
    exact hb.trans (exitFrequency_low_bound hA hc.le hy)
end

end

section
open Set ProbabilityTheory Parabolic Reconstruction
open scoped ENNReal
variable {d : ℕ}

/-- The actual time--velocity marginal of an exit-coordinate measure. -/
def exitMarginal (ν : Measure (Vec d × TimeVelocity d)) : Measure (TimeVelocity d) :=
  ν.map Prod.snd

/-- Position conditioned on exit time and velocity, using the standard Borel kernel. -/
def exitPositionKernel (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν] :
    Kernel (TimeVelocity d) (Vec d) :=
  (ν.map Prod.swap).condKernel

/-- The conditional position kernel is Markov, including at exceptional exit data. -/
instance exitPositionKernel_isMarkov (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] : IsMarkovKernel (exitPositionKernel ν) := by
  unfold exitPositionKernel
  infer_instance

/-- Projection preserves finiteness without imposing a density on exit time or velocity. -/
instance exitMarginal_isFinite (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] : IsFiniteMeasure (exitMarginal ν) := by
  unfold exitMarginal
  infer_instance

/-- Disintegration reconstructs the full exit measure in the swapped coordinate order. -/
theorem exitPositionKernel_disintegrate (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] :
    exitMarginal ν ⊗ₘ exitPositionKernel ν = ν.map Prod.swap := by
  simpa only [exitMarginal, exitPositionKernel, Measure.fst_map_swap, Measure.snd] using
    (Measure.disintegrate (ν.map Prod.swap) (ν.map Prod.swap).condKernel)

/-- Jointly measurable Fourier representatives from the conditional position kernel. -/
def exitFourierRep (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν]
    (ξ : Vec d) (z : TimeVelocity d) : ℂ :=
  fiberFourier (exitPositionKernel ν) ξ z

/-- The conditional Fourier representatives are jointly measurable. -/
theorem measurable_exitFourierRep (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] :
    Measurable (fun p : Vec d × TimeVelocity d => exitFourierRep ν p.1 p.2) :=
  measurable_fiberFourier (exitPositionKernel ν)

/-- Each conditional characteristic function is continuous in frequency. -/
theorem continuous_exitFourierRep (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] (z : TimeVelocity d) :
    Continuous (fun ξ => exitFourierRep ν ξ z) :=
  continuous_fiberFourier (exitPositionKernel ν) z

/-- Conditional characteristic functions have modulus at most one. -/
theorem norm_exitFourierRep_le_one (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] (ξ : Vec d) (z : TimeVelocity d) :
    ‖exitFourierRep ν ξ z‖ ≤ 1 :=
  norm_fiberFourier_le (exitPositionKernel ν) ξ z

/-- The Fourier representative is integrable over the actual finite marginal. -/
theorem integrable_exitFourierRep (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] (ξ : Vec d) :
    Integrable (exitFourierRep ν ξ) (exitMarginal ν) :=
  Integrable.of_bound
    ((measurable_exitFourierRep ν).comp measurable_prodMk_left).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_exitFourierRep_le_one ν ξ))

/-- Integration of the disintegrated representative equals the actual Fourier exit measure. -/
theorem setIntegral_exitFourierRep (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] (ξ : Vec d) {E : Set (TimeVelocity d)} (hE : MeasurableSet E) :
    (∫ z in E, exitFourierRep ν ξ z ∂exitMarginal ν) = exitFourier ν ξ E := by
  have hd := exitPositionKernel_disintegrate ν
  have hfin : IsFiniteMeasure (exitMarginal ν ⊗ₘ exitPositionKernel ν) :=
    hd.symm ▸ inferInstance
  have hfin' : IsFiniteMeasure
      ((exitMarginal ν).withDensity (fun _ => (1 : ℝ≥0∞)) ⊗ₘ exitPositionKernel ν) := by
    simpa only [withDensity_const, one_smul] using hfin
  have htop : ∀ᵐ _z ∂exitMarginal ν, (1 : ℝ≥0∞) < ⊤ := by simp
  have h := setIntegral_fiberDensity (m := exitMarginal ν) (g := fun _ => 1)
    measurable_const htop
    (exitPositionKernel ν) ξ hE
  simp only [withDensity_const, one_smul, fiberDensity, ENNReal.toReal_one, Complex.ofReal_one,
    one_mul] at h
  change (∫ z in E, exitFourierRep ν ξ z ∂exitMarginal ν) = _ at h
  rw [hd] at h
  rw [h, exitFourier_apply ν ξ E hE, ← integral_indicator (hE.prod MeasurableSet.univ),
    ← integral_indicator (hE.preimage measurable_snd)]
  rw [integral_map measurable_swap.aemeasurable]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by
      by_cases hp : p.2 ∈ E <;>
        simp [hp, exitPhase, mul_comm])
  · have hc : Continuous (fun p : TimeVelocity d × Vec d =>
        Complex.exp (-((vecDot ξ p.2 : ℝ) * Complex.I))) := by
      unfold vecDot
      fun_prop
    exact (hc.measurable.indicator (hE.prod MeasurableSet.univ)).aestronglyMeasurable

/-- The disintegrated representative is the Radon--Nikodym density of exit Fourier data. -/
theorem exitFourier_eq_withDensity (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] (ξ : Vec d) :
    exitFourier ν ξ = (exitMarginal ν).withDensityᵥ (exitFourierRep ν ξ) := by
  ext E hE
  rw [withDensityᵥ_apply (integrable_exitFourierRep ν ξ) hE,
    setIntegral_exitFourierRep ν ξ hE]
end

section
open Set Filter Topology Parabolic
open scoped ENNReal
variable {d : ℕ}

/-- Fourier exit data as an element of the complete `L¹` space of its marginal. -/
def exitL1Fourier (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν]
    (ξ : Vec d) : Lp ℂ 1 (exitMarginal ν) :=
  (integrable_exitFourierRep ν ξ).toL1 (exitFourierRep ν ξ)

/-- The `L¹` Fourier element has the jointly measurable conditional representative. -/
theorem coe_exitL1Fourier (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν]
    (ξ : Vec d) :
    (exitL1Fourier ν ξ : TimeVelocity d → ℂ) =ᵐ[exitMarginal ν] exitFourierRep ν ξ :=
  Integrable.coeFn_toL1 (integrable_exitFourierRep ν ξ)

/-- Total variation of Fourier exit data equals the norm in the complete `L¹` space. -/
theorem norm_exitL1Fourier (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν]
    (ξ : Vec d) :
    ‖exitL1Fourier ν ξ‖ = ((exitFourier ν ξ).variation univ).toReal := by
  rw [exitFourier_eq_withDensity ν ξ,
    Measure.variation_withDensityᵥ (integrable_exitFourierRep ν ξ),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact Integrable.norm_toL1_eq_lintegral_enorm _ _

/-- Frequency continuity holds in `L¹`, without a Banach-space structure on measures. -/
theorem continuous_exitL1Fourier (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] : Continuous (exitL1Fourier ν) := by
  apply continuous_iff_seqContinuous.mpr
  intro ξs ξ hξs
  change Tendsto
    (fun n => (memLp_one_iff_integrable.mpr (integrable_exitFourierRep ν (ξs n))).toLp
      (exitFourierRep ν (ξs n))) atTop
    (𝓝 ((memLp_one_iff_integrable.mpr (integrable_exitFourierRep ν ξ)).toLp
      (exitFourierRep ν ξ)))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have ht := tendsto_lintegral_norm_of_dominated_convergence
    (μ := exitMarginal ν) (F := fun n => exitFourierRep ν (ξs n))
    (f := exitFourierRep ν ξ) (bound := fun _ => (1 : ℝ))
    (fun n => (integrable_exitFourierRep ν (ξs n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ)).hasFiniteIntegral
    (fun n => Eventually.of_forall (norm_exitFourierRep_le_one ν (ξs n)))
    (Eventually.of_forall (fun z => (continuous_exitFourierRep ν z).tendsto ξ |>.comp hξs))
  convert ht using 1
  funext n
  rw [eLpNorm_one_eq_lintegral_enorm
    ((integrable_exitFourierRep ν (ξs n)).sub
      (integrable_exitFourierRep ν ξ)).aestronglyMeasurable]
  apply lintegral_congr
  intro z
  exact (ofReal_norm (exitFourierRep ν (ξs n) z - exitFourierRep ν ξ z)).symm
end

section
open Set Parabolic SectionTwo
section
variable {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
include hd

/-- Every polynomial moment of stretched exponential radial decay is integrable. -/
theorem integrable_exitFrequency_moment
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Vec d =>
      ‖ξ‖ ^ n * Real.exp (-c * ‖ξ‖ ^ (1 / 3 : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  have hdim : Module.finrank ℝ (Vec d) = d := by
    simpa only [Fintype.card_fin] using
      (Module.finrank_fintype_fun_eq_card ℝ (η := Fin d))
  apply (integrable_fun_norm_addHaar (volume : Measure (Vec d))
    (f := fun x : ℝ => x ^ n * Real.exp (-c * x ^ (1 / 3 : ℝ)))).mpr
  rw [hdim]
  have hn : -1 < ((d - 1 + n : ℕ) : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (d - 1 + n)
    linarith
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow hn
    (by norm_num : (0 : ℝ) < 1 / 3) hc
  refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, pow_add]
  simp only [smul_eq_mul]
  ring

/-- Rescaling the stretched exponential preserves every polynomial moment. -/
theorem integrable_exitFrequency_scaled_moment
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Integrable (fun ξ : Vec d =>
      ‖ξ‖ ^ n * Real.exp (-c * (R ^ 3 * ‖ξ‖) ^ (1 / 3 : ℝ))) := by
  have hi := integrable_exitFrequency_moment hd n (c := c * (R ^ 3) ^ (1 / 3 : ℝ))
    (mul_pos hc (Real.rpow_pos_of_pos (pow_pos hR 3) _))
  convert hi using 1
  funext ξ
  rw [Real.mul_rpow (pow_nonneg hR.le _) (norm_nonneg _)]
  ring_nf

end

/-- The upstream total-variation decay gives every moment in the complete `L¹` space. -/
theorem ballExitL1Fourier_integrable_moments
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (n : ℕ) :
    Integrable (fun ξ => ‖ξ‖ ^ n *
      ‖exitL1Fourier (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) ξ‖) := by
  obtain ⟨C, c, hC, hc, hdecay⟩ :=
    ballExit_fourier_decay hH hLE d hd lam Lam hlam hLam
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hi := (integrable_exitFrequency_scaled_moment hd n hc hR).const_mul C
  apply hi.mono'
    (continuous_norm.pow n |>.mul (continuous_exitL1Fourier ν).norm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖‖ξ‖ ^ n * ‖exitL1Fourier ν ξ‖‖ ≤
    C * (‖ξ‖ ^ n * Real.exp (-c * (R ^ 3 * ‖ξ‖) ^ (1 / 3 : ℝ)))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (norm_nonneg _)), norm_exitL1Fourier]
  have he := hdecay B hB v₀ R hR P T hv hT ξ
  have hnorm := norm_le_vecEuclideanNorm ξ
  have hexp : Real.exp (-c * (R ^ 3 * vecEuclideanNorm ξ) ^ (1 / 3 : ℝ)) ≤
      Real.exp (-c * (R ^ 3 * ‖ξ‖) ^ (1 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
    apply Real.rpow_le_rpow (mul_nonneg (pow_nonneg hR.le _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hnorm (pow_nonneg hR.le _)) (by norm_num)
  have hb := he.trans (mul_le_mul_of_nonneg_left hexp hC.le)
  simpa only [mul_assoc, mul_left_comm C] using
    mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg ξ) n)
end

section
open Set Parabolic SectionTwo Reconstruction ProbabilityTheory
open scoped ENNReal
/-- The jointly measurable real inverse representative in the original coordinate order. -/
def exitJointDensity {d : ℕ} (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] (p : Vec d × TimeVelocity d) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * (vecInvIntegral (fun ξ => exitFourierRep ν ξ p.2) p.1).re

/-- The real inverse integral is measurable jointly in position and exit data. -/
theorem measurable_exitJointDensity {d : ℕ} (ν : Measure (Vec d × TimeVelocity d))
    [IsFiniteMeasure ν] : Measurable (exitJointDensity ν) := by
  unfold exitJointDensity vecInvIntegral
  apply measurable_const.mul
  apply Complex.measurable_re.comp
  have hc : Continuous (fun p : Vec d × Vec d =>
      Complex.exp (Complex.I * (vecDot p.1 p.2 : ℂ))) := by
    unfold vecDot
    fun_prop
  have hm :=
    (hc.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      ((measurable_exitFourierRep ν).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B) (v₀ : Vec d) {R : ℝ} (hR : 0 < R) (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4)) (hT : T.1 - P.1.time = R ^ 2 / 8)
include hH hLE hd hlam hLam hB hR hv hT

/-- Joint integrability of the Fourier representatives follows from the actual decay. -/
theorem ballExitFourierRep_integrable_prod :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    Integrable (fun p : Vec d × TimeVelocity d => exitFourierRep ν p.1 p.2)
      (volume.prod (exitMarginal ν)) := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  apply (integrable_prod_iff (measurable_exitFourierRep ν).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (integrable_exitFourierRep ν), ?_⟩
  have hnorm : (fun ξ => ∫ z, ‖exitFourierRep ν ξ z‖ ∂exitMarginal ν) =
      fun ξ => ‖exitL1Fourier ν ξ‖ := by
    funext ξ
    exact (L1.norm_of_fun_eq_integral_norm (integrable_exitFourierRep ν ξ)).symm
  rw [hnorm]
  simpa using
    ballExitL1Fourier_integrable_moments hH hLE hd hlam hLam B hB v₀ hR P T hv hT 0

/-- Almost every conditional position measure has the explicit inverse-integral density. -/
theorem ballExitPositionKernel_density :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    ∀ᵐ z ∂exitMarginal ν,
      exitPositionKernel ν z = volume.withDensity (fun y =>
        ENNReal.ofReal (exitJointDensity ν (y, z))) ∧
      ∀ y, 0 ≤ exitJointDensity ν (y, z) := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hi := (ballExitFourierRep_integrable_prod hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT).prod_left_ae
  filter_upwards [hi] with z hz
  have hint := hz
  refine ⟨?_, ?_⟩
  · exact eq_withDensity_vecInvDensity (exitPositionKernel ν z) hint
  · exact vecInvDensity_nonneg (exitPositionKernel ν z) hint

/-- The joint inverse density reconstructs the actual exit measure over its own marginal. -/
theorem ballExit_eq_withDensity_exitJointDensity :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    ν = (volume.prod (exitMarginal ν)).withDensity
      (fun p => ENNReal.ofReal (exitJointDensity ν p)) := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hfib := ballExitPositionKernel_density hH hLE hd hlam hLam B hB v₀ hR P T hv hT
  change ∀ᵐ z ∂exitMarginal ν,
    exitPositionKernel ν z = volume.withDensity
      (fun y => ENNReal.ofReal (exitJointDensity ν (y, z))) ∧
      ∀ y, 0 ≤ exitJointDensity ν (y, z) at hfib
  change ν = (volume.prod (exitMarginal ν)).withDensity
    (fun p => ENNReal.ofReal (exitJointDensity ν p))
  have hm := measurable_exitJointDensity ν
  have hswap : ν.map Prod.swap = ((exitMarginal ν).prod volume).withDensity
      (fun p : TimeVelocity d × Vec d =>
        ENNReal.ofReal (exitJointDensity ν (p.2, p.1))) := by
    rw [← exitPositionKernel_disintegrate ν]
    ext S hS
    have hS' (z : TimeVelocity d) : MeasurableSet (Prod.mk z ⁻¹' S) :=
      measurable_prodMk_left hS
    rw [Measure.compProd_apply hS, withDensity_apply _ hS,
      ← lintegral_indicator hS, lintegral_prod _]
    · apply lintegral_congr_ae
      filter_upwards [hfib] with z hz
      rw [hz.1, withDensity_apply _ (hS' z), ← lintegral_indicator (hS' z)]
      apply lintegral_congr
      intro y
      by_cases hp : (z, y) ∈ S <;> simp [Set.indicator, hp]
    · exact ((hm.comp measurable_swap).ennreal_ofReal.indicator hS).aemeasurable
  have hmap := congrArg (fun μ : Measure (TimeVelocity d × Vec d) =>
    μ.map Prod.swap) hswap
  rw [Measure.map_map measurable_swap measurable_swap] at hmap
  have hid : Prod.swap ∘ Prod.swap = (id : Vec d × TimeVelocity d → _) := rfl
  rw [hid, Measure.map_id] at hmap
  refine hmap.trans ?_
  ext S hS
  rw [Measure.map_apply measurable_swap hS, withDensity_apply _
    (hS.preimage measurable_swap), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage measurable_swap), ← lintegral_indicator hS]
  rw [← Measure.prod_swap, lintegral_map]
  · apply lintegral_congr
    intro p
    by_cases hp : p ∈ S <;> simp [Set.indicator, hp]
  · exact ((hm.comp measurable_swap).ennreal_ofReal.indicator
      (hS.preimage measurable_swap))
  · exact measurable_swap
end

end

section
variable {d : ℕ} (c : ℝ) (j : ℕ)
include d c j

/-- The structural stretched-exponential moment at unit spatial scale. -/
def exitFrequencyMoment : ℝ :=
  ∫ ξ : Vec d, ‖ξ‖ ^ j * Real.exp (-c * ‖ξ‖ ^ (1 / 3 : ℝ))

/-- Unit-scale frequency moments are nonnegative. -/
theorem exitFrequencyMoment_nonneg :
    0 ≤ exitFrequencyMoment (d := d) c j :=
  integral_nonneg (fun ξ => mul_nonneg (pow_nonneg (norm_nonneg ξ) j) (Real.exp_pos _).le)

/-- Frequency dilation gives the raw dimension-plus-derivative scaling factor. -/
theorem exitFrequencyMoment_scaling {R : ℝ} (hR : 0 < R) :
    (∫ ξ : Vec d, ‖ξ‖ ^ j *
      Real.exp (-c * (R ^ 3 * ‖ξ‖) ^ (1 / 3 : ℝ))) =
      ((R ^ 3) ^ (d + j))⁻¹ * exitFrequencyMoment (d := d) c j := by
  let f : Vec d → ℝ := fun ξ =>
    ‖ξ‖ ^ j * Real.exp (-c * ‖ξ‖ ^ (1 / 3 : ℝ))
  have hn := (pow_pos hR 3).ne'
  have heq : (fun ξ : Vec d => ‖ξ‖ ^ j *
      Real.exp (-c * (R ^ 3 * ‖ξ‖) ^ (1 / 3 : ℝ))) =
      fun ξ => ((R ^ 3) ^ j)⁻¹ * f (R ^ 3 • ξ) := by
    funext ξ
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR 3), mul_pow]
    field_simp
  rw [heq, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume f (R ^ 3)
      (hR := (pow_pos hR 3).le)]
  have hdim : Module.finrank ℝ (Vec d) = d := by
    simpa only [Fintype.card_fin] using
      (Module.finrank_fintype_fun_eq_card ℝ (η := Fin d))
  rw [hdim]
  change ((R ^ 3) ^ j)⁻¹ * (((R ^ 3) ^ d)⁻¹ * exitFrequencyMoment c j) = _
  rw [pow_add, mul_inv_rev, mul_assoc]

end

section
open Set Parabolic SectionTwo
/-- The native coordinate dot product, as a continuous bilinear map. -/
def exitDot (d : ℕ) : Vec d →L[ℝ] Vec d →L[ℝ] ℝ :=
  ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

/-- This bilinear map uses the physical coordinate dot product. -/
theorem exitDot_apply {d : ℕ} (ξ y : Vec d) : exitDot d ξ y = vecDot ξ y := by
  simp [exitDot, vecDot]

/-- The bilinear Fourier pairing compensates for Mathlib's `2π` convention. -/
def exitInversePairing (d : ℕ) : Vec d →L[ℝ] Vec d →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹) • exitDot d

/-- The one inverse Fourier function used for every order of spatial differentiation. -/
def exitL1Inversion {d : ℕ} (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν] :
    Vec d → Lp ℂ 1 (exitMarginal ν) :=
  fun y => ((2 * Real.pi) ^ d)⁻¹ •
    VectorFourier.fourierIntegral Real.fourierChar volume
      (exitInversePairing d).toLinearMap₁₂ (exitL1Fourier ν) y

/-- The actual Fourier decay yields one smooth `L¹`-valued inverse for all orders. -/
theorem ballExitL1Inversion_contDiff
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) :
    ContDiff ℝ (⊤ : ℕ∞)
      (exitL1Inversion (ballExit hH hLE hd hlam hLam B hB v₀ hR P T)) := by
  apply ContDiff.const_smul
  apply VectorFourier.contDiff_fourierIntegral
  intro n _hn
  exact ballExitL1Fourier_integrable_moments hH hLE hd hlam hLam B hB v₀ hR P T hv hT n
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
