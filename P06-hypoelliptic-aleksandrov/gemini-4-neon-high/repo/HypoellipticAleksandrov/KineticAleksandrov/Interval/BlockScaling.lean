module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.KillingCalculus
public import HypoellipticAleksandrov.Parabolic.ScalarClassical
public import PDEFoundation.Sobolev.OneDimensional.SmoothTransport
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.KillingComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.SmoothTestOrder
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.BlockInterior
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierIntervalGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.Scaling
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FrequencyBlocksRadius
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open PDE
open HypoellipticAleksandrov

section
open HypoellipticAleksandrov.Parabolic
/-- The unique native coordinate direction agrees with scalar differentiation,
including Mathlib's total derivative convention at nonsmooth points. -/
theorem scalar_deriv_eq_native (f : Vec 1 → ℝ) (v : Vec 1) :
    deriv (fun t => f (fun _ => t)) (v 0) = (fderiv ℝ f v) (basisVec 0) := by
  have h := scalarToVecOneContinuousLinearEquiv.comp_right_fderiv
    (f := f) (x := v 0)
  have he := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  have h1 : (scalarToVecOneContinuousLinearEquiv : ℝ →L[ℝ] Vec 1) 1 =
      basisVec 0 := scalarToVecOneContinuousLinearEquiv_one
  have hv : scalarToVecOneContinuousLinearEquiv (v 0) = v := by
    ext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  rw [ContinuousLinearMap.comp_apply, h1, hv] at he
  exact he


/-- The one-dimensional native Hessian is the iterated scalar derivative. -/
theorem scalarSpatialHessian_one (u : TimeVelocity 1 → ℝ) (p : TimeVelocity 1) :
    scalarSpatialHessian u p 0 0 =
      deriv (deriv (fun v => u (p.1, fun _ => v))) (p.2 0) := by
  let g : Vec 1 → Vec 1 :=
    fun v => scalarSpatialGradient u (p.1, v)
  have hg : (fun t : ℝ => g (fun _ => t) 0) =
      deriv (fun v => u (p.1, fun _ => v)) := by
    funext t
    exact (scalar_deriv_eq_native (fun v => u (p.1, v)) (fun _ => t)).symm
  have he := scalar_deriv_eq_native (fun v => g v 0) p.2
  rw [hg] at he
  have hi : (fderiv ℝ (fun v => g v 0) p.2) (basisVec 0) =
      (fderiv ℝ g p.2 (basisVec 0)) 0 := by
    let E := scalarToVecOneContinuousLinearEquiv.symm
    change (fderiv ℝ (E ∘ g) p.2) (basisVec 0) = _
    rw [E.comp_fderiv]
    rfl
  exact hi.symm.trans he.symm

/-- Affine pullback of the scalar heat barrier has its expected first derivative. -/
theorem deriv_intervalHeat_affine (lam θ s e : ℝ) :
    deriv (fun y => intervalHeat lam θ (s * (y - e))) =
      fun y => s * deriv (intervalHeat lam θ) (s * (y - e)) := by
  funext y
  have h := (hasDerivAt_intervalHeat_space lam θ (s * (y - e))).comp y
    (((hasDerivAt_id y).sub_const e).const_mul s)
  dsimp only [Function.comp_def, id_eq] at h
  rw [h.deriv, (hasDerivAt_intervalHeat_space lam θ (s * (y - e))).deriv]
  ring

/-- Affine pullback of the scalar heat barrier has its expected second derivative. -/
theorem deriv2_intervalHeat_affine {lam θ : ℝ} (_hlam : 0 < lam) (_hθ : 0 < θ)
    (s e y : ℝ) :
    deriv (deriv (fun z => intervalHeat lam θ (s * (z - e)))) y =
      s ^ 2 * deriv (deriv (intervalHeat lam θ)) (s * (y - e)) := by
  have hd : DifferentiableAt ℝ (deriv (intervalHeat lam θ)) (s * (y - e)) := by
    rw [deriv_intervalHeat_space]
    fun_prop
  have h := (hd.hasDerivAt.comp y (((hasDerivAt_id y).sub_const e).const_mul s)).const_mul s
  dsimp only [Function.comp_def, id_eq] at h
  rw [deriv_intervalHeat_affine, h.deriv]
  ring

/-- The regularized terminal barrier based at an endpoint, with inward orientation `s`. -/
def endpointHeat (lam τ ε s e : ℝ) (p : TimeVelocity 1) : ℝ :=
  intervalHeat lam (τ - p.1 + ε) (s * (p.2 0 - e))

/-- Joint regularity of the regularized endpoint barrier. -/
theorem contDiffAt_endpointHeat {lam τ ε s e : ℝ} (hlam : 0 < lam)
    (p : TimeVelocity 1) (hp : 0 < τ - p.1 + ε) :
    ContDiffAt ℝ (⊤ : ℕ∞) (endpointHeat lam τ ε s e) p := by
  have hg : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : TimeVelocity 1 => (τ - q.1 + ε, s * (q.2 0 - e))) p :=
    ((contDiffAt_const.sub contDiffAt_fst).add contDiffAt_const).prodMk
      (contDiffAt_const.mul
        (((contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffAt.comp p contDiffAt_snd).sub
          contDiffAt_const))
  exact (contDiffAt_intervalHeat hlam (τ - p.1 + ε, s * (p.2 0 - e)) hp).comp p
    (f := fun q : TimeVelocity 1 => (τ - q.1 + ε, s * (q.2 0 - e))) hg

/-- The time derivative reverses the forward half-line time. -/
theorem scalarTimeDerivative_endpointHeat {lam τ ε s e : ℝ} (hlam : 0 < lam)
    (p : TimeVelocity 1) (hp : 0 < τ - p.1 + ε) :
    scalarTimeDerivative (endpointHeat lam τ ε s e) p =
      -deriv (fun θ => intervalHeat lam θ (s * (p.2 0 - e))) (τ - p.1 + ε) := by
  have h := (hasDerivAt_intervalHeat_time hlam hp (s * (p.2 0 - e))).comp p.1
    (((hasDerivAt_const p.1 τ).sub (hasDerivAt_id p.1)).add_const ε)
  dsimp only [Function.comp_def, id_eq, Pi.sub_apply] at h
  change deriv (fun r => intervalHeat lam (τ - r + ε) (s * (p.2 0 - e))) p.1 = _
  rw [h.deriv, (hasDerivAt_intervalHeat_time hlam hp (s * (p.2 0 - e))).deriv]
  ring

/-- The native Hessian is the scalar heat Hessian when the orientation has square one. -/
theorem scalarSpatialHessian_endpointHeat {lam τ ε s e : ℝ} (hlam : 0 < lam)
    (hs : s ^ 2 = 1) (p : TimeVelocity 1) (hp : 0 < τ - p.1 + ε) :
    scalarSpatialHessian (endpointHeat lam τ ε s e) p 0 0 =
      deriv (deriv (intervalHeat lam (τ - p.1 + ε))) (s * (p.2 0 - e)) := by
  rw [scalarSpatialHessian_one]
  change deriv (deriv (fun v => intervalHeat lam (τ - p.1 + ε) (s * (v - e))))
    (p.2 0) = _
  rw [deriv2_intervalHeat_affine hlam hp, hs, one_mul]

/-- The endpoint barrier is a backward supersolution under the source ellipticity bound. -/
theorem endpointHeat_operator_nonpos {lam τ ε s e : ℝ} (hlam : 0 < lam)
    (hs : s ^ 2 = 1) (B : CoefficientField 1) (p : TimeVelocity 1)
    (hp : 0 < τ - p.1 + ε) (hx : 0 ≤ s * (p.2 0 - e))
    (hB : lam ≤ B p.1 p.2 0 0) :
    scalarParabolicOperator B 0 (endpointHeat lam τ ε s e) p ≤ 0 := by
  rw [scalarParabolicOperator_apply, scalarTimeDerivative_endpointHeat hlam p hp]
  simp only [matrixContraction, Fin.sum_univ_one, Pi.zero_apply, vecDot,
    zero_mul, add_zero]
  rw [scalarSpatialHessian_endpointHeat hlam hs p hp]
  have h := (intervalHeat_supersolution hlam hp hx hB).2.2
  linarith
end

section
open Set MeasureTheory Filter Topology HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay
open scoped MatrixOrder
/-- The scalar diagonal inherits the source lower ellipticity bound. -/
theorem interval_coefficient_lower {lam Lam : ℝ} (B : CoefficientField 1)
    (hB : IsSectionTwoCoefficient lam Lam B) (r : ℝ) (v : Vec 1) :
    lam ≤ B r v 0 0 := by
  have h := (hB.2.2.2.2.1 r v).diag_nonneg (i := (0 : Fin 1))
  simpa using h

/-- Coordinates of the closure of an interval satisfy the closed endpoint bounds. -/
theorem interval_coordinate_closure {a c : ℝ} {v : Vec 1}
    (hv : v ∈ closure (oneDimensionalAxisBox a c)) : a ≤ v 0 ∧ v 0 ≤ c := by
  have hsub : oneDimensionalAxisBox a c ⊆ {w : Vec 1 | a ≤ w 0 ∧ w 0 ≤ c} := by
    intro w hw
    have hh := mem_oneDimensionalAxisBox_iff.mp hw
    exact ⟨hh.1.le, hh.2.le⟩
  exact closure_minimal hsub ((isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) continuous_const)) hv

/-- Positive endpoint distance on compact test support provides eventual terminal domination. -/
theorem endpointHeat_terminal_domination {lam s e κ : ℝ} (hlam : 0 < lam)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (φ : Vec 1 → ℝ) (hφc : HasCompactSupport φ)
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1)
    (hpos : ∀ v ∈ tsupport φ, 0 < s * (v 0 - e)) :
    ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ∀ v ∈ tsupport φ, κ * φ v ≤ intervalHeat lam ε (s * (v 0 - e)) := by
  by_cases hempty : (tsupport φ).Nonempty
  · have hc : Continuous (fun v : Vec 1 => s * (v 0 - e)) := by fun_prop
    obtain ⟨v₀, hv₀, hmin⟩ := hφc.exists_isMinOn hempty hc.continuousOn
    have ht := tendsto_intervalHeat_time_zero hlam (hpos v₀ hv₀)
    have he := ht.eventually (eventually_gt_nhds hκ)
    filter_upwards [he, self_mem_nhdsWithin] with ε hε hεpos v hv
    calc κ * φ v ≤ κ := by
          exact mul_le_of_le_one_right hκ0 (hφ v).2
      _ ≤ intervalHeat lam ε (s * (v₀ 0 - e)) := hε.le
      _ ≤ intervalHeat lam ε (s * (v 0 - e)) :=
        intervalHeat_mono_distance hlam hεpos (hmin hv)
  · exact Eventually.of_forall fun _ v hv => (hempty ⟨v, hv⟩).elim

/-- Smooth tests on the interval satisfy the endpoint killing estimate.
The endpoint geometry premises are discharged for both endpoints in `Killing`. -/
theorem interval_endpoint_test_bound {a c lam Lam σ τ s e : ℝ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam) (hs : s ^ 2 = 1)
    (B : CoefficientField 1) (hB : IsSectionTwoCoefficient lam Lam B)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hpar : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (hdpos : ∀ v ∈ oneDimensionalAxisBox a c, 0 < s * (v 0 - e))
    (hdnonneg : ∀ v ∈ closure (oneDimensionalAxisBox a c), 0 ≤ s * (v 0 - e))
    (v : Vec 1) (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ)
    (φ : Vec 1 → ℝ) (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφJ : tsupport φ ⊆ oneDimensionalAxisBox a c)
    (hφ : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1) :
    (∫ w, φ w ∂P K hJ (scalarQuery σ τ hστ.le v hv)) ≤
      intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
  let μ := P K hJ (scalarQuery σ τ hστ.le v hv)
  obtain ⟨Q, _hfirst, _hid, _hpos, _hsub, _hcomp, hrepr,
    _hmeas, _hend, _hkc, hsolve⟩ := hpar (fun _ _ _ _ => rfl)
  have hscaled : ∀ κ : ℝ, 0 ≤ κ → κ < 1 →
      κ * (∫ w, φ w ∂μ) ≤ intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
    intro κ hκ0 hκ1
    let F : BoundedBorel (Vec 1) :=
      ⟨fun w => κ * φ w, measurable_const.mul hφs.continuous.measurable,
        ⟨1, zero_le_one, fun w => by
          rw [abs_of_nonneg (mul_nonneg hκ0 (hφ w).1)]
          exact (mul_le_of_le_one_right hκ0 (hφ w).2).trans hκ1.le⟩⟩
    have hFJ : tsupport (fun w => κ * φ w) ⊆ oneDimensionalAxisBox a c :=
      tsupport_mul_subset_right.trans hφJ
    obtain ⟨V, hV, heval, _hunique⟩ := hsolve τ F
      ⟨contDiff_const.mul hφs, hφc.mul_left, by
        simpa only [movingDomain_stationary] using hFJ⟩
    have hdom := endpointHeat_terminal_domination hlam hκ0 hκ1 φ hφc hφ
      (fun w hw => hdpos w (hφJ hw))
    have hεbound : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        V (σ, v) ≤ intervalHeat lam (τ - σ + ε) (s * (v 0 - e)) := by
      filter_upwards [hdom, self_mem_nhdsWithin] with ε hdomε hε
      have hε0 : 0 < ε := hε
      apply interval_terminal_comparison hac hστ hlam B hB F V
        (endpointHeat lam τ ε s e) hV
      · intro p hp
        exact (contDiffAt_endpointHeat hlam p (by linarith only [hp.1.2, hε0])).continuousAt
          |>.continuousWithinAt
      · intro p hp
        exact (contDiffAt_endpointHeat hlam p (by linarith only [hp.1.2, hε0])).of_le (by simp)
      · intro p hp
        exact endpointHeat_operator_nonpos hlam hs B p (by linarith only [hp.1.2, hε0])
          (hdpos _ hp.2).le (interval_coefficient_lower B hB _ _)
      · intro w hw
        change κ * φ w ≤ intervalHeat lam (τ - τ + ε) (s * (w 0 - e))
        rw [sub_self, zero_add]
        by_cases hwφ : w ∈ tsupport φ
        · exact hdomε w hwφ
        · rw [image_eq_zero_of_notMem_tsupport hwφ, mul_zero]
          exact intervalErf_nonneg (div_nonneg (hdnonneg w hw) (by positivity))
      · intro p hp
        exact intervalErf_nonneg (div_nonneg (hdnonneg _ (frontier_subset_closure hp.2))
          (by positivity))
      · simpa only [movingDomain_stationary] using subset_closure
          ( by simpa only [movingDomain_stationary] using hv)
    have hlimit : Tendsto (fun ε => intervalHeat lam (τ - σ + ε) (s * (v 0 - e)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (intervalHeat lam (τ - σ) (s * (v 0 - e)))) := by
      have hc := (contDiffAt_intervalHeat hlam (τ - σ, s * (v 0 - e))
        (sub_pos.mpr hστ)).continuousAt
      have ht0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have ht1 : Tendsto (fun ε : ℝ => τ - σ + ε) (nhdsWithin 0 (Ioi 0))
          (𝓝 (τ - σ)) := by simpa only [add_zero] using ht0.const_add (τ - σ)
      have ht := ht1.prodMk_nhds (tendsto_const_nhds (x := s * (v 0 - e)))
      exact hc.tendsto.comp
        (f := fun ε : ℝ => (τ - σ + ε, s * (v 0 - e))) ht
    have hbound := ge_of_tendsto hlimit hεbound
    have he := heval σ hστ.le ⟨v, hv⟩
    rw [hrepr] at he
    have hi : (∫ w, φ w ∂μ) =
        ∫ w : EvolutionPosition (oneDimensionalAxisBox a c) stationary τ, φ w.1
          ∂parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩ := by
      exact integral_map measurable_subtype_coe.aemeasurable
        hφs.continuous.measurable.aestronglyMeasurable
    rw [hi, ← integral_const_mul]
    exact he ▸ hbound
  have ht : Tendsto (fun κ : ℝ => κ * (∫ w, φ w ∂μ)) (nhdsWithin 1 (Iio 1))
      (𝓝 (∫ w, φ w ∂μ)) := by
    have hκ : Tendsto (fun κ : ℝ => κ) (nhdsWithin 1 (Iio 1)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using hκ.mul_const (∫ w, φ w ∂μ)
  apply le_of_tendsto ht
  filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with κ hκ0 hκ1
  exact hscaled κ hκ0.le hκ1
end

section
open Set MeasureTheory HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay
/-- Smooth compact tests bounded by one determine an upper bound for supported mass. -/
theorem mass_le_of_interval_smooth_tests {U : Set (Vec 1)} (hU : IsOpen U)
    (μ : Measure (Vec 1)) [IsFiniteMeasure μ] (hμ : μ.restrict U = μ)
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ φ : Vec 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∀ w, 0 ≤ φ w ∧ φ w ≤ 1) → ∫ w, φ w ∂μ ≤ C) :
    μ.real univ ≤ C := by
  have hbound : μ U ≤ ENNReal.ofReal C := by
    rw [hU.measure_eq_iSup_isCompact μ]
    refine iSup_le fun A => iSup_le fun hAU => iSup_le fun hA => ?_
    obtain ⟨φ, hφ, hφc, hφU, hφr, hφA⟩ := SectionTwo.exists_smooth_cutoff hA hU hAU
    have hi := hφ.continuous.integrable_of_hasCompactSupport hφc (μ := μ)
    have hle : μ.real A ≤ ∫ w, φ w ∂μ := by
      rw [← integral_indicator_one hA.measurableSet]
      apply integral_mono ((integrable_const (1 : ℝ)).indicator hA.measurableSet) hi
      intro w
      by_cases hw : w ∈ A
      · simp only [indicator_of_mem hw, hφA w hw, le_refl]
      · simpa only [indicator_of_notMem hw] using (hφr w).1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (htest φ hφ hφc hφU hφr))
  have he : μ univ = μ U := by
    conv_lhs => rw [← hμ]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [Measure.real, he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- The endpoint test bound gives the total positive parabolic mass bound. -/
theorem interval_endpoint_mass_bound {a c lam Lam σ τ s e : ℝ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam) (hs : s ^ 2 = 1)
    (B : CoefficientField 1) (hB : IsSectionTwoCoefficient lam Lam B)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hpar : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (hdpos : ∀ w ∈ oneDimensionalAxisBox a c, 0 < s * (w 0 - e))
    (hdnonneg : ∀ w ∈ closure (oneDimensionalAxisBox a c), 0 ≤ s * (w 0 - e))
    (v : Vec 1) (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    (P K hJ (scalarQuery σ τ hστ.le v hv)).real univ ≤
      intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
  have hvJ : v ∈ oneDimensionalAxisBox a c := by
    simpa using hv
  apply mass_le_of_interval_smooth_tests
    (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac))
    (P K hJ (scalarQuery σ τ hστ.le v hv))
  · apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact P_compl_eq_zero_stationary K hJ _
  · exact intervalErf_nonneg (div_nonneg (hdpos v hvJ).le (by positivity))
  · intro φ hφs hφc hφJ hφ
    exact interval_endpoint_test_bound hac hστ hlam hs B hB hJ K hpar
      hdpos hdnonneg v hv φ hφs hφc hφJ hφ

private theorem master_mass_eq_marginal_mass {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (K : MovingFiberKernel Ω γ)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d) (hv : v ∈ movingDomain Ω γ σ)
    (hfirst : (parabolicMarginalKernel K hΩ σ τ hστ) ⟨v, hv⟩ =
      (K.fiberFirstMarginal hΩ σ τ hστ) (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z)) :
    (parabolicMarginalKernel K hΩ σ τ hστ ⟨v, hv⟩) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
  have hmap := K.map_fiberFirstMarginal_eq_firstMarginal hΩ σ τ hστ
    (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z)
  rw [← hfirst] at hmap
  have hq : evolutionQueryOfState Ω γ σ τ hστ
      (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z) = movingQuery σ τ hστ v z hv := rfl
  rw [hq] at hmap
  have h := congrArg (fun μ : Measure (Vec d) => μ univ) hmap
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ] at h
  simpa only [preimage_univ] using h


/-- Scalar marginal mass equals the ambient master mass of the same query. -/
theorem interval_parabolic_mass_eq_master {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (B : CoefficientField 1)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    P K hJ (scalarQuery σ τ hστ v hv) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
  obtain ⟨Q, hfirst, _⟩ := hp (fun _ _ _ _ => rfl)
  unfold P parabolicMarginalAmbientMeasure
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
  exact master_mass_eq_marginal_mass hJ K σ τ hστ v z hv (hfirst σ τ hστ ⟨v, hv⟩ z)

/-- The positive marginal is bounded by the half-line barrier at the nearer endpoint. -/
theorem interval_killing
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam m Lb a c : ℝ} (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hsetting : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hr : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K)
    (σ τ : ℝ) (hστ : σ < τ) (v : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    (P K hJ (scalarQuery σ τ hστ.le v hv)).real univ ≤
      intervalErf (min (v 0 - a) (c - v 0) / (2 * Real.sqrt (lam * (τ - σ)))) := by
  have hp := (interval_evolution_clauses hH hLE hac B b hsetting hJ S K hr).2.1
  have hleft := interval_endpoint_mass_bound hac hστ hsetting.1.1
    (s := 1) (e := a) (by norm_num) B hsetting.1 hJ K hp
    (fun w hw => by
      have h := mem_oneDimensionalAxisBox_iff.mp hw
      simpa only [one_mul, vecOneCoordinate] using sub_pos.mpr h.1)
    (fun w hw => by
      simpa only [one_mul] using sub_nonneg.mpr (interval_coordinate_closure hw).1) v hv
  have hright := interval_endpoint_mass_bound hac hστ hsetting.1.1
    (s := -1) (e := c) (by norm_num) B hsetting.1 hJ K hp
    (fun w hw => by
      have h := mem_oneDimensionalAxisBox_iff.mp hw
      change 0 < -1 * (w 0 - c)
      have hc : w 0 < c := h.2
      linarith)
    (fun w hw => by
      have h := (interval_coordinate_closure hw).2
      linarith) v hv
  rcases le_total (v 0 - a) (c - v 0) with hl | hr
  · rw [min_eq_left hl]
    simpa only [intervalHeat, one_mul] using hleft
  · rw [min_eq_right hr]
    convert hright using 1
    unfold intervalHeat
    congr 2
    ring

/-- Fourier total variation is bounded by scalar marginal mass on the same kernel. -/
theorem interval_fourier_tv_le_mass {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (B : CoefficientField 1)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z ξ : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ)
    (ν : ComplexMeasure (Vec 1))
    (hν : IsFourierProjection K (movingQuery σ τ hστ v z hv) ξ ν) :
    TV ν ≤ (P K hJ (scalarQuery σ τ hστ v hv)).real univ := by
  have h := (Measure.le_iff.mp (fourierProjection_variation_le K _ ξ ν hν))
    univ MeasurableSet.univ
  have hm : K.firstMarginal (movingQuery σ τ hστ v z hv) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
    rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  rw [hm, ← interval_parabolic_mass_eq_master hJ K B hp σ τ hστ v z hv] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h
end

section
open Set MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay
/-- A ball fits whenever both endpoint distances exceed its radius. -/
theorem interval_ball_subset_of_distance {a c R : ℝ} (hR : 0 < R) (v : Vec 1)
    (hd : R < min (v 0 - a) (c - v 0)) :
    euclideanBall v R ⊆ oneDimensionalAxisBox a c := by
  intro w hw
  rw [mem_oneDimensionalAxisBox_iff]
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR,
    vecEuclideanNorm_vec_one] at hw
  have hh := abs_lt.mp hw
  have hl := (lt_min_iff.mp hd).1
  have hr := (lt_min_iff.mp hd).2
  simp only [vecOneCoordinate]
  simp only [Pi.sub_apply] at hh
  constructor <;> linarith only [hh.1, hh.2, hl, hr]

/-- The length-independent boundary branch of the unit block. -/
theorem interval_boundary_block
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam m Lb a c : ℝ} (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hr : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K)
    (σ : ℝ) (v : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ)
    (hb : min (v 0 - a) (c - v 0) ≤ blockOuter Lb)
    (ξ : Vec 1) (hL : σ ≤ σ + blockTime m Lb)
    (ν : ComplexMeasure (Vec 1))
    (hν : IsFourierProjection K (movingQuery σ (σ + blockTime m Lb) hL v 0 hv) ξ ν) :
    TV ν ≤ intervalHeat lam (blockTime m Lb) (blockOuter Lb) := by
  have ht : 0 < blockTime m Lb := by
    unfold blockTime
    have h := blockL0_pos hs.2.2.1
    positivity
  have hp := (interval_evolution_clauses hH hLE hac B b hs hJ S K hr).2.1
  have hkill := interval_killing hH hLE hac B b hs hJ S K hr
    σ (σ + blockTime m Lb) (lt_add_of_pos_right σ ht) v hv
  have htv := interval_fourier_tv_le_mass hJ K B hp σ (σ + blockTime m Lb) hL
    v 0 ξ hv ν hν
  have hnorm : σ + blockTime m Lb - σ = blockTime m Lb := by ring
  rw [hnorm] at hkill
  exact htv.trans (hkill.trans (intervalHeat_mono_distance hs.1.1 ht hb))

/-- Case-I unit blocks have constants depending only on the source bounds. -/
theorem unit_frequency_block_interval
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam m Lb : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) :
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      ∀ (ξ : Vec 1), vecNormSq ξ = 1 →
      ∀ (σ : ℝ) (v : Vec 1)
      (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ)
      (hL : σ ≤ σ + L) (ν : ComplexMeasure (Vec 1)),
      IsFourierProjection K (movingQuery σ (σ + L) hL v 0 hv) ξ ν → TV ν ≤ 1 - δ := by
  obtain ⟨δ₁, hδ₁, hδ₁one, hi⟩ := interval_interior_block hH hLE lam Lam m Lb
    hlam hlamLam hm hmLb
  have ht : 0 < blockTime m Lb := by
    unfold blockTime
    have h := blockL0_pos hm
    positivity
  have hR : 0 < blockOuter Lb := by
    unfold blockOuter
    have h := blockRho_pos (hm.trans_le hmLb)
    positivity
  let δ₂ := 1 - intervalHeat lam (blockTime m Lb) (blockOuter Lb)
  have hδ₂ : 0 < δ₂ := sub_pos.mpr (intervalErf_lt_one (by
    exact div_nonneg hR.le (by positivity)))
  let δ := min δ₁ (min δ₂ (1 / 2))
  refine ⟨blockTime m Lb, δ, ht, lt_min hδ₁ (lt_min hδ₂ (by norm_num)),
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)), ?_⟩
  intro a c hac B b hs hJ S K hr ξ hξ σ v hv hL ν hν
  obtain ⟨hmono, hpar, _hcov⟩ := interval_evolution_clauses hH hLE hac B b hs hJ S K hr
  by_cases hfit : euclideanBall v (blockOuter Lb) ⊆ oneDimensionalAxisBox a c
  · exact (hi a c B b hs hJ S K hr hmono hpar ξ hξ σ v hv hfit hL ν hν).trans
      (sub_le_sub_left (min_le_left _ _) 1)
  · have hb : min (v 0 - a) (c - v 0) ≤ blockOuter Lb := by
      by_contra hn
      exact hfit (interval_ball_subset_of_distance hR v (lt_of_not_ge hn))
    have hbound := interval_boundary_block hH hLE hac B b hs hJ S K hr
      σ v hv hb ξ hL ν hν
    have hδle : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [δ₂] at hδle
    linarith
end

section
open Set MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay HypoellipticAleksandrov.KineticAleksandrov.Scaling
/-- Arbitrary nonzero frequencies conditions on their kinetic time scale. -/
theorem interval_frequency_blocks
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam m Lb : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) :
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (a c : ℝ) (_hac : a < c) (B : CoefficientField 1) (b : Vec 1 → Vec 1),
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ (hJ : MeasurableSet (oneDimensionalAxisBox a c))
      (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      ∀ (ξ : Vec 1), ξ ≠ 0 → ∀ (σ : ℝ) (v : oneDimensionalAxisBox a c),
      ∀ (ht : σ ≤ σ + L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))),
      TV (intervalFourierKernel K σ
        (σ + L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))) ht ξ v) ≤ 1 - δ := by
  obtain ⟨L, δ, hL, hδ, hδ1, hunit⟩ := unit_frequency_block_interval
    hH hLE lam Lam m Lb hlam hlamLam hm hmLb
  refine ⟨L, δ, hL, hδ, hδ1, ?_⟩
  intro a c hac B b hs hJ S K hr ξ hξ σ v ht
  obtain ⟨hrpos, hr2, hrunit⟩ := frequency_radius_identities hξ
  let r : {r : ℝ // 0 < r} := ⟨vecEuclideanNorm ξ ^ (-(1 / 3 : ℝ)), hrpos⟩
  let D := scaledDomain (oneDimensionalAxisBox a c) v.1 r
  let hmap := mapsDomain_interval a c σ v.1 0 b r
  let hDr := measurableSet_of_isAdmissibleEvolutionDomain (scaled_interval_admissible hac v.1 r)
  let K' := KineticAffineScaling.pushKernel hmap K
  let S' := fiberOperator K' hDr
  have hr' := realizes_ofRadius_interval a c σ hac v.1 0 b r hr
  have hs' := scaled_interval_setting lam Lam m Lb a c σ hac B b hs v.1 r
  have hv' : (0 : Vec 1) ∈ movingDomain D stationary 0 := by
    rw [movingDomain_stationary]
    change v.1 + r.1 • (0 : Vec 1) ∈ oneDimensionalAxisBox a c
    simpa only [smul_zero, add_zero] using v.2
  let q' := movingQuery 0 L hL.le (0 : Vec 1) 0 hv'
  let ν' := fourierProjection K' q' (r.1 ^ 3 • ξ)
  have hν' := fourierProjection_spec K' q' (r.1 ^ 3 • ξ)
  have hunit' := hunit ((a - v.1 0) / r.1) ((c - v.1 0) / r.1)
    (scaled_interval_endpoints hac v.1 r) (scaledCoefficient B σ v.1 r) (scaledDrift b v.1 r)
  rw [← scaledDomain_interval a c v.1 r] at hunit'
  have hνunit : IsFourierProjection K' (movingQuery 0 (0 + L)
      (by simpa only [zero_add] using hL.le) 0 0 hv') (r.1 ^ 3 • ξ) ν' := by
    simpa only [zero_add] using hν'
  have hbound := hunit' hs' hDr S' K' hr' (r.1 ^ 3 • ξ) hrunit
    0 0 hv' (by simpa only [zero_add] using hL.le) ν' hνunit
  let ν := intervalFourierKernel K σ
    (σ + L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))) ht ξ v
  have hquery : KineticAffineScaling.queryMap hmap q' =
      movingQuery σ (σ + L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))) ht v.1 0
        (by simpa only [movingDomain_stationary] using v.2) := by
    apply Subtype.ext
    change (σ + r.1 ^ 2 * 0, σ + r.1 ^ 2 * L,
      v.1 + r.1 • (0 : Vec 1), (0 : Vec 1) +
        (r.1 ^ 2 * 0) • b v.1 + r.1 ^ 3 • (0 : Vec 1)) = _
    change (σ + r.1 ^ 2 * 0, σ + r.1 ^ 2 * L,
      v.1 + r.1 • (0 : Vec 1), (0 : Vec 1) +
        (r.1 ^ 2 * 0) • b v.1 + r.1 ^ 3 • (0 : Vec 1)) =
      (σ, σ + L * vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ)), v.1, 0)
    simp only [mul_zero, add_zero, smul_zero, zero_smul]
    have hr2' := hr2
    rw [hr2', mul_comm L]
  have hν : IsFourierProjection K (KineticAffineScaling.queryMap hmap q') ξ ν := by
    rw [hquery]
    exact intervalFourierKernel_spec K _ _ ht ξ v
  have htv := (realizes_ofRadius_interval_fourier_tv a c σ hac v.1 0 b r hr hr'
    q' ξ ν ν' hν hν').2
  change (totalVariationNorm ν).toReal ≤ 1 - δ
  rw [htv]
  exact hbound
end

end HypoellipticAleksandrov.KineticAleksandrov.Interval
