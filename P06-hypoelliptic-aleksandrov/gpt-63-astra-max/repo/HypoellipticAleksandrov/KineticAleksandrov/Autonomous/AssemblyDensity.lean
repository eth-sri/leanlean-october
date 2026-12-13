module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BelowFourBandArrivalKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisits
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PreliminaryP6
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TimeBinConvolutionYoung
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeWindowIntegrals

/-! # Genuine per-entrance short-time counting inequalities before outer domination -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory

/-- The actual localized quadratic is bounded above by nine-sixteenths r squared everywhere. -/
theorem visitTimeQuadratic_le c b (p : Point) :
    visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0) ≤
      9 * c.r ^ 2 / 16 := by
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have hh := mul_le_mul_of_nonneg_right he.2 (by positivity : 0 ≤ 9 * c.r ^ 2 / 16)
  simp only [one_mul] at hh
  exact (mul_le_mul_of_nonneg_left (visitQuadratic_le c (p.velocity 0)) he.1).trans hh

/-- The true short-time count inequality holds for each actual entrance, with a universal cutoff. -/
theorem visitTimeQuadratic_entrance_mass_bound : ∃ D, 0 ≤ D ∧
    ∀ lam Lam hlam hLam (A : SmoothAutonomous lam Lam)
      c J s T b P
      (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) n,
      let mu := visitEntrancePiece hlam hLam A c J s T P n
      let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
      let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T
      let B := visitBoundary s T (visitActiveInterval c) J
      5 * c.r ^ 2 / 16 * (mu {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal ≤
        9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal +
          (9 * D / 16 + 2 * Lam) *
            ((G ∘ₘ mu) {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_activeGreen_integral_bound
  refine ⟨D, hD, ?_⟩
  intro lam Lam hlam hLam A c J s T b P hP n
  have hx :
    let mu := visitEntrancePiece hlam hLam A c J s T P n
    let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
    let B := visitBoundary s T (visitActiveInterval c) J
    (∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
      ∂E ∘ₘ mu) ≤ 9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal := by
    let mu := visitEntrancePiece hlam hLam A c J s T P n
    let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
    let B := visitBoundary s T (visitActiveInterval c) J
    let f := fun p : Point => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)
    have hiE :=
      visitTimeQuadratic_integrable_activeExitMixture hlam hLam A c J s T b mu
    have hz : (∫ p, f p ∂(E ∘ₘ mu).restrict B) = 0 :=
      visitTimeQuadratic_outgoing_integral_zero hlam hLam A c J s T b P n
    have hs := integral_add_compl (measurableSet_visitBoundary s T (visitActiveInterval c) J) hiE
    rw [hz, zero_add] at hs
    refine hs.symm.le.trans ?_
    simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using
      (integral_mono_ae (hiE.restrict (s := Bᶜ))
        (integrable_const (9 * c.r ^ 2 / 16))
        (Filter.Eventually.of_forall (visitTimeQuadratic_le c b)))
  have hg := hd lam Lam hlam hLam A c J s T b (visitEntrancePiece hlam hLam A c J s T P n) inferInstance
  have hh := by
    classical
    let mu := visitEntrancePiece hlam hLam A c J s T P n
    let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
    let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T
    let f := fun q : Point => visitTimeCutoff b c.r c.positive q.time *
      visitQuadratic c (q.velocity 0)
    let g := fun p => forwardScalarOperator A.a f p
    have hE :=
      visitTimeQuadratic_integrable_activeExitMixture hlam hLam A c J s T b mu
    have hG :=
      visitTimeQuadratic_operator_integrable_activeGreenMixture hlam hLam A c J s T b mu
    have hiE : Integrable (fun p => ∫ q, f q ∂E p) mu := by
      rw [Measure.comp_eq_comp_const_apply] at hE
      exact hE.integral_comp
    have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
      rw [Measure.comp_eq_comp_const_apply] at hG
      exact hG.integral_comp
    have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) - ∫ q, g q ∂G p := by
      filter_upwards [visitEntrancePiece_ae_activePole hlam hLam A c J s T P hP n]
        with p hp
      let ep := visitPoleInclusion (visitActiveUnion c J) s T ⟨p, hp⟩
      have he : E p = finiteUnionExit hlam hLam A (visitActiveUnion c J) T ep := by
        change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then
          finiteUnionExit hlam hLam A (visitActiveUnion c J) T
            (visitPoleInclusion _ s T ⟨p, ht⟩) else 0) = _
        rw [dite_eq_left]
      have hg : G p = finiteUnionGreen hlam hLam A (visitActiveUnion c J) T ep := by
        change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then
          finiteUnionGreen hlam hLam A (visitActiveUnion c J) T
            (visitPoleInclusion _ s T ⟨p, ht⟩) else 0) = _
        rw [dite_eq_left]
      have hh := by
        apply visitUnion_identity_bounded_smooth hlam hLam A (visitActiveUnion c J) T ep
          (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0))
        · exact visitTimeQuadratic_smooth c _ (visitTimeCutoff_properties b c.r c.positive).1
        · obtain ⟨D, _hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
          refine ⟨max (9 * c.r ^ 2 / 16) (9 * D / 16 + 2 * Lam), ?_⟩
          intro p hp
          have hv :=
            subset_closure ((visitActiveUnion_carrier c J).le hp).1
          have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
          have hf := visitQuadratic_nonneg c hv
          constructor
          · rw [abs_mul, abs_of_nonneg he.1, abs_of_nonneg hf]
            have hm := mul_le_mul_of_nonneg_right he.2 hf
            simp only [one_mul] at hm
            exact (hm.trans (visitQuadratic_le c _)).trans (le_max_left _ _)
          · exact (hd c b lam Lam hlam A p hv).trans (le_max_right _ _)
      rw [← he, ← hg] at hh
      exact hh
    change (∫ p, f p ∂mu) = (∫ p, f p ∂E ∘ₘ mu) - ∫ p, g p ∂G ∘ₘ mu
    rw [integral_congr_ae hp, integral_sub hiE hiG]
    rw [nested_integral_bind mu E E.measurable f hE,
      nested_integral_bind mu G G.measurable g hG]
  have visitTimeQuadratic_entrance_integral_lower :
    5 * c.r ^ 2 / 16 *
    (visitEntrancePiece hlam hLam A c J s T P n
      {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal ≤
    ∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
      ∂visitEntrancePiece hlam hLam A c J s T P n := by
    let mu := visitEntrancePiece hlam hLam A c J s T P n
    let W := {p : Point | p.time ∈ Icc b (b + c.r ^ 2)}
    have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
    have visitTimeQuadratic_integrable_entrance :
      Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0))
      (visitEntrancePiece hlam hLam A c J s T P n) := by
      apply visitTimeQuadratic_integrable_of_active_support
      exact (visitGamma_ae_closedEntrance P c J s T _ _ n).mono
        (fun p hp => subset_closure (visitClosedEntrance_subset_active c hp))
    have hi := integral_mono_ae ((integrable_const (5 * c.r ^ 2 / 16)).indicator hW)
      (visitTimeQuadratic_integrable_entrance) (by
        filter_upwards [visitGamma_ae_closedEntrance P c J s T _ _ n] with p hp
        by_cases ht : p ∈ W
        · rw [indicator_of_mem ht, visitTimeCutoff_eq_one b c.r c.positive ht, one_mul]
          exact visitQuadratic_entrance_lower c hp
        · rw [indicator_of_notMem ht]
          exact mul_nonneg ((visitTimeCutoff_properties b c.r c.positive).2 p.time).1
            ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
              (visitQuadratic_entrance_lower c hp)))
    rw [integral_indicator hW, integral_const] at hi
    simpa only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] using hi
  have hi := (visitTimeQuadratic_entrance_integral_lower).trans hh.le
  exact hi.trans (add_le_add hx hg)

/-- The actual short-time counting inequality sums over any finite number of visits. -/
theorem visitTimeQuadratic_partial_mass_bound : ∃ D, 0 ≤ D ∧
    ∀ lam Lam hlam hLam (A : SmoothAutonomous lam Lam)
      c J s T b P
      (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N,
      let mu := visitEntrancePiece hlam hLam A c J s T P
      let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
      let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T
      let B := visitBoundary s T (visitActiveInterval c) J
      5 * c.r ^ 2 / 16 *
        (∑ n ∈ Finset.range N, (mu n {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal) ≤
        9 * c.r ^ 2 / 16 *
          (∑ n ∈ Finset.range N, (((E ∘ₘ mu n).restrict Bᶜ) univ).toReal) +
        (9 * D / 16 + 2 * Lam) *
          (∑ n ∈ Finset.range N,
            ((G ∘ₘ mu n) {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal) := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_entrance_mass_bound
  refine ⟨D, hD, ?_⟩
  intro lam Lam hlam hLam A c J s T b P hP N
  simpa only [Finset.mul_sum, Finset.sum_add_distrib] using (Finset.sum_le_sum (s := Finset.range N)
    (fun n _ => hd lam Lam hlam hLam A c J s T b P hP n))

/-! # A uniform short-time bound for actual finite entrance sums -/

/-- The short-time counting constant is uniform in the coefficient, clock, and outer strip. -/
theorem exists_visitTime_partial_constant {lam Lam}
    hlam hLam :
    ∃ C, 0 < C ∧
      ∀ (A : SmoothAutonomous lam Lam) c J s T b (_hT : s < T)
        P (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N,
        (∑ n ∈ Finset.range N,
          (visitEntrancePiece hlam hLam A c J s T P n
            {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal) ≤ C := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_partial_mass_bound
  let M := 9 * D / 16 + 2 * Lam
  have hM : 0 ≤ M := by dsimp [M]; linarith
  refine ⟨9 / 5 + 48 * M / 5, by positivity, ?_⟩
  intro A c J s T b hT P hP N
  have h := hd lam Lam hlam hLam A c J s T b P hP N
  have he := visitRetainedExit_partial_real_mass_le_one hlam hLam A c J s T hT P hP N
  have hg := by
    let W : Set Point := {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}
    have hm := visitActiveGreen_partial_le hlam hLam A c J s T hT P hP N W
    rw [visitOuterGreen_eq_strip hlam hLam A J s T P hP] at hm
    have ht := stripGreen_timeMarginal hlam hLam A J T
      ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩
      (Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)) isClosed_Icc.measurableSet
    rw [Real.volume_Icc] at ht
    have hw : b + 2 * c.r ^ 2 - (b - c.r ^ 2) = 3 * c.r ^ 2 := by ring
    rw [hw] at ht
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans ht)
    rw [ENNReal.toReal_ofReal (by positivity), visit_partial_real_mass _ N W
      (isClosed_Icc.measurableSet.preimage continuous_time.measurable)] at hh
    exact hh
  dsimp only at h he hg
  have hh := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left hg hM))
  have hr : 0 < c.r ^ 2 := pow_pos c.positive _
  change _ ≤ 9 * c.r ^ 2 / 16 * 1 + M * (3 * c.r ^ 2) at hh
  nlinarith only [hh, hr]

/-! # Uniform short-time bounds for the full actual entrance counting measure -/

/-! # The source short-time entrance estimate, including the initial atom -/

/-- The literal source half-open short-time window satisfies the same uniform count bound. -/
theorem visit_short_time_mass {lam Lam} hlam hLam :
    ∃ C, 0 < C ∧
      ∀ (A : SmoothAutonomous lam Lam) c Z0 R hR
        P hP b,
        visitStartsQ hlam hLam A c Z0 R hR P hP
          {p | p.time ∈ Ioc b (b + c.r ^ 2)} ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := exists_visitTime_partial_constant hlam hLam
  have hc : ∀ A c J s T b (_hT : s < T) P (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier), Measure.sum (visitEntrancePiece hlam hLam A c J s T P) {p | p.time ∈ Icc b (b + c.r ^ 2)} ≤ ENNReal.ofReal C := by
    intro A c J s T b hT P hP
    let W : Set Point := {p | p.time ∈ Icc b (b + c.r ^ 2)}
    have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
    rw [Measure.sum_apply _ hW]
    apply ENNReal.tsum_le_of_sum_range_le
    intro N
    rw [← Measure.finsetSum_apply]
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ W) hC.le).mpr
    rw [visit_partial_real_mass _ N W hW]
    exact hc A c J s T b hT P hP N
  have hc : ∀ A c Z0 R hR P hP b, visitStartsQ hlam hLam A c Z0 R hR P hP {p | p.time ∈ Icc b (b + c.r ^ 2)} ≤ ENNReal.ofReal C := by
    intro A c Z0 R hR P hP b
    exact hc A c (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2) b
      (by nlinarith [sq_pos_of_pos hR]) P (visitCylinderStart_mem Z0 R hR P hP)
  refine ⟨C, hC, ?_⟩
  intro A c Z0 R hR P hP b
  have hs : {p : Point | p.time ∈ Ioc b (b + c.r ^ 2)} ⊆
      {p | p.time ∈ Icc b (b + c.r ^ 2)} := fun _ hp => ⟨hp.1.le, hp.2⟩
  exact (measure_mono hs).trans (hc A c Z0 R hR P hP b)

open Filter
open scoped ENNReal

/-! # The source integrated time-bin density q-power estimate -/

/-- Full-position output bins partition the entire active observation region. -/
theorem entranceOutputBin_iUnion c :
    (⋃ j : ℤ, entranceOutputBin c j) = {p | p.velocity 0 ∈ c.active} := by
  unfold entranceOutputBin
  rw [← iUnion_inter, iUnion_entranceTimeBin c.r c.positive, univ_inter]

/-- The genuine time-bin convolution gives the source global q-power density estimate. -/
theorem entrance_density_power_sum
    {lam Lam} hlam hLam
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      c nu [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
      (∫⁻ z, positionMixtureDensity hlam hLam A c nu z ^ q ∂volume) ≤
        ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
          ∑' k : ℤ, nu (entranceTimeBin c.r k) ^ q := by
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := entrance_source_bin_norm
    pushforwardStatement_holds restartTailStatement_holds
      hlam hLam q hq
  have hd : ∀ A c nu [IsFiniteMeasure nu], (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) → ∀ j, positionPositiveNorm (volume.restrict (entranceOutputBin c j)) q (positionMixtureDensity hlam hLam A c nu) ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) * ∑' k : ℤ, entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k) := by
    intro A c nu hfinite hnu j
    rw [(show positionMixtureDensity hlam hLam A c nu = fun z => ∑' k : ℤ, positionMixtureDensity hlam hLam A c (nu.restrict (entranceTimeBin c.r k)) z from by
        have he := by
          have hh := Measure.restrict_iUnion (μ := nu) (entranceTimeBin_pairwise c.r)
            (measurableSet_entranceTimeBin c.r)
          rw [iUnion_entranceTimeBin c.r c.positive, Measure.restrict_univ] at hh
          exact hh
        calc
          _ = positionMixtureDensity hlam hLam A c
              (Measure.sum (fun k => nu.restrict (entranceTimeBin c.r k))) :=
            congrArg (positionMixtureDensity hlam hLam A c) he
          _ = _ := by funext z; exact lintegral_sum_measure _ _)]
    apply (positionPositiveNorm_tsum (volume.restrict (entranceOutputBin c j)) q hq.1.le
      (fun k => positionMixtureDensity hlam hLam A c
        (nu.restrict (entranceTimeBin c.r k)))
      (fun k => measurable_positionMixtureDensity hlam hLam A c
        (nu.restrict (entranceTimeBin c.r k)))).trans
    calc
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k) :=
        ENNReal.tsum_le_tsum (hd A c nu hnu j)
      _ = _ := by simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]
  let W := ∑' k : ℤ, Real.exp (-c₀ * |(k : ℝ)|)
  have hs := position_exp_abs_summable c₀ hc₀
  have hw (k : ℤ) : 0 ≤ Real.exp (-c₀ * |(k : ℝ)|) := (Real.exp_pos _).le
  have hW := hs.tsum_pos hw 0 (Real.exp_pos _)
  let D := C * Real.exp c₀ * W
  have hD : 0 < D := mul_pos (mul_pos hC (Real.exp_pos _)) hW
  refine ⟨D ^ q, Real.rpow_pos_of_pos hD q, ?_⟩
  intro A c nu hfinite hnu
  have hq0 : 0 < q := by linarith [hq.1]
  have entranceMixtureDensity_power_partition :
    (∫⁻ z, positionMixtureDensity hlam hLam A c nu z ^ q ∂volume) =
    ∑' j : ℤ, positionPositiveNorm (volume.restrict (entranceOutputBin c j)) q
      (positionMixtureDensity hlam hLam A c nu) ^ q := by
    let F := positionMixtureDensity hlam hLam A c nu
    let U := {z : Point | z.velocity 0 ∈ c.active}
    have hU : MeasurableSet U :=
      isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
    have he : (∫⁻ z, F z ^ q ∂volume) = ∫⁻ z in U, F z ^ q ∂volume := by
      rw [← lintegral_indicator hU]
      apply lintegral_congr_ae
      filter_upwards [by
          apply (ae_withDensity_iff (measurable_positionMixtureDensity hlam hLam A c nu)).mp
          rw [withDensity_positionMixtureDensity pushforwardStatement_holds hlam hLam]
          apply Measure.ae_comp_of_ae_ae
            (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
          filter_upwards [hnu] with e he
          rw [← withDensity_positionActiveDensity pushforwardStatement_holds hlam hLam]
          apply (ae_withDensity_iff ((measurable_positionActiveDensity hlam hLam A c).comp
            (measurable_const.prodMk measurable_id))).mpr
          filter_upwards [timeActiveDensity_support pushforwardStatement_holds hlam hLam A c e he]
            with z hz hn
          exact (hz hn).2]
        with z hz
      by_cases h : z ∈ U
      · simp only [indicator_of_mem h]
      · have hf : F z = 0 := by by_contra hn; exact h (hz hn)
        simp [indicator_of_notMem h, hf, ENNReal.zero_rpow_of_pos hq0]
    rw [he]
    change (∫⁻ z in {p | p.velocity 0 ∈ c.active}, F z ^ q ∂volume) = _
    rw [← entranceOutputBin_iUnion,
      lintegral_iUnion (measurableSet_entranceOutputBin c) (fun i j hij => (entranceTimeBin_pairwise c.r hij).mono inter_subset_left inter_subset_left)]
    apply tsum_congr
    intro j
    exact (positionPositiveNorm_rpow _ q hq0 F).symm
  rw [entranceMixtureDensity_power_partition]
  calc
    _ ≤ ∑' j : ℤ, (ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
        ∑' k : ℤ, entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k)) ^ q :=
      ENNReal.tsum_le_tsum (fun j => ENNReal.rpow_le_rpow (hd A c nu hnu j) hq0.le)
    _ = ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ∑' j : ℤ, (∑' k : ℤ, entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k)) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ((ENNReal.ofReal (Real.exp c₀) * ENNReal.ofReal W) ^ q *
          ∑' k : ℤ, nu (entranceTimeBin c.r k) ^ q) := by
      rw [← (ENNReal.ofReal_tsum_of_nonneg hw hs).symm]
      exact mul_le_mul_right (entrance_convolution_power_sum c₀ hc₀
        (fun k => nu (entranceTimeBin c.r k)) q hq.1) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)),
        ENNReal.ofReal_rpow_of_pos
          (mul_pos (mul_pos hC (Real.rpow_pos_of_pos c.positive _))
            (mul_pos (Real.exp_pos _) hW))]
      congr 2
      have hbase : C * c.r ^ (6 / q - 4) * (Real.exp c₀ * W) =
          D * c.r ^ (6 / q - 4) := by ring
      rw [hbase, Real.mul_rpow hD.le (Real.rpow_nonneg c.positive.le _),
        ← Real.rpow_mul c.positive.le]
      congr 2
      field_simp

/-! # Real density representatives and the integrated entrance estimate -/

/-- Total and short-window starting masses yield the exact source integrated norm scaling. -/
theorem entrance_density_from_counts
    {lam Lam} hlam hLam
    q (hq : 1 < q ∧ q < 3 / 2) B M (hB : 0 < B) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c
      nu [IsFiniteMeasure nu] b, 0 ≤ b →
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
      nu univ ≤ ENNReal.ofReal (B * b) →
      (∀ k, nu (entranceTimeBin c.r k) ≤ ENNReal.ofReal M) →
      ∃ G, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        enlargedActiveGreen hlam hLam A c nu =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤
          C * c.r ^ (6 / q - 4) * b ^ (1 / q) := by
  obtain ⟨C, hD, hd⟩ := entrance_density_power_sum hlam hLam q hq
  let D := C
  have hd : ∀ A c nu [IsFiniteMeasure nu], (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) → ∃ G, Measurable G ∧ (∀ z, 0 ≤ G z) ∧ enlargedActiveGreen hlam hLam A c nu = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧ MemLp G (ENNReal.ofReal q) volume ∧ (∫⁻ z, ‖G z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal (D * c.r ^ (6 - 4 * q)) * ∑' k : ℤ, nu (entranceTimeBin c.r k) ^ q := by
    intro A c nu hfinite hnu
    have hq0 : 0 < q := by linarith [hq.1]
    let F := positionMixtureDensity hlam hLam A c nu
    have : IsFiniteMeasure (enlargedActiveGreen hlam hLam A c nu) :=
      enlargedActiveGreen_isFiniteMeasure hlam hLam A c nu
    obtain ⟨hG, hG0, hGd, hGi⟩ := position_density_real volume
      (enlargedActiveGreen hlam hLam A c nu) F (measurable_positionMixtureDensity hlam hLam A c nu)
        (withDensity_positionMixtureDensity pushforwardStatement_holds
          hlam hLam A c nu) q
    have hbound := hd A c nu hnu
    have hsum := entranceTimeBin_mass_rpow_sum nu c.r c.positive q hq.1.le (nu univ)
      (fun _ => measure_mono (subset_univ _))
    have hi := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hsum.trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _)
        (ENNReal.rpow_lt_top_of_nonneg (by linarith [hq.1]) (measure_ne_top _ _)))))
    rw [← hGi] at hi
    refine ⟨fun z => (F z).toReal, hG, hG0, hGd, ?_, ?_⟩
    · change _ < ⊤
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
        hG.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hi.ne
    · rwa [hGi]
  let C := (D * B * M ^ (q - 1)) ^ (1 / q)
  have hbase : 0 < D * B * M ^ (q - 1) :=
    mul_pos (mul_pos hD hB) (Real.rpow_pos_of_pos hM _)
  refine ⟨C, Real.rpow_pos_of_pos hbase _, ?_⟩
  intro A c nu hfinite b hb hnu htotal hshort
  obtain ⟨G, hGm, hG0, hGd, hGp, hGi⟩ := hd A c nu hnu
  have hq0 : 0 < q := by linarith [hq.1]
  have hsum := entranceTimeBin_mass_rpow_sum nu c.r c.positive q hq.1.le _ hshort
  have hn : eLpNorm G (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (C * c.r ^ (6 / q - 4) * b ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
      hGm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    apply (ENNReal.rpow_le_rpow (by
      calc
        _ ≤ ENNReal.ofReal (D * c.r ^ (6 - 4 * q)) *
            (nu univ * ENNReal.ofReal M ^ (q - 1)) := hGi.trans (mul_le_mul_right hsum _)
        _ ≤ ENNReal.ofReal (D * c.r ^ (6 - 4 * q)) *
            (ENNReal.ofReal (B * b) * ENNReal.ofReal M ^ (q - 1)) := by gcongr
        _ = _ := by
          rw [ENNReal.ofReal_rpow_of_pos hM, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hD.le (Real.rpow_nonneg c.positive.le _)),
            ← ENNReal.ofReal_mul (mul_nonneg
              (mul_nonneg hD.le (Real.rpow_nonneg c.positive.le _)) (mul_nonneg hB.le hb))]) (one_div_nonneg.mpr hq0.le)).trans_eq
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (mul_nonneg
        (mul_nonneg hD.le (Real.rpow_nonneg c.positive.le _)) (mul_nonneg hB.le hb))
          (Real.rpow_nonneg hM.le _)) (one_div_nonneg.mpr hq0.le)]
    congr 1
    have he : D * c.r ^ (6 - 4 * q) * (B * b) * M ^ (q - 1) =
        D * B * M ^ (q - 1) * c.r ^ (6 - 4 * q) * b := by ring
    rw [he, Real.mul_rpow (mul_nonneg hbase.le (Real.rpow_nonneg c.positive.le _)) hb,
      Real.mul_rpow hbase.le (Real.rpow_nonneg c.positive.le _),
      ← Real.rpow_mul c.positive.le]
    grind
  refine ⟨G, hGm, hG0, hGd, hGp, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.rpow_nonneg c.positive.le _))
        (Real.rpow_nonneg hb _)))

/-! # The literal entrance-density theorem on the clipped cylinder

Source: companion paper, (8.21). The counting and domination
estimates are used as proved; no analytic premise replaces their conclusions.
-/

/-! # The literal source entrance lemma

Source: companion paper, Lemma 8.6. This theorem assembles the actual
clipped-cylinder count, the mass, time and domination estimates and the proved
time-bin density estimate.
-/

/-- The exact source entrance proposition holds relative to the PDE classical inputs. -/
theorem entranceStatement_holds :
    EntranceStatement := by
  intro lam Lam hlam hLam
  constructor
  · obtain ⟨B, hB, hb⟩ := exists_visitStartsQ_mass_constant hlam hLam
    obtain ⟨M, hM, hm⟩ := visit_short_time_mass hlam hLam
    refine ⟨B + M, add_pos hB hM, ?_⟩
    intro A c Z0 R hR P hP _hcore
    refine ⟨visitStartsQ_isFiniteMeasure hlam hLam A c Z0 R hR P hP,
      entrance_visitStartsQ_ae_closedEntrance hlam hLam A c Z0 R hR P hP,
      ?_, ?_, ?_⟩
    · apply (hb A c Z0 R hR P hP).trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le)
      exact add_nonneg zero_le_one (div_nonneg hR.le c.positive.le)
    · intro a
      exact (hm A c Z0 R hR P hP a).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hB.le))
    · exact (core_green_le_visitGreen hlam hLam A c Z0 R hR P hP).trans_eq
        (congrArg (·.restrict {p | p.velocity 0 ∈ c.core})
          (entrance_coreAllTimeGreen_eq hlam hLam A c (visitStartsQ hlam hLam A c Z0 R hR P hP)))
  · intro q hq
    obtain ⟨B, hB, hb⟩ := exists_visitStartsQ_mass_constant hlam hLam
    obtain ⟨M, hM, hm⟩ := visit_short_time_mass hlam hLam
    obtain ⟨C, hC, hc⟩ := entrance_density_from_counts hlam hLam q hq B M hB hM
    refine ⟨C, hC, ?_⟩
    intro A c Z0 R hR P hP _hcore
    have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
    let nu := visitStartsQ hlam hLam A c Z0 R hR P hP
    have : IsFiniteMeasure nu := visitStartsQ_isFiniteMeasure hlam hLam A c Z0 R hR P hP
    obtain ⟨G, hGm, hG0, hGd, hGp, hGn⟩ := hc A c nu (1 + R / c.r)
      (by positivity [c.positive])
        ((entrance_visitStartsQ_ae_closedEntrance hlam hLam A c Z0 R hR P hP).mono
          (fun _ h => visitClosedEntrance_subset_active c h)) (hb A c Z0 R hR P hP) (fun k => by
        simpa [entranceTimeBin, add_mul, one_mul] using
          hm A c Z0 R hR P hP (k * c.r ^ 2))
    let Q := {p : Point | p.velocity 0 ∈ c.core}
    let mu := (stripGreen hlam hLam A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP)).restrict Q
    have hmajor :=
      ((core_green_le_visitGreen hlam hLam A c Z0 R hR P hP).trans_eq (congrArg (·.restrict Q)
        (entrance_coreAllTimeGreen_eq hlam hLam A c nu))).trans
        Measure.restrict_le_self
    have : IsFiniteMeasure (enlargedActiveGreen hlam hLam A c nu) :=
      enlargedActiveGreen_isFiniteMeasure hlam hLam A c nu
    have : IsFiniteMeasure mu := isFiniteMeasure_of_le _ hmajor
    obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ :=
      density_of_le_withDensity volume mu G hGm hG0 (ENNReal.ofReal q) hGp (hmajor.trans_eq hGd)
    let D := densityObservationStrip Z0 R hR
    refine ⟨g, ⟨hgm, hg0,
      (Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae (by
        let H := capacityCylinderInterval Z0 R hR
        let ep := capacityCylinderPole Z0 P R hR hP
        let K := (stripEvolution hlam hLam A H).2
        filter_upwards [reconstruction_green_ae_time_gt H K (Z0.time + R ^ 2) ep,
          stripGreenOfKernel_ae_mem_stripPast H K (Z0.time + R ^ 2) ep] with p hp hq
        exact ⟨hP.1.trans hp, hq.1, hq.2⟩))).symm.trans ((congrArg (·.restrict D) hgd).trans
        (restrict_withDensity ((continuous_time.measurable measurableSet_Ioi).inter
          ((continuous_time.measurable measurableSet_Iio).inter
            (isOpen_Ioo.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable))) (fun p => ENNReal.ofReal (g p))))⟩, hgp.restrict D, ?_⟩
    exact (ENNReal.toReal_mono hGp.ne_top ((eLpNorm_restrict_le g (ENNReal.ofReal q) volume D).trans hgn)).trans hGn

/-! # Improved density in cylinders whose velocities meet the region near zero -/

/-- The source geometric-cover density theorem from the band estimate and zero capacity. -/
theorem below_four_near_velocity_density (hband : BelowFourBandStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) hLam alpha q
    (ha : bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1)
    (hq : 1 < q ∧ q < (4 - (1 - alpha)) / (3 - (1 - alpha))) :
    ∃ C, 0 < C ∧ ∀ A
      Z₀ R hR P
      hP,
      |Z₀.velocity 0| ≤ 8 * R →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR) =
          (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (6 / q - 4) := by
  have hx := belowFour_exponent_range lam Lam hlam hLam alpha q ha hq
  let delta := 4 - 3 * q + (1 - alpha) * (q - 1)
  have hd := hx.2.2
  have hq0 := zero_lt_one.trans hq.1
  obtain ⟨C, hC, hc⟩ := hband lam Lam hlam hLam alpha q ha ⟨hq.1, hx.2.1⟩
  let total := ∑' j, geometricBandPower delta j
  have ht := geometricBandPower_tsum_pos delta hd
  refine ⟨(2 * C * total) ^ (1 / q), by positivity, ?_⟩
  intro A Z₀ R hR P hP hnear
  let Q := forwardCylinder Z₀ R hR
  let D := densityObservationStrip Z₀ R hR
  let ν := stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
    (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)
  let S : Bool × ℕ → Set Point := fun i =>
    {z | z.velocity 0 ∈ (geometricCoreClock R hR i.2 i.1).core}
  have hS i : MeasurableSet (S i) :=
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have hQ := (isOpen_forwardCylinder Z₀ R hR).measurableSet
  have hQD : Q ⊆ D := cylinder_subset_density_strip Z₀ R hR
  have hlocal (i : Bool × ℕ) : ∃ f : Point → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      ν.restrict (S i) = (volume.restrict D).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      MemLp f (ENNReal.ofReal q) (volume.restrict D) ∧
      (eLpNorm f (ENNReal.ofReal q) (volume.restrict D)).toReal ≤
        (C * R ^ (6 - 4 * q) * geometricBandPower delta i.2) ^ (1 / q) := by
    have hb := hc A (geometricCoreClock R hR i.2 i.1) Z₀ R hR P hP
      (by
        have h := geometricCoreScale_pos R hR i.2
        cases i.1 <;> simp only [geometricCoreClock, Bool.false_eq_true, ↓reduceIte,
          abs_neg, abs_of_pos h] <;> ring)
      (geometricCoreClock_radius R hR i.2 i.1)
    have hr : (geometricCoreClock R hR i.2 i.1).r / R = 4 * (7 / 8 : ℝ) ^ i.2 := by
      dsimp [geometricCoreClock, geometricCoreScale]
      field_simp [ne_of_gt hR]
      ring
    simpa [hr, geometricBandPower] using hb
  choose f hfm hf0 hfd hfp hfn using hlocal
  have hcover : (ν.restrict Q) (⋃ i, S i)ᶜ = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion hS).compl]
    apply measure_mono_null (t := {z | z.velocity 0 = 0})
    · intro z hz
      by_contra hv
      have hvQ := (capacityCylinderPole Z₀ z R hR hz.2).2.2
      obtain ⟨j, s, hs⟩ := geometricCoreClock_covers R (z.velocity 0) hR hv (by
        have h := abs_le.mp hnear
        change Z₀.velocity 0 - R < z.velocity 0 ∧
          z.velocity 0 < Z₀.velocity 0 + R at hvQ
        apply abs_le.mpr
        constructor <;> linarith [h.1, h.2, hvQ.1, hvQ.2])
      exact hz.1 (mem_iUnion.mpr ⟨(s, j), hs⟩)
    · exact cylinder_strip_velocity_slice_zero hlam hLam A Z₀ P R hR hP 0
  have : IsFiniteMeasure ν := stripGreen_isFiniteMeasure hlam hLam A
    (capacityCylinderInterval Z₀ R hR) (Z₀.time + R ^ 2)
    (capacityCylinderPole Z₀ P R hR hP)
  have := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgi⟩ := density_of_countable_cover
    (volume.restrict Q) (ν.restrict Q) S hS hcover f hfm hf0 q hq0 (fun (i : Bool × ℕ) => by
      have he : (ν.restrict Q).restrict (S i) =
          (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (f i z)) := by
        rw [Measure.restrict_comm (hS i), hfd, restrict_withDensity hQ,
          Measure.restrict_restrict hQ, inter_eq_left.mpr hQD]
      exact he.le)
  obtain ⟨hgp, hgn⟩ := density_norm_of_power_bound (volume.restrict Q) g hgm q
    (2 * C * total * R ^ (6 - 4 * q)) hq0 (by positivity) (by
      apply hgi.trans
      calc
        (∑' i, ∫⁻ z, ‖f i z‖ₑ ^ q ∂volume.restrict Q) ≤
            ∑' i : Bool × ℕ,
              ENNReal.ofReal (C * R ^ (6 - 4 * q) * geometricBandPower delta i.2) := by
          apply ENNReal.tsum_le_tsum
          intro i
          exact (lintegral_mono' (Measure.restrict_mono_set _ hQD) le_rfl).trans
            (density_power_integral_le (volume.restrict D) (f i) q
              (C * R ^ (6 - 4 * q) * geometricBandPower delta i.2) hq0
              (by unfold geometricBandPower; positivity) (hfp i) (hfn i))
        _ = _ := geometricBandPower_sum C R delta (6 - 4 * q) hC.le hR hd)
  refine ⟨g, hgm, hg0, hgd, hgp, ?_⟩
  exact hgn.trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le]
      congr 2
      field_simp)

/-! # The improved cylinder density from its two named source predecessors

The band estimate and the complete clock-pushforward proposition remain explicit
conditional inputs. The conclusion is the independently density Prop.
-/

/-- The exact improved density statement follows from the band and clock propositions. -/
theorem below_four_density_of_band (hband : BelowFourBandStatement)
    (hpush : PushforwardStatement) : BelowFourDensityStatement := by
  intro lam Lam hlam hLam alpha q ha hq
  obtain ⟨Cn, hCn, hn⟩ := below_four_near_velocity_density
    hband lam Lam hlam hLam alpha q ha hq
  obtain ⟨Cf, hCf, hf⟩ := cylinder_density_far
    hpush lam Lam hlam hLam q ⟨hq.1, (belowFour_exponent_range lam Lam hlam hLam alpha q ha hq).2.1⟩
  refine ⟨max Cn Cf, hCn.trans_le (le_max_left _ _), ?_⟩
  intro A Z₀ R hR P hP
  have hr : 0 ≤ R ^ (6 / q - 4) := Real.rpow_nonneg hR.le _
  by_cases hnear : |Z₀.velocity 0| ≤ 8 * R
  · obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := hn A Z₀ R hR P hP hnear
    exact ⟨g, hgm, hg0, hgd, hgp,
      hgn.trans (mul_le_mul_of_nonneg_right (le_max_left Cn Cf) hr)⟩
  · obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := hf A Z₀ R hR P hP (lt_of_not_ge hnear)
    exact ⟨g, hgm, hg0, hgd, hgp,
      hgn.trans (mul_le_mul_of_nonneg_right (le_max_right Cn Cf) hr)⟩

/-! # Removing the starting-velocity restriction by actual first arrival and Minkowski -/

/-- The actual core Green measure inherits a uniform entrance-pole bound by first arrival. -/
theorem belowFour_first_arrival
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) (c : Clock) H (s T q K : ℝ)
    (hq : 1 < q) (hK : 0 ≤ K)
    (hstart : ∀ ep, s ≤ ep.1.time →
      ep.1.velocity 0 ∈ closure c.entrance →
      ∃ G, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hlam hLam A H T ep).restrict {z | z.velocity 0 ∈ c.core} =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K)
    e (he : s < e.1.time) :
    ∃ G, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      (stripGreen hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core} =
        volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧
      (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
  by_cases hvel : e.1.velocity 0 ∈ closure c.entrance
  · exact hstart e he.le hvel
  obtain ⟨W, hv, hsub, hdisj, hface⟩ := belowFour_waiting_interval c H (e.1.velocity 0) e.2.2 hvel
  let ew : StripPole W T := ⟨e.1, e.2.1, hv⟩
  let tau := nestedIntervalRestartPoles hlam hLam A W H s T ew
  let k := belowFour_coreGreenKernel hlam hLam A c H T
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := by
    have hbound : ∀ᵐ x ∂tau, ∃ G,
          Measurable G ∧ (∀ z, 0 ≤ G z) ∧
          k x = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
          MemLp G (ENNReal.ofReal q) volume ∧ (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
      filter_upwards [belowFour_restart_ae_internal hlam hLam A W H s T ew] with ep hp
      exact hstart ep hp.1.le (hface _ hp.2.2.1 hp.2.2.2)
    have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
    let F := positionKernelDensity k volume
    have hF := measurable_positionKernelDensity k volume
    have hd : ∀ᵐ x ∂tau, volume.withDensity (F x) = k x := by
      filter_upwards [hbound] with x hx
      obtain ⟨G, _, _, hGd, _, _⟩ := hx
      apply withDensity_positionKernelDensity
      rw [hGd]
      exact withDensity_absolutelyContinuous _ _
    have hn := positionPositiveNorm_mixture_le tau volume F hF q hq (ENNReal.ofReal K) (by
      filter_upwards [hbound, hd] with x hx hdx
      obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := hx
      have h := positionPositiveNorm_of_density_le volume (F x)
        (hF.comp (measurable_const.prodMk measurable_id)) univ univ MeasurableSet.univ
        G hG hG0 (by simpa using hdx.trans hGd)
        q K (by linarith) hK (by simpa using hGp)
        (by simpa using hGn)
      simpa using h)
    refine belowFour_real_density_of_positive_bound volume (k ∘ₘ tau) (fun z => ∫⁻ x, F x z ∂tau) hF.lintegral_prod_left' ?_ q K
      (by linarith) hK
        (hn.trans ((mul_le_mul_left (belowFour_restart_mass_le_one hlam hLam A W H s T ew he.le) _).trans_eq (one_mul _)))
    ext B hB
    rw [withDensity_apply _ hB, Measure.bind_apply hB k.aemeasurable]
    rw [← lintegral_lintegral_swap hF.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hd] with x hx
    rw [← withDensity_apply _ hB, hx]
  have hC : MeasurableSet {z : Point | z.velocity 0 ∈ c.core} :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have hz : (stripGreen hlam hLam A W T ew).restrict {z | z.velocity 0 ∈ c.core} = 0 := by
    apply Measure.restrict_eq_zero.mpr
    exact le_antisymm ((measure_mono (show {z : Point | z.velocity 0 ∈ c.core} ⊆
      {z | z.velocity 0 ∉ W.carrier} from
        fun z hc hw => disjoint_left.mp hdisj hw hc)).trans_eq
          (ae_iff.mp ((stripGreenOfKernel_ae_mem_stripPast W (stripEvolution hlam hLam A W).2 T ew).mono (fun z hz => hz.2)))) zero_le
  have hid := nestedIntervalGreen_identity hlam hLam A W H hsub s T ew he
  have hep : nestedPoleInclusion W H hsub T ew = e := Subtype.ext rfl
  rw [hep] at hid
  have hr : (nestedIntervalRestartGreen hlam hLam A W H s T ew).restrict
      {z | z.velocity 0 ∈ c.core} = k ∘ₘ tau := nested_bind_restrict tau _
      (Measure.measurable_measure.mpr (stripGreen_measurable_apply hlam hLam A H T)) _ hC
  have hm : (stripGreen hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core} =
      k ∘ₘ tau := by
    rw [hid, Measure.restrict_add, hz, zero_add, hr]
  grind

/-! # The exact improved core-band proposition from its named source predecessors

The enlarged-strip source measure supplies the core-start estimate. Actual
nested-strip first arrival removes its entrance-velocity restriction. The
result remains conditional on the four unproved analytic predecessor Props
and the clock-pushforward proposition, with only the hypotheses /.
-/

/-- The band proposition follows from its direct predecessors. -/
theorem below_four_band_of_predecessors (hpush : PushforwardStatement)
    (htail : RestartTailStatement) (hvisits : PositionVisitsStatement)
    (hmasses : PositionVisitMassesStatement) (hcore : CoreDominationStatement) :
    BelowFourBandStatement := by
  intro lam Lam hlam hLam alpha q ha hq
  obtain ⟨C, hC, hd⟩ := core_start_visit_density hpush htail hvisits hmasses
    hlam hLam alpha q ha hq
  have hd : ∀ A (c : Clock) H s R (_hR : 0 < R) (e : StripPole H (s + R ^ 2 : ℝ)), s ≤ e.1.time → e.1.velocity 0 ∈ closure c.entrance → |c.vbar| = 2 * c.r → c.r ≤ 6 * R → ∃ G, Measurable G ∧ (∀ z, 0 ≤ G z) ∧ (stripGreen hlam hLam A H (s + R ^ 2) e).restrict {z | z.velocity 0 ∈ c.core} = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧ MemLp G (ENNReal.ofReal q) volume ∧ (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ (C * R ^ (6 - 4 * q) * (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q) := by
    intro A c H s R hR e hs he hc hr
    let J := coreStartOuterInterval H c
    let T := s + R ^ 2 - e.1.time
    have hJ : closure c.active ⊆ (coreStartOuterInterval H c).carrier := by
      change closure (Ioo c.activeInterval.lo c.activeInterval.hi) ⊆ _
      rw [closure_Ioo c.activeInterval.ordered.ne]
      intro v hv
      change min H.lo c.activeInterval.lo - 1 < v ∧ v < max H.hi c.activeInterval.hi + 1
      constructor
      · linarith [hv.1, min_le_right H.lo c.activeInterval.lo]
      · linarith [hv.2, le_max_right H.hi c.activeInterval.hi]
    obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := hd A c J R T e.1 hR (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)) (by linarith) hc hr hJ he
    have hsub : H.carrier ⊆ (coreStartOuterInterval H c).carrier := by
      intro v hv
      change min H.lo c.activeInterval.lo - 1 < v ∧ v < max H.hi c.activeInterval.hi + 1
      constructor
      · linarith [hv.1, min_le_left H.lo c.activeInterval.lo]
      · linarith [hv.2, le_max_left H.hi c.activeInterval.hi]
    have hh := hcore lam Lam hlam hLam A c J e.1.time (s + R ^ 2) e.1
      ⟨WithTop.coe_lt_coe.mp e.2.1, hsub e.2.2⟩ hc hJ le_rfl
    have heq : e.1.time + T = s + R ^ 2 := by ring
    have hnu : visitsFromZero hlam hLam A c J T e.1 =
        enlargedVisitStarts hlam hLam A c J e.1.time (s + R ^ 2) e.1 := by
      unfold visitsFromZero
      rw [heq]
    rw [hnu] at hGd
    have hle := (Measure.restrict_mono_measure
      (stripGreen_mono hlam hLam A H J hsub
        (s + R ^ 2) (s + R ^ 2) le_rfl e) {z | z.velocity 0 ∈ c.core}).trans hh.2
    have hdle := hle.trans Measure.restrict_le_self
    rw [hGd] at hdle
    have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
    obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := density_of_le_withDensity volume
      ((stripGreen hlam hLam A H (s + R ^ 2) e).restrict
        {z | z.velocity 0 ∈ c.core}) G hG hG0 (ENNReal.ofReal q) hGp hdle
    exact ⟨g, hgm, hg0, hgd, hgp,
      (ENNReal.toReal_mono hGp.ne hgn).trans hGn⟩
  refine ⟨C, hC, ?_⟩
  intro A c Z₀ R hR P hP hc hr
  let H := capacityCylinderInterval Z₀ R hR
  let T := Z₀.time + R ^ 2
  let e := capacityCylinderPole Z₀ P R hR hP
  have hstart ep hs
      hv := hd A c H Z₀.time R hR ep hs hv hc hr
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := belowFour_first_arrival hlam hLam A c H
    Z₀.time T q ((C * R ^ (6 - 4 * q) *
      (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q)) hq.1 (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg (div_pos c.positive hR).le _)) _) hstart e hP.1
  let mu := (stripGreen hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core}
  let D := densityObservationStrip Z₀ R hR
  have hD : MeasurableSet D :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      ((isOpen_lt continuous_time continuous_const).measurableSet.inter
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable))
  have hm : mu.restrict D = mu := Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [ae_restrict_of_ae
      (stripGreenOfKernel_ae_mem_stripPast H (stripEvolution hlam hLam A H).2 T e), ae_restrict_of_ae
      ((stripGreen_infinite_ae_future_carrier hlam hLam A H ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩).filter_mono
        (stripGreen_mono hlam hLam A H H Subset.rfl T ⊤ le_top e).absolutelyContinuous.ae_le)] with z hz ht
    exact ⟨hP.1.trans ht.1, hz.1, hz.2⟩)
  have hdensity : mu = (volume.restrict D).withDensity (fun z => ENNReal.ofReal (G z)) := by
    rw [← hm]
    dsimp [mu]
    rw [hGd, restrict_withDensity hD]
  refine ⟨G, hG, hG0, hdensity, hGp.restrict D, ?_⟩
  exact (ENNReal.toReal_mono hGp.ne (eLpNorm_restrict_le G (ENNReal.ofReal q) volume D)).trans hGn

/-! # Exact remaining autonomous source steps

These predicates repeat the hypotheses of the conditional theorems verbatim.
Their conjunction records open steps; it does not prove them.
-/

/-- Source l:timed-entrance#time-bin-count: the exact AU-14 hTime binder. -/
def TimeBinCountStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ Ct : ℝ, 0 < Ct ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j : ℕ,
        enlargedTimeVisitMass (visitsFromZero hlam hLam A c J T P) c P.time j ≤
          Ct * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ)

/-- Source e:position-start-identity: the exact AU-14 hStart binder. -/
def PositionStartStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ A0 Cs : ℝ, 0 < A0 ∧ 0 < Cs ∧
      ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ (a b : ℝ) (k : ℤ),
      0 ≤ a → a < b → b - a ≤ c.r ^ 2 → b ≤ T →
      enlargedPositionSlabMass (visitsFromZero hlam hLam A c J T P)
        c P.time 0 a b k ≤ Cs *
          ((kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal b)
            (P.position 0, P.velocity 0)
              (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal +
           c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
             (kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t)
               (P.position 0, P.velocity 0)
                 (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal)

/-- Source e:position-visit-masses (AU-14a): the exact hTerminal binder. -/
def TerminalDominationStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
      (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → 0 < T → closure c.active ⊆ J.carrier →
      P.velocity 0 ∈ closure c.entrance →
      ∀ (N : ℕ) (b : ℝ), P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hlam hLam A P b

/-- Exactly the four still-open inputs of the autonomous conditional chain. -/
def AutonomousRemainingFrontier : Prop :=
  TimeBinCountStatement ∧ PositionStartStatement ∧
    TerminalDominationStatement ∧ CoreDominationStatement

/-! # Composition of autonomous density results

Entrance discharges preliminary exponent-six admissibility. The improved density
still depends on precisely the four source steps in the remaining frontier.
-/

/-- Preliminary exponent-six admissibility, relative only to the three classical inputs. -/
theorem smoothAutonomousP6_holds :
    ∀ lam Lam, 0 < lam → lam ≤ Lam → SmoothAutonomousP6Statement lam Lam :=
      fun lam Lam hlam hLam => smoothAutonomousP6_of_entrance entranceStatement_holds
        lam Lam hlam hLam

/-- The improved cylinder density follows from exactly the remaining source frontier. -/
theorem below_four_density_of_frontier (hfront : AutonomousRemainingFrontier) : BelowFourDensityStatement := by
  obtain ⟨hTime, hStart, hTerminal, hCore⟩ := hfront
  have hpush := pushforwardStatement_holds
  have positionVisitsStatement_holds_of_start_time : PositionVisitsStatement := by
    intro lam Lam hlam hLam alpha ha
    have ht := hTime lam Lam hlam hLam
    obtain ⟨Cp, hCp, hcell⟩ :
      ∃ C, 0 < C ∧ ∀ A c
      J T P,
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j k,
        enlargedPositionVisitMass (visitsFromZero hlam hLam A c J T P)
          c P.time 0 j k ≤ C * (1 + j) ^ (-(2 - alpha) / 2) := by
      obtain ⟨Ct, hCt, htime⟩ := ht
      obtain ⟨A0, Cs, hA0, hCs, hstart⟩ := hStart lam Lam hlam hLam
      obtain ⟨B, hB, hbox⟩ := box_concentration_of_return_time lam Lam hlam hLam
        alpha ha.1 ha.2 A0 hA0 (return_time_ambient_of_scalar hlam hLam
          (return_time lam Lam hlam hLam (smoothAutonomousP6_holds lam Lam hlam hLam)))
      refine ⟨Ct + 2 * Cs * B, by positivity, ?_⟩
      intro A c J T P hbar hJ hT hvel j k
      let nu := visitsFromZero hlam hLam A c J T P
      have : IsFiniteMeasure nu :=
        visitsFromZero_isFiniteMeasure hlam hLam A c J T P hbar hJ hT hvel
      have hs :=
        (enlargedVisitStarts_ae_support hlam hLam A c J P.time (P.time + T)
          P le_rfl (by linarith)).mono fun _ hp => hp.2.1
      have hdecay : 0 ≤ (1 + (j : ℝ)) ^ (-(2 - alpha) / 2) :=
        Real.rpow_nonneg (by positivity) _
      by_cases hj : j = 0
      · subst j
        have hm := (show enlargedPositionVisitMass nu c P.time 0 0 k ≤ enlargedTimeVisitMass nu c P.time 0 from by
            apply ENNReal.toReal_mono (measure_ne_top nu _)
            apply measure_mono
            intro p hp
            exact ⟨hp.1.1, hp.2⟩).trans
          (htime A c J T P hbar hJ hT hvel 0)
        simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one] at hm ⊢
        exact hm.trans (le_add_of_nonneg_right (by positivity))
      · by_cases hlate : T ≤ j * c.r ^ 2
        · rw [enlargedPositionVisitMass_eq_zero_of_horizon nu c P.time 0 T j k hs hlate]
          bound
        · let a := j * c.r ^ 2
          let b := min (((j : ℝ) + 1) * c.r ^ 2) T
          have hr2 := sq_pos_of_pos c.positive
          have ha0 := mul_nonneg (Nat.cast_nonneg j) hr2.le
          have hab : a < b := lt_min (by nlinarith) (lt_of_not_ge hlate)
          have hlen : b - a ≤ c.r ^ 2 := by
            have h := min_le_left (((j : ℝ) + 1) * c.r ^ 2) T
            nlinarith
          let E := fullSpaceEvolution hlam hLam A
          let Y := ((k : ℝ) + 1 / 2) * c.r ^ 3
          have hz : |P.velocity 0| ≤ 3 * c.r := by
            have h := (c.active_abs_bounds (visitClosedEntrance_subset_active c hvel)).2
            linarith
          have hslab := position_concentration_slab_le (fun t => (kernelXV E (Real.toNNReal t)
            (P.position 0, P.velocity 0) (box A0 c.r Y)).toReal) B (gamma alpha) c.r b j hB.le
            (by dsimp [gamma]; linarith [ha.2]) c.positive hab.le hlen
            (position_box_probability_integrable E (P.position 0, P.velocity 0) A0 c.r Y a b)
              (fun t ht => by
                simpa only [Real.coe_toNNReal t ht] using
                  hbox A (P.position 0, P.velocity 0) Y c.r (Real.toNNReal t) c.positive hz)
          rw [show enlargedPositionVisitMass nu c P.time 0 j k = enlargedPositionSlabMass nu c P.time 0 (j * c.r ^ 2) (min ((j + 1) * c.r ^ 2) T) k from by
              unfold enlargedPositionVisitMass enlargedPositionSlabMass
              congr 1
              apply measure_congr
              filter_upwards [hs] with p hp
              apply propext
              simp [enlargedStartCell, enlargedTimeBin, hj]
              rw [(min_add_add_left P.time _ _).symm, le_min_iff]
              have hple := hp.le
              tauto]
          apply ((hstart A c J T P hbar hJ hT hvel a b k ha0 hab hlen (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hslab hCs.le)).trans
          dsimp [gamma]
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hdecay
          nlinarith
    obtain ⟨Ct, hCt, htime⟩ := ht
    have hg : 1 < 2 - alpha ∧ 2 - alpha < 2 := by
      have hb := bellmanAdjointExponent_two_le (Lam / lam) ((le_div_iff₀ hlam).2
        (by simpa using hLam))
      obtain ⟨hal, hau⟩ := ha
      constructor <;> linarith
    constructor
    · refine ⟨Ct + Cp, add_pos hCt hCp, ?_⟩
      intro A c J T P hbar hJ hT hvel j
      constructor
      · apply (htime A c J T P hbar hJ hT hvel j).trans
        bound
      · intro k
        apply (hcell A c J T P hbar hJ hT hvel j k).trans
        bound
    · intro q hq
      let g := 2 - alpha
      let F := (1 + 1 / (1 - (1 + g * (q - 1)) / 2)) *
        (3 : ℝ) ^ (1 - (1 + g * (q - 1)) / 2)
      have hprod : g * (q - 1) < 1 := by
        have hh := mul_lt_mul_of_pos_right hg.2 (by linarith [hq.1] : 0 < q - 1)
        linarith [hq.2]
      have hb : 0 < 1 - (1 + g * (q - 1)) / 2 := by linarith
      refine ⟨Cp ^ (q - 1) * Ct * F, by positivity, ?_⟩
      intro A c J R T P hR hT hTR hbar hJ hvel
      have : IsFiniteMeasure (visitsFromZero hlam hLam A c J T P) :=
        visitsFromZero_isFiniteMeasure hlam hLam A c J T P hbar hJ hT hvel
      apply enlargedPositionVisitMass_power_sum_horizon_le
        (visitsFromZero hlam hLam A c J T P) c P.time 0 R T hR hT hTR
      · exact (enlargedVisitStarts_ae_support hlam hLam A c J P.time (P.time + T)
          P le_rfl (by linarith)).mono fun _ hp => hp.2.1
      · exact hCt.le
      · exact hCp.le
      · exact hg
      · exact hq
      · exact htime A c J T P hbar hJ hT hvel
      · exact hcell A c J T P hbar hJ hT hvel
  exact below_four_density_of_band
    (below_four_band_of_predecessors hpush restartTailStatement_holds
      positionVisitsStatement_holds_of_start_time (positionVisitMassesStatement_holds_of_terminal_domination hTerminal) hCore) hpush

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
