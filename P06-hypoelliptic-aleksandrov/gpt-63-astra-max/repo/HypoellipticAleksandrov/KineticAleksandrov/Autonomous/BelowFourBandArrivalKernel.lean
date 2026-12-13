module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionDensitySumReal
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitMasses

/-! # Exact exponent arithmetic in the below-four band estimate -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

/-- The visit-sum factor converts to the exact relative-radius power, uniformly up to `6R`. -/
theorem coreStartBand_scaling (r R a eta : ℝ) (hr : 0 < r) (hR : 0 < R)
    (heta : 0 ≤ eta) (hscale : r ≤ 6 * R) :
    r ^ a * (1 + R / r) ^ eta ≤
      7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
  have hu := div_pos hr hR
  have hbase : 1 + R / r ≤ 7 * (R / r) := by
    have h : 1 ≤ 6 * (R / r) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hr).2 (by simpa using hscale)
    linarith
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ 1 + R / r) hbase heta) (Real.rpow_nonneg hr.le a)).trans_eq ?_
  have hrrep : r = R * (r / R) := by field_simp
  have hinv : R / r = (r / R)⁻¹ := by field_simp
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) (by positivity), hinv,
    Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
  nth_rw 1 [hrrep]
  rw [Real.mul_rpow hR.le hu.le]
  calc
    _ = 7 ^ eta * R ^ a * ((r / R) ^ a * (r / R) ^ (-eta)) := by ring
    _ = 7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
      rw [← Real.rpow_add hu]
      rfl

open Set MeasureTheory Filter
open scoped ENNReal

/-! # Source core-start bound for the same enlarged-strip visit measure -/

/-- The all-time active mixture of enlarged visits has the source improved band norm. -/
theorem core_start_visit_density (hpush : PushforwardStatement) (htail : RestartTailStatement)
    (hvisits : PositionVisitsStatement) (hmasses : PositionVisitMassesStatement)
    {lam Lam} hlam hLam alpha q
    (ha : enlargedAdmissibleAlpha lam Lam hlam hLam alpha) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C, 0 < C ∧ ∀ A c
      J R T P,
      0 < R → 0 < T → T ≤ R ^ 2 → |c.vbar| = 2 * c.r → c.r ≤ 6 * R →
      closure c.active ⊆ J.carrier → P.velocity 0 ∈ closure c.entrance →
      ∃ G, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        enlargedActiveGreen hlam hLam A c
          (visitsFromZero hlam hLam A c J T P) =
            volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤
          (C * R ^ (6 - 4 * q) *
            (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q) := by
  obtain ⟨C, hCd, hd⟩ := position_density_power_sum hpush htail hlam hLam q hq
  let Cd := C
  have hd : ∀ A c (_hc : |c.vbar| = 2 * c.r) s x nu [IsFiniteMeasure nu], (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) → ∃ G, Measurable G ∧ (∀ z, 0 ≤ G z) ∧ enlargedActiveGreen hlam hLam A c nu = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧ MemLp G (ENNReal.ofReal q) volume ∧ (∫⁻ z, ‖G z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal (Cd * c.r ^ (6 - 4 * q)) * ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
    intro A c hc s x nu hfinite hnu
    have hq0 : 0 < q := by linarith [hq.1]
    let F := positionMixtureDensity hlam hLam A c nu
    have : IsFiniteMeasure (enlargedActiveGreen hlam hLam A c nu) := by
      unfold enlargedActiveGreen
      infer_instance
    obtain ⟨hG, hG0, hGd, hGi⟩ := position_density_real volume
      (enlargedActiveGreen hlam hLam A c nu) F (measurable_positionMixtureDensity hlam hLam A c nu)
        (withDensity_positionMixtureDensity hpush hlam hLam A c nu) q
    have hbound := hd A c hc s x nu hnu
    have hsum : (∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q) ≤ nu univ ^ q := by
      calc
        _ ≤ ∑' a : ℕ × ℤ, nu univ ^ (q - 1) *
            nu (enlargedStartCell c s x a.1 a.2) := by
          apply ENNReal.tsum_le_tsum
          intro a
          rw [← position_rpow_sub_one_mul _ q hq.1.le]
          exact mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono (subset_univ _))
            (sub_nonneg.mpr hq.1.le)) _
        _ = nu univ ^ (q - 1) * nu univ := by
          rw [ENNReal.tsum_mul_left, show (∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2)) = nu univ from by
              simpa using
                (congrArg (· univ)
                  (enlargedStartCell_measure_sum nu c s x (hnu.mono (fun _ h => h.1)))).symm]
        _ = _ := position_rpow_sub_one_mul _ q hq.1.le
    have hsumfinite :=
      hsum.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith [hq.1]) (measure_ne_top _ _))
    have hi := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsumfinite)
    rw [← hGi] at hi
    refine ⟨fun z => (F z).toReal, hG, hG0, hGd, ?_, ?_⟩
    · change _ < ⊤
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
        hG.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hi.ne
    · rwa [hGi]
  obtain ⟨Cv, hCv, hv⟩ := (hvisits lam Lam hlam hLam alpha ha).2 q hq
  obtain ⟨Cm, _, hm⟩ := hmasses lam Lam hlam hLam
  let eta := 1 - (2 - alpha) * (q - 1)
  have ha0 : 0 < alpha := by linarith [ha.1,
    (bellmanAdjointExponent_range (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa using hLam))).1]
  let C := Cd * Cv * 7 ^ eta
  have hC : 0 < C := mul_pos (mul_pos hCd hCv) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, hC, ?_⟩
  intro A c J R T P hR hT hTR hc hr hJ hvel
  let nu := visitsFromZero hlam hLam A c J T P
  have hp := hm A c J R T P hR hT hTR hc hJ hvel
  have : IsFiniteMeasure nu := hp.1
  obtain ⟨G, hG, hG0, hGd, hGp, hGi⟩ := hd A c hc P.time 0 nu
    (hp.2.1.mono (fun _ h => ⟨h.1, visitClosedEntrance_subset_active c h.2.2⟩))
  rw [show (∑' a : ℕ × ℤ, nu (enlargedStartCell c P.time 0 a.1 a.2) ^ q) = ∑' j : ℕ, ∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c P.time 0 j k ^ q) from by
      have hq : 0 < q := by linarith
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro j
      apply tsum_congr
      intro k
      rw [show enlargedPositionVisitMass nu c P.time 0 j k = enlargedStartCellMass nu c P.time 0 j k from by
          have heq : nu.restrict {p | p.velocity 0 ∈ closure c.entrance} = nu :=
            Measure.restrict_eq_self_of_ae_mem (hp.2.1.mono (fun _ h => h.2.2))
          unfold enlargedPositionVisitMass enlargedStartCellMass
          rw [← Measure.restrict_apply (measurableSet_enlargedStartCell c P.time 0 j k), heq]]
      unfold enlargedStartCellMass
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]]
    at hGi
  have hscale := coreStartBand_scaling c.r R (6 - 4 * q) eta c.positive hR
    (by dsimp [eta]; nlinarith [hq.1, hq.2, ha.2]) hr
  have coreStartBand_exponent : 6 - 4 * q - (1 - (2 - alpha) * (q - 1)) = 4 - 3 * q + (1 - alpha) * (q - 1) := by ring
  rw [coreStartBand_exponent] at hscale
  let K := C * R ^ (6 - 4 * q) * (c.r / R) ^
    (4 - 3 * q + (1 - alpha) * (q - 1))
  obtain ⟨_, hnorm⟩ := density_norm_of_power_bound volume G hG q K (by linarith)
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg (div_pos c.positive hR).le _)) (by
    apply hGi.trans
    apply (mul_le_mul_right (hv A c J R T P hR hT hTR hc hJ hvel) _).trans
    rw [← ENNReal.ofReal_mul (mul_nonneg hCd.le (Real.rpow_nonneg c.positive.le _))]
    apply ENNReal.ofReal_le_ofReal
    have he : Cd * c.r ^ (6 - 4 * q) * (Cv * (1 + R / c.r) ^ eta) =
        Cd * Cv * (c.r ^ (6 - 4 * q) * (1 + R / c.r) ^ eta) := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hscale (mul_nonneg hCd.le hCv.le)).trans_eq
      (by ring))
  exact ⟨G, hG, hG0, hGd, hGp, hnorm⟩

/-! # Core domination by visits in an enlarged bounded velocity strip

Source: companion paper, Lemma 8.8 (core domination). The outer interval is independent
of J_Q.
-/

/-- Active pieces exhaust the core and are dominated by their all-time extensions. -/
def CoreDominationStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (hP : P.time < T ∧ P.velocity 0 ∈ J.carrier),
    |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → s ≤ P.time →
    let mu := stripGreen hlam hLam A J T
      ⟨P, WithTop.coe_lt_coe.mpr hP.1, hP.2⟩
    let nu := enlargedVisitStarts hlam hLam A c J s T P
    mu.restrict {p | p.velocity 0 ∈ c.core} =
      Measure.sum (fun n =>
        (enlargedActivePiece hlam hLam A c J s T P n).restrict
          {p | p.velocity 0 ∈ c.core}) ∧
      mu.restrict {p | p.velocity 0 ∈ c.core} ≤
        (enlargedActiveGreen hlam hLam A c nu).restrict
          {p | p.velocity 0 ∈ c.core}

/-! # The source core-start band estimate in an arbitrary observation velocity strip -/

/-- A literal bounded outer interval containing both closed velocity intervals. -/
def coreStartOuterInterval (H : Interval) (c : Clock) : Interval where
  lo := min H.lo c.activeInterval.lo - 1
  hi := max H.hi c.activeInterval.hi + 1
  ordered := by
    have hl := min_le_left H.lo c.activeInterval.lo
    have hh := le_max_left H.hi c.activeInterval.hi
    linarith [H.ordered]

open ProbabilityTheory

/-! # Minkowski for actual subprobability restart measures with canonical joint densities -/

section
variable {X : Type*} [MeasurableSpace X]

/-- Convert a finite positive density norm bound to its real measurable representative. -/
theorem belowFour_real_density_of_positive_bound
    m mu [IsFiniteMeasure mu] F (hF : Measurable F)
    (hd : m.withDensity F = mu) q K (hq : 0 < q) (hK : 0 ≤ K)
    (hn : positionPositiveNorm m q F ≤ ENNReal.ofReal K) :
    ∃ G : X → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
      mu = m.withDensity (fun x => ENNReal.ofReal (G x)) ∧
      MemLp G (ENNReal.ofReal q) m ∧ (eLpNorm G (ENNReal.ofReal q) m).toReal ≤ K := by
  obtain ⟨hG, hG0, hGd, hGi⟩ := position_density_real m mu F hF hd q
  have he : eLpNorm (fun x => (F x).toReal) (ENNReal.ofReal q) m =
      positionPositiveNorm m q F := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hG.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le, hGi]
    rfl
  refine ⟨fun x => (F x).toReal, hG, hG0, hGd, ?_, ?_⟩
  · change _ < ⊤
    rw [he]
    exact hn.trans_lt ENNReal.ofReal_lt_top
  · rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
      (ENNReal.toReal_ofReal hK)

end

/-! # The literal first-arrival waiting component outside the closed entrance band -/

/-- Every pole outside the entrance band has a waiting interval with entrance internal exits. -/
theorem belowFour_waiting_interval (c : Clock) (H : Interval) v
    (hv : v ∈ H.carrier) (hnot : v ∉ closure c.entrance) :
    ∃ W : Interval, v ∈ W.carrier ∧ W.carrier ⊆ H.carrier ∧
      Disjoint W.carrier c.core ∧
      ∀ w, (w = W.lo ∨ w = W.hi) → w ∈ H.carrier → w ∈ closure c.entrance := by
  have hlo : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo hlo.ne] at hnot ⊢
  change _ ∧ v < H.hi at hv
  by_cases hl : v < c.vbar - c.r / 2
  · refine ⟨⟨H.lo, min H.hi (c.vbar - c.r / 2), lt_min H.ordered (hv.1.trans hl)⟩, ⟨hv.1, lt_min hv.2 hl⟩, ?_, ?_, ?_⟩
    · intro w hw
      exact ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
    · apply disjoint_left.mpr
      intro w hw hc
      have hh := hw.2.trans_le (min_le_right H.hi (c.vbar - c.r / 2))
      linarith [hc.1, c.positive]
    · intro w hw hwH
      rcases hw with hw | hw
      · exact (lt_irrefl w (hw ▸ hwH.1)).elim
      · change w = min H.hi (c.vbar - c.r / 2) at hw
        have he : min H.hi (c.vbar - c.r / 2) = c.vbar - c.r / 2 := by
          by_cases hh : H.hi ≤ c.vbar - c.r / 2
          · rw [min_eq_left hh] at hw
            exact (lt_irrefl w (hw ▸ hwH.2)).elim
          · exact min_eq_right (le_of_not_ge hh)
        grind
  · have hr : c.vbar + c.r / 2 < v := by
      simp_all
    refine ⟨⟨max H.lo (c.vbar + c.r / 2), H.hi, max_lt H.ordered (hr.trans hv.2)⟩, ⟨max_lt hv.1 hr, hv.2⟩, ?_, ?_, ?_⟩
    · intro w hw
      exact ⟨(le_max_left _ _).trans_lt hw.1, hw.2⟩
    · apply disjoint_left.mpr
      intro w hw hc
      have hh := (le_max_right H.lo (c.vbar + c.r / 2)).trans_lt hw.1
      linarith [hc.2, c.positive]
    · intro w hw hwH
      rcases hw with hw | hw
      · change w = max H.lo (c.vbar + c.r / 2) at hw
        have he : max H.lo (c.vbar + c.r / 2) = c.vbar + c.r / 2 := by
          by_cases hh : c.vbar + c.r / 2 ≤ H.lo
          · rw [max_eq_left hh] at hw
            exact (lt_irrefl w (hw ▸ hwH.1)).elim
          · exact max_eq_right (le_of_not_ge hh)
        grind
      · exact (lt_irrefl w (hw ▸ hwH.2)).elim

/-! # The actual core Green kernel and internal first-arrival measures -/

/-- The native strip Green kernel restricted to the source closed core. -/
def belowFour_coreGreenKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (H : Interval) (T : ℝ) :
    Kernel (StripPole H (T : WithTop ℝ)) Point where
  toFun e := (stripGreen hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core}
  measurable' := nested_measurable_family_restrict _
    (Measure.measurable_measure.mpr (fun B hB =>
      stripGreen_measurable_apply hlam hLam A H T B hB)) _
    (isClosed_Icc.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Uniform quadratic strip mass makes the native core Green family a finite kernel. -/
instance belowFour_coreGreenKernel_isFinite
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (H : Interval) (T : ℝ) :
    IsFiniteKernel (belowFour_coreGreenKernel hlam hLam A c H T) := by
  refine ⟨ENNReal.ofReal ((H.hi - H.lo) ^ 2 / (2 * lam)), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  apply (Measure.restrict_le_self (μ := stripGreen hlam hLam A H T e)
    (s := {z | z.velocity 0 ∈ c.core}) univ).trans
  apply (stripGreen_quadratic_mass hlam hLam A H T e).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff_of_pos_right (by linarith : 0 < 2 * lam)).2
  nlinarith only [sq_nonneg (e.1.velocity 0 - H.lo),
    sq_nonneg (H.hi - e.1.velocity 0), sq_nonneg (H.hi - H.lo)]

/-- The actual internal first-arrival pole measure has mass at most one. -/
theorem belowFour_restart_mass_le_one
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) W H s T
    e (he : s ≤ e.1.time) :
    nestedIntervalRestartPoles hlam hLam A W H s T e univ ≤ 1 := by
  have hm := congrArg (· univ)
    (nestedIntervalRestartPoles_map hlam hLam A W H s T e)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hm
  rw [hm]
  exact (measure_mono (subset_univ _)).trans_eq
    (strip_exit_probability hlam hLam A W s T e he).1

/-- The actual internal first-arrival poles lie on the smaller interval's internal face. -/
theorem belowFour_restart_ae_internal
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) W H s T
    e :
    ∀ᵐ ep ∂nestedIntervalRestartPoles hlam hLam A W H s T e,
      ep.1 ∈ nestedIntervalInternalExit W H s T := by
  have hp := ae_restrict_mem (μ := stripExit hlam hLam A W T e)
    (measurableSet_nestedIntervalInternalExit W H s T)
  rw [← nestedIntervalRestartPoles_map] at hp
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H T)).ae_map_iff).mp hp

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
