module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EntranceSlab
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionInitial
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionDensitySumReal
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartIntegrals
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisitMassCanonical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Set

section
open MeasureTheory
/-- Finiteness, cell definitions, total count, and active domination for positioned visits. -/
def PositionVisitMassesStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (R T : ℝ) (P : Point),
      0 < R → ∀ (_hT : 0 < T), T ≤ R ^ 2 → |c.vbar| = 2 * c.r →
      ∀ (_hJ : closure c.active ⊆ J.carrier)
        (_hvel : P.velocity 0 ∈ closure c.entrance),
      let nu := visitsFromZero hH hLE hlam hLam A c J T P
      IsFiniteMeasure nu ∧
      (∀ᵐ p ∂nu, P.time ≤ p.time ∧ p.time < P.time + T ∧ p.velocity 0 ∈ closure c.entrance) ∧
      nu univ ≤ ENNReal.ofReal (C * (1 + R / c.r)) ∧
      (∀ j : ℕ, (∑' k : ℤ, enlargedPositionVisitMass nu c P.time 0 j k) =
        enlargedTimeVisitMass nu c P.time j) ∧
      (∀ N : ℕ,
        (∑ n ∈ Finset.range N, enlargedActivePiece hH hLE hlam hLam A c J P.time (P.time + T) P n) ≤
          enlargedFullSpaceOccupation hH hLE hlam hLam A P T) ∧
      (∀ (N : ℕ) (b : ℝ), P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hH hLE hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hH hLE hlam hLam A P b)
end

section
open MeasureTheory Filter
open scoped ENNReal
/-- The closed entrance band lies strictly inside the active band. -/
theorem enlargedEntrance_subset_active (c : Clock) : closure c.entrance ⊆ c.active := by
  rw [Clock.entrance, closure_Ioo (by linarith [c.positive])]
  intro v hv
  change c.vbar - 3 * c.r / 4 < v ∧ v < c.vbar + 3 * c.r / 4
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- Cell masses in the source position-visits theorem are the actual starting masses. -/
theorem enlargedVisit_power_sum_eq (nu : Measure Point) [IsFiniteMeasure nu]
    (c : Clock) (s q : ℝ) (hq : 0 < q)
    (hnu : ∀ᵐ p ∂nu, p.velocity 0 ∈ closure c.entrance) :
    (∑' a : ℕ × ℤ, nu (enlargedStartCell c s 0 a.1 a.2) ^ q) =
      ∑' j : ℕ, ∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c s 0 j k ^ q) := by
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro j
  apply tsum_congr
  intro k
  rw [enlargedPositionVisitMass_eq_startCellMass nu c s 0 j k hnu]
  unfold enlargedStartCellMass
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The all-time active mixture of enlarged visits has the source improved band norm. -/
theorem core_start_visit_density (hpush : PushforwardStatement) (htail : RestartTailStatement)
    (hvisits : PositionVisitsStatement) (hmasses : PositionVisitMassesStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ)
    (ha : enlargedAdmissibleAlpha lam Lam hlam hLam alpha) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (R T : ℝ) (P : Point),
      0 < R → 0 < T → T ≤ R ^ 2 → |c.vbar| = 2 * c.r → c.r ≤ 6 * R →
      closure c.active ⊆ J.carrier → P.velocity 0 ∈ closure c.entrance →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        enlargedActiveGreen hH hLE hlam hLam A c
          (visitsFromZero hH hLE hlam hLam A c J T P) =
            volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤
          (C * R ^ (6 - 4 * q) *
            (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q) := by
  obtain ⟨Cd, hCd, hd⟩ := position_density_sum hpush htail hH hLE hlam hLam q hq
  obtain ⟨Cv, hCv, hv⟩ := (hvisits hH hLE lam Lam hlam hLam alpha ha).2 q hq
  obtain ⟨Cm, _, hm⟩ := hmasses hH hLE lam Lam hlam hLam
  let eta := 1 - (2 - alpha) * (q - 1)
  have hb := bellmanAdjointExponent_range (Lam / lam) ((le_div_iff₀ hlam).2
    (by simpa only [one_mul] using hLam))
  have ha0 : 0 < alpha := by dsimp [enlargedAdmissibleAlpha] at ha; linarith [ha.1, hb.1]
  have heta : 0 ≤ eta := by dsimp [eta]; nlinarith [hq.1, hq.2, ha.2]
  let C := Cd * Cv * 7 ^ eta
  have hC : 0 < C := mul_pos (mul_pos hCd hCv) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, hC, ?_⟩
  intro A c J R T P hR hT hTR hc hr hJ hvel
  let nu := visitsFromZero hH hLE hlam hLam A c J T P
  have hp := hm A c J R T P hR hT hTR hc hJ hvel
  have : IsFiniteMeasure nu := hp.1
  have hnu : ∀ᵐ p ∂nu, P.time ≤ p.time ∧ p.velocity 0 ∈ c.active :=
    hp.2.1.mono (fun _ h => ⟨h.1, enlargedEntrance_subset_active c h.2.2⟩)
  obtain ⟨G, hG, hG0, hGd, hGp, hGi⟩ := hd A c hc P.time 0 nu hnu
  have hsum := hv A c J R T P hR hT hTR hc hJ hvel
  rw [enlargedVisit_power_sum_eq nu c P.time q (by linarith) (hp.2.1.mono (fun _ h => h.2.2))]
    at hGi
  have hscale := coreStartBand_scaling c.r R (6 - 4 * q) eta c.positive hR heta hr
  rw [coreStartBand_exponent alpha q] at hscale
  let K := C * R ^ (6 - 4 * q) * (c.r / R) ^
    (4 - 3 * q + (1 - alpha) * (q - 1))
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg (div_pos c.positive hR).le _)
  have hi : (∫⁻ z, ‖G z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal K := by
    apply hGi.trans
    apply (mul_le_mul_right hsum _).trans
    rw [← ENNReal.ofReal_mul (mul_nonneg hCd.le (Real.rpow_nonneg c.positive.le _))]
    apply ENNReal.ofReal_le_ofReal
    have he : Cd * c.r ^ (6 - 4 * q) * (Cv * (1 + R / c.r) ^ eta) =
        (Cd * Cv) * (c.r ^ (6 - 4 * q) * (1 + R / c.r) ^ eta) := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hscale (mul_nonneg hCd.le hCv.le)).trans_eq
      (by dsimp [K, C]; ring)
  obtain ⟨_, hnorm⟩ := density_norm_of_power_bound volume G hG q K (by linarith) hK hi
  exact ⟨G, hG, hG0, hGd, hGp, hnorm⟩
end

section
open MeasureTheory
open scoped ENNReal
section
variable (H : Interval) (c : Clock)

/-- A literal bounded outer interval containing both closed velocity intervals. -/
def coreStartOuterInterval : Interval where
  lo := min H.lo c.activeInterval.lo - 1
  hi := max H.hi c.activeInterval.hi + 1
  ordered := by
    have hl := min_le_left H.lo c.activeInterval.lo
    have hh := le_max_left H.hi c.activeInterval.hi
    linarith [H.ordered]

/-- The observation interval lies inside the chosen bounded outer interval. -/
theorem coreStartOuterInterval_contains :
    H.carrier ⊆ (coreStartOuterInterval H c).carrier := by
  intro v hv
  change min H.lo c.activeInterval.lo - 1 < v ∧ v < max H.hi c.activeInterval.hi + 1
  constructor
  · linarith [hv.1, min_le_left H.lo c.activeInterval.lo]
  · linarith [hv.2, le_max_left H.hi c.activeInterval.hi]

/-- The closed active interval lies strictly inside the chosen bounded outer interval. -/
theorem coreStartOuterInterval_contains_active :
    closure c.active ⊆ (coreStartOuterInterval H c).carrier := by
  change closure (Ioo c.activeInterval.lo c.activeInterval.hi) ⊆ _
  rw [closure_Ioo c.activeInterval.ordered.ne]
  intro v hv
  change min H.lo c.activeInterval.lo - 1 < v ∧ v < max H.hi c.activeInterval.hi + 1
  constructor
  · linarith [hv.1, min_le_right H.lo c.activeInterval.lo]
  · linarith [hv.2, le_max_right H.hi c.activeInterval.hi]

end

/-- The improved core-start norm is uniform in all positions and starting times in the strip. -/
theorem below_four_core_start_band (hpush : PushforwardStatement)
    (htail : RestartTailStatement) (hvisits : PositionVisitsStatement)
    (hmasses : PositionVisitMassesStatement) (hcore : CoreDominationStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ)
    (ha : enlargedAdmissibleAlpha lam Lam hlam hLam alpha) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (H : Interval) (s R : ℝ) (_hR : 0 < R)
      (e : StripPole H ((s + R ^ 2 : ℝ) : WithTop ℝ)),
      s ≤ e.1.time → e.1.velocity 0 ∈ closure c.entrance →
      |c.vbar| = 2 * c.r → c.r ≤ 6 * R →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hH hLE hlam hLam A H (s + R ^ 2) e).restrict
          {z | z.velocity 0 ∈ c.core} =
            volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤
          (C * R ^ (6 - 4 * q) *
            (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q) := by
  obtain ⟨C, hC, hd⟩ := core_start_visit_density hpush htail hvisits hmasses
    hH hLE hlam hLam alpha q ha hq
  refine ⟨C, hC, ?_⟩
  intro A c H s R hR e hs he hc hr
  let J := coreStartOuterInterval H c
  let T := s + R ^ 2 - e.1.time
  have ht := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
  have htR : T ≤ R ^ 2 := by dsimp [T]; linarith
  have hJ := coreStartOuterInterval_contains_active H c
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := hd A c J R T e.1 hR ht htR hc hr hJ he
  have hsub := coreStartOuterInterval_contains H c
  let ep := stripEnlargePole H J hsub (s + R ^ 2) (s + R ^ 2) le_rfl e
  have hh := hcore hH hLE lam Lam hlam hLam A c J e.1.time (s + R ^ 2) e.1
    ⟨WithTop.coe_lt_coe.mp e.2.1, hsub e.2.2⟩ hc hJ le_rfl
  have heq : e.1.time + T = s + R ^ 2 := by dsimp [T]; ring
  have hnu : visitsFromZero hH hLE hlam hLam A c J T e.1 =
      enlargedVisitStarts hH hLE hlam hLam A c J e.1.time (s + R ^ 2) e.1 := by
    unfold visitsFromZero
    rw [heq]
  rw [hnu] at hGd
  have hle := (Measure.restrict_mono_measure
    (stripGreen_mono hH hLE hlam hLam A H J hsub
      (s + R ^ 2) (s + R ^ 2) le_rfl e) {z | z.velocity 0 ∈ c.core}).trans hh.2
  have hdle := hle.trans Measure.restrict_le_self
  rw [hGd] at hdle
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := density_of_le_withDensity volume
    ((stripGreen hH hLE hlam hLam A H (s + R ^ 2) e).restrict
      {z | z.velocity 0 ∈ c.core}) G hG hG0 (ENNReal.ofReal q) hGp hdle
  exact ⟨g, hgm, hg0, hgd, hgp,
    (ENNReal.toReal_mono hGp.ne hgn).trans hGn⟩
end

/-- Every pole outside the entrance band has a waiting interval with entrance internal exits. -/
theorem belowFour_waiting_interval (c : Clock) (H : Interval) (v : ℝ)
    (hv : v ∈ H.carrier) (hnot : v ∉ closure c.entrance) :
    ∃ W : Interval, v ∈ W.carrier ∧ W.carrier ⊆ H.carrier ∧
      Disjoint W.carrier c.core ∧
      ∀ w : ℝ, (w = W.lo ∨ w = W.hi) → w ∈ H.carrier → w ∈ closure c.entrance := by
  have hlo : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo hlo.ne] at hnot ⊢
  change H.lo < v ∧ v < H.hi at hv
  by_cases hl : v < c.vbar - c.r / 2
  · have hp : H.lo < min H.hi (c.vbar - c.r / 2) := lt_min H.ordered (hv.1.trans hl)
    let W : Interval := ⟨H.lo, min H.hi (c.vbar - c.r / 2), hp⟩
    refine ⟨W, ⟨hv.1, lt_min hv.2 hl⟩, ?_, ?_, ?_⟩
    · intro w hw
      exact ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
    · apply disjoint_left.mpr
      intro w hw hc
      change c.vbar - c.r / 4 ≤ w ∧ w ≤ c.vbar + c.r / 4 at hc
      have hh := hw.2.trans_le (min_le_right H.hi (c.vbar - c.r / 2))
      linarith [hc.1, c.positive]
    · intro w hw hwH
      rcases hw with hw | hw
      · change w = H.lo at hw
        exact (lt_irrefl w (hw ▸ hwH.1)).elim
      · change w = min H.hi (c.vbar - c.r / 2) at hw
        have he : min H.hi (c.vbar - c.r / 2) = c.vbar - c.r / 2 := by
          by_cases hh : H.hi ≤ c.vbar - c.r / 2
          · rw [min_eq_left hh] at hw
            exact (lt_irrefl w (hw ▸ hwH.2)).elim
          · exact min_eq_right (le_of_not_ge hh)
        rw [hw, he]
        exact ⟨le_rfl, hlo.le⟩
  · have hr : c.vbar + c.r / 2 < v := by
      by_contra hh
      exact hnot ⟨le_of_not_gt hl, le_of_not_gt hh⟩
    have hp := max_lt H.ordered (hr.trans hv.2)
    let W : Interval := ⟨max H.lo (c.vbar + c.r / 2), H.hi, hp⟩
    refine ⟨W, ⟨max_lt hv.1 hr, hv.2⟩, ?_, ?_, ?_⟩
    · intro w hw
      exact ⟨(le_max_left _ _).trans_lt hw.1, hw.2⟩
    · apply disjoint_left.mpr
      intro w hw hc
      change c.vbar - c.r / 4 ≤ w ∧ w ≤ c.vbar + c.r / 4 at hc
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
        rw [hw, he]
        exact ⟨hlo.le, le_rfl⟩
      · change w = H.hi at hw
        exact (lt_irrefl w (hw ▸ hwH.2)).elim

section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
/-- The native strip Green kernel restricted to the source closed core. -/
def belowFour_coreGreenKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (H : Interval) (T : ℝ) :
    Kernel (StripPole H (T : WithTop ℝ)) Point where
  toFun e := (stripGreen hH hLE hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core}
  measurable' := nested_measurable_family_restrict _
    (Measure.measurable_measure.mpr (fun B hB =>
      stripGreen_measurable_apply hH hLE hlam hLam A H T B hB)) _
    (isClosed_Icc.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Uniform quadratic strip mass makes the native core Green family a finite kernel. -/
instance belowFour_coreGreenKernel_isFinite
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (H : Interval) (T : ℝ) :
    IsFiniteKernel (belowFour_coreGreenKernel hH hLE hlam hLam A c H T) := by
  refine ⟨ENNReal.ofReal ((H.hi - H.lo) ^ 2 / (2 * lam)), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  apply (Measure.restrict_le_self (μ := stripGreen hH hLE hlam hLam A H T e)
    (s := {z | z.velocity 0 ∈ c.core}) univ).trans
  apply (stripGreen_quadratic_mass hH hLE hlam hLam A H T e).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff_of_pos_right (by linarith : 0 < 2 * lam)).2
  nlinarith only [sq_nonneg (e.1.velocity 0 - H.lo),
    sq_nonneg (H.hi - e.1.velocity 0), sq_nonneg (H.hi - H.lo)]

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The actual internal first-arrival pole measure has mass at most one. -/
theorem belowFour_restart_mass_le_one (W H : Interval) (s T : ℝ)
    (e : StripPole W (T : WithTop ℝ)) (he : s ≤ e.1.time) :
    nestedIntervalRestartPoles hH hLE hlam hLam A W H s T e univ ≤ 1 := by
  have hm := congrArg (fun mu : Measure Point => mu univ)
    (nestedIntervalRestartPoles_map hH hLE hlam hLam A W H s T e)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hm
  rw [hm]
  exact (measure_mono (subset_univ _)).trans_eq
    (strip_exit_probability hH hLE hlam hLam A W s T e he).1

/-- The actual internal first-arrival poles lie on the smaller interval's internal face. -/
theorem belowFour_restart_ae_internal (W H : Interval) (s T : ℝ)
    (e : StripPole W (T : WithTop ℝ)) :
    ∀ᵐ ep ∂nestedIntervalRestartPoles hH hLE hlam hLam A W H s T e,
      ep.1 ∈ nestedIntervalInternalExit W H s T := by
  have hp := ae_restrict_mem (μ := stripExit hH hLE hlam hLam A W T e)
    (measurableSet_nestedIntervalInternalExit W H s T)
  rw [← nestedIntervalRestartPoles_map hH hLE hlam hLam A W H s T e] at hp
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H T)).ae_map_iff).mp hp

/-- The actual core Green measure inherits a uniform entrance-pole bound by first arrival. -/
theorem belowFour_first_arrival (c : Clock) (H : Interval) (s T q K : ℝ)
    (hq : 1 < q) (hK : 0 ≤ K)
    (hstart : ∀ ep : StripPole H (T : WithTop ℝ), s ≤ ep.1.time →
      ep.1.velocity 0 ∈ closure c.entrance →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hH hLE hlam hLam A H T ep).restrict {z | z.velocity 0 ∈ c.core} =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K)
    (e : StripPole H (T : WithTop ℝ)) (he : s < e.1.time) :
    ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      (stripGreen hH hLE hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core} =
        volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧
      (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
  by_cases hvel : e.1.velocity 0 ∈ closure c.entrance
  · exact hstart e he.le hvel
  obtain ⟨W, hv, hsub, hdisj, hface⟩ := belowFour_waiting_interval c H (e.1.velocity 0) e.2.2 hvel
  let ew : StripPole W (T : WithTop ℝ) := ⟨e.1, e.2.1, hv⟩
  let tau := nestedIntervalRestartPoles hH hLE hlam hLam A W H s T ew
  let k := belowFour_coreGreenKernel hH hLE hlam hLam A c H T
  have hbound : ∀ᵐ ep ∂tau, ∃ G : Point → ℝ,
      Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      k ep = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧ (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
    filter_upwards [belowFour_restart_ae_internal hH hLE hlam hLam A W H s T ew] with ep hp
    exact hstart ep hp.1.le (hface _ hp.2.2.1 hp.2.2.2)
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := belowFour_density_subprobability_mixture tau k q K hq hK
    (belowFour_restart_mass_le_one hH hLE hlam hLam A W H s T ew he.le) hbound
  have hC : MeasurableSet {z : Point | z.velocity 0 ∈ c.core} :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have hz : (stripGreen hH hLE hlam hLam A W T ew).restrict {z | z.velocity 0 ∈ c.core} = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have hp := stripGreenOfKernel_ae_mem_stripPast W (stripEvolution hH hLE hlam hLam A W).2 T ew
    have hzero := ae_iff.mp (hp.mono (fun z hz => hz.2))
    exact le_antisymm ((measure_mono (show {z : Point | z.velocity 0 ∈ c.core} ⊆
      {z | z.velocity 0 ∉ W.carrier} from
        fun z hc hw => disjoint_left.mp hdisj hw hc)).trans_eq hzero) zero_le
  have hid := nestedIntervalGreen_identity hH hLE hlam hLam A W H hsub s T ew he
  have hep : nestedPoleInclusion W H hsub T ew = e := Subtype.ext rfl
  rw [hep] at hid
  have hr : (nestedIntervalRestartGreen hH hLE hlam hLam A W H s T ew).restrict
      {z | z.velocity 0 ∈ c.core} = k ∘ₘ tau := by
    exact nested_bind_restrict tau _
      (Measure.measurable_measure.mpr (fun B hB =>
        stripGreen_measurable_apply hH hLE hlam hLam A H T B hB)) _ hC
  have hm : (stripGreen hH hLE hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core} =
      k ∘ₘ tau := by
    rw [hid, Measure.restrict_add, hz, zero_add, hr]
  exact ⟨G, hG, hG0, hm.trans hGd, hGp, hGn⟩
end

end

section
open MeasureTheory Filter
open scoped ENNReal
/-- The band proposition follows from its direct predecessors. -/
theorem below_four_band_of_predecessors (hpush : PushforwardStatement)
    (htail : RestartTailStatement) (hvisits : PositionVisitsStatement)
    (hmasses : PositionVisitMassesStatement) (hcore : CoreDominationStatement) :
    BelowFourBandStatement := by
  intro hH hLE lam Lam hlam hLam alpha q ha hq
  obtain ⟨C, hC, hd⟩ := below_four_core_start_band hpush htail hvisits hmasses hcore
    hH hLE hlam hLam alpha q ha hq
  refine ⟨C, hC, ?_⟩
  intro A c Z₀ R hR P hP hc hr
  let H := capacityCylinderInterval Z₀ R hR
  let T := Z₀.time + R ^ 2
  let e := capacityCylinderPole Z₀ P R hR hP
  let K := (C * R ^ (6 - 4 * q) *
    (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q)
  have hK : 0 ≤ K := Real.rpow_nonneg
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg (div_pos c.positive hR).le _)) _
  have hstart (ep : StripPole H (T : WithTop ℝ)) (hs : Z₀.time ≤ ep.1.time)
      (hv : ep.1.velocity 0 ∈ closure c.entrance) := hd A c H Z₀.time R hR ep hs hv hc hr
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := belowFour_first_arrival hH hLE hlam hLam A c H
    Z₀.time T q K hq.1 hK hstart e hP.1
  let mu := (stripGreen hH hLE hlam hLam A H T e).restrict {z | z.velocity 0 ∈ c.core}
  let D := densityObservationStrip Z₀ R hR
  have hD : MeasurableSet D :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      ((isOpen_lt continuous_time continuous_const).measurableSet.inter
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable))
  have hpast := stripGreenOfKernel_ae_mem_stripPast H (stripEvolution hH hLE hlam hLam A H).2 T e
  let ei : StripPole H ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩
  have hfuture := (stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A H ei).filter_mono
    (stripGreen_mono hH hLE hlam hLam A H H Subset.rfl T ⊤ le_top e).absolutelyContinuous.ae_le
  have hmu : ∀ᵐ z ∂mu, z ∈ D := by
    filter_upwards [ae_restrict_of_ae hpast, ae_restrict_of_ae hfuture] with z hz ht
    exact ⟨hP.1.trans ht.1, hz.1, hz.2⟩
  have hm := Measure.restrict_eq_self_of_ae_mem hmu
  have hdensity : mu = (volume.restrict D).withDensity (fun z => ENNReal.ofReal (G z)) := by
    rw [← hm]
    dsimp only [mu]
    rw [hGd, restrict_withDensity hD]
  refine ⟨G, hG, hG0, hdensity, hGp.restrict D, ?_⟩
  exact (ENNReal.toReal_mono hGp.ne (eLpNorm_restrict_le G (ENNReal.ofReal q) volume D)).trans hGn
end

section
open MeasureTheory HypoellipticAleksandrov
/-- The corrected mass conditions, assuming the terminal domination estimate. -/
theorem positionVisitMassesStatement_holds_of_terminal_domination
    (hTerminal : ∀ (hH : HormanderHypoellipticityStatement)
      (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
      (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → 0 < T → closure c.active ⊆ J.carrier →
      P.velocity 0 ∈ closure c.entrance →
      ∀ (N : ℕ) (b : ℝ), P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hH hLE hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hH hLE hlam hLam A P b) :
    PositionVisitMassesStatement := by
  intro hH hLE lam Lam hlam hLam
  refine ⟨enlargedVisitMassConstant lam Lam, enlargedVisitMassConstant_pos hlam hLam, ?_⟩
  intro A c J R T P hR hT hTR hbar hJ hvel
  dsimp only
  have hPT : P.time < P.time + T := by linarith
  have : IsFiniteMeasure (visitsFromZero hH hLE hlam hLam A c J T P) :=
    enlargedVisitStarts_isFiniteMeasure hH hLE hlam hLam A c J R T P
      hR hT hTR hbar hJ hvel
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact enlargedVisitStarts_ae_support hH hLE hlam hLam A c J P.time (P.time + T)
      P le_rfl hPT
  · exact enlargedVisitStarts_mass_le hH hLE hlam hLam A c J R T P hR hT hTR hbar hJ hvel
  · intro j
    exact enlargedPositionVisitMass_sum _ c P.time 0 j
  · intro N
    exact enlarged_active_occupation_le_fullspace hH hLE hlam hLam A c J T hT P
      (hJ (subset_closure (enlarged_closedEntrance_subset_active c hvel))) N
  · exact hTerminal hH hLE lam Lam hlam hLam A c J T P hbar hT hJ hvel
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
