module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Bellman.AutonomousOperatorAdd
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import HypoellipticAleksandrov.Autonomous.EnlargedPositionVisitMassEqStartCellMass
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable
public import HypoellipticAleksandrov.Autonomous.PositionVisitMassesStatementHolds
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import HypoellipticAleksandrov.Autonomous.ActiveRestartMeasureIsFiniteMeasure
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.NestedIntervalDomainFrontierOfEndpoint
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Autonomous.VisitTimeQuadraticZeroOffWindow
public import HypoellipticAleksandrov.Green.BorelKineticBoundaryNonempty
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal MatrixOrder Topology CompactlySupported Matrix.Norms.Elementwise Convolution Classical

namespace KineticAleksandrovChallenge

/-- The improved core-start norm is uniform in all positions and starting times in the strip. -/
theorem below_four_core_start_band
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ)
    (ha : enlargedAdmissibleAlpha lam Lam hlam hLam alpha) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      H s R (_hR : 0 < R)
      (e : StripPole H ((s + R ^ 2 : ℝ) : WithTop ℝ)),
      s ≤ e.1.time → e.1.velocity 0 ∈ closure c.entrance →
      |c.vbar| = 2 * c.r → c.r ≤ 6 * R →
      ∃ G , Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen A H (s + R ^ 2) e).restrict
          {z | z.velocity 0 ∈ c.core} =
            volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤
          (C * R ^ (6 - 4 * q) *
            (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q) := by
  -- The all-time active mixture of enlarged visits has the source improved band norm.
  obtain ⟨C, hC, hd⟩ : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c
        J R T P,
        0 < R → 0 < T → T ≤ R ^ 2 → |c.vbar| = 2 * c.r → c.r ≤ 6 * R →
        closure c.active ⊆ J.carrier → P.velocity 0 ∈ closure c.entrance →
        ∃ G , Measurable G ∧ (∀ z, 0 ≤ G z) ∧
          enlargedActiveGreen A c
            (visitsFromZero A c J T P) =
              volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
          MemLp G (ENNReal.ofReal q) volume ∧
          (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤
            (C * R ^ (6 - 4 * q) *
              (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q) := by
    obtain ⟨Cd, hCd, hd⟩ := position_density_sum hlam hLam q hq
    obtain ⟨Cv, hCv, hv⟩ := (positionVisitsStatement_holds lam Lam hlam hLam alpha ha).2 q hq
    obtain ⟨Cm, _, hm⟩ := positionVisitMassesStatement_holds lam Lam hlam hLam
    let eta := 1 - (2 - alpha) * (q - 1)
    have hb := bellmanAdjointExponent_range (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa using hLam))
    have ha0 : 0 < alpha := by dsimp [enlargedAdmissibleAlpha] at ha; linarith [ha.1, hb.1]
    have heta : 0 ≤ eta := by nlinarith [hq.1, hq.2, ha.2]
    let C := Cd * Cv * 7 ^ eta
    have hC : 0 < C := mul_pos (mul_pos hCd hCv) (Real.rpow_pos_of_pos (by norm_num) _)
    refine ⟨C, hC, ?_⟩
    intro A c J R T P hR hT hTR hc hr hJ hvel
    let nu := visitsFromZero A c J T P
    have hp := hm A c J R T P hR hT hTR hc hJ hvel
    have := hp.1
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
        (by ring)
    obtain ⟨_, hnorm⟩ := density_norm_of_power_bound volume G hG q K (by linarith) hK hi
    exact ⟨G, hG, hG0, hGd, hGp, hnorm⟩
  refine ⟨C, hC, ?_⟩
  intro A c H s R hR e hs he hc hr
  let J := coreStartOuterInterval H c
  let T := s + R ^ 2 - e.1.time
  have ht := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
  have htR : T ≤ R ^ 2 := by linarith
  -- The closed active interval lies strictly inside the chosen bounded outer interval.
  have coreStartOuterInterval_contains_active : closure c.active ⊆ (coreStartOuterInterval H c).carrier := by
    change closure (Ioo c.activeInterval.lo c.activeInterval.hi) ⊆ _
    rw [closure_Ioo c.activeInterval.ordered.ne]
    intro v hv
    change min H.lo c.activeInterval.lo - 1 < v ∧ v < max H.hi c.activeInterval.hi + 1
    grind
  have hJ := coreStartOuterInterval_contains_active
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := hd A c J R T e.1 hR ht htR hc hr hJ he
  -- The observation interval lies inside the chosen bounded outer interval.
  have coreStartOuterInterval_contains : H.carrier ⊆ (coreStartOuterInterval H c).carrier := by
    intro v hv
    change min H.lo c.activeInterval.lo - 1 < v ∧ v < max H.hi c.activeInterval.hi + 1
    constructor
    · linarith [hv.1, min_le_left H.lo c.activeInterval.lo]
    · linarith [hv.2, le_max_left H.hi c.activeInterval.hi]
  have hsub := coreStartOuterInterval_contains
  have hh := coreDominationStatement_holds lam Lam hlam hLam A c J e.1.time (s + R ^ 2) e.1
    ⟨WithTop.coe_lt_coe.mp e.2.1, hsub e.2.2⟩ hc hJ le_rfl
  have heq : e.1.time + T = s + R ^ 2 := by ring
  have hnu : visitsFromZero A c J T e.1 =
      enlargedVisitStarts A c J e.1.time (s + R ^ 2) e.1 := by
    unfold visitsFromZero
    rw [heq]
  rw [hnu] at hGd
  have hle := (Measure.restrict_mono_measure
    (stripGreen_mono A H J hsub
      (s + R ^ 2) (s + R ^ 2) le_rfl e) {z | z.velocity 0 ∈ c.core}).trans hh.2
  have hdle := hle.trans Measure.restrict_le_self
  rw [hGd] at hdle
  have := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgn, -⟩ := density_of_le_withDensity volume
    ((stripGreen A H (s + R ^ 2) e).restrict
      {z | z.velocity 0 ∈ c.core}) G hG0 hdle
  exact ⟨g, hgm, hg0, hgd, hGp.mono hgm.aestronglyMeasurable hgn,
    (ENNReal.toReal_mono hGp.ne (eLpNorm_mono_ae hgm.aestronglyMeasurable hgn)).trans hGn⟩

/-- Convert a finite positive density norm bound to its real measurable representative. -/
theorem belowFour_real_density_of_positive_bound {X : Type*} [MeasurableSpace X]
    (m mu : Measure X) [IsFiniteMeasure mu] (F : X → ℝ≥0∞) (hF : Measurable F)
    (hd : m.withDensity F = mu) (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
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
  · change eLpNorm _ _ _ < ⊤
    rw [he]
    exact hn.trans_lt ENNReal.ofReal_lt_top
  · rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
      (ENNReal.toReal_ofReal hK)

/-- The actual core Green measure inherits a uniform entrance-pole bound by first arrival. -/
theorem belowFour_first_arrival {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (H : Interval) (s T q K : ℝ) (hq : 1 < q) (hK : 0 ≤ K) (hstart : ∀ ep , s ≤ ep.1.time →
      ep.1.velocity 0 ∈ closure c.entrance →
      ∃ G , Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen A H T ep).restrict {z | z.velocity 0 ∈ c.core} =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K) (e : StripPole H T) (he : s < e.1.time):
    ∃ G , Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      (stripGreen A H T e).restrict {z | z.velocity 0 ∈ c.core} =
        volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧
      (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
  by_cases hvel : e.1.velocity 0 ∈ closure c.entrance
  · exact hstart e he.le hvel
  -- Every pole outside the entrance band has a waiting interval with entrance internal exits.
  obtain ⟨W, hv, hsub, hdisj, hface⟩ : ∃ W : Interval, (e.1.velocity 0) ∈ W.carrier ∧ W.carrier ⊆ H.carrier ∧
        Disjoint W.carrier c.core ∧
        ∀ w , (w = W.lo ∨ w = W.hi) → w ∈ H.carrier → w ∈ closure c.entrance := by
    have hlo : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
    rw [Clock.entrance, closure_Ioo hlo.ne] at hvel ⊢
    by_cases hl : (e.1.velocity 0) < c.vbar - c.r / 2
    · let W : Interval := ⟨H.lo, min H.hi (c.vbar - c.r / 2), lt_min H.ordered (e.2.2.1.trans hl)⟩
      refine ⟨W, ⟨e.2.2.1, lt_min e.2.2.2 hl⟩, ?_, ?_, ?_⟩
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
            grind
          grind
    · have hr : c.vbar + c.r / 2 < (e.1.velocity 0) := by
        grind
      let W : Interval := ⟨max H.lo (c.vbar + c.r / 2), H.hi, max_lt H.ordered (hr.trans e.2.2.2)⟩
      refine ⟨W, ⟨max_lt e.2.2.1 hr, e.2.2.2⟩, ?_, ?_, ?_⟩
      · intro w hw
        exact ⟨(le_max_left _ _).trans_lt hw.1, hw.2⟩
      · apply disjoint_left.mpr
        intro w hw hc
        have hh := (le_max_right H.lo (c.vbar + c.r / 2)).trans_lt hw.1
        linarith [hc.2]
      · intro w hw hwH
        rcases hw with hw | hw
        · change w = max H.lo (c.vbar + c.r / 2) at hw
          have he : max H.lo (c.vbar + c.r / 2) = c.vbar + c.r / 2 := by
            by_cases hh : c.vbar + c.r / 2 ≤ H.lo
            · rw [max_eq_left hh] at hw
              exact (lt_irrefl w (hw ▸ hwH.1)).elim
            grind
          grind
        · exact (lt_irrefl w (hw ▸ hwH.2)).elim
  let ew : StripPole W (T : WithTop ℝ) := ⟨e.1, e.2.1, hv⟩
  let tau := nestedIntervalRestartPoles A W H s T ew
  let k := belowFour_coreGreenKernel A c H T
  have hbound : ∀ᵐ ep ∂tau, ∃ G ,
      Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      k ep = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧ (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
    -- The actual internal first-arrival poles lie on the smaller interval's internal face.
    filter_upwards [(by
        have hp := ae_restrict_mem (μ := stripExit A W T ew)
          (measurableSet_nestedIntervalInternalExit W H s T)
        rw [← nestedIntervalRestartPoles_map A W H s T ew] at hp
        exact ((MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H T)).ae_map_iff).mp hp)] with ep hp
    exact hstart ep hp.1.le (hface _ hp.2.2.1 hp.2.2.2)
  -- The actual internal first-arrival pole measure has mass at most one.
  -- Actual kernel mixtures preserve a uniform real Lq density bound under mass at most one.
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ : ∃ G , Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        k ∘ₘ tau = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧ (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
    have := density_volume_sigmaFinite
    let F := positionKernelDensity k volume
    have hF := measurable_positionKernelDensity k volume
    have hd : ∀ᵐ x ∂tau, volume.withDensity (F x) = k x := by
      filter_upwards [hbound] with x hx
      obtain ⟨G, _, _, hGd, _, _⟩ := hx
      apply withDensity_positionKernelDensity
      rw [hGd]
      exact withDensity_absolutelyContinuous _ _
    have hp : ∀ᵐ x ∂tau, positionPositiveNorm volume q (F x) ≤ ENNReal.ofReal K := by
      filter_upwards [hbound, hd] with x hx hdx
      obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := hx
      simpa using positionPositiveNorm_of_density_le volume (F x)
        (hF.comp (measurable_const.prodMk measurable_id)) univ univ MeasurableSet.univ
        G hG hG0 (by simp_all)
        q K (by linarith) hK (by simp_all)
        (by simp_all)
    let M := fun z => ∫⁻ x, F x z ∂tau
    have hm : volume.withDensity M = k ∘ₘ tau := by
      ext B hB
      rw [withDensity_apply _ hB, Measure.bind_apply hB k.aemeasurable]
      rw [← lintegral_lintegral_swap
         hF.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hd] with x hx
      rw [← withDensity_apply _ hB, hx]
    exact belowFour_real_density_of_positive_bound volume (k ∘ₘ tau) M hF.lintegral_prod_left' hm q K
      (by linarith) hK ((positionPositiveNorm_mixture_le tau volume F hF q hq (ENNReal.ofReal K) hp).trans ((mul_le_mul_left (have hm := congrArg (fun mu => mu univ) (nestedIntervalRestartPoles_map A W H s T ew);
  Eq.mpr (id (congrArg (fun _a => _a ≤ 1) (Eq.mp (congrArg (fun _a => (nestedIntervalRestartPoles A W H s T ew) univ = _a) (Measure.restrict_apply_univ (nestedIntervalInternalExit W H s T))) (Eq.mp (congrArg (fun _a => (nestedIntervalRestartPoles A W H s T ew) _a = ((stripExit A W T ew).restrict (nestedIntervalInternalExit W H s T)) univ) preimage_univ) (Eq.mp (congrArg (fun _a => _a = ((stripExit A W T ew).restrict (nestedIntervalInternalExit W H s T)) univ) (Measure.map_apply measurable_subtype_coe MeasurableSet.univ)) hm))))) (LE.le.trans_eq (measure_mono (subset_univ (nestedIntervalInternalExit W H s T))) (strip_exit_probability A W s T ew (LT.lt.le he)).left)) _).trans_eq (one_mul _)))
  have hC : MeasurableSet {z : Point | z.velocity 0 ∈ c.core} :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have hz : (stripGreen A W T ew).restrict {z | z.velocity 0 ∈ c.core} = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have hp := stripGreenOfKernel_ae_mem_stripPast W (stripEvolution A W).2 T ew
    have hzero := ae_iff.mp (hp.mono (fun z hz => hz.2))
    exact le_antisymm ((measure_mono (show {z : Point | z.velocity 0 ∈ c.core} ⊆
      {z | z.velocity 0 ∉ W.carrier} from
        fun z hc hw => disjoint_left.mp hdisj hw hc)).trans_eq hzero) zero_le
  have hid := nestedIntervalGreen_identity A W H hsub s T ew he
  have hep : nestedPoleInclusion W H hsub T ew = e := Subtype.ext rfl
  rw [hep] at hid
  have hr : (nestedIntervalRestartGreen A W H s T ew).restrict
      {z | z.velocity 0 ∈ c.core} = k ∘ₘ tau := nested_bind_restrict tau _
      (Measure.measurable_measure.mpr (fun B hB =>
        stripGreen_measurable_apply A H T B hB)) _ hC
  have hm : (stripGreen A H T e).restrict {z | z.velocity 0 ∈ c.core} =
      k ∘ₘ tau := by
    rw [hid, Measure.restrict_add, hz, zero_add, hr]
  exact ⟨G, hG, hG0, hm.trans hGd, hGp, hGn⟩

/-- The below-four band estimate gives the full below-four density on every cylinder. -/
theorem below_four_density_of_band {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) {alpha q : ℝ}
    (ha : bellmanAdjointExponent (Lam / lam) - 2 < alpha ∧ alpha < 1)
    (hq : 1 < q ∧ q < (4 - (1 - alpha)) / (3 - (1 - alpha))) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) Z₀ R hR P hP,
      enlargedDensityBound ((stripGreen A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict (forwardCylinder Z₀ R hR))
        (forwardCylinder Z₀ R hR) q (C * R ^ (6 / q - 4)) := by
  have hx := belowFour_exponent_range lam Lam hlam hLam alpha q ha hq
  replace hq : 1 < q ∧ q < 3 / 2 := ⟨hq.1, hx.2.1⟩
  obtain ⟨C, hC, hd⟩ := below_four_core_start_band hlam hLam alpha q ha hq
  refine cylinder_density_of_bands hlam hLam hq hx.2.2 hC fun A c Z₀ R hR P hP hc hr => ?_
  let H := capacityCylinderInterval Z₀ R hR
  let T := Z₀.time + R ^ 2
  let e := capacityCylinderPole Z₀ P R hR hP
  let K := (C * R ^ (6 - 4 * q) *
    (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q)
  have hK : 0 ≤ K := Real.rpow_nonneg
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg (div_pos c.positive hR).le _)) _
  have hstart (ep : StripPole H T) (hs : Z₀.time ≤ ep.1.time)
      (hv : ep.1.velocity 0 ∈ closure c.entrance) := hd A c H Z₀.time R hR ep hs hv hc hr
  obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := belowFour_first_arrival A c H
    Z₀.time T q K hq.1 hK hstart e hP.1
  let mu := (stripGreen A H T e).restrict {z | z.velocity 0 ∈ c.core}
  let D := densityObservationStrip Z₀ R hR
  have hD : MeasurableSet D :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      ((isOpen_lt continuous_time continuous_const).measurableSet.inter
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable))
  have hpast := stripGreenOfKernel_ae_mem_stripPast H (stripEvolution A H).2 T e
  let ei : StripPole H ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩
  have hfuture := (stripGreen_infinite_ae_future_carrier A H ei).filter_mono
    (stripGreen_mono A H H Subset.rfl T ⊤ le_top e).absolutelyContinuous.ae_le
  have hmu : ∀ᵐ z ∂mu, z ∈ D := by
    filter_upwards [ae_restrict_of_ae hpast, ae_restrict_of_ae hfuture] with z hz ht
    exact ⟨hP.1.trans ht.1, hz.1, hz.2⟩
  have hm := Measure.restrict_eq_self_of_ae_mem hmu
  have hdensity : mu = (volume.restrict D).withDensity (fun z => ENNReal.ofReal (G z)) := by
    rw [← hm]
    dsimp only [mu]
    rw [hGd, restrict_withDensity hD]
  refine ⟨G, ⟨hG, hG0, hdensity⟩, hGp.restrict D, ?_⟩
  exact (ENNReal.toReal_mono hGp.ne (eLpNorm_restrict_le G (ENNReal.ofReal q) volume D)).trans hGn

end KineticAleksandrovChallenge
