module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AssemblyDensity

/-! # The position-start count inequality before full-space domination -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory

/-- Pull the literal phase-space source box back to physical spacetime. -/
def positionStartBox (c : Clock) (Y : ℝ) : Set Point :=
  {q | (q.position 0, q.velocity 0) ∈ box 4 c.r Y}

/-- The physical source box is measurable. -/
theorem measurableSet_positionStartBox c Y :
    MeasurableSet (positionStartBox c Y) :=
  (box_measurable 4 c.r Y).preimage
    (((continuous_apply 0).comp continuous_position).measurable.prodMk
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- One uniform generator constant bounds the count in every finite entrance mixture. -/
theorem positionStartQuadratic_slab_mass_bound {lam Lam}
    hlam hLam :
    ∃ C, 0 < C ∧
    ∀ (A : SmoothAutonomous lam Lam) c J s x a b (k : ℤ)
      mu [IsFiniteMeasure mu],
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → a ≤ b →
      (∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.entrance) →
      let Y := x + ((k : ℝ) + 1 / 2) * c.r ^ 3
      5 * c.r ^ 2 / 16 * enlargedPositionSlabMass mu c s x a b k ≤
        9 * c.r ^ 2 / 16 *
          ((positionStartTerminalKernel hlam hLam A c J (s + b) ∘ₘ mu)
            (positionStartBox c Y)).toReal +
        C * ((coreAllTimeGreenKernel hlam hLam A c ∘ₘ mu)
          ({q : Point | s + a < q.time ∧ q.time ≤ s + b} ∩ positionStartBox c Y)).toReal := by
  obtain ⟨C, hC, hbound⟩ := positionStartQuadratic_operator_bound hlam hLam
  refine ⟨C, hC, ?_⟩
  intro A c J s x a b k mu _ hc hJ hab hmu
  let Y := x + ((k : ℝ) + 1 / 2) * c.r ^ 3
  let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
    visitQuadratic c (q.velocity 0)
  let g := fun q : Point => forwardScalarOperator A.a f q
  let S := {q : Point | s + a < q.time ∧ q.time ≤ s + b}
  let W := positionStartBox c Y
  let B := positionStartTerminalKernel hlam hLam A c J (s + b) ∘ₘ mu
  let D := positionStartTerminalKernel hlam hLam A c J (s + a) ∘ₘ mu
  let G := coreAllTimeGreenKernel hlam hLam A c ∘ₘ mu
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hW := measurableSet_positionStartBox c Y
  have hterm : (∫ q, f q ∂B) ≤ 9 * c.r ^ 2 / 16 * (B W).toReal := by
    have hh := by
      apply integral_mono_ae (positionStartQuadratic_integrable c Y B
        (positionStartTerminalMixture_ae_closedActive hlam hLam A c J (s + b) mu)) ((integrable_const _).indicator hW)
      filter_upwards [positionStartTerminalMixture_ae_closedActive
        hlam hLam A c J (s + b) mu] with q hq
      have h := (positionStartQuadratic_box_bound c Y q hc hq).2
      by_cases hw : q ∈ W
      · rw [indicator_of_mem hw]
        simpa [indicator_of_mem
          (show (q.position 0, q.velocity 0) ∈ box 4 c.r Y from hw),
          mul_one] using h
      · rw [indicator_of_notMem hw]
        simpa [indicator_of_notMem
          (show (q.position 0, q.velocity 0) ∉ box 4 c.r Y from hw),
          mul_zero] using h
    rw [integral_indicator hW, integral_const] at hh
    simpa [smul_eq_mul, Measure.real, Measure.restrict_apply, univ_inter, mul_comm] using hh
  have hop : -(∫ q in S, g q ∂G) ≤ C * (G (S ∩ W)).toReal := by
    have hh : (∫ q in S, -g q ∂G) ≤ ∫ q in S, W.indicator (fun _ => C) q ∂G := by
      apply integral_mono_ae (positionStartQuadratic_operator_integrable
        hlam hLam A c Y hc G (positionStartAllTimeMixture_ae_active hlam hLam A c mu)).neg.restrict ((integrable_const C).indicator hW).restrict
      filter_upwards [(positionStartAllTimeMixture_ae_active hlam hLam A c mu).filter_mono
        (ae_mono Measure.restrict_le_self)] with q hq
      have hb := (neg_le_abs (g q)).trans (hbound A c Y q hc hq)
      by_cases hw : q ∈ W
      · rw [indicator_of_mem hw]
        simpa [indicator_of_mem
          (show (q.position 0, q.velocity 0) ∈ box 4 c.r Y from hw),
          mul_one] using hb
      · rw [indicator_of_notMem hw]
        simpa [indicator_of_notMem
          (show (q.position 0, q.velocity 0) ∉ box 4 c.r Y from hw),
          mul_zero] using hb
    rw [integral_neg, integral_indicator hW, integral_const] at hh
    simpa [smul_eq_mul, Measure.real, Measure.restrict_apply, univ_inter,
      Measure.restrict_apply hW, inter_comm, mul_comm] using hh
  have hi := positionStartQuadratic_integrated_slab_identity
    hlam hLam A c J Y (s + a) (s + b) hc hJ mu
      (hmu.mono fun _ hp => visitClosedEntrance_subset_active c hp) (by linarith only [hab])
  have hlo := positionStartQuadratic_slab_lower mu c s x a b k hmu
  have hn :
    0 ≤ ∫ q, positionStartCutoff Y c.r c.positive (q.position 0) *
    visitQuadratic c (q.velocity 0)
    ∂(positionStartTerminalKernel hlam hLam A c J (s + a) ∘ₘ mu) := by
    apply integral_nonneg_of_ae
    exact (positionStartTerminalMixture_ae_closedActive hlam hLam A c J (s + a) mu).mono
      fun q hq => mul_nonneg ((positionStartCutoff_properties Y c.r c.positive).2 _).1
        (visitQuadratic_nonneg c hq)
  change 0 ≤ ∫ q, f q ∂D at hn
  linarith

open scoped Classical ENNReal

/-! # Passing actual finite-piece occupation domination to the canonical starting measure -/

/-- Domination of every initial partial sum dominates the complete positive measure sum. -/
theorem positionStart_sum_le_of_partial_le {X} [MeasurableSpace X]
    mu (nu : Measure X)
    (h : ∀ N, (∑ n ∈ Finset.range N, mu n) ≤ nu) : Measure.sum mu ≤ nu := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  simpa using h N B

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Restricting actual starting mixtures preserves the finite-horizon slab identity. -/
theorem positionStartGreenMixture_slab_eq_finite c J a b U
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ c.active ∧ p.time < U) (hb : b ≤ U) :
    (coreAllTimeGreenKernel hlam hLam A c ∘ₘ mu).restrict
      {q : Point | a < q.time ∧ q.time ≤ b} =
    (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) U ∘ₘ mu).restrict
      {q : Point | a < q.time ∧ q.time ≤ b} := by
  let S := {q : Point | a < q.time ∧ q.time ≤ b}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter hS) (Kernel.aemeasurable _),
    Measure.bind_apply (hB.inter hS) (Kernel.aemeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [hmu] with p hp
  simpa only [Measure.restrict_apply hB] using (congrArg (· B)
    (show (coreAllTimeGreenKernel hlam hLam A c p).restrict {q : Point | a < q.time ∧ q.time ≤ b} = (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) U p).restrict {q : Point | a < q.time ∧ q.time ≤ b} from by
        have he : coreAllTimeGreenKernel hlam hLam A c p =
            stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c p hp.1) := by
          change (if h : p.velocity 0 ∈ c.active then _ else (0 : Measure Point)) = _
          rw [dite_eq_left hp.1]
          rfl
        rw [he, positionStartGreen_eq_restrict hlam hLam A c J U hJ p hp.1 hp.2]
        have hS : MeasurableSet {q : Point | a < q.time ∧ q.time ≤ b} :=
          (isOpen_lt continuous_const continuous_time).measurableSet.inter
            (isClosed_le continuous_time continuous_const).measurableSet
        rw [Measure.restrict_restrict hS]
        apply Measure.restrict_congr_set
        filter_upwards [positionStartGreen_ae_time_ne hlam hLam A c p hp.1 U] with q hq
        apply propext
        constructor
        · intro h
          grind
        · exact fun h => h.1))

/-- All actual active occupations are dominated by full-space occupation. -/
theorem positionStart_all_occupation_le_fullspace c J T P
    (hT : 0 < T) (hv : P.velocity 0 ∈ J.carrier) :
    enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) (P.time + T) ∘ₘ
      enlargedVisitStarts hlam hLam A c J P.time (P.time + T) P ≤
        enlargedFullSpaceOccupation hlam hLam A P T := by
  change (Measure.sum (enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P)).bind
    (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) (P.time + T)) ≤ _
  rw [Measure.bind_sum _ _ (Kernel.aemeasurable _)]
  apply positionStart_sum_le_of_partial_le
  exact enlarged_active_occupation_le_fullspace hlam hLam A c J T hT P hv

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical ENNReal

/-! # The literal source box actions of full-space terminal and occupation measures -/

/-- The full-space occupation mass in a physical slab is the source iterated box action. -/
theorem positionStartFullSpaceOccupation_box_slab
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c P Y a b T
    (ha : 0 ≤ a) (hb : b ≤ T) :
    enlargedFullSpaceOccupation hlam hLam A P T
      ({q : Point | P.time + a < q.time ∧ q.time ≤ P.time + b} ∩ positionStartBox c Y) =
      ∫⁻ t in Ioc a b, kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t)
        (P.position 0, P.velocity 0) (box 4 c.r Y) := by
  let S := {q : Point | P.time + a < q.time ∧ q.time ≤ P.time + b}
  let W := positionStartBox c Y
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hW := measurableSet_positionStartBox c Y
  let F : Point → ℝ≥0∞ := (S ∩ W).indicator 1
  rw [← lintegral_indicator_one (hS.inter hW)]
  rw [enlargedFullSpaceOccupation_lintegral hlam hLam A P T F (measurable_one.indicator (hS.inter hW))]
  have he (t : ℝ) : (∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
      ∂kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t)
        (P.position 0, P.velocity 0)) =
      (Ioc a b).indicator (fun u => kernelXV (fullSpaceEvolution hlam hLam A)
        (Real.toNNReal u) (P.position 0, P.velocity 0) (box 4 c.r Y)) t := by
    by_cases ht : t ∈ Ioc a b
    · rw [indicator_of_mem ht, ← lintegral_indicator_one (box_measurable 4 c.r Y)]
      apply lintegral_congr
      intro z
      have heq : enlargedTerminalPoint (P.time + t) z ∈ S ∩ W ↔ z ∈ box 4 c.r Y := by
        change (P.time + a < P.time + t ∧ P.time + t ≤ P.time + b) ∧
          z ∈ box 4 c.r Y ↔ z ∈ box 4 c.r Y
        refine and_iff_right ?_
        constructor <;> linarith only [ht.1, ht.2]
      simp only [F, Set.indicator, heq, Pi.one_apply]
    · rw [indicator_of_notMem ht]
      have hz : (fun z => F (enlargedTerminalPoint (P.time + t) z)) =
          fun _ => (0 : ℝ≥0∞) := by
        funext z
        have hn : enlargedTerminalPoint (P.time + t) z ∉ S ∩ W := by
          intro hz
          apply ht
          have hs : P.time + a < P.time + t ∧ P.time + t ≤ P.time + b := hz.1
          constructor <;> linarith only [hs.1, hs.2]
        exact indicator_of_notMem hn _
      rw [hz, lintegral_zero]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hs : Ioc a b ∩ Ioc 0 T = Ioc a b :=
    inter_eq_left.mpr (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)
  rw [hs]

/-- The extended slab box action equals the ofReal of the actual integrable real action. -/
theorem positionStartBox_slab_ofReal_integral E z
    r Y a b :
    ENNReal.ofReal (∫ t in Ioc a b, (kernelXV E (Real.toNNReal t) z (box 4 r Y)).toReal) =
      ∫⁻ t in Ioc a b, kernelXV E (Real.toNNReal t) z (box 4 r Y) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (position_box_probability_integrable E z 4 r Y a b)
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro t
  exact ENNReal.ofReal_toReal ((measure_mono (subset_univ _)).trans_lt
    ((kernelXV_mass_le_one E (Real.toNNReal t) z).trans_lt ENNReal.one_lt_top)).ne

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

/-! # Normalizing the exact quadratic weight in the source slab bound -/

/-- The quadratic weight gives a uniform constant after its exact radius cancellation. -/
theorem positionStart_slab_arithmetic (r C n F I : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (hF : 0 ≤ F) (hI : 0 ≤ I)
    (h : 5 * r ^ 2 / 16 * n ≤ 9 * r ^ 2 / 16 * F + C * I) :
    n ≤ (9 / 5 + 16 * C / 5) * (F + r ^ (-2 : ℤ) * I) := by
  have he : 5 * r ^ 2 / 16 * (9 / 5 * F + 16 * C / 5 * r ^ (-2 : ℤ) * I) =
      9 * r ^ 2 / 16 * F + C * I := by field_simp [hr.ne']
  have hn :=
    le_of_mul_le_mul_left (h.trans_eq he.symm) (by positivity)
  calc
    n ≤ 9 / 5 * F + 16 * C / 5 * r ^ (-2 : ℤ) * I := hn
    _ ≤ (9 / 5 + 16 * C / 5) * F +
        (9 / 5 + 16 * C / 5) * (r ^ (-2 : ℤ) * I) := by
      rw [mul_assoc]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [hC]) hF)
        (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (zpow_nonneg hr.le _) hI))
    _ = _ := by ring

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory

/-! # The source position-start slab bound for the canonical enlarged visit measure

The only conditional domination input is the already assigned terminal-domination
conclusion. Occupation domination, finiteness and the localized identity are internal.
-/

/-- The exact source `hStart` estimate, relative only to the existing terminal domination input. -/
theorem positionStartSlabBound_holds
    (hTerminal : ∀
      lam Lam hlam hLam
      (A : SmoothAutonomous lam Lam) c J T P,
      |c.vbar| = 2 * c.r → 0 < T → closure c.active ⊆ J.carrier →
      P.velocity 0 ∈ closure c.entrance →
      ∀ N b, P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hlam hLam A P b) :
    ∀ lam Lam hlam hLam,
      ∃ A0 Cs, 0 < A0 ∧ 0 < Cs ∧
      ∀ (A : SmoothAutonomous lam Lam) c J T P,
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ a b k,
      0 ≤ a → a < b → b - a ≤ c.r ^ 2 → b ≤ T →
      enlargedPositionSlabMass (visitsFromZero hlam hLam A c J T P)
        c P.time 0 a b k ≤ Cs *
          ((kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal b)
            (P.position 0, P.velocity 0)
              (box A0 c.r ((k + 1 / 2) * c.r ^ 3))).toReal +
           c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
             (kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t)
               (P.position 0, P.velocity 0)
                 (box A0 c.r ((k + 1 / 2) * c.r ^ 3))).toReal) := by
  intro lam Lam hlam hLam
  obtain ⟨C, hC, hbound⟩ := positionStartQuadratic_slab_mass_bound hlam hLam
  refine ⟨4, 9 / 5 + 16 * C / 5, by norm_num, by positivity, ?_⟩
  intro A c J T P hc hJ hT hv a b k ha hab _hlen hb
  let mu := visitsFromZero hlam hLam A c J T P
  have : IsFiniteMeasure mu :=
    visitsFromZero_isFiniteMeasure hlam hLam A c J T P hc hJ hT hv
  let Y := ((k : ℝ) + 1 / 2) * c.r ^ 3
  let S := {q : Point | P.time + a < q.time ∧ q.time ≤ P.time + b}
  let W := positionStartBox c Y
  let E := fullSpaceEvolution hlam hLam A
  let I := ∫ t in Ioc a b,
    (kernelXV E (Real.toNNReal t) (P.position 0, P.velocity 0) (box 4 c.r Y)).toReal
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun _ _ => ENNReal.toReal_nonneg
  have hs := enlargedVisitStarts_ae_support hlam hLam A c J P.time (P.time + T)
    P le_rfl (by linarith only [hT])
  have hB : (positionStartTerminalKernel hlam hLam A c J (P.time + b) ∘ₘ mu) ≤ enlargedFullSpaceTerminal hlam hLam A P (P.time + b) := by
    change (Measure.sum
      (enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P)).bind
        (positionStartTerminalKernel hlam hLam A c J (P.time + b)) ≤ _
    rw [Measure.bind_sum _ _ (Kernel.aemeasurable _)]
    apply positionStart_sum_le_of_partial_le
    intro N
    exact hTerminal lam Lam hlam hLam A c J T P hc hT hJ hv N (P.time + b)
      (by linarith) (by linarith only [hb])
  have hW := measurableSet_positionStartBox c Y
  have he := positionStartGreenMixture_slab_eq_finite hlam hLam A c J
    (P.time + a) (P.time + b) (P.time + T) hJ mu
      (hs.mono fun _ hp => ⟨visitClosedEntrance_subset_active c hp.2.2, hp.2.1⟩)
        (by linarith only [hb])
  have hGE : (coreAllTimeGreenKernel hlam hLam A c ∘ₘ mu) (S ∩ W) ≤ ENNReal.ofReal I := by
    have hh := congrArg (· W) he
    rw [Measure.restrict_apply hW, Measure.restrict_apply hW, inter_comm] at hh
    rw [hh]
    apply (positionStart_all_occupation_le_fullspace hlam hLam A c J T P hT
      (hJ (subset_closure (visitClosedEntrance_subset_active c hv))) (S ∩ W)).trans_eq
    exact (positionStartFullSpaceOccupation_box_slab
      hlam hLam A c P Y a b T ha hb).trans
        (positionStartBox_slab_ofReal_integral E (P.position 0, P.velocity 0) c.r Y a b).symm
  have hGI := ENNReal.toReal_mono ENNReal.ofReal_ne_top hGE
  rw [ENNReal.toReal_ofReal hI] at hGI
  have hn := hbound A c J P.time 0 a b k mu hc hJ hab.le (hs.mono fun _ hp => hp.2.2)
  simp only [zero_add] at hn
  have hfinal := hn.trans (add_le_add
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
        ((measure_mono (subset_univ _)).trans_lt
          ((kernelXV_mass_le_one E (Real.toNNReal b) (P.position 0, P.velocity 0)).trans_lt
            ENNReal.one_lt_top)).ne ((hB W).trans_eq
              (show enlargedFullSpaceTerminal hlam hLam A P (P.time + b) (positionStartBox c Y) = kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal b) (P.position 0, P.velocity 0) (box 4 c.r Y) from by
                  unfold enlargedFullSpaceTerminal
                  rw [Measure.map_apply (measurable_enlargedTerminalPoint _)
                    (measurableSet_positionStartBox c Y), add_sub_cancel_left]
                  rfl))) (by positivity))
    (mul_le_mul_of_nonneg_left hGI hC.le))
  exact positionStart_slab_arithmetic c.r C _
    ((kernelXV E (Real.toNNReal b) (P.position 0, P.velocity 0) (box 4 c.r Y)).toReal) I c.positive hC.le
    ENNReal.toReal_nonneg hI hfinal

/-! # Independence of the named lower observation time below the initial pole -/

/-- A supported exit mixture stays strictly later than a common lower pole bound. -/
theorem enlargedExitMixture_ae_time_gt_lower
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T L
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, L ≤ p.time) :
    ∀ᵐ q ∂(enlargedVisitExitKernel hlam hLam A H T ∘ₘ mu), L < q.time := by
  apply Measure.ae_comp_of_ae_ae
    (isOpen_lt continuous_const continuous_time).measurableSet
  filter_upwards [hmu] with p hp
  exact (enlargedVisitExitKernel_ae_time_gt hlam hLam A H T p).mono
    fun q hq => hp.trans_lt hq

/-! # Equality with a strictly earlier clipped recursion -/

/-- Lowering the clipped cutoff strictly below the initial pole preserves every entrance. -/
theorem enlargedVisitEntrance_eq_clipped
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) c J s T
    P (hs : s ≤ P.time) (hT : P.time < T) n :
    enlargedVisitEntrance hlam hLam A c J s T P n =
      visitEntrancePiece hlam hLam A c J (s - 1) T P n := by
  let EA := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T
  have he (H : FiniteIntervalUnion) (mu : Measure Point) (hm : ∀ᵐ p ∂mu, s ≤ p.time) :
    enlargedVisitExitKernel hlam hLam A H T ∘ₘ mu =
    visitUnionExitKernel hlam hLam A H (s - 1) T ∘ₘ mu := by
    classical
    apply Measure.comp_congr
    filter_upwards [hm] with p hp
    change (if h : p ∈ enlargedVisitPoleSet H T then
      finiteUnionExit hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩) else 0) =
        (if h : p ∈ visitPoleSet H (s - 1) T then
          finiteUnionExit hlam hLam A H T
            (visitPoleInclusion H (s - 1) T ⟨p, h⟩) else 0)
    have he : p ∈ enlargedVisitPoleSet H T ↔ p ∈ visitPoleSet H (s - 1) T := by
      constructor
      · intro h
        exact ⟨by linarith, h⟩
      · exact fun h => h.2
    by_cases h : p ∈ enlargedVisitPoleSet H T
    · rw [dite_eq_left h, dite_eq_left (he.mp h)]
      rfl
    · rw [dite_eq_right h, dite_eq_right (fun hh => h (he.mpr hh))]
  have hb I (mu : Measure Point) (hm : ∀ᵐ p ∂mu, s < p.time) :=
    (show mu.restrict (visitBoundary (s - 1) T I J) = mu.restrict (visitBoundary s T I J) from by
        have hs : s - 1 ≤ s := by linarith
        apply Measure.restrict_congr_set
        filter_upwards [hm] with p hp
        simp [visitBoundary, mem_ofPred_eq, hs.trans_lt hp, hp, true_and]).symm
  induction n with
  | zero =>
    unfold enlargedVisitEntrance visitEntrancePiece visitGamma visitInitial
    split
    · rfl
    · have hx := he (visitWaitingUnion c J) (Measure.dirac P)
        ((ae_dirac_iff (isClosed_le continuous_const continuous_time).measurableSet).mpr hs)
      simp only [visitKernel_comp_dirac] at hx
      rw [← hx]
      exact hb _ _ ((enlargedVisitExitKernel_ae_time_gt hlam hLam A
        (visitWaitingUnion c J) T P).mono fun _ hp => hs.trans_lt hp)
  | succ n ih =>
    change (enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T ∘ₘ (EA ∘ₘ enlargedVisitEntrance hlam hLam A c J s T P n).restrict
      (visitBoundary s T (visitActiveInterval c) J)).restrict
        (visitBoundary s T (visitEntranceInterval c) J) = _
    have hg := (enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT n).mono
      fun _ hp => hp.1
    have hbeta : ∀ᵐ p ∂(EA ∘ₘ enlargedVisitEntrance hlam hLam A c J s T P n).restrict
        (visitBoundary s T (visitActiveInterval c) J), s ≤ p.time :=
      (ae_restrict_mem (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
        fun _ hp => hp.1.le
    rw [hb _ _ (enlargedExitMixture_ae_time_gt_lower hlam hLam A
      (visitWaitingUnion c J) T s _ hbeta), he _ _ hbeta, hb _ _ (enlargedExitMixture_ae_time_gt_lower hlam hLam A
      (visitActiveUnion c J) T s _ hg), he _ _ hg, ih]
    rfl

/-! # Actual waiting-domain occupation gives no mass to core velocities -/

/-- Every actual waiting Green kernel gives zero occupation to the core. -/
theorem enlargedWaitingGreenKernel_core_zero
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J T p :
    enlargedVisitGreenKernel hlam hLam A (visitWaitingUnion c J) T p
      {q | q.velocity 0 ∈ c.core} = 0 := by
  classical
  change (if hp : p ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T then
    finiteUnionGreen hlam hLam A (visitWaitingUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0) {q | q.velocity 0 ∈ c.core} = 0
  split
  · rename_i hp
    have hz := ae_iff.mp (visitUnionGreen_ae_velocity hlam hLam A (visitWaitingUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩))
    apply le_antisymm _ zero_le
    apply (measure_mono (show {q : Point | q.velocity 0 ∈ c.core} ⊆
        {q | q.velocity 0 ∉ (visitWaitingUnion c J).carrier} from
      fun _ hc hv => Set.disjoint_left.mp (visitWaiting_disjoint_core c J) hv hc)).trans_eq hz
  · rfl

open Filter
open scoped Topology

/-! # The actual core occupation identity after removing the continuation remainder -/

/-- The actual outer core occupation is exactly the sum of its active visit occupations. -/
theorem enlargedOuterGreen_core_identity_of_finite_count
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
    [IsFiniteMeasure (enlargedVisitStarts hlam hLam A c J s T P)] :
    (enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T P).restrict
      {q | q.velocity 0 ∈ c.core} =
    Measure.sum (fun n => (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J)
      T ∘ₘ enlargedVisitEntrance hlam hLam A c J s T P n).restrict
        {q | q.velocity 0 ∈ c.core}) := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  let GW := enlargedVisitGreenKernel hlam hLam A (visitWaitingUnion c J) T
  let GO := enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T
  let gamma := enlargedVisitEntrance hlam hLam A c J s T P
  let beta := enlargedVisitOutgoing hlam hLam A c J s T P
  have hi : (visitInitialGreen P (visitEntranceInterval c) GW).restrict C = 0 := by
    classical
    unfold visitInitialGreen
    split
    · simp
    · exact Measure.restrict_eq_zero.mpr
        (enlargedWaitingGreenKernel_core_zero hlam hLam A c J T P)
  have hw n : (GW ∘ₘ beta n).restrict C = 0 :=
    Measure.restrict_eq_zero.mpr
      (show (enlargedVisitGreenKernel hlam hLam A (visitWaitingUnion c J) T ∘ₘ beta n) {q | q.velocity 0 ∈ c.core} = 0 from by
          have hC : MeasurableSet {q : Point | q.velocity 0 ∈ c.core} :=
            isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
          rw [Measure.bind_apply hC (Kernel.aemeasurable _)]
          simp [enlargedWaitingGreenKernel_core_zero, lintegral_zero])
  apply measure_eq_sum_of_remainder_mass_tendsto_zero _ _
    (fun n => (GO ∘ₘ gamma n).restrict C)
  · intro N
    have h := congrArg (·.restrict C)
      (enlargedAlternating_green hlam hLam A c J s T hT P hP N)
    change _ =
      (visitInitialGreen P (visitEntranceInterval c) GW +
        ∑ n ∈ Finset.range N, (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N).restrict C at h
    simpa [Measure.restrict_add, visit_restrict_finset_sum, hi, hw, add_zero, zero_add] using h
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => (enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T ∘ₘ enlargedVisitEntrance hlam hLam A c J s T P n) univ) atTop (𝓝 0) from by
          have he n := enlargedVisitGreen_comp_eq_clipped hlam hLam A
            J.toFiniteUnion s T (enlargedVisitEntrance hlam hLam A c J s T P n)
              ((enlargedVisitEntrance_ae_support hlam hLam A c J s T P hP.1 hP.2.1 n).mono
                fun _ hp => hp.1)
          have : IsFiniteMeasure (Measure.sum
              (enlargedVisitEntrance hlam hLam A c J s T P)) := by
            change IsFiniteMeasure (enlargedVisitStarts hlam hLam A c J s T P)
            infer_instance
          simpa [he] using visit_green_mixture_remainder_tendsto_zero hlam hLam A
            J.toFiniteUnion (s - 1) T (enlargedVisitEntrance hlam hLam A c J s T P))
      (fun _ => zero_le) (fun n => Measure.restrict_le_self univ)

/-! # Genuine core domination by the all-time Green measure of the actual entrance count -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Each actual clipped active Green kernel is bounded by the full all-time active-strip kernel. -/
theorem enlargedActiveGreenKernel_le_allTime c J T p :
    enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T p ≤
      enlargedActiveGreenKernel hlam hLam A c p := by
  classical
  by_cases hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T
  · let H := visitActiveUnion c J
    let e := enlargedVisitPole H T ⟨p, hp⟩
    let i := finiteUnionPoleIndex H T e
    have h := stripGreen_mono hlam hLam A (H.component i) (visitActiveInterval c)
      (fun v hv' => ((visitActiveUnion_carrier c J).le (H.component_subset i hv')).1) T ⊤ le_top (finiteUnionComponentPole H T e)
    change (if ht : p ∈ enlargedVisitPoleSet H T then
      finiteUnionGreen hlam hLam A H T (enlargedVisitPole H T ⟨p, ht⟩) else 0) ≤
        (if ht : p.velocity 0 ∈ c.active then
          stripGreen hlam hLam A (visitActiveInterval c) ⊤
            (densityClockPole c p ht) else 0)
    rw [dite_eq_left hp, dite_eq_left ((visitActiveUnion_carrier c J).le hp.2).1]
    exact h
  · change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then _ else 0) ≤ _
    rw [dite_eq_right hp]
    intro B
    exact zero_le

/-- The genuine active Green mixture is bounded by its all-time active-strip extension. -/
theorem enlargedActiveGreenMixture_le_allTime c J T mu :
    enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu ≤
      enlargedActiveGreen hlam hLam A c mu := by
  unfold enlargedActiveGreen
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  exact lintegral_mono (enlargedActiveGreenKernel_le_allTime hlam hLam A c J T · B)

end

/-! # Core occupation exhausted and dominated by the canonical enlarged visits -/

/-- The core domination statement, including initial poles at the named lower time. -/
theorem coreDominationStatement_holds : CoreDominationStatement := by
  classical
  intro lam Lam hlam hLam A c J s T P hP _hbar _hJ hs
  have := show IsFiniteMeasure (enlargedVisitStarts hlam hLam A c J s T P) from by
      have hP₀ : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier := ⟨hs, hP⟩
      have he : enlargedVisitStarts hlam hLam A c J s T P =
          Measure.sum (visitEntrancePiece hlam hLam A c J (s - 1) T P) := by
        unfold enlargedVisitStarts
        congr 1
        funext n
        exact enlargedVisitEntrance_eq_clipped hlam hLam A c J s T P hP₀.1 hP₀.2.1 n
      rw [he]
      exact visitCount_isFiniteMeasure hlam hLam A c J (s - 1) T (by linarith [hP₀.1])
        P ⟨by linarith [hP₀.1], hP₀.2⟩
  have hT := hs.trans_lt hP.1
  have hi := enlargedOuterGreen_core_identity_of_finite_count hlam hLam A c J s T
    hT P ⟨hs, hP⟩
  have hd :
    (enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T P).restrict
      {q | q.velocity 0 ∈ c.core} ≤
    (enlargedActiveGreen hlam hLam A c
      (Measure.sum (enlargedVisitEntrance hlam hLam A c J s T P))).restrict
        {q | q.velocity 0 ∈ c.core} := by
    let C : Set Point := {q | q.velocity 0 ∈ c.core}
    have hC : MeasurableSet C :=
      isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
    rw [enlargedOuterGreen_core_identity_of_finite_count hlam hLam A c J s T hT P ⟨hs, hP⟩]
    unfold enlargedActiveGreen
    rw [Measure.bind_sum _ _ (Kernel.aemeasurable _), Measure.restrict_sum _ hC]
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
    apply ENNReal.tsum_le_tsum
    intro n
    exact Measure.restrict_mono_measure
      (enlargedActiveGreenMixture_le_allTime hlam hLam A c J T
        (enlargedVisitEntrance hlam hLam A c J s T P n)) C B
  have he : enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T P =
      stripGreen hlam hLam A J T ⟨P, WithTop.coe_lt_coe.mpr hP.1, hP.2⟩ := by
    change (if hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion T then _ else 0) = _
    rw [dite_eq_left (show P ∈ enlargedVisitPoleSet J.toFiniteUnion T from
      ⟨hP.1, by simpa [Interval.toFiniteUnion_carrier] using hP.2⟩)]
    rfl
  rw [he] at hi hd
  exact ⟨hi, hd⟩

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov MeasureTheory Set Autonomous TheoremA Parabolic
open scoped ENNReal

/-! # Localized autonomous estimate conditional on improved cylinder density

The conclusion and all binders are those of the localized autonomous estimate.
The density proposition remains an explicit unproved hypothesis.
-/

/-- The scalar Borel passage applies with the coefficient-uniform smooth constant. -/
theorem autonomous_localised_borel_of_below_four_density
    (hdensity : BelowFourDensityStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) p
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ C, 0 < C ∧ ∀ a,
      Measurable (Function.uncurry a) → (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (P₀ : Point) R, 0 < R → ∀ (u f : Point → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
              (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hsm⟩ := autonomous_smooth_localised_of_below_four_density hdensity
    lam Lam hlam hLam p hp
  have hsmooth : ∀ a : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) →
      (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ P₀ R, 0 < R → ∀ u f,
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm (borelSource true u f) (ENNReal.ofReal p)
              (volume.restrict (backwardCylinder P₀ R))).toReal := by
    intro a ha hb P₀ R hR u f hcont hreg _hf hLp hsub P hP
    have hbound := hsm ⟨a, ha, hb⟩ P₀ R hR u f hcont hreg hLp hsub P hP
    exact hbound
  refine ⟨C, hC, ?_⟩
  intro a ha hb P₀ R hR u f hcont hreg hf hLp hsub
  refine autonomous_abp_smooth_to_borel lam Lam hlam hLam p ?_ (2 - 6 / p) C true
    hsmooth a ha hb P₀ R hR u f hcont hreg hf hLp hsub
  linarith only [(criticalP_bounds ⟨Lam / lam, (le_div_iff₀ hlam).2
  (by simpa using hLam)⟩).1, hp]

/-- Localized autonomous estimate relative to the density assertion and the
Hörmander and Lieberman theorems. -/
theorem kinetic_aleksandrov_autonomous_localised_relative_of_below_four_density
    (hdensity : Autonomous.BelowFourDensityStatement)
    (lam Lam p : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp : 1 + bellmanAdjointExponent (Lam / lam)
      ((le_div_iff₀ hlam).2 (by simpa only [one_mul] using hLam)) < p) :
    ∃ C, 0 ≤ C ∧
      ∀ P₀ R, 0 < R →
      ∀ a,
        Measurable (Function.uncurry a) →
        (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (f u : KineticPoint 1 → ℝ),
        Measurable (fun P : backwardCylinder P₀ R => f P) →
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        Parabolic.IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          autonomousScalarOperator a u P ≤ f P) →
        MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R)) →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
            C * R ^ (2 - 6 / p) *
              (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hborel⟩ := autonomous_localised_borel_of_below_four_density hdensity
    lam Lam hlam hLam p hp
  refine ⟨C, hC.le, ?_⟩
  intro P₀ R hR a ha hb f u hf hcont hreg hsub hLp P hP
  have hQ := (isOpen_backwardCylinder P₀ R hR).measurableSet
  let f₀ := (backwardCylinder P₀ R).indicator f
  have hae := source_indicator_ae_eq hQ f
  have hLp₀ := hLp.ae_eq (by
    filter_upwards [hae] with P hP
    change max (f P) 0 = max ((backwardCylinder P₀ R).indicator f P) 0
    rw [hP])
  have hbound := hborel a ha hb P₀ R hR u f₀ hcont hreg (measurable_source_indicator hQ f hf) hLp₀ (by
    filter_upwards [hsub, hae] with P hsub hEq
    change _ ≤ (backwardCylinder P₀ R).indicator f P
    rw [hEq]
    exact hsub) P hP
  simpa only [f₀, eLpNorm_localized_source_indicator hQ f u] using hbound

/-! # Exact autonomous headline surface relative to the remaining frontier

Pure composition of results. The four source steps and three
classical inputs remain explicit; this is a conditional theorem.
-/

open Holder

/-! # Uniform autonomous admissibility at exponent six -/

open scoped MatrixOrder

/-!
# Proposed corollary: Hölder continuity for one-dimensional autonomous coefficients

Source: companion paper, Corollary 9.10. The coefficient is
literally Borel a(x,v) with values in [lam,Lam]; the equation is homogeneous a.e.
The estimate and compact-inner-cylinder convention are (9.7).
Conditional theorem; the improved density assertion remains an explicit hypothesis.
-/

/-! # Autonomous Aleksandrov theorem conditional only on improved cylinder density

The conclusion and all binders are those of the autonomous Aleksandrov estimate.
The density proposition remains an explicit unproved hypothesis.
-/

/-! # Exact autonomous headline surface relative to the remaining frontier

Pure composition of results. The four source steps and three
classical inputs remain explicit; this is a conditional theorem.
-/

/-- The conclusion, conditional on the remaining open steps and the two classical theorems. -/
theorem kinetic_aleksandrov_autonomous_relative_of_frontier
    (hfront : Autonomous.AutonomousRemainingFrontier)
    (lam Lam p : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp : 1 + bellmanAdjointExponent (Lam / lam)
      ((le_div_iff₀ hlam).2 (by simpa only [one_mul] using hLam)) < p) :
    ∃ C, 0 ≤ C ∧
      ∀ P₀ R, 0 < R →
      ∀ a,
        Measurable (Function.uncurry a) →
        (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (f u : KineticPoint 1 → ℝ),
        Measurable (fun P : backwardCylinder P₀ R => f P) →
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        Parabolic.IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          autonomousScalarOperator a u P ≤ f P) →
        MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R)) →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
            C * R ^ (2 - 6 / p) *
              (eLpNorm (fun P => max (f P) 0) (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal :=
                  by
                    obtain ⟨C, hC, hborel⟩ := autonomous_borel_of_below_four_density (below_four_density_of_frontier hfront)
                      lam Lam hlam hLam p hp
                    refine ⟨C, hC.le, ?_⟩
                    intro P₀ R hR a ha hb f u hf hcont hreg hsub hLp P hP
                    have hQ := (isOpen_backwardCylinder P₀ R hR).measurableSet
                    let f₀ := (backwardCylinder P₀ R).indicator f
                    have hae := source_indicator_ae_eq hQ f
                    have hLp₀ := hLp.ae_eq (by
                      filter_upwards [hae] with P hP
                      change max (f P) 0 = max ((backwardCylinder P₀ R).indicator f P) 0
                      rw [hP])
                    have hbound := hborel a ha hb P₀ R hR u f₀ hcont hreg (measurable_source_indicator hQ f hf) hLp₀ (by
                      filter_upwards [hsub, hae] with P hsub hEq
                      change _ ≤ (backwardCylinder P₀ R).indicator f P
                      rw [hEq]
                      exact hsub) P hP
                    simpa only [f₀, eLpNorm_positive_source_indicator hQ f] using hbound

/-! # Exact autonomous headline surface relative to the remaining frontier

Pure composition of results. The four source steps and three
classical inputs remain explicit; this is a conditional theorem.
-/

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Autonomous estimates relative to the Hörmander and Lieberman theorems

Composition discharges all four autonomous steps and preserves the statements' types.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov
open HypoellipticAleksandrov MeasureTheory Set Autonomous Holder
open scoped ENNReal

namespace Autonomous

/-- The enlarged terminal measures satisfy the exact frontier domination statement. -/
theorem terminalDominationStatement_holds : TerminalDominationStatement :=
  fun lam Lam hlam hLam A c J T P _hbar hT hJ _hvel N b hb hBT => enlarged_active_terminal_le_fullspace hlam hLam A c J
    P.time (P.time + T) P le_rfl (lt_add_of_pos_right P.time hT) hJ N b hb hBT

/-- All autonomous frontier steps hold relative to the source theorem. -/
theorem autonomousRemainingFrontier_holds : AutonomousRemainingFrontier :=
  ⟨fun lam Lam hlam hLam => timeBinCount_holds_of_return_time hlam hLam
    (return_time lam Lam hlam hLam
      (smoothAutonomousP6_holds lam Lam hlam hLam)),
    positionStartSlabBound_holds terminalDominationStatement_holds,
    terminalDominationStatement_holds, coreDominationStatement_holds⟩

end Autonomous

end HypoellipticAleksandrov.KineticAleksandrov
