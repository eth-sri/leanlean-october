module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import HypoellipticAleksandrov.Autonomous.ActiveRestartMeasureIsFiniteMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import HypoellipticAleksandrov.Autonomous.IntervalExtensionCovariance
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Classical Topology MatrixOrder CompactlySupported NNReal

namespace KineticAleksandrovChallenge

/-- The literal restarted-tail statement follows from the genuine restart and density proofs. -/
theorem restartTailStatement_holds :
    RestartTailStatement := fun lam Lam hlam hLam q hq => by
        obtain ⟨C1, hC1, hm⟩ := enlargedActiveGreen_density hlam hLam q hq.1 hq.2
        obtain ⟨C2, c₀, hC2, hc₀, hs⟩ :=
          activeRestartMeasure_mass_exp hlam hLam
        obtain ⟨_, _, hp⟩ := one_sign_pole_density hlam hLam q hq.1 hq.2
        refine ⟨C1 * C2, c₀, mul_pos hC1 hC2, hc₀, ?_⟩
        intro A c e he
        obtain ⟨G, hGm, hG0, hGd, _, hGa⟩ := hp A c e he
        have := density_volume_sigmaFinite
        refine ⟨G, ⟨hGm, hG0, ?_⟩, ?_⟩
        · have hr := Measure.restrict_eq_self_of_ae_mem hGa
          have hS : MeasurableSet (densityClockStrip c e) :=
            (continuous_time.measurable measurableSet_Ioi).inter
              (isOpen_Ioo.measurableSet.preimage
                ((continuous_apply 0).comp continuous_velocity).measurable)
          exact hr.symm.trans ((congrArg (fun mu =>
            mu.restrict (densityClockStrip c e)) hGd).trans
              (restrict_withDensity hS (fun p => ENNReal.ofReal (G p))))
        · intro t ht
          let nu := activeRestartMeasure A c e he t ht
          have :=
            activeRestartMeasure_isFiniteMeasure A c e he t ht
          obtain ⟨g, hgm, hg0, hgd, hgp, hgb⟩ := hm A c nu
          have heq := active_tail_restart_identity A c e he t ht
          have hed := (congrArg (fun mu =>
            mu.restrict {p | e.time + t ≤ p.time}) hGd).symm.trans (heq.trans hgd)
          have hL : MeasurableSet {p : Point | e.time + t ≤ p.time} :=
            continuous_time.measurable measurableSet_Ici
          obtain ⟨hGp, hGn⟩ := mixture_density_restrict_bound volume G g hGm hgm hG0 hg0
            _ hL (ENNReal.ofReal q) hgp hed
          let S := {p : Point | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}
          have hsub : S ⊆ {p : Point | e.time + t ≤ p.time} := fun _ h => h.1
          have hpn := hGp.mono_measure (Measure.restrict_mono hsub le_rfl)
          have hnn := (eLpNorm_mono_measure G (Measure.restrict_mono hsub le_rfl)).trans hGn
          refine ⟨hpn, ?_⟩
          have hreal := (ENNReal.toReal_mono hgp.ne_top hnn).trans hgb
          have hmass :=
            (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs A c e he t ht)).trans_eq
              (ENNReal.toReal_ofReal (mul_nonneg hC2.le (Real.exp_pos _).le))
          have hb := mul_le_mul_of_nonneg_left hmass
            (mul_nonneg hC1.le (Real.rpow_nonneg c.positive.le (6 / q - 4)))
          exact hreal.trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hb)

/-- The canonical active density obeys precisely the source restarted tail estimate. -/
theorem positionActiveDensity_tail
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀ , 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      c e (_he : e.velocity 0 ∈ c.active) t,
      0 ≤ t →
      positionPositiveNorm
        (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) q
        (positionActiveDensity A c e) ≤
          ENNReal.ofReal (C * Real.exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4)) := by
  have := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc, hd⟩ := restartTailStatement_holds lam Lam hlam hLam q hq
  refine ⟨C, c₀, hC, hc, ?_⟩
  intro A c e he t ht
  obtain ⟨G, hG, hGt⟩ := hd A c e he
  apply positionPositiveNorm_of_density_le volume _
    ((measurable_positionActiveDensity A c).comp
      (measurable_const.prodMk measurable_id)) (densityClockStrip c e) _
      ((isOpen_lt continuous_const continuous_time).measurableSet.inter
          (isOpen_Ioo.measurableSet.preimage
            ((continuous_apply 0).comp continuous_velocity).measurable))
      G hG.1 hG.2.1 ((withDensity_positionActiveDensity A c e).trans
    ((enlargedActiveGreenKernel_apply A c e he).trans hG.2.2)) q _ (by linarith)
      (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)
        (Real.rpow_nonneg c.positive.le _))
      (hGt t ht).1 (hGt t ht).2

/-- Output cells are measurable in physical spacetime. -/
theorem measurableSet_enlargedOutputCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) :
    MeasurableSet (enlargedOutputCell c s x j k) :=
  (measurableSet_enlargedStartCell c s x j k).inter
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The finite-horizon Green measure gives zero mass to violations of the physical cone. -/
theorem strip_cone_finite_of_realization {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    stripGreenOfKernel H E.2 T e
      {p | |p.position 0 - e.1.position 0| > max |H.lo| |H.hi| * (p.time - e.1.time)} = 0 := by
  -- Both actual measures lie in the literal physical finite-speed cone.
  have strip_cone_ae_of_realization : (∀ᵐ p ∂stripExitOfRealization A H E hE T e,
        |p.position 0 - e.1.position 0| ≤ max |H.lo| |H.hi| * (p.time - e.1.time)) ∧
      ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
        |p.position 0 - e.1.position 0| ≤ max |H.lo| |H.hi| * (p.time - e.1.time) := by
    let V := max |H.lo| |H.hi|
    have hr := reconstruction_transport_cone_ae A H E hE T e
      (-V) 1 (V * e.1.time - e.1.position 0)
      (by dsimp only [reconstructionConeCoordinate]; ring)
      (fun v hv => by
        have hh : v ≤ V := hv.2.le.trans ((le_abs_self H.hi).trans (le_max_right _ _))
        linarith)
    have hl := reconstruction_transport_cone_ae A H E hE T e
      (-V) (-1) (V * e.1.time + e.1.position 0)
      (by dsimp only [reconstructionConeCoordinate]; ring)
      (fun v hv => by
        have hh := ((neg_le_neg (le_max_left |H.lo| |H.hi|)).trans
          (neg_abs_le H.lo)).trans hv.1.le
        linarith)
    have hbound (p : Point)
        (hr : reconstructionConeCoordinate (-V) 1 (V * e.1.time - e.1.position 0) p ≤ 0)
        (hl : reconstructionConeCoordinate (-V) (-1) (V * e.1.time + e.1.position 0) p ≤ 0) :
        |p.position 0 - e.1.position 0| ≤ V * (p.time - e.1.time) := by
      dsimp only [reconstructionConeCoordinate] at hr hl
      apply abs_le.mpr
      constructor <;> nlinarith
    constructor
    · filter_upwards [hr.1, hl.1] with p hp hq
      exact hbound p hp hq
    · filter_upwards [hr.2, hl.2] with p hp hq
      exact hbound p hp hq
  have hh := (strip_cone_ae_of_realization).2
  rw [ae_iff] at hh
  simpa using hh

/-- The canonical Green measure obeys the same literal physical cone for every horizon. -/
theorem strip_cone {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T):
    stripGreen A H T e
      {p | |p.position 0 - e.1.position 0| > max |H.lo| |H.hi| * (p.time - e.1.time)} = 0 :=
  by
    cases T with
    | coe T => exact strip_cone_finite_of_realization A H (stripEvolution A H) (stripEvolution_spec A H) T e
    | top =>
      apply reconstruction_green_infinite_zero_of_finite H (stripEvolution A H) e
      · exact isOpen_lt
          ((continuous_const.mul (continuous_time.sub continuous_const)))
          ((((continuous_apply 0).comp continuous_position).sub continuous_const).abs)
            |>.measurableSet
      · intro T hT
        exact strip_cone_finite_of_realization A H (stripEvolution A H) (stripEvolution_spec A H) T _

/-- Every nonzero canonical active density value lies in its strict future finite-speed cone. -/
theorem positionActiveDensity_support {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (hc : |c.vbar| = 2 * c.r) (e : Point) (he : e.velocity 0 ∈ c.active):
    ∀ᵐ z ∂volume,
      positionActiveDensity A c e z ≠ 0 →
        e.time < z.time ∧ z.velocity 0 ∈ c.active ∧
          |z.position 0 - e.position 0| ≤ 3 * c.r * (z.time - e.time) := by
  have hm : Measurable (positionActiveDensity A c e) :=
    (measurable_positionActiveDensity A c).comp
      (measurable_const.prodMk measurable_id)
  apply (ae_withDensity_iff hm).mp
  rw [withDensity_positionActiveDensity,
    enlargedActiveGreenKernel_apply A c e he]
  obtain ⟨C, _, hd⟩ := pushforwardStatement_holds lam Lam A.hlam A.hLam (5 / 4) (by norm_num)
  obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
  have hmem : ∀ᵐ z ∂stripGreen A c.activeInterval ⊤
      (densityClockPole c e he), z ∈ densityClockStrip c e := by
    rw [hG]
    exact (ae_restrict_mem ((isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable))).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hcone : ∀ᵐ z ∂stripGreen A c.activeInterval ⊤
      (densityClockPole c e he),
      |z.position 0 - e.position 0| ≤
        max |c.activeInterval.lo| |c.activeInterval.hi| * (z.time - e.time) := by
    rw [ae_iff]
    simpa [densityClockPole] using strip_cone A c.activeInterval ⊤
      (densityClockPole c e he)
  filter_upwards [hmem, hcone] with z hz hcZ
  -- The source centred active interval has speed bounded by `3r`.
  exact ⟨hz.1, hz.2, hcZ.trans
    (mul_le_mul_of_nonneg_right (by
        apply max_le
        · have h := abs_sub c.vbar (3 * c.r / 4)
          rw [hc] at h
          change |c.vbar - 3 * c.r / 4| ≤ 3 * c.r
          grind
        · have h := abs_add_le c.vbar (3 * c.r / 4)
          rw [hc] at h
          change |c.vbar + 3 * c.r / 4| ≤ 3 * c.r
          grind) (sub_nonneg.mpr hz.1.le))⟩

/-- Support inside a larger observation set transfers the positive Lq norm bound. -/
theorem positionPositiveNorm_restrict_le {X : Type*} [MeasurableSpace X]
    (m : Measure X) (F : X → ℝ≥0∞) (q : ℝ) (hq : 0 < q)
    (E T : Set X) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hs : ∀ᵐ x ∂m, x ∈ E → F x ≠ 0 → x ∈ T) :
    positionPositiveNorm (m.restrict E) q F ≤ positionPositiveNorm (m.restrict T) q F := by
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
  rw [← lintegral_indicator hE, ← lintegral_indicator hT]
  apply lintegral_mono_ae
  filter_upwards [hs] with x hx
  by_cases he : x ∈ E
  · rw [indicator_of_mem he]
    by_cases hf : F x = 0
    · simp_all
    simp_all
  simp_all

/-- Strict future support forces the source time-bin index to precede the output index. -/
theorem positionOverlap_time_index (c : Clock) (s x : ℝ) (j i : ℕ) (k ell : ℤ)
    (e z : Point) (he : e ∈ enlargedStartCell c s x j k)
    (hz : z ∈ enlargedStartCell c s x i ell) (ht : e.time < z.time) : j ≤ i := by
  by_contra hji
  have hj := lt_of_not_ge hji
  have hcast : i + 1 ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith only [(enlargedTimeBin_lower_strict c.r s e.time j (by omega) he.1), (enlargedTimeBin_bounds c.r s z.time i hz.1).2, hcast, ht]

/-- The canonical mixture satisfies the source exponential two-index overlap convolution. -/
theorem position_density_convolution_positive
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀ , 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      c (_hc : |c.vbar| = 2 * c.r) s x
      nu [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) →
      ∀ i ell,
      positionPositiveNorm (volume.restrict (enlargedOutputCell c s x i ell)) q
        (positionMixtureDensity A c nu) ≤
        ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          ∑' a : ℕ × ℤ, positionOverlapWeight c₀ i a.1 ell a.2 *
            nu (enlargedStartCell c s x a.1 a.2) := by
  have := density_volume_sigmaFinite
  -- Each starting cell has its mass times the source exponential tail on an output cell.
  have position_source_cell_norm : ∃ C c₀ , 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
        c (_hc : |c.vbar| = 2 * c.r) s x
        nu [IsFiniteMeasure nu],
        (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
        ∀ i j ell k,
        positionPositiveNorm (volume.restrict (enlargedOutputCell c s x i ell)) q
          (positionMixtureDensity A c
            (nu.restrict (enlargedStartCell c s x j k))) ≤
          ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
            positionOverlapWeight c₀ i j ell k * nu (enlargedStartCell c s x j k) := by
    have := density_volume_sigmaFinite
    obtain ⟨C, c₀, hC, hc₀, hd⟩ := positionActiveDensity_tail hlam hLam q hq
    refine ⟨C, c₀, hC, hc₀, ?_⟩
    intro A c hc s x nu hfinite hnu i j ell k
    let E := enlargedOutputCell c s x i ell
    let B := enlargedStartCell c s x j k
    let F := positionActiveDensity A c
    have hF := measurable_positionActiveDensity A c
    have hq0 : 0 < q := by linarith
    by_cases hover : j ≤ i ∧ |((ell - k : ℤ) : ℝ)| ≤ 5 * (i - j + 1)
    · let K := ENNReal.ofReal (C * Real.exp (-c₀ * positionOverlapDelay i j) *
        c.r ^ (6 / q - 4))
      have hpole : ∀ᵐ e ∂nu.restrict B, positionPositiveNorm (volume.restrict E) q (F e) ≤ K := by
        filter_upwards [ae_restrict_of_ae hnu,
          ae_restrict_mem (measurableSet_enlargedStartCell c s x j k)] with e hv he
        have h := hd A c e hv (positionOverlapDelay i j * c.r ^ 2) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
        have hexp : -c₀ * (positionOverlapDelay i j * c.r ^ 2) / c.r ^ 2 =
            -c₀ * positionOverlapDelay i j := by field_simp [c.positive.ne']
        rw [hexp] at h
        -- A source pole obeys the restarted-tail norm bound on any output cell.
        apply LE.le.trans _ h
        apply positionPositiveNorm_restrict_le volume _ q hq0 _ _
          (measurableSet_enlargedOutputCell c s x i ell)
          ((isClosed_le continuous_const continuous_time).measurableSet.inter
            (isOpen_Ioo.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable))
        filter_upwards [positionActiveDensity_support A c hc e hv]
          with z hz hcell hnonzero
        have hs := hz hnonzero
        -- Strict future support converts the grid delay to an elapsed-time lower bound.
        have positionOverlapDelay_le : e.time + positionOverlapDelay i j * c.r ^ 2 ≤ z.time := by
          unfold positionOverlapDelay
          by_cases h : 0 ≤ i - (j : ℝ) - 1
          · rw [max_eq_left h]
            have heup := (enlargedTimeBin_bounds c.r s e.time j he.1).2
            have hzlo := (enlargedTimeBin_bounds c.r s z.time i hcell.1.1).1
            linarith
          · rw [max_eq_right (le_of_not_ge h), zero_mul, add_zero]
            exact hs.1.le
        exact ⟨positionOverlapDelay_le, hs.2.1⟩
      apply (positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
        F hF q hq.1 K hpole).trans_eq
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      unfold K positionOverlapWeight
      rw [ite_eq_left hover]
      rw [show C * Real.exp (-c₀ * positionOverlapDelay i j) * c.r ^ (6 / q - 4) =
        (C * c.r ^ (6 / q - 4)) * Real.exp (-c₀ * positionOverlapDelay i j) by ring,
        ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))]
      ring
    · have hpole : ∀ᵐ e ∂nu.restrict B, positionPositiveNorm (volume.restrict E) q (F e) ≤ 0 := by
        filter_upwards [ae_restrict_of_ae hnu,
          ae_restrict_mem (measurableSet_enlargedStartCell c s x j k)] with e hv he
        -- Cells outside the finite-speed overlap region receive no density contribution.
        have positionActiveDensity_output_zero : ∀ᵐ z ∂volume.restrict (enlargedOutputCell c s x i ell),
              positionActiveDensity A c e z = 0 := by
          filter_upwards [ae_restrict_of_ae
            (positionActiveDensity_support A c hc e hv),
            ae_restrict_mem (measurableSet_enlargedOutputCell c s x i ell)] with z hz hcell
          by_contra hnonzero
          have hs := hz hnonzero
          -- Speed at most `3r` permits only linearly many position-cell differences.
          exact hover ⟨positionOverlap_time_index c s x j i k ell e z he hcell.1 hs.1,
            (by
                have hji := positionOverlap_time_index c s x j i k ell e z he hcell.1 hs.1
                have hcast : j ≤ (i : ℝ) := by gcongr
                have hs : |z.position 0 - e.position 0| ≤
                    3 * (i - j + 1) * c.r ^ 3 := by
                  apply hs.2.2.trans
                  -- Elapsed time on a source-output pair is bounded by the index difference plus one.
                  calc
                    _ ≤ 3 * c.r * ((i - j + 1) * c.r ^ 2) :=
                      mul_le_mul_of_nonneg_left (by
                          have helo := (enlargedTimeBin_bounds c.r s e.time j he.1).1
                          have hzup := (enlargedTimeBin_bounds c.r s z.time i hcell.1.1).2
                          linarith) (by linarith [c.positive])
                    _ = _ := by ring
                have hep := he.2
                have hzp := hcell.1.2
                have hr3 := pow_pos c.positive 3
                have hleft : (ell - k) * c.r ^ 3 ≤
                    (3 * (i - j + 1) + 1) * c.r ^ 3 := by
                  nlinarith only [hep.2, hzp.1, hs, (le_abs_self (z.position 0 - e.position 0))]
                have hright : -(ell - k) * c.r ^ 3 ≤
                    (3 * (i - j + 1) + 1) * c.r ^ 3 := by
                  nlinarith only [hep.1, hzp.2, hs, (neg_le_abs (z.position 0 - e.position 0))]
                have hl := (mul_le_mul_iff_left₀ hr3).mp hleft
                have hr := (mul_le_mul_iff_left₀ hr3).mp hright
                grind)⟩
        have hz := positionActiveDensity_output_zero
        unfold positionPositiveNorm
        have hi : (∫⁻ z, F e z ^ q ∂volume.restrict E) = 0 := by
          rw [← lintegral_zero]
          apply lintegral_congr_ae
          filter_upwards [hz] with z hz
          simp [F, hz, ENNReal.zero_rpow_of_pos hq0]
        rw [hi, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]
      have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
        F hF q hq.1 0 hpole
      change positionPositiveNorm (volume.restrict E) q
        (positionMixtureDensity A c (nu.restrict B)) ≤
          (nu.restrict B) univ * 0 at hn
      simpa only [positionOverlapWeight, ite_eq_right hover, mul_zero, zero_mul] using hn
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := position_source_cell_norm
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c hc s x nu hfinite hnu i ell
  rw [positionMixtureDensity_sum_cells A c nu s x (hnu.mono (fun _ h => h.1))]
  apply (positionPositiveNorm_tsum (volume.restrict (enlargedOutputCell c s x i ell))
    q hq.1.le
    (fun a => positionMixtureDensity A c
      (nu.restrict (enlargedStartCell c s x a.1 a.2)))
    (fun a : ℕ × ℤ => measurable_positionMixtureDensity A c
      (nu.restrict (enlargedStartCell c s x a.1 a.2)))).trans
  calc
    _ ≤ ∑' a , ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
        positionOverlapWeight c₀ i a.1 ell a.2 * nu (enlargedStartCell c s x a.1 a.2) :=
      ENNReal.tsum_le_tsum (fun a => hd A c hc s x nu (hnu.mono (fun _ h => h.2)) i a.1 ell a.2)
    _ = _ := by simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]

/-- Raising the positive norm to its exponent recovers the power integral. -/
theorem positionPositiveNorm_rpow {X : Type*} [MeasurableSpace X]
    (m : Measure X) (q : ℝ) (hq : 0 < q) (f : X → ℝ≥0∞) :
    positionPositiveNorm m q f ^ q = ∫⁻ z, f z ^ q ∂m := by
  rw [positionPositiveNorm, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Exponential absolute-value tails on the integer grid are summable. -/
theorem position_exp_abs_summable (d : ℝ) (hd : 0 < d) :
    Summable (fun k : ℤ => Real.exp (-d * |(k : ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm]
      using (Real.summable_exp_nat_mul_iff).mpr (show -d < 0 by linarith)
  · simpa [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm] using (Real.summable_exp_nat_mul_iff).mpr (show -d < 0 by linarith)

/-- Include the nonnegative time-bin lattice in the full two-index group. -/
def positionIndexEmbedding (a : ℕ × ℤ) : ℤ × ℤ := (a.1, a.2)

/-- Extend the source starting masses by zero to negative time indices. -/
def positionMassSequence (nu : Measure Point) (c : Clock) (s x : ℝ) (a : ℤ × ℤ) : ℝ≥0∞ :=
  if 0 ≤ a.1 then nu (enlargedStartCell c s x a.1.toNat a.2) else 0

/-- The source grid embedding is injective. -/
theorem positionIndexEmbedding_injective : Function.Injective positionIndexEmbedding := by
  intro a b h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    change a.1 = (b.1 : ℤ) at he
    exact_mod_cast he
  · exact congrArg (fun a => a.2) h

/-- On the source grid the extended mass sequence is exactly the starting-cell mass. -/
theorem positionMassSequence_embed (nu : Measure Point) (c : Clock) (s x : ℝ) (a : ℕ × ℤ) :
    positionMassSequence nu c s x (positionIndexEmbedding a) =
      nu (enlargedStartCell c s x a.1 a.2) := by
  rfl

/-- Finite-speed overlap is majorized by a separable exponential kernel. -/
theorem position_overlap_majorant (c h k : ℝ) (hc : 0 < c) (hh : 0 ≤ h)
    (hk : |k| ≤ 5 * (h + 1)) :
    Real.exp (-c * max (h - 1) 0) ≤
      Real.exp (2 * c) * (Real.exp (-(c / 12) * |h|) * Real.exp (-(c / 12) * |k|)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonneg hh]
  have hm := le_max_left (h - 1) 0
  nlinarith

/-- Translation-invariant positive convolution is bounded on the q-power counting norm. -/
theorem position_two_index_young {ι : Type*} [AddCommGroup ι] [Countable ι]
    (w a : ι → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' g, (∑' h, w h * a (g - h)) ^ q) ≤
      (∑' h, w h) ^ q * ∑' g, a g ^ q := by
  -- Weighted positive sums satisfy the q-power form of Holder's inequality.
  calc
    _ ≤ ∑' g, (∑' h, w h) ^ (q - 1) * ∑' h, w h * a (g - h) ^ q :=
      ENNReal.tsum_le_tsum (fun g => by
          let : MeasurableSpace ι := ⊤
          have hm (f : ι → ℝ≥0∞) : Measurable f := measurable_from_top
          have h := position_integral_rpow_le (Measure.count.withDensity w) (fun h => a (g - h)) (hm (fun h => a (g - h))) q hq
          have hw : (Measure.count.withDensity w) univ = ∑' i, w i := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
          rwa [hw, lintegral_withDensity_eq_lintegral_mul _ (hm w) (hm (fun h => a (g - h))),
            lintegral_withDensity_eq_lintegral_mul _ (hm w) ((hm (fun h => a (g - h))).pow_const q),
            lintegral_count, lintegral_count] at h)
    _ = (∑' h, w h) ^ (q - 1) * ∑' h, w h * ∑' g, a (g - h) ^ q := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      congr 1
      apply tsum_congr
      intro h
      exact ENNReal.tsum_mul_left
    _ = (∑' h, w h) ^ (q - 1) * ((∑' h, w h) * ∑' g, a g ^ q) := by
      have hshift (h : ι) : (∑' g, a (g - h) ^ q) = ∑' g, a g ^ q := (Equiv.subRight h).tsum_eq (fun g => a g ^ q)
      simp_rw [hshift]
      rw [ENNReal.tsum_mul_right]
    _ = (∑' h, w h) ^ q * ∑' g, a g ^ q := by
      rw [← mul_assoc, position_rpow_sub_one_mul _ q hq.le]

/-- The source overlap q-power sum is bounded by the starting-mass q-power sum. -/
theorem position_overlap_power_sum (c₀ : ℝ) (hc₀ : 0 < c₀)
    (nu : Measure Point) (c : Clock) (s x q : ℝ) (hq : 1 < q) :
    (∑' b : ℕ × ℤ, (∑' a : ℕ × ℤ,
      positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
        nu (enlargedStartCell c s x a.1 a.2)) ^ q) ≤
      (ENNReal.ofReal (Real.exp (2 * c₀)) *
        ∑' h, ENNReal.ofReal (positionYoungKernel (c₀ / 12) h)) ^ q *
      ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  let w := fun h => ENNReal.ofReal (positionYoungKernel (c₀ / 12) h)
  let a := positionMassSequence nu c s x
  let D := ENNReal.ofReal (Real.exp (2 * c₀))
  have hcell (b : ℕ × ℤ) : (∑' z : ℕ × ℤ,
      positionOverlapWeight c₀ b.1 z.1 b.2 z.2 *
        nu (enlargedStartCell c s x z.1 z.2)) ≤
      D * ∑' h, w (positionIndexEmbedding b - h) * a h := by
    calc
      _ ≤ ∑' z , D * w (positionIndexEmbedding b - positionIndexEmbedding z) *
          a (positionIndexEmbedding z) := by
        apply ENNReal.tsum_le_tsum
        intro z
        change _ ≤ D * w (positionIndexEmbedding b - positionIndexEmbedding z) *
          positionMassSequence nu c s x (positionIndexEmbedding z)
        rw [positionMassSequence_embed]
        -- The source overlap weight is bounded by the same summable two-index majorant.
        have positionOverlapWeight_le : positionOverlapWeight c₀ b.1 z.1 b.2 z.2 ≤ ENNReal.ofReal (Real.exp (2 * c₀)) *
              ENNReal.ofReal (positionYoungKernel (c₀ / 12)
                (positionIndexEmbedding (b.1, b.2) - positionIndexEmbedding (z.1, z.2))) := by
          unfold positionOverlapWeight
          split
          · rename_i hover
            have hj : z.1 ≤ (b.1 : ℝ) := by exact_mod_cast hover.1
            have hh := sub_nonneg.mpr hj
            apply (ENNReal.ofReal_le_ofReal (position_overlap_majorant c₀ (b.1 - z.1)
              (b.2 - z.2 : ℤ) hc₀ hh hover.2)).trans_eq
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            simp [positionYoungKernel, positionIndexEmbedding, Int.cast_sub]
          · exact zero_le
        exact mul_le_mul_left (positionOverlapWeight_le) _
      _ = D * ∑' z ,
          w (positionIndexEmbedding b - positionIndexEmbedding z) *
            a (positionIndexEmbedding z) := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        positionIndexEmbedding_injective
        (fun h => w (positionIndexEmbedding b - h) * a h)) D
  -- Young's inequality in the source-index rather than displacement-index convention.
  calc
    _ ≤ ∑' b , (D * ∑' h, w (positionIndexEmbedding b - h) * a h) ^ q :=
      ENNReal.tsum_le_tsum (fun b => ENNReal.rpow_le_rpow (hcell b) (by linarith))
    _ = D ^ q * ∑' b ,
        (∑' h, w (positionIndexEmbedding b - h) * a h) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
      rw [ENNReal.tsum_mul_left]
    _ ≤ _ :=
      mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        positionIndexEmbedding_injective (fun g => (∑' h, w (g - h) * a h) ^ q)) _
    _ ≤ _ :=
      mul_le_mul_right (by
          have he (g : ℤ × ℤ) : (∑' h, w (g - h) * a h) =
              ∑' h, w h * a (g - h) := by
            simpa using ((Equiv.subLeft g).tsum_eq (fun h => w (g - h) * a h)).symm
          simp_rw [he]
          exact position_two_index_young w a q hq) _
    _ = _ := by
      -- The extension by zero preserves the q-power sum of the starting masses.
      have positionMassSequence_power_sum : (∑' a , positionMassSequence nu c s x a ^ q) =
            ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
        rw [ENNReal.tsum_prod', ENNReal.tsum_prod',
          tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
        have hpos : (∑' n : ℕ, ∑' k , positionMassSequence nu c s x (n, k) ^ q) =
            ∑' n , ∑' k , nu (enlargedStartCell c s x n k) ^ q := by
          rfl
        have hneg : (∑' n : ℕ, ∑' k ,
            positionMassSequence nu c s x (-(n + 1), k) ^ q) = 0 := by
          have hn (n : ℕ) : ¬(0 ≤ -((n : ℤ) + 1)) := by omega
          simp only [positionMassSequence, hn, ite_false, ENNReal.zero_rpow_of_pos (by linarith), tsum_zero]
        rw [hpos, hneg, add_zero]
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
        positionMassSequence_power_sum]

/-- The actual active mixture has a real density with precisely the source power bound. -/
theorem position_density_sum
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      c (_hc : |c.vbar| = 2 * c.r) s x
      nu [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) →
      ∃ G , Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        enlargedActiveGreen A c nu =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (∫⁻ z, ‖G z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
          ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  -- The overlap convolution gives the source global density power bound.
  have position_density_power_sum : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
        c (_hc : |c.vbar| = 2 * c.r) s x
        nu [IsFiniteMeasure nu],
        (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) →
        (∫⁻ z, positionMixtureDensity A c nu z ^ q ∂volume) ≤
          ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
            ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
    obtain ⟨C, c₀, hC, hc₀, hd⟩ :=
      position_density_convolution_positive hlam hLam q hq
    let W := ∑' h, positionYoungKernel (c₀ / 12) h
    -- The two-index majorant has finite real l1 mass.
    have positionYoungKernel_summable : Summable (positionYoungKernel (c₀ / 12)) := (position_exp_abs_summable (c₀ / 12) (by linarith)).mul_of_nonneg
        (position_exp_abs_summable (c₀ / 12) (by linarith)) (fun _ => (Real.exp_pos _).le)
        (fun _ => (Real.exp_pos _).le)
    have hs := positionYoungKernel_summable
    have hw (h : ℤ × ℤ) : 0 ≤ positionYoungKernel (c₀ / 12) h :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hW := hs.tsum_pos (fun _ => hw _) (0, 0) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hWe := (ENNReal.ofReal_tsum_of_nonneg hw hs).symm
    let D := C * Real.exp (2 * c₀) * W
    have hD : 0 < D := mul_pos (mul_pos hC (Real.exp_pos _)) hW
    refine ⟨D ^ q, Real.rpow_pos_of_pos hD q, ?_⟩
    intro A c hc s x nu hfinite hnu
    have hq0 : 0 < q := by linarith [hq.1]
    -- Summing output-cell q-power norms recovers the full density power integral.
    have positionMixtureDensity_power_partition : (∫⁻ z, positionMixtureDensity A c nu z ^ q ∂volume) =
          ∑' a : ℕ × ℤ,
            positionPositiveNorm (volume.restrict (enlargedOutputCell c s x a.1 a.2)) q
              (positionMixtureDensity A c nu) ^ q := by
      let F := positionMixtureDensity A c nu
      let U := {z : Point | s ≤ z.time ∧ z.velocity 0 ∈ c.active}
      have hU : MeasurableSet U := (measurableSet_Ici.preimage continuous_time.measurable).inter
        (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
      have he : (∫⁻ z, F z ^ q ∂volume) = ∫⁻ z in U, F z ^ q ∂volume := by
        rw [← lintegral_indicator hU]
        apply lintegral_congr_ae
        -- A mixture started after the origin stays after the origin in the active interval.
        filter_upwards [(by
            apply (ae_withDensity_iff (measurable_positionMixtureDensity A c nu)).mp
            rw [withDensity_positionMixtureDensity]
            have hS : MeasurableSet {z : Point | s ≤ z.time ∧ z.velocity 0 ∈ c.active} :=
              (measurableSet_Ici.preimage continuous_time.measurable).inter
                (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
            apply Measure.ae_comp_of_ae_ae hS
            filter_upwards [hnu] with e he
            rw [← withDensity_positionActiveDensity]
            apply (ae_withDensity_iff ((measurable_positionActiveDensity A c).comp
              (measurable_const.prodMk measurable_id))).mpr
            filter_upwards [positionActiveDensity_support A c hc e he.2]
              with z hz hnonzero
            grind)]
          with z hz
        by_cases h : z ∈ U
        · simp_all
        · have hf : F z = 0 := by grind
          simp_all
      rw [he]
      dsimp only [U]
      -- The output cells partition the region after the grid origin in the active interval.
      have enlargedOutputCell_iUnion : (⋃ a : ℕ × ℤ, enlargedOutputCell c s x a.1 a.2) =
            {p | s ≤ p.time ∧ p.velocity 0 ∈ c.active} := by
        unfold enlargedOutputCell
        rw [← iUnion_inter, enlargedStartCell_iUnion]
        rfl
      -- The output-cell partition is pairwise disjoint.
      rw [← enlargedOutputCell_iUnion,
        lintegral_iUnion (fun a : ℕ × ℤ => measurableSet_enlargedOutputCell c s x a.1 a.2)
          (fun a b hab => (enlargedStartCell_pairwiseDisjoint c s x hab).mono inter_subset_left inter_subset_left)]
      apply tsum_congr
      intro a
      exact (positionPositiveNorm_rpow _ q hq0 F).symm
    rw [positionMixtureDensity_power_partition]
    calc
      _ ≤ ∑' b , (ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          ∑' a : ℕ × ℤ, positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
            nu (enlargedStartCell c s x a.1 a.2)) ^ q :=
        ENNReal.tsum_le_tsum (fun b => ENNReal.rpow_le_rpow
          (hd A c hc s x nu hnu b.1 b.2) hq0.le)
      _ = ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
          ∑' b : ℕ × ℤ, (∑' a : ℕ × ℤ, positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
            nu (enlargedStartCell c s x a.1 a.2)) ^ q := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
          ((ENNReal.ofReal (Real.exp (2 * c₀)) * ENNReal.ofReal W) ^ q *
            ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q) := by
        rw [← hWe]
        exact mul_le_mul_right (position_overlap_power_sum c₀ hc₀ nu c s x q hq.1) _
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)),
          ENNReal.ofReal_rpow_of_pos
            (mul_pos (mul_pos hC (Real.rpow_pos_of_pos c.positive _))
              (mul_pos (Real.exp_pos _) hW))]
        congr 2
        have hbase : C * c.r ^ (6 / q - 4) * (Real.exp (2 * c₀) * W) =
            D * c.r ^ (6 / q - 4) := by ring
        rw [hbase, Real.mul_rpow hD.le (Real.rpow_nonneg c.positive.le _),
          ← Real.rpow_mul c.positive.le]
        congr 2
        field_simp
  obtain ⟨C, hC, hd⟩ := position_density_power_sum
  refine ⟨C, hC, ?_⟩
  intro A c hc s x nu hfinite hnu
  have hq0 : 0 < q := by linarith [hq.1]
  let F := positionMixtureDensity A c nu
  have hF := measurable_positionMixtureDensity A c nu
  have hm := withDensity_positionMixtureDensity A c nu
  have : IsFiniteMeasure (enlargedActiveGreen A c nu) := by
    unfold enlargedActiveGreen
    infer_instance
  obtain ⟨hG, hG0, hGd, hGi⟩ := position_density_real volume
    (enlargedActiveGreen A c nu) F hF hm q
  have hbound := hd A c hc s x nu hnu
  have hsum := enlargedStartCell_power_sum_le nu c s x q hq.1.le
    (hnu.mono (fun _ h => h.1)) (nu univ) fun _ => measure_mono (subset_univ _)
  have hsumfinite := hsum.trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _)
    (ENNReal.rpow_lt_top_of_nonneg (by linarith [hq.1]) (measure_ne_top _ _)))
  have hi : (∫⁻ z, ‖(F z).toReal‖ₑ ^ q ∂volume) < ⊤ := by
    rw [hGi]
    exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsumfinite)
  refine ⟨fun z => (F z).toReal, hG, hG0, hGd, ?_, ?_⟩
  · change eLpNorm (fun z => (F z).toReal) (ENNReal.ofReal q) volume < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hi.ne
  · rwa [hGi]

/-- The source band exponent is exactly the homogeneity minus the visit-sum exponent. -/
theorem coreStartBand_exponent (alpha q : ℝ) :
    (6 - 4 * q) - (1 - (2 - alpha) * (q - 1)) =
      4 - 3 * q + (1 - alpha) * (q - 1) := by ring

/-- The visit-sum factor converts to the exact relative-radius power, uniformly up to `6R`. -/
theorem coreStartBand_scaling (r R a eta : ℝ) (hr : 0 < r) (hR : 0 < R)
    (heta : 0 ≤ eta) (hscale : r ≤ 6 * R) :
    r ^ a * (1 + R / r) ^ eta ≤
      7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
  have hu := div_pos hr hR
  have hbase : 1 + R / r ≤ 7 * (R / r) := by
    have h : 1 ≤ 6 * (R / r) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hr).2 (by linarith)
    linarith
  have heq : r ^ a * (7 * (R / r)) ^ eta =
      7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
    have hrrep : r = R * (r / R) := by field_simp
    have hinv : R / r = (r / R)⁻¹ := by field_simp
    rw [Real.mul_rpow (by norm_num) (by positivity), hinv,
      Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    nth_rw 1 [hrrep]
    rw [Real.mul_rpow hR.le hu.le]
    calc
      _ = 7 ^ eta * R ^ a * ((r / R) ^ a * (r / R) ^ (-eta)) := by ring
      _ = 7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
        rw [← Real.rpow_add hu]
        ring

  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase heta) (Real.rpow_nonneg hr.le a)).trans_eq heq

/-- The closed entrance band lies strictly inside the active band. -/
theorem enlargedEntrance_subset_active (c : Clock) : closure c.entrance ⊆ c.active := by
  rw [Clock.entrance, closure_Ioo (by linarith [c.positive])]
  intro v hv
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- The real starting mass in a time-position cell. -/
def enlargedStartCellMass (nu : Measure Point) (c : Clock) (s x : ℝ)
    (j : ℕ) (k : ℤ) : ℝ := (nu (enlargedStartCell c s x j k)).toReal

/-- Entrance-supported measures have the same cell masses with or without that restriction. -/
theorem enlargedPositionVisitMass_eq_startCellMass (nu : Measure Point) (c : Clock)
    (s x : ℝ) (j : ℕ) (k : ℤ)
    (hnu : ∀ᵐ p ∂nu, p.velocity 0 ∈ closure c.entrance) :
    enlargedPositionVisitMass nu c s x j k = enlargedStartCellMass nu c s x j k := by
  have heq : nu.restrict {p | p.velocity 0 ∈ closure c.entrance} = nu :=
    Measure.restrict_eq_self_of_ae_mem hnu
  unfold enlargedPositionVisitMass enlargedStartCellMass
  rw [← Measure.restrict_apply (measurableSet_enlargedStartCell c s x j k), heq]

end KineticAleksandrovChallenge
