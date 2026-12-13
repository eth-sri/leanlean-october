module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EntranceSlab
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionOverlapRestriction
public import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The finite enlarged terminal mass at its observation horizon -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory

/-! # Canonical enlarged-strip finiteness and uniform total visit count -/

/-- An explicit ellipticity-only constant for the enlarged-strip visit count. -/
def enlargedVisitMassConstant (lam Lam : ℝ) : ℝ :=
  9 / 5 + 16 / 5 * (128 * Lam / lam * Real.sqrt (2 * Lam))

/-- The explicit counting constant is positive under the source ellipticity assumptions. -/
theorem enlargedVisitMassConstant_pos {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) : 0 < enlargedVisitMassConstant lam Lam := by
  have hLp := hlam.trans_le hLam
  unfold enlargedVisitMassConstant
  positivity

/-! # Unconditional canonical enlarged count from the enlarged recursion results -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock) (J : Interval) (R T : ℝ) (P : Point) (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2)
  (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
  (hvel : P.velocity 0 ∈ closure c.entrance)
include hR hT hTR hbar hJ hvel

/-- The actual enlarged count has the source horizon bound independently of the outer interval. -/
theorem enlargedVisitStarts_mass_le :
    enlargedVisitStarts hlam hLam A c J P.time (P.time + T) P univ ≤
      ENNReal.ofReal (enlargedVisitMassConstant lam Lam * (1 + R / c.r)) := by
  have hPT : P.time < P.time + T := by linarith
  have hv :=
    hJ (subset_closure (visitClosedEntrance_subset_active c hvel))
  have hLn := hlam.le.trans hLam
  have hr := c.positive
  have hscale : 64 * c.r / lam * Real.sqrt (2 * Lam * T) ≤
      64 * c.r / lam * (Real.sqrt (2 * Lam) * R) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Lam)]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (by positivity)
    have h := Real.sqrt_le_sqrt hTR
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hR] at h
    exact h
  apply visit_sum_mass_le_of_partial_mass_le
  intro N
  let mu := enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P
  let tm := fun n => (mu n).bind
    (enlargedActiveTerminalFamily hlam hLam A c J (P.time + T))
  have : ∀ n, IsFiniteMeasure (tm n) := fun n =>
    enlarged_terminalPiece_isFiniteMeasure hlam hLam A c J P.time (P.time + T)
      P le_rfl hPT n
  have he := ENNReal.toReal_mono ENNReal.one_ne_top (by
      let T₀ := P.time + T
      have hP : P.time ≤ P.time ∧ P.time < T₀ ∧ P.velocity 0 ∈ J.carrier := ⟨le_rfl, hPT, hv⟩
      let gamma := enlargedVisitEntrance hlam hLam A c J P.time T₀ P
      let outer := finiteUnionExitSet J.toFiniteUnion P.time T₀
      have hpiece n :
          (gamma n).bind (enlargedActiveTerminalFamily hlam hLam A c J T₀) ≤
            (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T₀ ∘ₘ gamma n).restrict outer := by
        rw [enlargedActiveTerminal_bind_eq_restrict hlam hLam A c J T₀ (gamma n)
          ((enlargedVisitEntrance_ae_support hlam hLam A c J P.time T₀ P hP.1 hP.2.1 n).mono
            fun _ hp => hp.2.1)]
        apply Measure.restrict_mono_ae
        filter_upwards [enlargedActiveExitMixture_ae_velocity hlam hLam A c J T₀ (gamma n)]
          with q hq
        intro ht
        apply Or.inl
        refine ⟨ht, ?_⟩
        rw [Interval.toFiniteUnion_carrier]
        exact subset_closure (hJ hq)
      exact ((Finset.sum_le_sum (s := Finset.range N) (fun n _ => hpiece n)) univ).trans
        (enlarged_piece_domination hlam hLam A c J P.time T₀ P hP N).1)
  change ((∑ n ∈ Finset.range N, tm n) univ).toReal ≤ _ at he
  rw [visit_partial_real_mass tm N univ MeasurableSet.univ, ENNReal.toReal_one] at he
  have enlargedActivePiece_partial_capacity_of_domination :
    (∑ n ∈ Finset.range N,
    (enlargedActivePiece hlam hLam A c J P.time (P.time + T) P n univ).toReal) ≤
      64 * c.r / lam * Real.sqrt (2 * Lam * T) := by
    let gm := enlargedActivePiece hlam hLam A c J P.time (P.time + T) P
    have hPT : P.time < P.time + T := by linarith
    have : ∀ n, IsFiniteMeasure (gm n) := fun n =>
      enlargedActivePiece_isFiniteMeasure hlam hLam A c J P.time (P.time + T)
        P le_rfl hPT n
    let B : Set Point := {q | |q.velocity 0| ≤ 3 * c.r}
    have hs : ∀ᵐ q ∂(∑ n ∈ Finset.range N, gm n), q ∈ B := by
      apply ae_finsetSum_measure_iff.mpr
      intro n _
      apply (show ∀ᵐ q ∂enlargedActivePiece hlam hLam A c J P.time (P.time + T) P n, q.velocity 0 ∈ c.active from by
          let T₀ := P.time + T
          unfold enlargedActivePiece
          rw [enlargedVisitGreen_comp_eq_clipped hlam hLam A (visitActiveUnion c J) P.time T₀ _
            ((enlargedVisitEntrance_ae_support hlam hLam A c J P.time T₀ P le_rfl hPT n).mono
              fun _ hp => hp.1)]
          exact visitActiveGreenMixture_ae_active hlam hLam A c J (P.time - 1) T₀ _).mono
      intro q hq
      have hv := (c.active_abs_bounds hq).2
      rw [hbar] at hv
      change _ ≤ 3 * c.r
      linarith
    have he := congrArg (· univ)
      (Measure.restrict_eq_self_of_ae_mem hs)
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at he
    have hb := ((enlarged_active_occupation_le_fullspace hlam hLam A c J T hT P hv N) B).trans
      (show enlargedFullSpaceOccupation hlam hLam A P T {p | |p.velocity 0| ≤ 3 * c.r} ≤ ENNReal.ofReal (64 * c.r / lam * Real.sqrt (2 * Lam * T)) from by
          rw [enlargedFullSpaceOccupation_band_eq]
          simp_rw [← velocityBandProbability_eq_kernelXV]
          rw [← restrict_Ioo_eq_restrict_Ioc,
            ← velocityGreenRaw_band_eq_lintegral _ hT]
          exact velocityGreenRaw_band_mass_le hlam hLam A _
            (fullSpaceEvolution_spec hlam hLam A) c.positive hT _)
    rw [he] at hb
    have hnon : 0 ≤ 64 * c.r / lam * Real.sqrt (2 * Lam * T) := by positivity
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal hnon, visit_partial_real_mass gm N univ MeasurableSet.univ] at hr
    exact hr
  have hnum := (enlargedQuadratic_partial_mass_bound hlam hLam A c J
    P.time (P.time + T) P le_rfl hPT hJ N).trans (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left ((enlargedActivePiece_partial_capacity_of_domination).trans hscale) (by positivity : 0 ≤ 2 * Lam)))
  have heq : 2 * Lam * (64 * c.r / lam * (Real.sqrt (2 * Lam) * R)) =
      128 * Lam / lam * Real.sqrt (2 * Lam) * R * c.r := by ring
  rw [mul_one, heq] at hnum
  have hbound := enlarged_mass_arithmetic hr hR.le
    (by positivity : 0 ≤ 128 * Lam / lam * Real.sqrt (2 * Lam)) hnum
  rw [← visit_partial_real_mass mu N univ MeasurableSet.univ] at hbound
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) ?_).mpr hbound
  exact mul_nonneg (enlargedVisitMassConstant_pos hlam hLam).le (by positivity)

/-- The canonical total enlarged visit count is finite, including the initial atom. -/
theorem enlargedVisitStarts_isFiniteMeasure :
    IsFiniteMeasure (enlargedVisitStarts hlam hLam A c J P.time (P.time + T) P) :=
  ⟨(enlargedVisitStarts_mass_le hlam hLam A c J R T P
    hR hT hTR hbar hJ hvel).trans_lt ENNReal.ofReal_lt_top⟩

end

/-! # Uniform velocity decay throughout an elapsed-time bin

This is the velocity-return input to time-bin counting, rather than a bound
on the visit-counting measure itself.
-/

/-- A uniform probability bound on a bin gives radius-squared times that bound in occupation. -/
theorem timeBinCount_integral_le {r a b D : ℝ} {f}
    (hab : a ≤ b) (hlen : b - a ≤ r ^ 2) (hD : 0 ≤ D)
    (hi : IntegrableOn f (Ioc a b)) (hb : ∀ t ∈ Ioc a b, f t ≤ D) :
    (∫ t in Ioc a b, f t) ≤ r ^ 2 * D := by
  have hm := setIntegral_mono_on hi
    (integrableOn_const (by simp : volume (Ioc a b) ≠ ⊤)) measurableSet_Ioc hb
  have hv : volume.real (Ioc a b) = b - a := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [setIntegral_const, hv, smul_eq_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hlen hD)

/-! # Uniform time-bin decay from the entrance slab estimate -/

/-! # The initial atom and zero later bins of the canonical visit count -/

/-! # The exact enlarged time-bin count, conditional on the source return-time theorem -/

/-- The actual canonical visits satisfy the exact uniform time-bin count from the source. -/
theorem timeBinCount_holds_of_return_time
    {lam Lam} hlam hLam
    (hReturn : ∃ C, 0 < C ∧ ∀ A F,
      (∀ z, 0 ≤ F z) → ∀ t s X v,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
      S hlam hLam A t F (X, v) ≤ C * S hlam hLam A s F (X, v)) :
    ∃ Ct, 0 < Ct ∧ ∀ (A : SmoothAutonomous lam Lam) c J
      T P, |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j,
      enlargedTimeVisitMass (visitsFromZero hlam hLam A c J T P) c P.time j ≤
        Ct * (1 + j) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := velocity_band_return_of_return_time hlam hLam hReturn
  have h : ∀ (A : SmoothAutonomous lam Lam) c z t, |c.vbar| = 2 * c.r → |z.2| ≤ 3 * c.r → 0 ≤ t → S hlam hLam A t (activeVelocityDatum c) z ≤ C * (1 + t / c.r ^ 2) ^ (-(1 : ℝ) / 2) := by
    intro A c z t hc hz ht
    rw [activeVelocityDatum_action_eq hlam hLam A c t ht z]
    apply (ENNReal.toReal_mono (((measure_mono (subset_univ {w : Z | |w.2| ≤ 3 * c.r})).trans
      (kernelXV_mass_le_one (fullSpaceEvolution hlam hLam A) (Real.toNNReal t) z)).trans_lt ENNReal.one_lt_top).ne
      (measure_mono (by
        intro w hw
        have hh := (c.active_abs_bounds hw).2
        rw [hc] at hh
        grind))).trans
    simpa only [Real.coe_toNNReal t ht] using h A c.r z (Real.toNNReal t) c.positive hz
  have hDecay : ∀ (A : SmoothAutonomous lam Lam) c (P : Point), |c.vbar| = 2 * c.r → P.velocity 0 ∈ closure c.entrance → ∀ (j : ℕ) t, (j : ℝ) * c.r ^ 2 ≤ t → S hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0) ≤ C * (1 + j) ^ (-1 / 2 : ℝ) := by
    intro A c P hbar hv j t ht
    have hb := (c.active_abs_bounds (visitClosedEntrance_subset_active c hv)).2
    exact (h A c (P.position 0, P.velocity 0) t hbar (by linarith)
      ((mul_nonneg (Nat.cast_nonneg j) (sq_nonneg c.r)).trans ht)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by
            linarith only [((le_div_iff₀ (sq_pos_of_pos c.positive)).mpr ht)])
          (by norm_num)) hC.le)
  let D := 2 * entranceSlabConstant Lam * C
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) (entranceSlabConstant_pos hlam hLam)) hC
  refine ⟨1 + D, by positivity, ?_⟩
  intro A c J T P hbar hJ hT hvel j
  let nu := visitsFromZero hlam hLam A c J T P
  have : IsFiniteMeasure nu := enlargedVisitStarts_isFiniteMeasure
    hlam hLam A c J (1 + T) T P (by linarith) hT
      (by nlinarith [sq_nonneg T]) hbar hJ hvel
  have hnu :=
    (enlargedVisitStarts_ae_support hlam hLam A c J P.time (P.time + T)
      P le_rfl (by linarith)).mono fun _ hp => hp.2.1
  have hslab (a b : ℝ) (hja : (j : ℝ) * c.r ^ 2 ≤ a) (hab : a ≤ b)
      (hbT : b ≤ T) (hlen : b - a ≤ c.r ^ 2) := by
    let d := C * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ)
    let f := fun t => S hlam hLam A t (activeVelocityDatum c)
      (P.position 0, P.velocity 0)
    have ha := (by positivity : 0 ≤ (j : ℝ) * c.r ^ 2).trans hja
    have hp := hDecay A c P hbar hvel j b (hja.trans hab)
    have hg :=
      timeBinCount_integral_le hab hlen (by positivity)
        (by
          let z := (P.position 0, P.velocity 0)
          let E := fullSpaceEvolution hlam hLam A
          let B : Set Z := {w | w.2 ∈ c.active}
          have hi : IntegrableOn (fun t => (kernelXV E (Real.toNNReal t) z B).toReal)
              (Ioc a b) := by
            apply Integrable.mono' (integrable_const (1 : ℝ))
              ((physicalElapsedKernel E z).measurable_coe (isOpen_Ioo.measurableSet.preimage measurable_snd)).ennreal_toReal.aestronglyMeasurable
            exact Filter.Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
              exact ENNReal.toReal_mono ENNReal.one_ne_top
                ((measure_mono (subset_univ B)).trans (kernelXV_mass_le_one E (Real.toNNReal t) z))
          apply hi.congr
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (activeVelocityDatum_action_eq hlam hLam A c t (ha.trans ht.1.le) z).symm)
        (fun t ht => hDecay A c P hbar hvel j t (hja.trans ht.1.le))
    have hn : c.r ^ (-2 : ℤ) * c.r ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos c.positive))
    have hb : entranceSlabConstant Lam *
        (f b + c.r ^ (-2 : ℤ) * ∫ t in Ioc a b, f t) ≤
          (2 * entranceSlabConstant Lam * C) * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) := by
      calc
        _ ≤ entranceSlabConstant Lam * (d + c.r ^ (-2 : ℤ) * (c.r ^ 2 * d)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hp (mul_le_mul_of_nonneg_left hg (by positivity)))
            (entranceSlabConstant_pos hlam hLam).le
        _ = _ := by rw [← mul_assoc, hn]; ring
    have hm' := (entranceSlab_mass_le hlam hLam A c J T a b hT ha hab hbT hJ P (hJ
      (subset_closure (visitClosedEntrance_subset_active c hvel)))).trans (ENNReal.ofReal_le_ofReal hb)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm'
    have hCs := entranceSlabConstant_pos hlam hLam
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    exact hr
  by_cases hj : j = 0
  · subst j
    have hs := hslab 0 (min (c.r ^ 2) T) (by simp) (lt_min (sq_pos_of_pos c.positive) hT).le (min_le_right _ _)
      (by linarith [min_le_left (c.r ^ 2) T])
    have hm :
      enlargedTimeVisitMass nu c P.time 0 ≤ (nu {p | p.time = P.time}).toReal +
      (nu {p | p.time ∈ Ioc P.time (P.time + min (c.r ^ 2) T)}).toReal := by
      let A : Set Point := {p | p.time = P.time}
      let B : Set Point := {p | p.time ∈ Ioc P.time (P.time + min (c.r ^ 2) T)}
      have hm : nu {p | p.time ∈ enlargedTimeBin c.r P.time 0 ∧
          p.velocity 0 ∈ closure c.entrance} ≤ nu A + nu B := by
        apply (measure_mono_ae ?_).trans (measure_union_le A B)
        filter_upwards [hnu] with p hp
        intro hcell
        have ht := hcell.1
        rcases eq_or_lt_of_le ht.1 with he | hlt
        · exact Or.inl he.symm
        · right
          refine ⟨hlt, ?_⟩
          rw [add_min]
          exact le_min ht.2 hp.le
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top nu A, measure_ne_top nu B⟩) hm
      rw [ENNReal.toReal_add (measure_ne_top nu A) (measure_ne_top nu B)] at hr
      exact hr
    have he := by
      let gm := enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P
      change Measure.sum gm {p | p.time = P.time} = 1
      rw [Measure.sum_apply _ ((isClosed_eq continuous_time continuous_const).measurableSet)]
      have hz : ∀ n : ℕ, n ≠ 0 → gm n {p | p.time = P.time} = 0 := by
        intro n hn
        cases n with
        | zero => exact (hn rfl).elim
        | succ n =>
          change (_ : Measure Point).restrict (visitBoundary P.time (P.time + T) (visitEntranceInterval c) J)
            {p | p.time = P.time} = 0
          rw [Measure.restrict_apply ((isClosed_eq continuous_time continuous_const).measurableSet)]
          have he : {p : Point | p.time = P.time} ∩ visitBoundary P.time (P.time + T) (visitEntranceInterval c) J =
              ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro p hp
            exact (ne_of_lt hp.2.1) hp.1.symm
          rw [he, measure_empty]
      rw [tsum_eq_single 0 hz]
      have he : gm 0 = Measure.dirac P := ite_eq_left hvel
      rw [he, Measure.dirac_apply_of_mem (show P ∈ {p : Point | p.time = P.time} from rfl)]
    have hs' := by
      simpa only [Nat.cast_zero, zero_add, add_zero, Real.one_rpow, mul_one] using hs
    have he' : (nu {p | p.time = P.time}).toReal = 1 := congrArg ENNReal.toReal he
    linarith
  · by_cases hlate : T ≤ (j : ℝ) * c.r ^ 2
    · rw [(show enlargedTimeVisitMass (visitsFromZero hlam hLam A c J T P) c P.time j = 0 from by
          have hz : visitsFromZero hlam hLam A c J T P
              {p | p.time ∈ enlargedTimeBin c.r P.time j ∧
                p.velocity 0 ∈ closure c.entrance} = 0 := by
            apply measure_eq_zero_iff_ae_notMem.mpr
            filter_upwards [(enlargedVisitStarts_ae_support hlam hLam A c J P.time (P.time + T)
              P le_rfl (by linarith only [hT]))] with p hp
            intro hcell
            have ht := hcell.1
            rw [enlargedTimeBin, ite_eq_right hj] at ht
            exact (not_lt_of_ge (lt_of_le_of_lt
              (by linarith only [hlate]) ht.1).le) hp.2.1
          exact congrArg ENNReal.toReal hz)]
      positivity
    · have hs := hslab ((j : ℝ) * c.r ^ 2) (min (((j : ℝ) + 1) * c.r ^ 2) T) le_rfl (le_min (by nlinarith [sq_pos_of_pos c.positive]) (lt_of_not_ge hlate).le) (min_le_right _ _)
        (by nlinarith [min_le_left (((j : ℝ) + 1) * c.r ^ 2) T])
      exact ((show enlargedTimeVisitMass nu c P.time j ≤ (nu {p | p.time ∈ Ioc (P.time + j * c.r ^ 2) (P.time + min ((j + 1) * c.r ^ 2) T)}).toReal from by
          apply ENNReal.toReal_mono (measure_ne_top nu _)
          apply measure_mono_ae
          filter_upwards [hnu] with p hp
          intro hcell
          have ht := hcell.1
          rw [enlargedTimeBin, ite_eq_right hj] at ht
          exact ⟨ht.1, by
            rw [add_min]
            exact le_min ht.2 hp.le⟩).trans hs).trans (mul_le_mul_of_nonneg_right (by linarith)
        (by positivity))

open scoped BigOperators

/-! # The finite square-root decay power sum in timed entrance counting -/

section
variable (q : ℝ) (hq : 1 < q) (hq2 : q < 2)
include hq hq2

/-- The literal time-decay sequence has the source power growth for `1 < q < 2`. -/
theorem time_decay_power_sum_le N :
    (∑ i ∈ Finset.range (N + 1), (1 + (i : ℝ)) ^ (-q / 2)) ≤
      (1 + 1 / (1 - q / 2)) * ((N : ℝ) + 1) ^ (1 - q / 2) := by
  let f := fun x : ℝ => x ^ (-q / 2)
  have hb : 0 < 1 - q / 2 := by linarith
  have he : -1 < -q / 2 := by linarith
  have hf : AntitoneOn f (Icc 1 (1 + N)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hs := hf.sum_le_integral
  have hi : (∫ x in 1..1 + N, f x) =
      ((1 + (N : ℝ)) ^ (1 - q / 2) - 1) / (1 - q / 2) := by
    rw [integral_rpow (Or.inl he), Real.one_rpow]
    ring
  rw [hi] at hs
  have hsum : (∑ i ∈ Finset.range (N + 1), (1 + (i : ℝ)) ^ (-q / 2)) =
      1 + ∑ i ∈ Finset.range N, f (1 + (i + 1 : ℕ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, Real.one_rpow]
    ring
  rw [hsum]
  have hp : 1 ≤ ((N : ℝ) + 1) ^ (1 - q / 2) :=
    Real.one_le_rpow (by linarith) hb.le
  rw [add_comm _ _] at hs
  apply (add_le_add_right hs 1).trans
  have hle : (((N : ℝ) + 1) ^ (1 - q / 2) - 1) / (1 - q / 2) ≤
      ((N : ℝ) + 1) ^ (1 - q / 2) / (1 - q / 2) :=
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hb.le
  calc
    _ ≤ 1 + ((N : ℝ) + 1) ^ (1 - q / 2) / (1 - q / 2) := add_le_add_right hle 1
    _ ≤ ((N : ℝ) + 1) ^ (1 - q / 2) +
        ((N : ℝ) + 1) ^ (1 - q / 2) / (1 - q / 2) := add_le_add_left hp _
    _ = _ := by ring

/-- The observation-horizon count converts to the source factor `(1+R/r)^(2-q)`. -/
theorem time_decay_power_sum_horizon_le
    R r (hR : 0 ≤ R) (hr : 0 < r) (N : ℕ)
    (hN : (N : ℝ) ≤ 2 + (R / r) ^ 2) :
    (∑ i ∈ Finset.range (N + 1), (1 + (i : ℝ)) ^ (-q / 2)) ≤
      ((1 + 1 / (1 - q / 2)) * 3 ^ (1 - q / 2)) *
        (1 + R / r) ^ (2 - q) := by
  have hb : 0 < 1 - q / 2 := by linarith
  have hx := div_nonneg hR hr.le
  have hs : (N : ℝ) + 1 ≤ 3 * (1 + R / r) ^ 2 := by nlinarith
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (N : ℝ) + 1) hs hb.le
  have he : (3 * (1 + R / r) ^ 2) ^ (1 - q / 2) =
      (3 : ℝ) ^ (1 - q / 2) * (1 + R / r) ^ (2 - q) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _),
      ← Real.rpow_natCast_mul (by linarith : 0 ≤ 1 + R / r)]
    norm_num only [Nat.cast_ofNat]
    ring
  rw [he] at hp
  apply (time_decay_power_sum_le q hq hq2 N).trans
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (mul_assoc _ _ _).symm

end

/-! # Summation of the combined time and position decay

Source: companion paper, (8.30). This is the numeric summation step; it makes no
assertion that the canonical visit masses satisfy the required decay.
-/

/-! # Box concentration conditional on the full source return-time conclusion -/

/-- Concentration follows from occupation and the full bounded-Borel return-time conclusion.
The explicit conditional input quantifies over every coefficient field and every nonnegative
bounded Borel datum; it is not a box-specific comparison assumption. -/
theorem box_concentration_of_return_time
    lam Lam hlam hLam alpha
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) A0 (hA0 : 0 < A0)
    (hReturn : ∃ C, 0 < C ∧ ∀ A
      F, (∀ p, 0 ≤ F p) →
      ∀ (t s : NNReal) (z : Z), 0 < (t : ℝ) →
        2 * t ≤ (s : ℝ) → s ≤ 3 * (t : ℝ) →
        |z.2| ≤ Real.sqrt t →
        let E := fullSpaceEvolution hlam hLam A
        fullSpaceAction E F ⟨t, fun _ => z.1, fun _ => z.2⟩ ≤
          C * fullSpaceAction E F ⟨s, fun _ => z.1, fun _ => z.2⟩) :
    ∃ C, 0 < C ∧ ∀ A z Y r t,
      0 < r → |z.2| ≤ 3 * r →
      (kernelXV (fullSpaceEvolution hlam hLam A) t z (box A0 r Y)).toReal ≤
        C * (1 + t / r ^ 2) ^ (-gamma alpha / 2) := by
  obtain ⟨CR, hCR, hreturn⟩ := hReturn
  obtain ⟨B, hB, hocc⟩ :=
    deterministic_box_occupation lam Lam hlam hLam alpha ha ha1 A0 1 hA0
  have hg : 0 < gamma alpha := by dsimp [gamma]; linarith
  let K := CR * B * (3 : ℝ) ^ (alpha / 2)
  have hK : 0 < K := by positivity
  let C := (10 : ℝ) ^ (gamma alpha / 2) + K * (2 : ℝ) ^ (gamma alpha / 2)
  refine ⟨C, by positivity, ?_⟩
  intro A z Y r t hr hz
  let E := fullSpaceEvolution hlam hLam A
  let f := fun s => (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal
  let x := t / r ^ 2
  have hx : 0 ≤ x := div_nonneg t.property (sq_nonneg r)
  have hx1 : 0 < 1 + x := by linarith
  have hdecay : 0 ≤ (1 + x) ^ (-gamma alpha / 2) := Real.rpow_nonneg hx1.le _
  by_cases hlarge : 9 * r ^ 2 ≤ t
  · have ht := lt_of_lt_of_le (by positivity) hlarge
    have hv : |z.2| ≤ Real.sqrt t := hz.trans
      (Real.le_sqrt_of_sq_le (by nlinarith))
    have hav := box_return_time_average E z A0 r Y t CR ht hCR.le
      (fun s hs => by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have hh := hreturn A (boxIndicatorDatum A0 r Y) (fun p => indicator_nonneg (fun _ _ => zero_le_one) _)
          t (Real.toNNReal s) z ht
          (by simpa only [Real.coe_toNNReal s hs0] using hs.1.le)
          (by simpa using hs.2) hv
        dsimp only at hh
        rw [← box_action_eq_fullSpaceAction A E
          (fullSpaceEvolution_spec hlam hLam A) z t A0 r Y,
          ← box_action_eq_fullSpaceAction A E
          (fullSpaceEvolution_spec hlam hLam A) z (Real.toNNReal s) A0 r Y] at hh
        simpa using hh)
    have htime : 0 ≤ 3 * (t : ℝ) := by positivity
    have hoc := hocc A z Y r (Real.toNNReal (3 * t)) hr (by
      simpa using
        hv.trans (Real.sqrt_le_sqrt (by linarith : t ≤ 3 * (t : ℝ))))
    simp only [Real.coe_toNNReal _ htime] at hoc
    have hprod := hav.trans (mul_le_mul_of_nonneg_left hoc hCR.le)
    have hpow : (3 * (t : ℝ)) ^ (alpha / 2) =
        (3 : ℝ) ^ (alpha / 2) * (t : ℝ) ^ (alpha / 2) :=
      Real.mul_rpow (by norm_num) t.property
    rw [hpow] at hprod
    have hraw : f t ≤ K * (r ^ gamma alpha * (t : ℝ) ^ (alpha / 2) / t) := by
      have hdiv : f t ≤
          CR * (B * r ^ gamma alpha *
            ((3 : ℝ) ^ (alpha / 2) * (t : ℝ) ^ (alpha / 2))) / t :=
        (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hprod)
      convert hdiv using 1
      ring
    rw [box_decay_scaling hr ht] at hraw
    have hxlarge : 1 ≤ x := by
      dsimp [x]
      apply (le_div_iff₀ (by positivity : 0 < r ^ 2)).mpr
      nlinarith
    have hbound : K * ((2 : ℝ) ^ (gamma alpha / 2) *
        (1 + x) ^ (-gamma alpha / 2)) ≤ C * (1 + x) ^ (-gamma alpha / 2) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hdecay
      exact le_add_of_nonneg_left (by positivity)
    simpa [f] using (hraw.trans (mul_le_mul_of_nonneg_left
      (box_decay_large_comparison hxlarge hg.le) hK.le)).trans hbound
  · have hxsmall : 1 + x ≤ 10 := by
      have hh := (div_lt_iff₀ (by positivity : 0 < r ^ 2)).mpr (lt_of_not_ge hlarge)
      linarith
    have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx1 hxsmall
      (by linarith : -gamma alpha / 2 ≤ 0))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (gamma alpha / 2))
    have hone : (10 : ℝ) ^ (gamma alpha / 2) * 10 ^ (-gamma alpha / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      rw [show gamma alpha / 2 + -gamma alpha / 2 = 0 by ring, Real.rpow_zero]
    rw [hone] at hm
    refine (((ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans (kernelXV_mass_le_one E t z))).trans_eq
        ENNReal.toReal_one).trans hm).trans (mul_le_mul_of_nonneg_right ?_ hdecay)
    exact le_add_of_nonneg_right (by positivity)

/-! # Applying box concentration to a truncated source time slab -/

/-- A short slab beginning in bin `j` retains the bin's concentration decay. -/
theorem position_concentration_slab_le
    f (B g r b : ℝ) (j : ℕ) (hB : 0 ≤ B) (hg : 0 ≤ g) (hr : 0 < r)
    (hab : j * r ^ 2 ≤ b) (hlen : b - j * r ^ 2 ≤ r ^ 2)
    (hi : Integrable f (volume.restrict (Ioc (j * r ^ 2) b)))
    (hf : ∀ t, 0 ≤ t → f t ≤ B * (1 + t / r ^ 2) ^ (-g / 2)) :
    f b + r ^ (-2 : ℤ) * (∫ t in Ioc (j * r ^ 2) b, f t) ≤
      2 * B * (1 + j) ^ (-g / 2) := by
  have hr2 := sq_pos_of_pos hr
  let D := B * (1 + (j : ℝ)) ^ (-g / 2)
  have hbound t (ht : j * r ^ 2 ≤ t) : f t ≤ D := by
    apply (hf t ((mul_nonneg (Nat.cast_nonneg j) hr2.le).trans ht)).trans
    apply mul_le_mul_of_nonneg_left _ hB
    have hratio := (le_div_iff₀ hr2).mpr ht
    exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + (j : ℝ))
      (by linarith) (by linarith)
  have hb := hbound b hab
  have hiBound : (∫ t in Ioc (j * r ^ 2) b, f t) ≤
      D * (b - j * r ^ 2) := by
    simpa [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm] using integral_mono_ae hi (integrable_const D)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hbound t ht.1.le)
  have hz : 0 ≤ r ^ (-2 : ℤ) := zpow_nonneg hr.le _
  have hnum := mul_le_mul_of_nonneg_left (hiBound.trans (mul_le_mul_of_nonneg_left hlen
    (mul_nonneg hB (Real.rpow_nonneg (by positivity) _)))) hz
  have he : r ^ (-2 : ℤ) * (D * r ^ 2) = D := by field_simp
  bound

/-- Real full-space box probabilities are integrable on every finite time slab. -/
theorem position_box_probability_integrable E z
    A0 r Y a b :
    Integrable (fun t => (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal)
      (volume.restrict (Ioc a b)) := by
  apply Integrable.mono' (integrable_const 1)
    ((kernelXV_realTime_measurable E z _ (box_measurable A0 r Y)).ennreal_toReal).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ (box A0 r Y))).trans
    (kernelXV_mass_le_one E (Real.toNNReal t) z))

/-! # Summing the literal position-resolved visit cells

Source: companion paper, Lemma 8.6. These identities hold for any finite measure and
preserve the entrance restriction and the initial time-bin convention.
-/

/-- Each position-resolved visit cell is measurable. -/
theorem measurableSet_enlargedPositionVisitCell c s x
    j k :
    MeasurableSet (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) :=
  (measurableSet_enlargedStartCell c s x j k).inter
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Position cells partition the entrance-supported portion of one time bin. -/
theorem iUnion_enlargedPositionVisitCell c s x j :
    (⋃ k : ℤ, enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) =
      {p | p.time ∈ enlargedTimeBin c.r s j ∧ p.velocity 0 ∈ closure c.entrance} := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact ⟨hk.1.1, hk.2⟩
  · intro hp
    obtain ⟨k, hk⟩ := enlargedPositionCell_covers c.r x (p.position 0) c.positive
    exact mem_iUnion.mpr ⟨k, ⟨⟨hp.1, hk⟩, hp.2⟩⟩

/-- The extended masses sum to the entrance-supported time-bin mass. -/
theorem tsum_enlargedPositionVisitCell_measure (nu : Measure Point) c
    s x j :
    (∑' k : ℤ, nu (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance})) =
      nu {p | p.time ∈ enlargedTimeBin c.r s j ∧
        p.velocity 0 ∈ closure c.entrance} := by
  rw [← measure_iUnion (show Pairwise (fun k l => Disjoint (enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ closure c.entrance}) (enlargedStartCell c s x j l ∩ {p | p.velocity 0 ∈ closure c.entrance})) from by
      intro k l hkl
      apply disjoint_left.mpr
      intro p hk hl
      exact disjoint_left.mp (enlargedPositionCell_disjoint c.r x c.positive hkl)
        hk.1.2 hl.1.2)
    (measurableSet_enlargedPositionVisitCell c s x j)]
  rw [iUnion_enlargedPositionVisitCell]

/-! # The largest-cell times total-mass step in position visit summation -/

section
variable (nu : Measure Point) [IsFiniteMeasure nu]

/-- Extended real masses of all position cells sum to the time-bin mass. -/
theorem tsum_ofReal_enlargedPositionVisitMass
    c s x j :
    (∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k)) =
      ENNReal.ofReal (enlargedTimeVisitMass nu c s j) := by
  unfold enlargedPositionVisitMass enlargedTimeVisitMass
  simp_rw [ENNReal.ofReal_toReal (measure_ne_top nu _)]
  exact tsum_enlargedPositionVisitCell_measure nu c s x j

/-- For each time bin, the q-power sum is largest-cell power times total mass. -/
theorem enlargedPositionVisitMass_power_sum_le
    c s x j (M q : ℝ) (hM : 0 ≤ M) (hq : 1 < q)
    (hcell : ∀ k, enlargedPositionVisitMass nu c s x j k ≤ M) :
    (∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) ≤
      ENNReal.ofReal (M ^ (q - 1) * enlargedTimeVisitMass nu c s j) := by
  have hn : ∀ k, 0 ≤ enlargedPositionVisitMass nu c s x j k :=
    fun _ => ENNReal.toReal_nonneg
  calc
    _ ≤ ∑' k : ℤ, ENNReal.ofReal
        (M ^ (q - 1) * enlargedPositionVisitMass nu c s x j k) :=
      ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
        (by
          let x₀ := enlargedPositionVisitMass nu c s x j k
          calc
            x₀ ^ q = x₀ ^ (q - 1) * x₀ := by
              calc
                _ = x₀ ^ (q - 1 + 1) := by congr 1; ring
                _ = _ := by
                  rw [Real.rpow_add_of_nonneg (hn k) (by linarith : 0 ≤ q - 1) zero_le_one,
                    Real.rpow_one]
            _ ≤ M ^ (q - 1) * x₀ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hn k) (hcell k) (by linarith)) (hn k))
    _ = ENNReal.ofReal (M ^ (q - 1)) *
        ∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k) := by
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
      exact ENNReal.tsum_mul_left
    _ = _ := by
      rw [tsum_ofReal_enlargedPositionVisitMass,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]

/-- Combining the two decay estimates gives the literal exponent used in the time sum. -/
theorem enlargedPositionVisitMass_power_sum_decay_le c s x j
    (Ct Cp g q : ℝ) (_hCt : 0 ≤ Ct) (hCp : 0 ≤ Cp) (hq : 1 < q)
    (htime : enlargedTimeVisitMass nu c s j ≤ Ct * (1 + j) ^ (-1 / 2 : ℝ))
    (hcell : ∀ k,
      enlargedPositionVisitMass nu c s x j k ≤ Cp * (1 + j) ^ (-g / 2)) :
    (∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) ≤
      ENNReal.ofReal (Cp ^ (q - 1) * Ct *
        (1 + j) ^ (-(1 + g * (q - 1)) / 2)) := by
  have hp : 0 < 1 + (j : ℝ) := by positivity
  apply (enlargedPositionVisitMass_power_sum_le nu c s x j
    (Cp * (1 + (j : ℝ)) ^ (-g / 2)) q
      (mul_nonneg hCp (Real.rpow_nonneg hp.le _)) hq hcell).trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left htime
    (Real.rpow_nonneg (mul_nonneg hCp (Real.rpow_nonneg hp.le (-g / 2))) (q - 1))).trans_eq
  rw [Real.mul_rpow hCp (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le]
  calc
    _ = Cp ^ (q - 1) * Ct *
        ((1 + (j : ℝ)) ^ (-g / 2 * (q - 1)) *
          (1 + (j : ℝ)) ^ (-1 / 2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hp]
      congr 2
      ring

end

/-! # The source position-resolved visit measure and its mass and domination properties

Source: companion paper, Section 8, including the properties preceding the displayed
cell-mass definition. All clauses use the same enlarged-strip recursion.
-/

/-- Finiteness, cell definitions, total count, and active domination for positioned visits. -/
def PositionVisitMassesStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (R T : ℝ) (P : Point),
      0 < R → ∀ (_hT : 0 < T), T ≤ R ^ 2 → |c.vbar| = 2 * c.r →
      ∀ (_hJ : closure c.active ⊆ J.carrier)
        (_hvel : P.velocity 0 ∈ closure c.entrance),
      let nu := visitsFromZero hlam hLam A c J T P
      IsFiniteMeasure nu ∧
      (∀ᵐ p ∂nu, P.time ≤ p.time ∧ p.time < P.time + T ∧ p.velocity 0 ∈ closure c.entrance) ∧
      nu univ ≤ ENNReal.ofReal (C * (1 + R / c.r)) ∧
      (∀ j : ℕ, (∑' k : ℤ, enlargedPositionVisitMass nu c P.time 0 j k) =
        enlargedTimeVisitMass nu c P.time j) ∧
      (∀ N : ℕ,
        (∑ n ∈ Finset.range N, enlargedActivePiece hlam hLam A c J P.time (P.time + T) P n) ≤
          enlargedFullSpaceOccupation hlam hLam A P T) ∧
      (∀ (N : ℕ) (b : ℝ), P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hlam hLam A P b)

/-! # The source position-resolved mass package

Finiteness, support, the uniform count, the cell sum, and occupation domination
are proved internally. Only the precise full-space terminal domination conclusion
is taken as a hypothesis.
-/

/-- The corrected mass conditions, assuming the terminal domination estimate. -/
theorem positionVisitMassesStatement_holds_of_terminal_domination
    (hTerminal : ∀
      lam Lam hlam hLam
      (A : SmoothAutonomous lam Lam) c J T P,
      |c.vbar| = 2 * c.r → 0 < T → closure c.active ⊆ J.carrier →
      P.velocity 0 ∈ closure c.entrance →
      ∀ N b, P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hlam hLam A P b) :
    PositionVisitMassesStatement := by
  intro lam Lam hlam hLam
  refine ⟨enlargedVisitMassConstant lam Lam, enlargedVisitMassConstant_pos hlam hLam, ?_⟩
  intro A c J R T P hR hT hTR hbar hJ hvel
  have : IsFiniteMeasure (visitsFromZero hlam hLam A c J T P) :=
    enlargedVisitStarts_isFiniteMeasure hlam hLam A c J R T P
      hR hT hTR hbar hJ hvel
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact enlargedVisitStarts_ae_support hlam hLam A c J P.time (P.time + T)
      P le_rfl (by linarith)
  · exact enlargedVisitStarts_mass_le hlam hLam A c J R T P hR hT hTR hbar hJ hvel
  · intro j
    unfold enlargedPositionVisitMass enlargedTimeVisitMass
    rw [← ENNReal.tsum_toReal_eq]
    · rw [tsum_enlargedPositionVisitCell_measure]
    · intro k
      exact measure_ne_top (visitsFromZero hlam hLam A c J T P) _
  · intro N
    exact enlarged_active_occupation_le_fullspace hlam hLam A c J T hT P
      (hJ (subset_closure (visitClosedEntrance_subset_active c hvel))) N
  · exact hTerminal lam Lam hlam hLam A c J T P hbar hT hJ hvel

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
