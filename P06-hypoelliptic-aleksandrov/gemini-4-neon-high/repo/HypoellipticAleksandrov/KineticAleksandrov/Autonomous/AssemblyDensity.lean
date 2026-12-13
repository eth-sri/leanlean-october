module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EntranceDensityPower
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionDensitySumReal
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionOverlapSupport
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTime
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TailRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.MixtureDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitMasses

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (q : ℝ)

section
open Set MeasureTheory
open scoped ENNReal
section
variable (hq : 1 < q ∧ q < 3 / 2)
include hq

/-- The actual all-time mixture has the source real density and q-power bin estimate. -/
theorem entrance_density_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        enlargedActiveGreen hH hLE hlam hLam A c nu =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (∫⁻ z, ‖G z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
          ∑' k : ℤ, nu (entranceTimeBin c.r k) ^ q := by
  obtain ⟨C, hC, hd⟩ := entrance_density_power_sum hH hLE hlam hLam q hq
  refine ⟨C, hC, ?_⟩
  intro A c nu hfinite hnu
  have hq0 : 0 < q := by linarith [hq.1]
  let F := positionMixtureDensity hH hLE hlam hLam A c nu
  have hF := measurable_positionMixtureDensity hH hLE hlam hLam A c nu
  have hm := withDensity_positionMixtureDensity (pushforwardStatement_holds)
    hH hLE hlam hLam A c nu
  have : IsFiniteMeasure (enlargedActiveGreen hH hLE hlam hLam A c nu) :=
    enlargedActiveGreen_isFiniteMeasure hH hLE hlam hLam A c nu
  obtain ⟨hG, hG0, hGd, hGi⟩ := position_density_real volume
    (enlargedActiveGreen hH hLE hlam hLam A c nu) F hF hm q
  have hbound := hd A c nu hnu
  have hsum := entranceTimeBin_mass_rpow_sum nu c.r c.positive q hq.1.le (nu univ)
    (fun _ => measure_mono (subset_univ _))
  have hsumfinite :=
    hsum.trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _)
      (ENNReal.rpow_lt_top_of_nonneg (by linarith [hq.1]) (measure_ne_top _ _)))
  have hi : (∫⁻ z, ‖(F z).toReal‖ₑ ^ q ∂volume) < ⊤ := by
    rw [hGi]
    exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsumfinite)
  refine ⟨fun z => (F z).toReal, hG, hG0, hGd, ?_, ?_⟩
  · change eLpNorm (fun z => (F z).toReal) (ENNReal.ofReal q) volume < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hi.ne
  · rwa [hGi]

/-- Total and short-window starting masses yield the exact source integrated norm scaling. -/
theorem entrance_density_from_counts (B M : ℝ) (hB : 0 < B) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (nu : Measure Point) [IsFiniteMeasure nu] (b : ℝ), 0 ≤ b →
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
      nu univ ≤ ENNReal.ofReal (B * b) →
      (∀ k : ℤ, nu (entranceTimeBin c.r k) ≤ ENNReal.ofReal M) →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        enlargedActiveGreen hH hLE hlam hLam A c nu =
          volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧
        (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤
          C * c.r ^ (6 / q - 4) * b ^ (1 / q) := by
  obtain ⟨D, hD, hd⟩ := entrance_density_sum hH hLE hlam hLam q hq
  let C := (D * B * M ^ (q - 1)) ^ (1 / q)
  have hbase : 0 < D * B * M ^ (q - 1) :=
    mul_pos (mul_pos hD hB) (Real.rpow_pos_of_pos hM _)
  refine ⟨C, Real.rpow_pos_of_pos hbase _, ?_⟩
  intro A c nu hfinite b hb hnu htotal hshort
  obtain ⟨G, hGm, hG0, hGd, hGp, hGi⟩ := hd A c nu hnu
  have hq0 : 0 < q := by linarith [hq.1]
  have hsum := entranceTimeBin_mass_rpow_sum nu c.r c.positive q hq.1.le _ hshort
  have hp : (∫⁻ z, ‖G z‖ₑ ^ q ∂volume) ≤
      ENNReal.ofReal (D * c.r ^ (6 - 4 * q) * (B * b) * M ^ (q - 1)) := by
    calc
      _ ≤ ENNReal.ofReal (D * c.r ^ (6 - 4 * q)) *
          (nu univ * ENNReal.ofReal M ^ (q - 1)) := by
        exact hGi.trans (mul_le_mul_right hsum _)
      _ ≤ ENNReal.ofReal (D * c.r ^ (6 - 4 * q)) *
          (ENNReal.ofReal (B * b) * ENNReal.ofReal M ^ (q - 1)) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_pos hM, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg hD.le (Real.rpow_nonneg c.positive.le _)),
          ← ENNReal.ofReal_mul (mul_nonneg
            (mul_nonneg hD.le (Real.rpow_nonneg c.positive.le _)) (mul_nonneg hB.le hb))]
  have hn : eLpNorm G (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (C * c.r ^ (6 / q - 4) * b ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
      hGm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    apply (ENNReal.rpow_le_rpow hp (one_div_nonneg.mpr hq0.le)).trans_eq
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (mul_nonneg
        (mul_nonneg hD.le (Real.rpow_nonneg c.positive.le _)) (mul_nonneg hB.le hb))
          (Real.rpow_nonneg hM.le _)) (one_div_nonneg.mpr hq0.le)]
    congr 1
    have he : D * c.r ^ (6 - 4 * q) * (B * b) * M ^ (q - 1) =
        (D * B * M ^ (q - 1)) * c.r ^ (6 - 4 * q) * b := by ring
    rw [he, Real.mul_rpow (mul_nonneg hbase.le (Real.rpow_nonneg c.positive.le _)) hb,
      Real.mul_rpow hbase.le (Real.rpow_nonneg c.positive.le _),
      ← Real.rpow_mul c.positive.le]
    have hex : (6 - 4 * q) * (1 / q) = 6 / q - 4 := by field_simp
    rw [hex]
  refine ⟨G, hGm, hG0, hGd, hGp, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.rpow_nonneg c.positive.le _))
        (Real.rpow_nonneg hb _)))
end

end

section
open Set MeasureTheory HypoellipticAleksandrov
open scoped ENNReal
/-- The source core Green density has the exact radius and entrance-count scaling. -/
theorem entrance_density (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (Z0 : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z0 R hR)
      (_hcore : (c.core ∩ (capacityCylinderInterval Z0 R hR).carrier).Nonempty),
      enlargedDensityBound
        ((stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z0 R hR)
          (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP)).restrict
            {p | p.velocity 0 ∈ c.core}) (densityObservationStrip Z0 R hR) q
        (C * c.r ^ (6 / q - 4) * (1 + R / c.r) ^ (1 / q)) := by
  obtain ⟨B, hB, hb⟩ := exists_visitStartsQ_mass_constant hlam hLam
  obtain ⟨M, hM, hm⟩ := visit_short_time_mass hlam hLam
  obtain ⟨C, hC, hc⟩ := entrance_density_from_counts hH hLE hlam hLam q hq B M hB hM
  refine ⟨C, hC, ?_⟩
  intro A c Z0 R hR P hP _hcore
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  let nu := visitStartsQ hH hLE hlam hLam A c Z0 R hR P hP
  have : IsFiniteMeasure nu := visitStartsQ_isFiniteMeasure hH hLE hlam hLam A c Z0 R hR P hP
  have hnu :=
    (entrance_visitStartsQ_ae_closedEntrance hH hLE hlam hLam A c Z0 R hR P hP).mono
      (fun _ h => visitClosedEntrance_subset_active c h)
  have hshort (k : ℤ) : nu (entranceTimeBin c.r k) ≤ ENNReal.ofReal M := by
    simpa only [entranceTimeBin, add_mul, one_mul] using
      hm hH hLE A c Z0 R hR P hP ((k : ℝ) * c.r ^ 2)
  obtain ⟨G, hGm, hG0, hGd, hGp, hGn⟩ := hc A c nu (1 + R / c.r)
    (by positivity [c.positive]) hnu (hb hH hLE A c Z0 R hR P hP) hshort
  let Q := {p : Point | p.velocity 0 ∈ c.core}
  let mu := (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z0 R hR)
    (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP)).restrict Q
  have hdom := core_green_le_visitGreen hH hLE hlam hLam A c Z0 R hR P hP
  have hbridge := entrance_coreAllTimeGreen_eq hH hLE hlam hLam A c nu
  have hmajor :=
    (hdom.trans_eq (congrArg (fun rho : Measure Point => rho.restrict Q) hbridge)).trans
      Measure.restrict_le_self
  have : IsFiniteMeasure (enlargedActiveGreen hH hLE hlam hLam A c nu) :=
    enlargedActiveGreen_isFiniteMeasure hH hLE hlam hLam A c nu
  have : IsFiniteMeasure mu := isFiniteMeasure_of_le _ hmajor
  have hle :=
    hmajor.trans_eq hGd
  obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ :=
    density_of_le_withDensity volume mu G hGm hG0 (ENNReal.ofReal q) hGp hle
  let D := densityObservationStrip Z0 R hR
  have hD : MeasurableSet D :=
    (continuous_time.measurable measurableSet_Ioi).inter
      ((continuous_time.measurable measurableSet_Iio).inter
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable))
  have hmu : ∀ᵐ p ∂mu, p ∈ D :=
    ae_restrict_of_ae (entrance_cylinderGreen_ae_observation hH hLE hlam hLam A Z0 R hR P hP)
  have hr := Measure.restrict_eq_self_of_ae_mem hmu
  have hden :=
    hr.symm.trans ((congrArg (fun rho : Measure Point => rho.restrict D) hgd).trans
      (restrict_withDensity hD (fun p => ENNReal.ofReal (g p))))
  refine ⟨g, ⟨hgm, hg0, hden⟩, hgp.restrict D, ?_⟩
  have hn := (eLpNorm_restrict_le g (ENNReal.ofReal q) volume D).trans hgn
  exact (ENNReal.toReal_mono hGp.ne_top hn).trans hGn
end

section
open Set MeasureTheory HypoellipticAleksandrov
/-- The exact source entrance proposition holds relative to the PDE classical inputs. -/
theorem entranceStatement_holds :
    EntranceStatement := by
  intro hH hLE lam Lam hlam hLam
  constructor
  · obtain ⟨B, hB, hb⟩ := exists_visitStartsQ_mass_constant hlam hLam
    obtain ⟨M, hM, hm⟩ := visit_short_time_mass hlam hLam
    refine ⟨B + M, add_pos hB hM, ?_⟩
    intro A c Z0 R hR P hP _hcore
    let nu := visitStartsQ hH hLE hlam hLam A c Z0 R hR P hP
    refine ⟨visitStartsQ_isFiniteMeasure hH hLE hlam hLam A c Z0 R hR P hP,
      entrance_visitStartsQ_ae_closedEntrance hH hLE hlam hLam A c Z0 R hR P hP,
      ?_, ?_, ?_⟩
    · apply (hb hH hLE A c Z0 R hR P hP).trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le)
      exact add_nonneg zero_le_one (div_nonneg hR.le c.positive.le)
    · intro a
      exact (hm hH hLE A c Z0 R hR P hP a).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hB.le))
    · exact (core_green_le_visitGreen hH hLE hlam hLam A c Z0 R hR P hP).trans_eq
        (congrArg (fun rho : Measure Point => rho.restrict {p | p.velocity 0 ∈ c.core})
          (entrance_coreAllTimeGreen_eq hH hLE hlam hLam A c nu))
  · intro q hq
    exact entrance_density hH hLE hlam hLam q hq
end

/-- Preliminary exponent-six admissibility, relative only to the three classical inputs. -/
theorem smoothAutonomousP6_holds
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement) :
    ∀ (lam Lam : ℝ), 0 < lam → lam ≤ Lam → SmoothAutonomousP6Statement lam Lam := by
  intro lam Lam hlam hLam
  exact smoothAutonomousP6_of_entrance (entranceStatement_holds)
    hH hLE lam Lam hlam hLam

/-- The improved cylinder density follows from exactly the remaining source frontier. -/
theorem below_four_density_of_frontier (hfront : AutonomousRemainingFrontier)
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement) : BelowFourDensityStatement := by
  obtain ⟨hTime, hStart, hTerminal, hCore⟩ := hfront
  have hpush := pushforwardStatement_holds
  have hvisits := positionVisitsStatement_holds_of_start_time
    (smoothAutonomousP6_holds hH hLE) hTime hStart
  have hmasses := positionVisitMassesStatement_holds_of_terminal_domination hTerminal
  exact below_four_density_of_band
    (below_four_band_of_predecessors hpush (restartTailStatement_holds)
      hvisits hmasses hCore) hpush

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
