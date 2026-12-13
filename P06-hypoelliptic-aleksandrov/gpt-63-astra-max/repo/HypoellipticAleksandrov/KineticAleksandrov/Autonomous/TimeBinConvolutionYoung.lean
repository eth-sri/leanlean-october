module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionOverlapRestriction
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TailRestartDensity
import Mathlib.Algebra.Order.Floor.Ring

/-! # Disjoint source time bins and their q-power mass bound

Source: companion paper, Lemma 8.6. The bins use integer indices and retain their right endpoints.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory
open scoped ENNReal

/-- The literal source time bin of length r² on the full integer grid. -/
def entranceTimeBin (r : ℝ) (j : ℤ) : Set Point :=
  {p | p.time ∈ Ioc ((j : ℝ) * r ^ 2) (((j : ℝ) + 1) * r ^ 2)}

/-- Every full-grid source bin is Borel. -/
theorem measurableSet_entranceTimeBin r j :
    MeasurableSet (entranceTimeBin r j) :=
  measurableSet_Ioc.preimage continuous_time.measurable

/-- Full-grid right-closed source bins are pairwise disjoint. -/
theorem entranceTimeBin_pairwise r :
    Pairwise (fun i j => Disjoint (entranceTimeBin r i) (entranceTimeBin r j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  have hi' : (i : ℝ) * r ^ 2 < p.time ∧ p.time ≤ ((i : ℝ) + 1) * r ^ 2 := hi
  have hj' : (j : ℝ) * r ^ 2 < p.time ∧ p.time ≤ ((j : ℝ) + 1) * r ^ 2 := hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
    linarith
  · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
    linarith

/-- Every real time lies in exactly one right-closed integer bin. -/
theorem iUnion_entranceTimeBin r (hr : 0 < r) :
    (⋃ j : ℤ, entranceTimeBin r j) = univ := by
  apply Set.eq_univ_of_forall
  intro p
  let a := p.time / r ^ 2
  let j := Int.ceil a - 1
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  have hl : j < a := Int.lt_ceil.mp (by omega)
  have hr2 := sq_pos_of_pos hr
  refine ⟨(lt_div_iff₀ hr2).mp hl, (div_le_iff₀ hr2).mp ?_⟩
  simpa [j] using Int.le_ceil a

section
variable (nu : Measure Point) (r : ℝ) (hr : 0 < r)
include hr

/-- Disjoint integer bin masses sum to the original total starting mass. -/
theorem entranceTimeBin_mass_sum :
    (∑' j : ℤ, nu (entranceTimeBin r j)) = nu univ := by
  rw [← measure_iUnion (entranceTimeBin_pairwise r) (measurableSet_entranceTimeBin r),
    iUnion_entranceTimeBin r hr]

/-- Short-window mass control gives the exact source q-power sum estimate. -/
theorem entranceTimeBin_mass_rpow_sum
    (q : ℝ) (hq : 1 ≤ q) M
    (hM : ∀ j, nu (entranceTimeBin r j) ≤ M) :
    (∑' j : ℤ, nu (entranceTimeBin r j) ^ q) ≤ nu univ * M ^ (q - 1) := by
  calc
    _ ≤ ∑' j : ℤ, nu (entranceTimeBin r j) * M ^ (q - 1) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have he : nu (entranceTimeBin r j) ^ q =
          nu (entranceTimeBin r j) * nu (entranceTimeBin r j) ^ (q - 1) := by
        calc
          _ = nu (entranceTimeBin r j) ^ (1 + (q - 1)) := by congr 1; ring
          _ = _ := by
            rw [ENNReal.rpow_add_of_nonneg 1 (q - 1) zero_le_one (sub_nonneg.mpr hq), ENNReal.rpow_one]
      rw [he]
      gcongr
      exact hM j
    _ = (∑' j : ℤ, nu (entranceTimeBin r j)) * M ^ (q - 1) :=
      ENNReal.tsum_mul_right
    _ = _ := by rw [entranceTimeBin_mass_sum nu r hr]

end

open Filter

/-! # One-index time-bin localization of the canonical active density -/

/-- The observation bin includes every position and the entire active velocity interval. -/
def entranceOutputBin (c : Clock) (j : ℤ) : Set Point :=
  entranceTimeBin c.r j ∩ {p | p.velocity 0 ∈ c.active}

/-- Full-position observation bins are Borel. -/
theorem measurableSet_entranceOutputBin c j :
    MeasurableSet (entranceOutputBin c j) :=
  (measurableSet_entranceTimeBin c.r j).inter
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The canonical positive pole density retains its exact strict future support. -/
theorem timeActiveDensity_support (hpush : PushforwardStatement)
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e (he : e.velocity 0 ∈ c.active) :
    ∀ᵐ z ∂volume,
      positionActiveDensity hlam hLam A c e z ≠ 0 →
        e.time < z.time ∧ z.velocity 0 ∈ c.active := by
  have hm : Measurable (positionActiveDensity hlam hLam A c e) :=
    (measurable_positionActiveDensity hlam hLam A c).comp
    (measurable_const.prodMk measurable_id)
  apply (ae_withDensity_iff hm).mp
  rw [withDensity_positionActiveDensity hpush hlam hLam,
    enlargedActiveGreenKernel_apply hlam hLam A c e he]
  obtain ⟨_, _, hd⟩ := (hpush lam Lam hlam hLam).2 (5 / 4) (by norm_num)
  obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
  rw [hG]
  exact (ae_restrict_mem ((continuous_time.measurable measurableSet_Ioi).inter
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable))).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Source and output bins determine the nonnegative elapsed restart delay. -/
def entranceBinDelay (j k : ℤ) : ℝ := max ((j : ℝ) - (k : ℝ) - 1) 0

open scoped Classical

/-! # The source one-index exponential time-bin convolution

Source: companion paper, Lemma 8.6. No spatial grid or centre-to-radius equality is used.
-/

/-- The causal time-bin kernel, including the adjacent-bin delay. -/
def entranceBinWeight (c₀ : ℝ) (j k : ℤ) : ℝ≥0∞ :=
  if k ≤ j then ENNReal.ofReal (Real.exp (-c₀ * entranceBinDelay j k)) else 0

/-- Each source-bin mixture inherits its mass times the proved restarted-tail norm. -/
theorem entrance_source_bin_norm (hpush : PushforwardStatement)
    (htail : RestartTailStatement)
    {lam Lam} hlam hLam
    q (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      c nu [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) → ∀ j k,
      positionPositiveNorm (volume.restrict (entranceOutputBin c j)) q
        (positionMixtureDensity hlam hLam A c (nu.restrict (entranceTimeBin c.r k))) ≤
        ENNReal.ofReal (C * c.r ^ (6 / q - 4)) * entranceBinWeight c₀ j k *
          nu (entranceTimeBin c.r k) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := positionActiveDensity_tail hpush htail hlam hLam q hq
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c nu hfinite hnu j k
  let E := entranceOutputBin c j
  let B := entranceTimeBin c.r k
  let F := positionActiveDensity hlam hLam A c
  have hF := measurable_positionActiveDensity hlam hLam A c
  have hq0 : 0 < q := by linarith [hq.1]
  by_cases hkj : k ≤ j
  · let K := ENNReal.ofReal (C * Real.exp (-c₀ * entranceBinDelay j k) *
      c.r ^ (6 / q - 4))
    have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 K (by
        filter_upwards [ae_restrict_of_ae hnu,
          ae_restrict_mem (measurableSet_entranceTimeBin c.r k)] with e hv he
        have h := hd A c e hv (entranceBinDelay j k * c.r ^ 2) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
        have hexp : -c₀ * (entranceBinDelay j k * c.r ^ 2) / c.r ^ 2 =
            -c₀ * entranceBinDelay j k := by field_simp [c.positive.ne']
        rw [hexp] at h
        apply LE.le.trans _ h
        apply positionPositiveNorm_restrict_le volume _ q hq0 _ _
          (measurableSet_entranceOutputBin c j)
          ((continuous_time.measurable measurableSet_Ici).inter
            (isOpen_Ioo.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable))
        filter_upwards [timeActiveDensity_support hpush hlam hLam A c e hv]
          with z hz hcell hnonzero
        have hs := hz hnonzero
        refine ⟨?_, hs.2⟩
        have heup := he.2
        have hzlo := hcell.1.1
        unfold entranceBinDelay
        by_cases h : 0 ≤ (j : ℝ) - k - 1
        · rw [max_eq_left h]
          calc
            _ ≤ ((k : ℝ) + 1) * c.r ^ 2 + ((j : ℝ) - k - 1) * c.r ^ 2 :=
              add_le_add heup le_rfl
            _ = j * c.r ^ 2 := by ring
            _ ≤ z.time := hzlo.le
        · grind)
    apply hn.trans_eq
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    unfold K entranceBinWeight
    rw [ite_eq_left hkj]
    rw [show C * Real.exp (-c₀ * entranceBinDelay j k) * c.r ^ (6 / q - 4) =
      C * c.r ^ (6 / q - 4) * Real.exp (-c₀ * entranceBinDelay j k) by ring,
      ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))]
    exact mul_comm _ _
  · have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 0 (by
        filter_upwards [ae_restrict_of_ae hnu,
          ae_restrict_mem (measurableSet_entranceTimeBin c.r k)] with e hv he
        have hz :
          ∀ᵐ z ∂volume.restrict (entranceOutputBin c j),
          positionActiveDensity hlam hLam A c e z = 0 := by
          filter_upwards [ae_restrict_of_ae
            (timeActiveDensity_support hpush hlam hLam A c e hv),
            ae_restrict_mem (measurableSet_entranceOutputBin c j)] with z hz hcell
          by_contra hn
          have hs := (hz hn).1
          have hcast : (j : ℝ) + 1 ≤ k := by exact_mod_cast lt_of_not_ge hkj
          have hh := mul_le_mul_of_nonneg_right hcast (sq_nonneg c.r)
          have helo := he.1
          have hzup := hcell.1.2
          linarith
        unfold positionPositiveNorm
        have hi : (∫⁻ z, F e z ^ q ∂volume.restrict E) = 0 := by
          rw [← lintegral_zero]
          apply lintegral_congr_ae
          filter_upwards [hz] with z hz
          simp [F, hz, ENNReal.zero_rpow_of_pos hq0]
        rw [hi, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)])
    change positionPositiveNorm (volume.restrict E) q
      (positionMixtureDensity hlam hLam A c (nu.restrict B)) ≤
        _ at hn
    simpa [entranceBinWeight, ite_eq_right hkj, mul_zero, zero_mul] using hn

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory
open scoped ENNReal Classical

/-! # Young's inequality for the literal one-index time convolution -/

/-- The actual causal time convolution has its q-power sum bounded by the input mass sum. -/
theorem entrance_convolution_power_sum c₀ (hc₀ : 0 < c₀)
    (a : ℤ → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' j : ℤ, (∑' k : ℤ, entranceBinWeight c₀ j k * a k) ^ q) ≤
      (ENNReal.ofReal (Real.exp c₀) *
        ∑' k : ℤ, ENNReal.ofReal (Real.exp (-c₀ * |(k : ℝ)|))) ^ q *
          ∑' k : ℤ, a k ^ q := by
  let D := ENNReal.ofReal (Real.exp c₀)
  let w := fun k : ℤ => ENNReal.ofReal (Real.exp (-c₀ * |(k : ℝ)|))
  have hc (j : ℤ) : (∑' k : ℤ, entranceBinWeight c₀ j k * a k) ≤
      D * ∑' k : ℤ, w (j - k) * a k := by
    calc
      _ ≤ ∑' k : ℤ, D * w (j - k) * a k := by
        apply ENNReal.tsum_le_tsum
        intro k
        gcongr
        unfold entranceBinWeight
        split_ifs with hkj
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hh : 0 ≤ (j : ℝ) - k := by exact_mod_cast sub_nonneg.mpr hkj
          rw [Int.cast_sub, abs_of_nonneg hh]
          change -c₀ * max ((j : ℝ) - k - 1) 0 ≤ _
          nlinarith only [hc₀, le_max_left ((j : ℝ) - k - 1) 0]
        · exact zero_le
      _ = _ := by simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' j : ℤ, (D * ∑' k : ℤ, w (j - k) * a k) ^ q :=
      ENNReal.tsum_le_tsum (fun j => ENNReal.rpow_le_rpow (hc j) (by linarith))
    _ = D ^ q * ∑' j : ℤ, (∑' k : ℤ, w (j - k) * a k) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
      rw [ENNReal.tsum_mul_left]
    _ ≤ D ^ q * ((∑' k : ℤ, w k) ^ q * ∑' k : ℤ, a k ^ q) := by
      gcongr
      have he j := by
        simpa using
          ((Equiv.subLeft j).tsum_eq (fun k => w (j - k) * a k)).symm
      simp_rw [he]
      exact position_two_index_young w a q hq
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
