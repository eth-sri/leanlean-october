module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace DOZZ.Proofs

variable (s R : ℝ) (hR : 0 < R)

theorem measurable_norm_rpow :
    Measurable  fun w : ℂ => ‖w‖ ^ s  := by
  fun_prop

theorem integrableOn_nonneg_iff_lintegral_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ}
    (hf : Measurable f) (hnonneg : 0 ≤ᵐ[μ.restrict s] f) :
    IntegrableOn f s μ ↔  ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ  < ∞ := by
  change Integrable f _ ↔ _
  rw [Integrable, hasFiniteIntegral_iff_ofReal 
    hnonneg]
  simp [hf.aestronglyMeasurable]

theorem ofReal_mul_rpow {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * ENNReal.ofReal (r ^ s) = ENNReal.ofReal (r ^ (s + 1)) := by
  calc
    _ = ENNReal.ofReal (r * r ^ s) := by
      grind [ENNReal.ofReal_mul]
    _ = ENNReal.ofReal (r ^ (1 + s)) := by
      congr 1
      exact Eq.trans (by simp) (Real.rpow_add hr ..).symm
    _ = _ := by
      ring_nf

def angularInterval : Set ℝ := Ioo (-Real.pi) Real.pi

theorem angular_volume_pos : 0 < volume angularInterval := by
  grind [angularInterval, Real.volume_Ioo, ENNReal.ofReal_pos.mpr, Real.pi_pos]

theorem angular_volume_ne_top : volume angularInterval ≠ ∞ := by
  simp [angularInterval]

def radialLocal (s R r : ℝ) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) R).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (s + 1))) r

def radialTail (s R r : ℝ) : ℝ≥0∞ :=
  (Ici R).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (s + 1))) r

include hR

theorem integrableOn_norm_rpow_ball_iff :
    IntegrableOn (fun w : ℂ => ‖w‖ ^ s) (Metric.ball 0 R) volume ↔ -2 < s := by
  rw [integrableOn_nonneg_iff_lintegral_lt_top (measurable_norm_rpow s) (by
      filter_upwards with w
      positivity),
    show  ∫⁻ w : ℂ in Metric.ball 0 R, ENNReal.ofReal _  = (∫⁻ r : ℝ in Ioo 0 R, ENNReal.ofReal (r ^ (s + 1))) * volume angularInterval by
      let F  :=  (Metric.ball 0 R).indicator fun z : ℂ => ENNReal.ofReal (‖z‖ ^ s) 
      have hradial :
           ∫⁻ r  in Ioi 0, radialLocal s R r  =
            ∫⁻ r  in Ioo 0 R, ENNReal.ofReal (r ^ (s + 1)) := by
        change  ∫⁻ r  in Ioi 0,
          (Ioo _ R).indicator _ r  = _
        rw [setLIntegral_indicator measurableSet_Ioo]
        have hset : Ioo (0 : ℝ) R ∩ Ioi 0 = Ioo 0 R := by
          grind
        grind
      have hprodMeas : Measurable  fun p : ℝ × ℝ => radialLocal s R p.1  :=
        (show Measurable _ by
          measurability).comp measurable_fst
      exact (Eq.trans (by rw [← lintegral_indicator  Metric.isOpen_ball.measurableSet ]) (Complex.lintegral_comp_polarCoord_symm F).symm).trans ((show  ∫⁻ p in Complex.polarCoord.target,
            ENNReal.ofReal p.1 • F _  =
            ∫⁻ p  in Set.Ioi 0 ×ˢ angularInterval, radialLocal s R p.1 by
          rw [Complex.polarCoord_target, angularInterval]
          apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
          intro p hp
          change p.1 ∈ Ioi _ ∧ p.2 ∈ Ioo _ Real.pi at hp
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            simp [abs_of_pos hp.1]
          have hball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R ↔ p.1 < R := by
            simp [abs_of_pos hp.1]
          by_cases hlt : p.1 < R
          · have hpow := ofReal_mul_rpow s hp.1
            dsimp [F, radialLocal]
            grind [Set.indicator_of_mem]
          · dsimp [F, radialLocal]
            simp_all).trans (by
          calc
            _ =
                ∫⁻ r  in Ioi 0, ∫⁻ θ  in angularInterval, radialLocal s R r := by
              rw [Measure.volume_eq_prod, setLIntegral_prod _ hprodMeas.aemeasurable]
            _ = ∫⁻ r  in Ioi 0, radialLocal s R r * volume angularInterval := by
              simp
            _ = (∫⁻ r  in Ioi 0, radialLocal s R r) * volume angularInterval := by
              grind [lintegral_mul_const', angular_volume_ne_top]
            _ = _ := by
              grind))]
  have hfactor a :
      a * volume angularInterval < ∞ ↔ a < ∞ := by
    rw [ENNReal.mul_lt_top_iff]
    constructor
    · rintro (⟨ha, _⟩ | ha0 | hC0)
      · assumption
      · simp [ha0]
      · exact (angular_volume_pos.ne' hC0).elim
    grind [angular_volume_ne_top]
  exact (hfactor _).trans (by
      rw [← integrableOn_nonneg_iff_lintegral_lt_top (by fun_prop) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact Real.rpow_nonneg hr.1.le _),
        intervalIntegral.integrableOn_Ioo_rpow_iff hR]
      grind)

theorem integrableOn_norm_rpow_ball_compl_iff :
    IntegrableOn (fun w : ℂ => ‖w‖ ^ s) (Metric.ball 0 R)ᶜ volume ↔ s < -2 := by
  rw [integrableOn_nonneg_iff_lintegral_lt_top (measurable_norm_rpow s) (by
      filter_upwards with w
      positivity),
    show  ∫⁻ w : ℂ in (Metric.ball 0 R)ᶜ, ENNReal.ofReal _  = (∫⁻ r : ℝ in Ici R, ENNReal.ofReal (r ^ (s + 1))) * volume angularInterval by
      let F  :=  ((Metric.ball 0 R)ᶜ).indicator fun z : ℂ => ENNReal.ofReal (‖z‖ ^ s) 
      have hchange := Complex.lintegral_comp_polarCoord_symm F
      have hradial :
           ∫⁻ r  in Ioi 0, radialTail s R r  =
            ∫⁻ r  in Ici R, ENNReal.ofReal (r ^ (s + 1)) := by
        change  ∫⁻ r  in Ioi 0,
          (Ici R).indicator _ r  = _
        rw [setLIntegral_indicator measurableSet_Ici]
        have hset : Ici R ∩ Ioi (0 : ℝ) = Ici R := by
          grind
        grind
      have hprodMeas : Measurable  fun p : ℝ × ℝ => radialTail s R p.1  :=
        (show Measurable _ by
          measurability).comp measurable_fst
      exact (Eq.trans (by rw [← lintegral_indicator (MeasurableSet.compl Metric.isOpen_ball.measurableSet)]) hchange.symm).trans ((show  ∫⁻ p in Complex.polarCoord.target,
            ENNReal.ofReal p.1 • F _  =
            ∫⁻ p  in Set.Ioi 0 ×ˢ angularInterval, radialTail s R p.1 by
          rw [Complex.polarCoord_target, angularInterval]
          apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
          intro p hp
          change p.1 ∈ Ioi _ ∧ p.2 ∈ Ioo _ Real.pi at hp
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            simp [abs_of_pos hp.1]
          have hball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R ↔ p.1 < R := by
            simp [abs_of_pos hp.1]
          by_cases hle : R ≤ p.1
          · have hpow := ofReal_mul_rpow s hp.1
            dsimp [F, radialTail]
            grind [Set.indicator_of_mem]
          simp_all [F, radialTail]).trans (by
          calc
            _ =
                ∫⁻ r  in Ioi 0, ∫⁻ θ  in angularInterval, radialTail s R r := by
              rw [Measure.volume_eq_prod, setLIntegral_prod _ hprodMeas.aemeasurable]
            _ = ∫⁻ r  in Ioi 0, radialTail s R r * volume angularInterval := by
              simp
            _ = (∫⁻ r  in Ioi 0, radialTail s R r) * volume angularInterval := by
              grind [lintegral_mul_const', angular_volume_ne_top]
            _ = _ := by
              grind))]
  have hfactor a :
      a * volume angularInterval < ∞ ↔ a < ∞ := by
    rw [ENNReal.mul_lt_top_iff]
    constructor
    · rintro (⟨ha, _⟩ | ha0 | hC0)
      · assumption
      · simp [ha0]
      · exact (angular_volume_pos.ne' hC0).elim
    grind [angular_volume_ne_top]
  exact (hfactor _).trans (by
      rw [← integrableOn_nonneg_iff_lintegral_lt_top (by fun_prop) (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
          apply Real.rpow_nonneg <;> grind),
        ← integrableOn_congr_set_ae   Ioi_ae_eq_Ici ,
        integrableOn_Ioi_rpow_iff hR]
      grind)

end DOZZ.Proofs
