/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.GMC.SharpMoments.MomentConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- A cutoff-uniform bound on exterior power moments bounds the exterior power moment of the
limiting chaos. -/
theorem gmc_exterior_power_moment_le_of_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {R : ℝ} {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 < t) (C : ℝ≥0∞)
    (hC : ∀ r : ℝ, 0 ≤ r → ∫⁻ ω, (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β)
      ∂regularizedGMC P Xc γ r ω) ^ t ∂P ≤ C) :
    ∫⁻ ω, (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β) ∂M ω) ^ t ∂P ≤ C := by
  let ann (m : ℕ) : Set ℂ := {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}
  let f (m : ℕ) : ℂ → ℝ≥0 := (ann m).indicator fun x => (‖x‖ ^ β).toNNReal
  have hann (m : ℕ) : MeasurableSet (ann m) :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hfm (m : ℕ) : Measurable (f m) := (measurable_norm.pow_const β).real_toNNReal.indicator (hann m)
  have hfcoe (m : ℕ) (x : ℂ) : (f m x : ℝ≥0∞) = (ann m).indicator (fun x => ENNReal.ofReal (‖x‖ ^ β)) x := by
    by_cases hx : x ∈ ann m <;> simp [f, hx]
  have hfmono (x : ℂ) : Monotone fun m => (f m x : ℝ≥0∞) := fun m n hmn => by
    simp only [hfcoe]
    exact Set.indicator_le_indicator_of_subset (fun y hy => ⟨hy.1, hy.2.trans (by linarith [Nat.cast_le (α := ℝ).2 hmn])⟩)
      (fun _ => zero_le) x
  have hftend (x : ℂ) : Tendsto (fun m => (f m x : ℝ≥0∞)) atTop
      (𝓝 ({x : ℂ | R ≤ ‖x‖}.indicator (fun x => ENNReal.ofReal (‖x‖ ^ β)) x)) := by
    by_cases hx : R ≤ ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {x : ℂ | R ≤ ‖x‖} from hx)]
      obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ - R)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [hfcoe, Set.indicator_of_mem (show x ∈ ann m from ⟨hx, by linarith [Nat.cast_le (α := ℝ).2 hm]⟩)]
    · rw [Set.indicator_of_notMem (show x ∉ {x : ℂ | R ≤ ‖x‖} from hx)]
      exact tendsto_const_nhds.congr fun m => by rw [hfcoe, Set.indicator_of_notMem fun h => hx h.1]
  have hlim : Tendsto (fun m : ℕ => ∫⁻ ω, (∫⁻ x, (f m x : ℝ≥0∞) ∂M ω) ^ t ∂P) atTop
      (𝓝 (∫⁻ ω, (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β) ∂M ω) ^ t ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun m => (gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _ (measurable_coe_nnreal_ennreal.comp (hfm m))).pow_const t)
      (Eventually.of_forall fun ω m n hmn => ENNReal.rpow_le_rpow (lintegral_mono fun x => hfmono x hmn) ht.le)
      (Eventually.of_forall fun ω => (ENNReal.continuous_rpow_const.tendsto _).comp ?_)
    rw [← lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
    exact lintegral_tendsto_of_tendsto_of_monotone (fun m => (measurable_coe_nnreal_ennreal.comp (hfm m)).aemeasurable)
      (Eventually.of_forall hfmono) (Eventually.of_forall hftend)
  refine le_of_tendsto' hlim fun m => ?_
  have hb : ∀ x, f m x ≤ ((R + m) ^ β).toNNReal := fun x => by
    by_cases hx : x ∈ ann m
    · simp only [f, Set.indicator_of_mem hx]; exact Real.toNNReal_le_toNNReal (Real.rpow_le_rpow (norm_nonneg x) hx.2 hβ)
    · simp [f, hx]
  have hfin : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], ∫⁻ x, (f m x : ℝ≥0∞) ∂μ < ⊤ := fun μ _ =>
    (lintegral_mono fun x => ENNReal.coe_le_coe.2 (hb x)).trans_lt
      (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ _))
  refine momentConv_lintegral_rpow_limit_le P
    (fun n ω => ∫⁻ x, (f m x : ℝ≥0∞) ∂regularizedGMC P Xc γ n ω)
    (fun ω => ∫⁻ x, (f m x : ℝ≥0∞) ∂M ω)
    (fun n => ((Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp (hfm m))).comp
      (regularizedGMC_measurable P X hX Xc hXc γ n)).aemeasurable)
    (fun n => (regularizedGMC_finite_ae P X hX Xc hXc γ n).mono fun ω hω => (hfin _).ne)
    (Eventually.of_forall fun ω => by have := hM.1 ω; exact (hfin _).ne)
    (regularizedGMC_lintegral_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc _ (hfm m) _ hb
      (R + m) fun x hx => Set.indicator_of_notMem (fun h => hx (by simpa [mem_closedBall_zero_iff] using h.2)) _)
    t C fun n => le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (by simp only [hfcoe]; rw [lintegral_indicator (hann m)]; exact lintegral_mono_set fun _ h => h.1) ht.le)
      (hC n (Nat.cast_nonneg n))

end DOZZ.Proofs
