/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import DOZZ.GFFStructure.DenseHolder

/-! # Measurable Hölder limit modifications -/

@[expose] public section

open MeasureTheory Filter _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology Asymptotics

namespace DOZZ.Proofs

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

lemma exists_modification_holder_aux' [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [hE : Nonempty E] [SecondCountableTopology T] [IsFiniteMeasure P]
    (hT : HasBoundedCoveringNumber U c d) (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t ∈ U, Y t =ᵐ[P] X t) ∧
      (∀ ω, ∃ C : ℝ≥0, HolderOnWith C β (Y · ω) U) ∧ IsLimitOfIndicator Y X P U := by
  classical
  let A := holderSet X (denseCountable T) p β U
  let Y : T → Ω → E := fun t ω => if t ∈ U then limUnder (comap Subtype.val (𝓝 t))
    (fun t' : denseCountable T => indicatorProcess X A t' ω) else hE.some
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := ae_mem_holderSet hT hX hc hd_pos hdq_lt hβ_pos hβ_lt countable_denseCountable
  have hYlim : IsLimitOfIndicator Y X P U :=
    ⟨A, DOZZ.Proofs.IsKolmogorovProcess.measurableSet_holderSet hX countable_denseCountable, hA_ae,
      fun t htU ω hω => exists_tendsto_of_mem_holderSet hT hU hX.p_pos hβ_pos dense_denseCountable hω t htU,
      fun t htU ω => by simp only [Y, htU, ↓reduceIte, Dense.extend, IsDenseInducing.extend, A]; exact edist_self _,
      fun t htUc ω => by simp [Y, htUc]⟩
  have hYmeas : ∀ t, Measurable (Y t) := IsLimitOfIndicator.measurable hX.measurable hYlim
  have hYholder (ω : Ω) : ∃ C : ℝ≥0, HolderOnWith C β (Y · ω) U := by
    suffices ∃ C, HolderOnWith C β (fun x => limUnder (comap Subtype.val (𝓝 x))
        fun t' : denseCountable T => indicatorProcess X A t' ω) U by
      obtain ⟨C, hH⟩ := this
      exact ⟨C, fun s hs t ht => by simpa only [Y, hs, ht, ↓reduceIte] using hH s hs t ht⟩
    by_cases hω : ω ∈ A
    · simp only [hω, ↓reduceIte, indicatorProcess_apply]
      exact ⟨((⨆ (s : (denseCountable T ∩ U : Set T)) (t : (denseCountable T ∩ U : Set T)),
          edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)) ^ p⁻¹).toNNReal,
        DOZZ.Proofs.Dense.holderOnWith_extend hU dense_denseCountable (holderOnWith_of_mem_holderSet hT hX.p_pos hβ_pos hω) hβ_pos⟩
    · simp only [hω, ↓reduceIte, indicatorProcess_apply]
      exact ⟨0, (DOZZ.Proofs.Dense.holderWith_extend dense_denseCountable (by simp [HolderWith]) hβ_pos).holderOnWith _⟩
  have hYedist (t : T) (htU : t ∈ U) : ∀ᵐ ω ∂P, edist (Y t ω) (X t ω) = 0 := by
    have hPA {s : Set Ω} : P (s ∩ A) = P s := by rw [Set.inter_comm, Measure.measure_inter_eq_of_ae hA_ae]
    have hY_eq {ω : Ω} (hω : ω ∈ A) (t' : denseCountable T) (ht'U : ↑t' ∈ U) : edist (Y t' ω) (X t' ω) = 0 := by
      simp only [Y, ht'U, ↓reduceIte, indicatorProcess_apply, hω]
      have : @NeBot {x // x ∈ denseCountable T} (comap Subtype.val (𝓝 t')) := by rw [← nhds_subtype]; infer_instance
      rw [← EMetric.inseparable_iff]
      have htend : Tendsto (fun (t' : denseCountable T) => X t' ω) (𝓝 t') (𝓝 (X t' ω)) :=
        (continuousOn_of_mem_holderSet hT hX.p_pos hβ_pos hω).continuousAt
          ((Continuous.isOpen_preimage (by fun_prop) _ hU).mem_nhds (by simpa))
      exact tendsto_nhds_unique_inseparable (f := fun t' : denseCountable T => X t' ω) (l := comap Subtype.val (𝓝 t'))
        (by rw [← nhds_subtype]; exact tendsto_nhds_limUnder ⟨X t' ω, htend⟩) (by rwa [← nhds_subtype])
    obtain ⟨u', hu'_mem, hu'⟩ := mem_closure_iff_seq_limit.mp (by simp [dense_denseCountable.closure_eq] : t ∈ closure (denseCountable T))
    obtain ⟨t₀, ht₀⟩ := dense_denseCountable.exists_mem_open hU ⟨t, htU⟩
    let u : ℕ → denseCountable T := fun n => if u' n ∈ U then ⟨u' n, hu'_mem n⟩ else ⟨t₀, ht₀.1⟩
    have huU (n : ℕ) : (u n : T) ∈ U := by dsimp [u]; split_ifs with h <;> simp [h, ht₀.2]
    have hu : Tendsto (fun n => (u n : T)) atTop (𝓝 t) :=
      hu'.congr' ((hu'.eventually_mem (hU.mem_nhds htU)).mono fun n hn => by simp [u, hn])
    have htendX : TendstoInMeasure P (fun n => X (u n)) atTop (X t) := tendstoInMeasure_of_ne_top fun ε hε hε_top => by
      have h_t : Tendsto (fun n => ∫⁻ ω, edist (X (u n) ω) (X t ω) ^ p ∂P) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) (fun n => hX.kolmogorovCondition (u n) t)
        have hq0 : 0 < q := hd_pos.trans hdq_lt
        rw [← mul_zero (M : ℝ≥0∞)]
        refine ENNReal.Tendsto.const_mul ?_ (by simp)
        change Tendsto ((fun x : ℝ≥0∞ => x ^ q) ∘ (fun n => edist (u n).1 t)) atTop (𝓝 0)
        exact Tendsto.comp (by convert ENNReal.continuous_rpow_const.tendsto 0; simp [hq0])
          (by rwa [← tendsto_iff_edist_tendsto_0])
      suffices Tendsto (fun n => P {ω | ε ^ p ≤ edist (X (u n) ω) (X t ω) ^ p}) atTop (𝓝 0) by
        convert this using 3 with n; ext ω; simp only [Set.mem_ofPred_eq]; rw [ENNReal.rpow_le_rpow_iff hX.p_pos]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by rw [← mul_zero (ε ^ p)⁻¹]; exact ENNReal.Tendsto.const_mul h_t (by simp [hε_top, hε.ne']))
        (fun _ => zero_le) fun n => (meas_ge_le_lintegral_div (hX.measurable_edist.pow_const _).aemeasurable
          (by simp [hε.ne', hX.p_pos.le]) (by simp [hε.ne', hε_top])).trans_eq (by rw [ENNReal.div_eq_inv_mul])
    have htendY : TendstoInMeasure P (fun n => Y (u n)) atTop (Y t) :=
      tendstoInMeasure_of_tendsto_ae_of_measurable_edist
        (fun n => IsLimitOfIndicator.measurable_edist hX.measurable hX.measurable hX.measurablePair hYlim hYlim (u n) t)
        (ae_of_all _ fun ω => by
          obtain ⟨C, hC⟩ := hYholder ω
          exact ((hC.uniformContinuousOn hβ_pos).continuousOn t htU).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (.of_forall huU)))
    suffices ∀ᵐ ω ∂P, edist (Y t ω) (X t ω) ≤ 0 from this.mono fun ω h => by simpa using h
    refine (ae_le_const_iff_forall_gt_measure_zero _ _).mpr fun ε hε => ?_
    suffices Tendsto (fun _ : ℕ => P {ω | ε ≤ edist (Y t ω) (X t ω)}) atTop (𝓝 0) by simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by rw [← add_zero (0 : ℝ≥0∞)]; exact (htendY (ε / 2) (ENNReal.half_pos hε.ne')).add (htendX (ε / 2) (ENNReal.half_pos hε.ne')))
      (fun _ => zero_le) fun n => calc
        P {ω | ε ≤ edist (Y t ω) (X t ω)} = P ({ω | ε ≤ edist (Y t ω) (X t ω)} ∩ A) := hPA.symm
        _ ≤ P ({ω | ε ≤ edist (Y (u n) ω) (Y t ω) + edist (X (u n) ω) (X t ω)} ∩ A) :=
            measure_mono fun ω ⟨hε_le, hω⟩ => ⟨hε_le.trans <|
              (edist_triangle4 (Y t ω) (Y (u n) ω) (X (u n) ω) (X t ω)).trans_eq
                (by rw [hY_eq hω (u n) (huU n), add_zero, edist_comm (Y t ω)]), hω⟩
        _ = P {ω | ε ≤ edist (Y (u n) ω) (Y t ω) + edist (X (u n) ω) (X t ω)} := hPA
        _ ≤ _ := measure_add_ge_le_add_measure_ge_half
  obtain ⟨Z, hZ_meas, hZ_edist, hZ_eq⟩ := exists_modification_on_of_edist_modification_on hYmeas hYedist
  refine ⟨Z, hZ_meas, hZ_eq, fun ω => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hYholder ω
    exact ⟨C, fun s hs t ht => by
      rw [edist_congr_left (hZ_edist t ω), edist_congr_right (hZ_edist s ω)]; exact hC s hs t ht⟩
  · obtain ⟨A', hA'm, hA'ae, hYt, hYU, hYUc⟩ := hYlim
    exact ⟨A', hA'm, hA'ae, hYt,
      fun t htU ω => le_antisymm ((edist_triangle _ (Y t ω) _).trans (by rw [hZ_edist, hYU t htU ω, zero_add])) zero_le,
      fun t htU ω => le_antisymm ((edist_triangle _ (Y t ω) _).trans (by rw [hZ_edist, hYUc t htU ω, zero_add])) zero_le⟩

open TopologicalSpace in
lemma indistinguishable_of_edist_modification_on {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoEMetricSpace E] [TopologicalSpace T]
    [SeparableSpace T] {P : Measure Ω} {U : Set T} (hU : IsOpen U)
    {X Y : T → Ω → E}
    (hX : ∀ᵐ ω ∂P, ContinuousOn (X · ω) U) (hY : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) U)
    (h : ∀ t ∈ U, ∀ᵐ ω ∂P, edist (X t ω) (Y t ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ U, edist (X t ω) (Y t ω) = 0 := by
  let ⟨D, D_countable, D_dense⟩ := ‹SeparableSpace T›
  filter_upwards [hX, hY, (ae_ball_iff (D_countable.mono Set.inter_subset_left)).mpr fun t ht => h t ht.2]
    with ω hX hY h t htU
  exact (Set.EqOn.of_subset_closure (s := D ∩ U) (t := U) h (fun s hsU => (hX s hsU).edist (hY s hsU))
    (by fun_prop) Set.inter_subset_right (subset_closure_dense_inter D_dense hU)) htU

end PseudoEMetricSpace
end DOZZ.Proofs
