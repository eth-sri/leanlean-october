/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import DOZZ.GFFStructure.KolmogorovCover

@[expose] public section

open MeasureTheory _root_.ProbabilityTheory _root_.Metric _root_.Finset Filter
open scoped ENNReal NNReal Finset Topology

namespace DOZZ.Proofs

theorem finite_set_bound_of_edist_le {T Ω E : Type*} [PseudoEMetricSpace T]
    {mΩ : MeasurableSpace Ω} [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E}
    {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}
    (hJ : HasBoundedCoveringNumber J c d)
    (hJ_finite : J.Finite) (hX : IsAEKolmogorovProcess X P p q M) (hc : c ≠ ∞)
    (hd_pos : 0 < d) (hdq_lt : d < q) (hδ : δ ≠ 0) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ (2 * p + 4 * q + 1) * M * c * δ ^ (q - d)
        * (4 ^ d * (ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d))) ^ q
            + Cp d p q) := by
  rcases isEmpty_or_nonempty J with hJ_empty | hJ_nonempty
  · simp
  have : Nonempty J := hJ_nonempty
  replace hJ_nonempty : J.Nonempty := Set.nonempty_coe_sort.mp hJ_nonempty
  have hε' : Metric.ediam J < ∞ := hJ.ediam_lt_top
  let ε₀ := (Metric.ediam J).toNNReal
  rcases eq_zero_or_pos ε₀ with hε₀_eq_zero | hε₀_pos
  · simp only [ENNReal.toNNReal_eq_zero_iff, hε'.ne, or_false, ε₀] at hε₀_eq_zero
    suffices ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P = 0 by simp [this]
    exact DOZZ.Proofs.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero' hX hJ_finite.countable fun s t =>
      le_antisymm ((Metric.edist_le_ediam_of_mem s.2 t.1.2).trans_eq hε₀_eq_zero) zero_le
  have hq_pos : 0 < q := hd_pos.trans hdq_lt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (ε₀ : ℝ≥0∞) * 2⁻¹ ^ k < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t := by
    have hinf_pos : 0 < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t := by
      rw [iInf_subtype]; change 0 < ⨅ s ∈ J, ⨅ (t : J) (_h : 0 < edist s t), edist s t
      rw [DOZZ.Proofs.Set.Finite.lt_iInf_iff hJ_nonempty hJ_finite]; intro s _
      rw [iInf_subtype]; change 0 < ⨅ t ∈ J, ⨅ (_h : 0 < edist s t), edist s t
      rw [DOZZ.Proofs.Set.Finite.lt_iInf_iff hJ_nonempty hJ_finite]; intro t _
      by_cases hst : 0 < edist s t <;> simp [hst]
    have h_tendsto : Tendsto (fun n : ℕ => (ε₀ : ℝ≥0∞) * 2⁻¹ ^ n) atTop (𝓝 0) := by
      rw [← mul_zero (ε₀ : ℝ≥0∞)]
      exact (ENNReal.tendsto_mul (a := (ε₀ : ℝ≥0∞)) (b := 0) (by simp) (.inr ENNReal.coe_ne_top)).comp
        (Tendsto.prodMk_nhds tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr (by simp)))
    exact (h_tendsto.eventually_lt_const hinf_pos).exists
  have hε₀_mul_pos n : 0 < ε₀ * 2⁻¹ ^ n := by positivity
  let C' : ℕ → Set T := fun n => minimalCover (ε₀ * 2⁻¹ ^ n) J
  have hC'_fin n : (C' n).Finite := finite_minimalCover
  let C : ℕ → Finset T := fun n => (hC'_fin n).toFinset
  have hC_subset n : (C n : Set T) ⊆ J := by simpa [C, C'] using (minimalCover_subset : C' n ⊆ J)
  have hC_card n : #(C n) = coveringNumber (ε₀ * 2⁻¹ ^ n) J := by
    rw [← encard_minimalCover (DOZZ.Proofs.TotallyBounded.coveringNumber_ne_top hJ_finite.totallyBounded (hε₀_mul_pos n).ne')]
    simp [C, C', ← Set.Finite.encard_eq_coe_toFinset_card]
  have hC n : IsCover (ε₀ * 2⁻¹ ^ n) J (C n) := by
    simpa [C, C'] using isCover_minimalCover
      (DOZZ.Proofs.TotallyBounded.coveringNumber_ne_top hJ_finite.totallyBounded (hε₀_mul_pos n).ne')
  have hcover_eq : (∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P) =
      ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P := by
    have hC_zero : IsCover 0 J (C k : Set T) := fun s hs => by
      obtain ⟨t, ht, hst⟩ := hC k hs
      simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, Set.mem_ofPred_eq] at hst ⊢
      refine ⟨t, ht, ?_⟩
      by_contra hne
      have hst' : edist s t ≤ (ε₀ : ℝ≥0∞) * 2⁻¹ ^ k := by simpa [ENNReal.inv_pow] using hst
      exact lt_irrefl _ (hk.trans_le ((iInf_le _ ⟨s, hs⟩).trans ((iInf_le _ ⟨t, hC_subset k ht⟩).trans
        (by simp [show 0 < edist s t by positivity, hst']))))
    refine le_antisymm (lintegral_mono fun ω => iSup_le fun s => iSup_le fun t =>
      le_iSup_of_le ⟨s.1, hC_subset k s.2⟩ (le_iSup_of_le ⟨⟨t.1, hC_subset k t.1.2⟩, t.2⟩ le_rfl)) ?_
    choose f' hf'C hf'_edist using hC_zero
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, Set.mem_ofPred_eq] at hf'_edist
    let f : J → C k := fun s => ⟨f' s.2, hf'C s.2⟩
    let g : (s : J) → { t : J // edist s t ≤ δ } → { t : C k // edist (f s) t ≤ δ } := fun s t =>
      ⟨⟨f' t.1.2, hf'C t.1.2⟩, (edist_triangle4 (f s).1 s.1 t.1.1 (f' t.1.2)).trans (by
        rw [edist_comm]; simpa [f, hf'_edist s.2, hf'_edist t.1.2, Subtype.edist_eq] using t.2)⟩
    have h_edist_le (s : J) (t : { t : J // edist s t ≤ δ }) :
        ∀ᵐ ω ∂P, edist (X s ω) (X t ω) ≤ edist (X (f s) ω) (X (g s t) ω) := by
      filter_upwards [hX.edist_eq_zero (hf'_edist s.2), hX.edist_eq_zero (hf'_edist t.1.2)] with ω h₁ h₂
      exact (edist_triangle4 (X s ω) (X (f s) ω) (X (g s t) ω) (X t ω)).trans
        (by rw [edist_comm (X (g s t) ω)]; simp [f, g, h₁, h₂])
    have : Countable J := by simp [hJ_finite.countable]
    have (s : J) : Countable { t : J // edist s t ≤ δ } := Subtype.countable
    simp_rw [← ae_all_iff] at h_edist_le
    exact (lintegral_mono_ae (h_edist_le.mono fun ω h => by gcongr with s t; exact hX.p_pos.le; exact h s t)).trans
      (lintegral_mono fun ω => iSup_le fun s => iSup_le fun t => le_iSup_of_le (f s) (le_iSup_of_le (g s t) le_rfl))
  have hscale : ∀ m : ℕ,
      (∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P) ≤
        2 ^ p * (∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
            edist (X (chainingSequence C s k m) ω) (X (chainingSequence C t k m) ω) ^ p ∂P) +
        4 ^ p * ∫⁻ ω, ⨆ (s : C k), edist (X s ω) (X (chainingSequence C s k m) ω) ^ p ∂P := fun m => by
    rw [← lintegral_const_mul'' _ (AEMeasurable.iSup fun _ => AEMeasurable.iSup fun _ => hX.aemeasurable_edist.pow_const _),
      ← lintegral_const_mul'' _ (AEMeasurable.iSup fun _ => hX.aemeasurable_edist.pow_const _),
      ← lintegral_add_left' ((AEMeasurable.iSup fun _ => AEMeasurable.iSup fun _ => hX.aemeasurable_edist.pow_const _).const_mul _)]
    exact lintegral_mono fun ω => scale_change_rpow m (fun s => X s ω) _ _ hX.p_pos.le
  rw [← hcover_eq]
  by_cases hδ_le : δ / 4 ≤ Metric.ediam J
  · have hδ_le_mul : δ ≤ ε₀ * 4 := by
      rw [← ENNReal.coe_toNNReal hε'.ne, ENNReal.div_le_iff (by simp) (by simp)] at hδ_le
      norm_cast at hδ_le
    rcases lt_or_ge δ (ε₀ * 2⁻¹ ^ k) with hδ_lt | hδ_ge
    · suffices (∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P) = 0 by simp [this]
      refine DOZZ.Proofs.IsAEKolmogorovProcess.lintegral_sup_rpow_edist_eq_zero' hX (J := C k)
        (hJ_finite.subset (hC_subset k)).countable fun s t => ?_
      by_contra! h_pos; replace h_pos := h_pos.bot_lt; rw [bot_eq_zero] at h_pos
      have hδ_lt' : (δ : ℝ≥0∞) < ε₀ * 2⁻¹ ^ k := by
        simpa [ENNReal.inv_pow] using (mod_cast hδ_lt : (δ : ℝ≥0∞) < ((ε₀ * 2⁻¹ ^ k : ℝ≥0) : ℝ≥0∞))
      exact not_le.mpr ((hδ_lt'.trans hk).trans_le ((iInf_le _ ⟨s, hC_subset k s.2⟩).trans
        ((iInf_le _ ⟨t.1, hC_subset k t.1.2⟩).trans (iInf_le _ h_pos)))) t.2
    have h_logb_nonneg : 0 ≤ Real.logb 2⁻¹ (δ / (ε₀ * 4)).toReal :=
      Real.logb_nonneg_of_base_lt_one (by simp) (by field_simp; norm_num) (by positivity)
        (by norm_cast; field_simp; exact hδ_le_mul)
    let m := min k ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊
    have hmk : m ≤ k := min_le_left _ _
    have hδ_eq_logb : δ = ε₀ * 4 * 2⁻¹ ^ (Real.logb 2⁻¹ (δ / (ε₀ * 4))) := by
      symm; ext; simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, NNReal.coe_inv]
      rw [mul_assoc, Real.rpow_logb (by simp) (by simp) (by positivity)]; field
    have hmδ : ε₀ * 2⁻¹ ^ m ≤ δ := by
      unfold m; rcases le_total k ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊ with hkm | hkm
      · rwa [min_eq_left hkm]
      · rw [min_eq_right hkm]
        calc ε₀ * 2⁻¹ ^ ⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊
            = ε₀ * 4 * 2⁻¹ ^ ((⌊Real.logb 2⁻¹ (δ / (ε₀ * 4))⌋₊ : ℝ) + 2) := by
                rw [mul_assoc]; congr; rw [NNReal.rpow_add (by simp), mul_comm 4, mul_assoc]; norm_num
          _ ≤ ε₀ * 4 * 2⁻¹ ^ (Real.logb 2⁻¹ (δ / (ε₀ * 4))) := by
                gcongr _ * ?_
                exact NNReal.rpow_le_rpow_of_exponent_ge (by simp) (by simp)
                  ((Nat.le_ceil _).trans (by norm_cast; exact (Nat.ceil_le_floor_add_one _).trans (by simp)))
          _ = δ := hδ_eq_logb.symm
    have hmδ₂ : δ ≤ ε₀ * 4 * 2⁻¹ ^ m :=
      hδ_eq_logb.le.trans ((mul_le_mul_right (NNReal.rpow_le_rpow_of_exponent_ge (by simp) (by simp)
        (Nat.floor_le h_logb_nonneg)) _).trans (by
          simp only [NNReal.rpow_natCast]
          exact mul_le_mul_right (pow_le_pow_right_of_le_one' (by simp) (min_le_right _ _)) _))
    have h1 : (∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P) ≤
        2 ^ (2 * p + 4 * q + 1) * M * δ ^ (q - d) *
          (δ ^ d * (Nat.log2 (coveringNumber (δ / 4) J).toNat) ^ q * coveringNumber (δ / 4) J + c * Cp d p q) := by
      refine (hscale m).trans ?_
      simp_rw [mul_add]; gcongr ?_ + ?_
      · grw [lintegral_sup_rpow_edist_cover_rescale hX hJ_finite hC hC_subset hC_card (by positivity) hδ_le_mul hmδ hmδ₂ hmk]
        have h_eq : (2 : ℝ≥0∞) ^ p * 2 ^ (p + 1) * M * 16 ^ q = 2 ^ (2 * p + 4 * q + 1) * M := by
          calc ((2 : ℝ≥0∞) ^ p * 2 ^ (p + 1)) * M * 16 ^ q
              = (2 ^ (2 * p) * 2) * M * 2 ^ (4 * q) := by
                  rw [ENNReal.rpow_add _ _ (by simp) (by simp), ENNReal.rpow_one, ← mul_assoc,
                    ← ENNReal.rpow_add _ _ (by simp) (by simp), ← two_mul, ENNReal.rpow_mul, ENNReal.rpow_mul]; norm_cast
            _ = (2 ^ (2 * p) * 2 ^ (4 * q) * 2) * M := by ring
            _ = 2 ^ (2 * p + 4 * q + 1) * M := by
                  rw [mul_comm _ (M : ℝ≥0∞), mul_assoc, mul_comm (M : ℝ≥0∞),
                    ENNReal.rpow_add _ _ (by simp) (by simp), ENNReal.rpow_add _ _ (by simp) (by simp), ENNReal.rpow_one]
                  simp_rw [← mul_assoc]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hX.q_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hX.q_pos.le]
        simp_rw [← mul_assoc]; rw [h_eq]
        refine le_of_eq ?_
        calc 2 ^ (2 * p + 4 * q + 1) * (M : ℝ≥0∞) * δ ^ q * (coveringNumber (δ / 4) J).toNat.log2 ^ q * coveringNumber (δ / 4) J
            = 2 ^ (2 * p + 4 * q + 1) * M * (δ ^ (q - d) * δ ^ d) * (coveringNumber (δ / 4) J).toNat.log2 ^ q * coveringNumber (δ / 4) J := by
                rw [← ENNReal.rpow_add _ _ (mod_cast hδ) (by simp)]; ring_nf
          _ = _ := by ring
      · simp_rw [add_assoc]; rw [ENNReal.rpow_add _ _ (by positivity) (by simp)]
        simp_rw [mul_assoc]; rw [ENNReal.rpow_mul]; norm_num; gcongr _ * ?_; simp_rw [← mul_assoc]
        refine (second_term_bound hX (by simp [ε₀, ENNReal.coe_toNNReal hε'.ne]) hC hC_subset hC_card hdq_lt hJ hmk).trans ?_
        change 2 ^ d * ↑M * c * (2 * ε₀ * 2⁻¹ ^ m) ^ (q - d) * Cp d p q ≤
          2 ^ (4 * q + 1) * ↑M * δ ^ (q - d) * c * Cp d p q
        rw [mul_assoc _ (ε₀ : ℝ≥0∞)]
        have hmδ' : (ε₀ : ℝ≥0∞) * 2⁻¹ ^ m ≤ δ := by
          simpa [ENNReal.inv_pow] using (mod_cast hmδ : ((ε₀ * 2⁻¹ ^ m : ℝ≥0) : ℝ≥0∞) ≤ δ)
        grw [hmδ']; swap; · positivity
        gcongr ?_ * _; rw [ENNReal.mul_rpow_of_nonneg _ _ (by bound)]
        calc 2 ^ d * M * c * (2 ^ (q - d) * δ ^ (q - d))
            = 2 ^ d * 2 ^ (q - d) * M * δ ^ (q - d) * c := by ring
          _ = 2 ^ q * M * δ ^ (q - d) * c := by rw [← ENNReal.rpow_add _ _ (by simp) (by simp)]; ring_nf
          _ ≤ 2 ^ (4 * q + 1) * M * δ ^ (q - d) * c := by gcongr; norm_cast; linarith
    refine h1.trans ?_
    simp_rw [mul_assoc]; gcongr _ * (_ * ?_); simp_rw [mul_add, ← mul_assoc]; gcongr ?_ + ?_
    · rw [mul_comm c]; simp_rw [mul_assoc]; gcongr _ * ?_; simp_rw [← mul_assoc]
      have hδ_ne_top : (δ : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      have hJ' : coveringNumber (δ / 4) J ≤ c * 4 ^ d * δ⁻¹ ^ d := by
        refine (hJ.coveringNumber_le (δ / 4) (by simpa)).trans_eq ?_
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_div, ENNReal.coe_ofNat]
        rw [ENNReal.inv_div, ENNReal.div_rpow_of_nonneg, div_eq_mul_inv, ENNReal.coe_inv hδ, ENNReal.inv_rpow]
        · ring
        · exact hd_pos.le
        · simp
        · exact .inr <| mod_cast hδ
      have hJ'' : Nat.log2 (coveringNumber (δ / 4) J).toNat ≤
          ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d)) := by
        by_cases h0 : Nat.log2 (coveringNumber (δ / 4) J).toNat = 0
        · simp [h0]
        refine (ENNReal.natCast_le_ofReal h0).mpr ((Real.log2_le_logb _).trans ?_)
        have h_ne_top : coveringNumber (δ / 4) J ≠ ⊤ := (hJ.coveringNumber_lt_top (by simp [hδ]) hc hd_pos.le).ne
        gcongr
        · simp
        · by_contra h_eq
          simp only [Nat.cast_pos, not_lt, nonpos_iff_eq_zero, ENat.toNat_eq_zero, h_ne_top, or_false] at h_eq
          simp [h_eq] at h0
        have h_toReal : c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d = (c * 4 ^ d * δ⁻¹ ^ d).toReal := by
          simp [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
        rw [h_toReal, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by finiteness)]
        exact (le_of_eq (by norm_cast; simp [h_ne_top])).trans hJ'
      calc (δ : ℝ≥0∞) ^ d * (Nat.log2 (coveringNumber (δ / 4) J).toNat) ^ q * coveringNumber (δ / 4) J
          ≤ δ ^ d * (ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d))) ^ q * (c * 4 ^ d * δ⁻¹ ^ d) := by gcongr
        _ = c * 4 ^ d * (ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d))) ^ q := by
            rw [ENNReal.coe_inv hδ, ENNReal.inv_rpow]; simp_rw [mul_assoc]; rw [mul_comm]
            simp_rw [← mul_assoc, mul_assoc]; rw [ENNReal.inv_mul_cancel (by simp [hδ]) (by simp [hδ_ne_top, hδ])]; ring
    · exact le_of_eq (by ring)
  · have hδ_le' : Metric.ediam J ≤ δ := (not_le.mp hδ_le).le.trans (by
      rw [ENNReal.div_le_iff (by simp) (by simp)]
      conv_lhs => rw [← mul_one (δ : ℝ≥0∞)]
      gcongr; norm_num)
    have hC_zero : #(C 0) ≤ 1 := by
      suffices (#(C 0) : ℕ∞) = 1 by norm_cast at this; simp [this]
      simp only [hC_card 0, pow_zero, mul_one, ε₀]
      exact coveringNumber_eq_one_of_ediam_le hJ_nonempty (by rw [ENNReal.coe_toNNReal hε'.ne])
    have h_first_eq_zero : (∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
        edist (X (chainingSequence C s k 0) ω) (X (chainingSequence C t k 0) ω) ^ p ∂P) = 0 := by
      refine (lintegral_eq_zero_iff' (AEMeasurable.iSup fun _ => AEMeasurable.iSup fun _ =>
        hX.aemeasurable_edist.pow_const _)).mpr (ae_of_all _ fun ω => ?_)
      simp only [Pi.zero_apply, ENNReal.iSup_eq_zero, ENNReal.rpow_eq_zero_iff]
      intro s t
      rw [Finset.card_le_one_iff] at hC_zero
      simp [hC_zero (chainingSequence_mem hC hJ_nonempty s.2 0 zero_le)
        (chainingSequence_mem hC hJ_nonempty t.1.2 0 zero_le), hX.p_pos]
    have hbound : (∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P) ≤
        4 ^ p * 2 ^ q * M * c * δ ^ (q - d) * Cp d p q := by
      refine (hscale 0).trans ?_
      simp only [h_first_eq_zero, mul_zero, zero_add]; simp_rw [mul_assoc]; gcongr; simp_rw [← mul_assoc]
      refine (second_term_bound hX (by simp [ε₀, ENNReal.coe_toNNReal hε'.ne]) hC hC_subset hC_card hdq_lt hJ zero_le).trans ?_
      simp only [pow_zero, mul_one, ε₀, ENNReal.coe_toNNReal hε'.ne]
      grw [hδ_le']; swap; · positivity
      refine le_of_eq ?_
      calc 2 ^ d * M * c * (2 * δ) ^ (q - d) * Cp d p q
          = 2 ^ d * 2 ^ (q - d) * M * c * δ ^ (q - d) * Cp d p q := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by bound)]; ring
        _ = 2 ^ q * M * c * δ ^ (q - d) * Cp d p q := by rw [← ENNReal.rpow_add _ _ (by simp) (by simp)]; ring_nf
    have hstep : 4 ^ p * 2 ^ q * ↑M * c * δ ^ (q - d) * Cp d p q ≤
        2 ^ (2 * p + 4 * q + 1) * ↑M * c * δ ^ (q - d) * Cp d p q := by
      gcongr
      rw [ENNReal.rpow_add _ _ (by positivity) (by simp), ENNReal.rpow_add _ _ (by positivity) (by simp),
        mul_assoc, ENNReal.rpow_one, ENNReal.rpow_mul]
      gcongr
      · exact hX.p_pos.le
      · norm_num
      calc (2 : ℝ≥0∞) ^ q ≤ 2 ^ (4 * q + 1) := by gcongr; norm_cast; linarith
        _ = 2 ^ (4 * q) * 2 := by rw [ENNReal.rpow_add _ _ (by positivity) (by simp), ENNReal.rpow_one]
    exact hbound.trans (hstep.trans (by rw [mul_add]; exact le_add_self))

end DOZZ.Proofs
