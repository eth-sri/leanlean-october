/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import DOZZ.GFFStructure.KolmogorovFinite
public import Mathlib.Data.Set.FiniteExhaustion

@[expose] public section

open MeasureTheory Filter _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology Asymptotics

namespace DOZZ.Proofs

lemma Set.FiniteExhaustion.subset {α : Type*} {s : Set α} (K : _root_.Set.FiniteExhaustion s) (n : ℕ) :
    K n ⊆ s := by
  simp_rw [← K.iUnion_eq]; exact Set.subset_iUnion K n

lemma measure_add_ge_le_add_measure_ge_half {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} {x : ℝ≥0∞} :
    P {ω | x ≤ f ω + g ω} ≤ P {ω | x / 2 ≤ f ω} + P {ω | x / 2 ≤ g ω} := by
  by_cases hx : x = ∞
  · have h2 : (∞ : ℝ≥0∞) / 2 = ∞ := ENNReal.top_div_of_ne_top (by norm_num)
    simp only [hx, h2, top_le_iff, ENNReal.add_eq_top]
    exact measure_union_le (μ := P) {ω | f ω = ∞} {ω | g ω = ∞}
  calc P {ω | x ≤ f ω + g ω}
      ≤ P ({ω | x / 2 ≤ f ω} ∪ {ω | x / 2 ≤ g ω}) := measure_mono fun ω hω => by
          by_contra! h; rw [Set.mem_union, not_or] at h
          simp only [Set.mem_ofPred_eq, not_le] at h
          exact (lt_of_lt_of_le (ENNReal.add_lt_add h.1 h.2) (by rw [ENNReal.add_halves])).not_ge hω
    _ ≤ _ := measure_union_le _ _

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω} {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
lemma IsKolmogorovProcess.ae_iSup_rpow_edist_div_lt_top
    (hT : HasBoundedCoveringNumber U c d) (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    {T' : Set T} (hT' : T'.Countable) (hT'U : T' ⊆ U) :
    ∀ᵐ ω ∂P, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) < ∞ := by
  have : Countable T' := hT'
  have hXA := hX.IsAEKolmogorovProcess
  have hp_pos := hXA.p_pos
  have hq_pos : 0 < q := lt_trans hd_pos hdq_lt
  let constL : ℝ≥0∞ := 2 ^ (2 * p + 5 * q + 1) * c * (c ^ d⁻¹ + 1) ^ (q - d) *
    ∑' k : ℕ, 2 ^ (k * (β * p - (q - d))) *
      (4 ^ d * (ENNReal.ofReal (Real.logb 2 c.toReal + (k + 2) * d)) ^ q + Cp d p q)
  have hL_lt : constL < ∞ := by
    have hC : Cp d p q ≠ ⊤ := max_ne_top
      (ENNReal.div_ne_top (by norm_num) (ENNReal.rpow_pos (tsub_pos_of_lt (ENNReal.one_lt_rpow (by norm_num) (by bound))) (by finiteness)).ne')
      (ENNReal.div_ne_top (by norm_num) (tsub_pos_of_lt (ENNReal.one_lt_rpow (by norm_num) (by bound))).ne')
    have h_rpow_ne : c ^ d⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hd_pos.le) hc
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness)
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by finiteness))) ?_
    let r : ℝ := 2 ^ ((β : ℝ) * p - (q - d))
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp [← lt_div_iff₀, hp_pos, hβ_lt])
    let m : ℕ := ⌈q⌉₊
    let A : ℝ := max (Real.logb 2 c.toReal + 2 * d) 0 + d + 1
    have hA1 : 1 ≤ A := by dsimp [A]; linarith [le_max_right (Real.logb 2 c.toReal + 2 * d) 0]
    have hsum : Summable fun k : ℕ => r ^ k * (4 ^ d * (A * ((k : ℝ) + 1)) ^ m + (Cp d p q).toReal) := by
      have hg : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0.le hr1
      have hpm : Summable fun k : ℕ => ((k : ℝ) + 1) ^ m * r ^ k := by
        have h := summable_pow_mul_geometric_of_norm_lt_one m (r := r) (by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1)
        exact (((summable_nat_add_iff 1).2 h).mul_left r⁻¹).congr fun k => by push_cast; rw [pow_succ]; field_simp [hr0.ne']
      have hpm' : Summable fun k : ℕ => r ^ k * (4 ^ d * (A * ((k : ℝ) + 1)) ^ m) :=
        (hpm.mul_left (4 ^ d * A ^ m)).congr fun k => by rw [mul_pow]; ring
      exact (hpm'.add (hg.mul_right (Cp d p q).toReal)).congr fun k => by ring
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun k : ℕ => ENNReal.ofReal (r ^ k * (4 ^ d * (A * ((k : ℝ) + 1)) ^ m + (Cp d p q).toReal))) fun k => ?_) ?_
    swap
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]; exact ENNReal.ofReal_lt_top
    have hbase : Real.logb 2 c.toReal + ((k : ℝ) + 2) * d ≤ A * ((k : ℝ) + 1) := by
      have h1 : Real.logb 2 c.toReal + 2 * d ≤ max (Real.logb 2 c.toReal + 2 * d) 0 := le_max_left _ _
      have h2 : (0 : ℝ) ≤ max (Real.logb 2 c.toReal + 2 * d) 0 := le_max_right _ _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp [A]; nlinarith
    have hlog : (ENNReal.ofReal (Real.logb 2 c.toReal + ((k : ℝ) + 2) * d)) ^ q ≤ ENNReal.ofReal ((A * ((k : ℝ) + 1)) ^ m) := by
      have hA1' : 1 ≤ A * ((k : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc (ENNReal.ofReal (Real.logb 2 c.toReal + ((k : ℝ) + 2) * d)) ^ q
          ≤ (ENNReal.ofReal (A * ((k : ℝ) + 1))) ^ q := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbase) hq_pos.le
        _ = ENNReal.ofReal ((A * ((k : ℝ) + 1)) ^ q) := ENNReal.ofReal_rpow_of_nonneg (by linarith) hq_pos.le
        _ ≤ ENNReal.ofReal ((A * ((k : ℝ) + 1)) ^ (m : ℝ)) := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hA1' (Nat.le_ceil q))
        _ = ENNReal.ofReal ((A * ((k : ℝ) + 1)) ^ m) := by rw [Real.rpow_natCast]
    have hrk : (2 : ℝ≥0∞) ^ ((k : ℝ) * ((β : ℝ) * p - (q - d))) = ENNReal.ofReal (r ^ k) := by
      rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num), mul_comm (k : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h4d : (4 : ℝ≥0∞) ^ d = ENNReal.ofReal (4 ^ d) := by
      rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num)]
    conv_lhs => rw [hrk, h4d, ← ENNReal.ofReal_toReal hC]
    calc ENNReal.ofReal (r ^ k) * (ENNReal.ofReal (4 ^ d) * (ENNReal.ofReal (Real.logb 2 c.toReal + (k + 2) * d)) ^ q + ENNReal.ofReal (Cp d p q).toReal)
        ≤ ENNReal.ofReal (r ^ k) * (ENNReal.ofReal (4 ^ d) * ENNReal.ofReal ((A * ((k : ℝ) + 1)) ^ m) + ENNReal.ofReal (Cp d p q).toReal) :=
          mul_le_mul_right (add_le_add_left (mul_le_mul_right hlog _) _) _
      _ = ENNReal.ofReal (r ^ k * (4 ^ d * (A * ((k : ℝ) + 1)) ^ m + (Cp d p q).toReal)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
  have hfin : ∀ (S : Set T) [Finite S], S ⊆ U →
      ∫⁻ ω, ⨆ (s : S) (t : S), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P ≤ M * constL := fun S hS hSU => by
    have h_diam : Metric.ediam U < ∞ := hT.ediam_lt_top
    simp only [constL, ← ENNReal.tsum_mul_left]
    by_cases h_ae : ∀ᵐ ω ∂P, ∀ s t : S, edist (X s ω) (X t ω) = 0
    · exact (lintegral_eq_zero_of_ae_eq_zero (by
        filter_upwards [h_ae] with ω h
        simp only [Pi.zero_apply, ENNReal.iSup_eq_zero]
        exact fun s t => by simp [h s t, hp_pos])).trans_le zero_le
    have hM : (M : ℝ≥0∞) ≠ 0 := by
      contrapose! h_ae
      rw [Filter.eventually_all]; intro s; rw [Filter.eventually_all]; intro t
      rw_mod_cast [h_ae] at hXA; exact hXA.edist_eq_zero_of_const_eq_zero _ _
    have h_diam_zero : 0 < Metric.ediam U := by
      contrapose! h_ae
      rw [Filter.eventually_all]; intro s; rw [Filter.eventually_all]; intro t
      exact hXA.edist_eq_zero (le_antisymm ((Metric.edist_le_ediam_of_mem (hSU s.2) (hSU t.2)).trans h_ae) zero_le)
    have hdiv : ∫⁻ ω, ⨆ (s : S) (t : S), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P ≤
        ∑' k : ℕ, 2 ^ (k * β * p) * ∫⁻ ω, ⨆ (s : S) (t : {t : S // edist s t ≤ 2 * 2⁻¹ ^ k * (Metric.ediam U + 1)}), edist (X s ω) (X t ω) ^ p ∂P := by
      let η k := 2⁻¹ ^ k * (Metric.ediam U + 1)
      have hη_lim : Tendsto η atTop (𝓝 0) := by
        rw [← zero_mul (Metric.ediam U + 1)]
        exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (by simp [← lt_top_iff_ne_top, h_diam])
      conv in 2 ^ _ * _ => rw [← lintegral_const_mul' _ _ (by simp)]
      rw [← lintegral_tsum fun _ => by have h_ae s t := hXA.aemeasurable_edist (s := s) (t := t); fun_prop]
      have h_ae0 : ∀ᵐ ω ∂P, ∀ s t : S, edist s t = 0 → edist (X s ω) (X t ω) = 0 := by
        rw [eventually_countable_forall]; intro s; rw [eventually_countable_forall]; intro t
        by_cases hd0 : edist s t = 0
        · exact (hXA.edist_eq_zero hd0).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (hd0 h).elim
      refine lintegral_mono_ae (h_ae0.mono fun ω h => iSup_le fun s => iSup_le fun t => ?_)
      wlog hst : 0 < edist s t
      · simp [h s t (nonpos_iff_eq_zero.mp (le_of_not_gt hst)), ENNReal.zero_rpow_of_pos hp_pos]
      have hη_dist : ∃ k, η k ≤ edist s t := (hη_lim.eventually_le_const hst).exists
      let k := Nat.find hη_dist
      have lb : η k ≤ edist s t := Nat.find_spec hη_dist
      have ub : edist s t ≤ 2 * η k := by
        cases hk : k with
        | zero =>
          exact (Metric.edist_le_ediam_of_mem (hSU s.2) (hSU t.2)).trans
            (by simp only [η, pow_zero, one_mul]; exact le_mul_of_one_le_of_le (by norm_num) (le_add_right le_rfl))
        | succ j =>
          rw [show η (j + 1) = 2⁻¹ * η j by simp [η, pow_add, mul_comm]; grind,
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
          exact le_of_not_ge (Nat.find_min hη_dist (by omega))
      refine le_trans ?_ (Summable.le_tsum ENNReal.summable k fun _ _ => zero_le)
      rw [ENNReal.div_eq_inv_mul]
      refine mul_le_mul ?_ (le_iSup_of_le s (le_iSup_of_le ⟨t, by rwa [mul_assoc]⟩ le_rfl)) zero_le zero_le
      rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.inv_rpow, mul_assoc, ENNReal.rpow_mul, ENNReal.rpow_le_rpow_iff (by positivity)]
      exact (by simp [η, mul_add] : 2⁻¹ ^ (k : ℝ) ≤ η k).trans lb
    refine hdiv.trans (ENNReal.tsum_le_tsum fun k => ?_)
    have h_two : ENNReal.toNNReal 2 = 2 := rfl
    have h := finite_set_bound_of_edist_le (c := 2 ^ d * c) (hT.subset hSU hd_pos.le) hS hXA (by finiteness)
      hd_pos hdq_lt (by simp [h_two, ENNReal.toNNReal_eq_zero_iff, h_diam.ne])
      (δ := (2 * 2⁻¹ ^ k * (Metric.ediam U + 1)).toNNReal)
    rw [ENNReal.coe_toNNReal (by finiteness)] at h
    grw [h]
    rw [ENNReal.mul_rpow_of_ne_top (by finiteness) (by finiteness), ← mul_assoc,
      ← mul_assoc _ (2 ^ ((k : ℝ) * _)), ← mul_assoc (M : ℝ≥0∞)]
    refine mul_le_mul' ?_ ?_
    · calc 2 ^ (k * β * p) * (2 ^ (2 * p + 4 * q + 1) * M * (2 ^ d * c) * ((2 * 2⁻¹ ^ k) ^ (q - d) * (Metric.ediam U + 1) ^ (q - d)))
          = M * (2 ^ (2 * p + 4 * q + 1) * (2 ^ (q - d) * 2 ^ d)) * c * (Metric.ediam U + 1) ^ (q - d) * (2 ^ (k * β * p) * 2 ^ (-k * (q - d))) := by
            have : ((2 : ℝ≥0∞) * 2⁻¹ ^ k) ^ (q - d) = 2 ^ (q - d) * 2 ^ (-(k : ℝ) * (q - d)) := by
              rw [ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by bound), ENNReal.rpow_neg, ← ENNReal.inv_pow, ENNReal.rpow_natCast]
            rw [this]; ring
        _ = M * 2 ^ (2 * p + 5 * q + 1) * c * (Metric.ediam U + 1) ^ (q - d) * 2 ^ ((k : ℝ) * ((β : ℝ) * p - (q - d))) := by
            congr
            · rw [← ENNReal.rpow_add _ _ (by simp) (by simp), ← ENNReal.rpow_add _ _ (by simp) (by simp)]; ring_nf
            · rw [← ENNReal.rpow_add _ _ (by simp) (by simp)]; ring_nf
        _ ≤ _ := by
            have hle : (Metric.ediam U + 1) ^ (q - d) ≤ (c ^ d⁻¹ + 1) ^ (q - d) :=
              ENNReal.rpow_le_rpow (add_le_add_left (hT.ediam_le hd_pos) 1) (by linarith)
            exact (mul_le_mul' (mul_le_mul' le_rfl hle) le_rfl).trans_eq (by ring)
    · by_cases hc0 : c.toReal = 0
      · simp only [ENNReal.toReal_mul, hc0, mul_zero, zero_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow,
          ENNReal.toNNReal_inv, inv_pow, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow, mul_inv_rev, inv_inv,
          Real.logb_zero, ENNReal.ofReal_zero, zero_add]
        gcongr; exact zero_le
      gcongr
      simp only [ENNReal.toReal_mul, ENNReal.toNNReal_mul, h_two, ENNReal.toNNReal_pow, ENNReal.toNNReal_inv,
        inv_pow, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_inv, NNReal.coe_pow, mul_inv_rev, inv_inv,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat]
      calc Real.logb 2 (2 ^ d * c.toReal * 4 ^ d * (((Metric.ediam U + 1).toNNReal)⁻¹ * (2 ^ k * 2⁻¹)) ^ d)
          ≤ Real.logb 2 (2 ^ d * c.toReal * 4 ^ d * (2 ^ k * 2⁻¹) ^ d) := by
            gcongr 3
            · simp
            · exact mul_pos (by positivity) (Real.rpow_pos_of_pos (mul_pos (by simp [ENNReal.toNNReal_pos_iff, h_diam]) (by positivity)) _)
            · conv_rhs => rw [← one_mul (2 ^ k * 2⁻¹)]
              gcongr; rw [NNReal.coe_inv, inv_le_one_iff₀]; right
              simp only [NNReal.one_le_coe]; rw [← ENNReal.toNNReal_one]
              gcongr
              · finiteness
              · exact CanonicallyOrderedAdd.le_add_self 1 (Metric.ediam U)
        _ = Real.logb 2 (c.toReal * 2 ^ ((k + 2) * d)) := by
            congr 1; rw [Real.mul_rpow (by simp) (by simp), Real.inv_rpow (by simp)]; field_simp
            rw [add_mul, add_comm, Real.rpow_add (by simp), Real.rpow_mul (by simp), Real.rpow_mul (by simp)]; norm_num
        _ ≤ Real.logb 2 c.toReal + (k + 2) * d := by
            rw [Real.logb_mul (by positivity) (by positivity)]; gcongr; rw [Real.logb_rpow (by simp) (by simp)]
  refine ae_lt_top' (AEMeasurable.iSup fun _ => AEMeasurable.iSup fun _ =>
    AEMeasurable.div (hX.measurable_edist.aemeasurable.pow_const _) (by fun_prop)) ?_
  refine ((?_ : ∫⁻ ω, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P ≤ M * constL).trans_lt
    (ENNReal.mul_lt_top (by simp) hL_lt)).ne
  let K := Set.Countable.finiteExhaustion hT'
  simp only [iSup_subtype, Subtype.edist_mk_mk, ← biSup_prod', ← (K.prod K).iUnion_eq,
    Set.mem_iUnion, iSup_exists, K.prod_apply, iSup_comm (ι' := ℕ)]
  simp only [← iSup_subtype'']
  rw [MeasureTheory.lintegral_iSup' (fun _ => by have h_ae s t := hXA.aemeasurable_edist (s := s) (t := t); fun_prop)
    (Eventually.of_forall fun ω _ _ h => by simp only [iSup_subtype]; exact iSup_le_iSup_of_subset (Set.prod_mono (K.mono h) (K.mono h)))]
  refine iSup_le fun n => (lintegral_mono fun ω => ?_).trans (hfin (K n) ((DOZZ.Proofs.Set.FiniteExhaustion.subset K n).trans hT'U))
  exact iSup_le fun i => le_iSup_of_le ⟨i.1.1, i.2.1⟩ (le_iSup_of_le ⟨i.1.2, i.2.2⟩ le_rfl)

end PseudoEMetricSpace

end DOZZ.Proofs
