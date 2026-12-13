/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InfinityChart

/-! # Pointwise bounds for the single-chart regularized Coulomb weight -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

private lemma weight_le_of_charts (partition : GMCChartPartition) {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) {x : ℂ} (hx : x ≠ 0) {C : ℝ≥0∞}
    (hf : partition.finiteWeight x ≠ 0 → coulombCutoffFiniteWeight γ α z αinf r x ≤ C)
    (hi : partition.infinityWeight x⁻¹ ≠ 0 →
      coulombCutoffInfinityWeight γ α z αinf r x⁻¹ ≤ C) :
    coulombCutoffWeight partition γ α z αinf r x ≤ C := by
  have h : (partition.finiteWeight x : ℝ≥0∞) + (partition.infinityWeight x⁻¹ : ℝ≥0∞) = 1 := by
    exact_mod_cast partition.sum_one x hx
  have hmul : ∀ (w : ℝ≥0) (a : ℝ≥0∞), (w ≠ 0 → a ≤ C) → (w : ℝ≥0∞) * a ≤ (w : ℝ≥0∞) * C :=
    fun w a ha => by
      by_cases hw : w = 0
      · simp [hw]
      · exact mul_le_mul_right (ha hw) _
  calc coulombCutoffWeight partition γ α z αinf r x
      ≤ (partition.finiteWeight x : ℝ≥0∞) * C + (partition.infinityWeight x⁻¹ : ℝ≥0∞) * C :=
        add_le_add (hmul _ _ hf) (hmul _ _ hi)
    _ = ((partition.finiteWeight x : ℝ≥0∞) + (partition.infinityWeight x⁻¹ : ℝ≥0∞)) * C :=
        (add_mul _ _ _).symm
    _ = C := by rw [h, one_mul]

private lemma le_weight_of_charts (partition : GMCChartPartition) {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) {x : ℂ} (hx : x ≠ 0) {c : ℝ≥0∞}
    (hf : c ≤ coulombCutoffFiniteWeight γ α z αinf r x)
    (hi : c ≤ coulombCutoffInfinityWeight γ α z αinf r x⁻¹) :
    c ≤ coulombCutoffWeight partition γ α z αinf r x := by
  have h : (partition.finiteWeight x : ℝ≥0∞) + (partition.infinityWeight x⁻¹ : ℝ≥0∞) = 1 := by
    exact_mod_cast partition.sum_one x hx
  calc c = ((partition.finiteWeight x : ℝ≥0∞) + (partition.infinityWeight x⁻¹ : ℝ≥0∞)) * c := by
        rw [h, one_mul]
    _ = (partition.finiteWeight x : ℝ≥0∞) * c + (partition.infinityWeight x⁻¹ : ℝ≥0∞) * c :=
        add_mul _ _ _
    _ ≤ _ := add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hi _)

private lemma infinityWeight_inv {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) {x : ℂ} (hx : x ≠ 0) :
    coulombCutoffInfinityWeight γ α z αinf r x⁻¹ =
      (∏ k, ENNReal.rpow
          (ENNReal.ofReal (normPlus x / (‖x - z k‖ + Real.exp (-r) * ‖x‖))) (γ * α k)) *
        ENNReal.rpow (ENNReal.ofReal (normPlus x / (1 + Real.exp (-r) * ‖x‖))) (γ * αinf) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold coulombCutoffInfinityWeight
  congr 1
  · refine Finset.prod_congr rfl fun k _ => congrArg (fun u => ENNReal.rpow (ENNReal.ofReal u) _) ?_
    have h1 : ‖1 - z k * x⁻¹‖ = ‖x - z k‖ / ‖x‖ := by rw [← norm_div]; congr 1; field_simp
    rw [normPlus_inv_identity hx, h1, div_add' _ _ _ hn.ne', div_div_div_cancel_right₀ hn.ne']
  · congr 2
    rw [normPlus_inv_identity hx, norm_inv,
      show ‖x‖⁻¹ + Real.exp (-r) = (1 + Real.exp (-r) * ‖x‖) / ‖x‖ by field_simp,
      div_div_div_cancel_right₀ hn.ne']

private lemma rpow_le_of_Icc {L y e E : ℝ} (hL : 1 ≤ L) (hy : L⁻¹ ≤ y ∧ y ≤ L) (he : |e| ≤ E) :
    ENNReal.rpow (ENNReal.ofReal y) e ≤ ENNReal.ofReal (L ^ E) :=
  (ennreal_rpow_ofReal_le_of_mem_Icc hL hy.1 hy.2 e).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL he))

private lemma prod_rpow_le {N : ℕ} (s : Finset (Fin N)) (a e : Fin N → ℝ) {L E : ℝ}
    (hL : 1 ≤ L) (hE : 0 ≤ E) (h : ∀ j ∈ s, L⁻¹ ≤ a j ∧ a j ≤ L) (he : ∀ j ∈ s, |e j| ≤ E) :
    ∏ j ∈ s, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) ≤ ENNReal.ofReal (L ^ ((N : ℝ) * E)) := by
  refine (coulombWeight_prod_le s a e hL h).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL ?_))
  calc ∑ j ∈ s, |e j| ≤ ∑ _j ∈ s, E := Finset.sum_le_sum he
    _ = s.card * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * E := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)) hE

private lemma form_le {N : ℕ} (a e : Fin N → ℝ) (g eg : ℝ) {L E : ℝ} (hL : 1 ≤ L) (hE : 0 ≤ E)
    (ha : ∀ j, L⁻¹ ≤ a j ∧ a j ≤ L) (hg : L⁻¹ ≤ g ∧ g ≤ L)
    (he : ∀ j, |e j| ≤ E) (heg : |eg| ≤ E) :
    (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg ≤
      ENNReal.ofReal (L ^ ((N : ℝ) * E + E)) := by
  calc _ ≤ ENNReal.ofReal (L ^ ((N : ℝ) * E)) * ENNReal.ofReal (L ^ E) :=
        mul_le_mul' (prod_rpow_le Finset.univ a e hL hE (fun j _ => ha j) fun j _ => he j)
          (rpow_le_of_Icc hL hg heg)
    _ = _ := coulombWeight_ofReal_rpow_mul (by linarith) _ _

private lemma form_ge {N : ℕ} (a e : Fin N → ℝ) (g eg : ℝ) {L E : ℝ} (hL : 1 ≤ L)
    (ha : ∀ j, L⁻¹ ≤ a j ∧ a j ≤ L) (hg : L⁻¹ ≤ g ∧ g ≤ L)
    (he : ∀ j, |e j| ≤ E) (heg : |eg| ≤ E) :
    ENNReal.ofReal (L ^ (-((N : ℝ) * E + E))) ≤
      (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg := by
  have hLpos : 0 < L := by linarith
  have hprod : ENNReal.ofReal (L ^ (-((N : ℝ) * E))) ≤ ∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) :=
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL <| neg_le_neg_iff.2 <|
      (Finset.sum_le_sum fun j _ => he j).trans_eq (by simp))).trans
      (coulombWeight_prod_ge Finset.univ a e hL fun j _ => ha j)
  have hg' : ENNReal.ofReal (L ^ (-E)) ≤ ENNReal.rpow (ENNReal.ofReal g) eg :=
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg heg))).trans
      (ennreal_ofReal_le_rpow_ofReal_of_mem_Icc hL hg.1 hg.2 eg)
  calc ENNReal.ofReal (L ^ (-((N : ℝ) * E + E)))
      = ENNReal.ofReal (L ^ (-((N : ℝ) * E))) * ENNReal.ofReal (L ^ (-E)) := by
        rw [coulombWeight_ofReal_rpow_mul hLpos, neg_add]
    _ ≤ _ := mul_le_mul' hprod hg'

private lemma rootForm_le {N : ℕ} (a e : Fin N → ℝ) (c D g eg : ℝ) (k : Fin N)
    {L E : ℝ} (hL : 1 ≤ L) (hE : 0 ≤ E) (hD : 0 < D) (hak : a k = c / D)
    (hc : L⁻¹ ≤ c ∧ c ≤ L) (hg : L⁻¹ ≤ g ∧ g ≤ L)
    (ha : ∀ j, j ≠ k → L⁻¹ ≤ a j ∧ a j ≤ L) (he : ∀ j, |e j| ≤ E) (heg : |eg| ≤ E) :
    (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg ≤
      ENNReal.ofReal (L ^ ((N : ℝ) * E + E + E)) * ENNReal.rpow (ENNReal.ofReal D) (-e k) := by
  have hLpos : 0 < L := by linarith
  have hcpos : 0 < c := lt_of_lt_of_le (inv_pos.mpr hLpos) hc.1
  have hP := prod_rpow_le (Finset.univ.erase k) a e hL hE
    (fun j hj => ha j (Finset.ne_of_mem_erase hj)) fun j _ => he j
  have hC := rpow_le_of_Icc hL hc (he k)
  have hG := rpow_le_of_Icc hL hg heg
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hak,
    coulombWeight_rpow_ofReal_div hcpos hD]
  generalize ENNReal.rpow (ENNReal.ofReal D) (-e k) = R
  calc _ = (ENNReal.rpow (ENNReal.ofReal c) (e k) *
          (∏ j ∈ Finset.univ.erase k, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) *
            ENNReal.rpow (ENNReal.ofReal g) eg) * R := by ring
    _ ≤ (ENNReal.ofReal (L ^ E) * ENNReal.ofReal (L ^ ((N : ℝ) * E)) * ENNReal.ofReal (L ^ E)) * R := by gcongr
    _ = _ := by
      rw [mul_comm (ENNReal.ofReal (L ^ E)), coulombWeight_ofReal_rpow_mul hLpos,
        coulombWeight_ofReal_rpow_mul hLpos]

private lemma infty_base_mem {t m δ : ℝ} (hm1 : 1 ≤ m) (htm : t ≤ m) (ht0 : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) : (2 : ℝ)⁻¹ ≤ m / (1 + δ * t) ∧ m / (1 + δ * t) ≤ m := by
  have hδt : δ * t ≤ t := mul_le_of_le_one_left ht0 hδ1
  have hδt0 : 0 ≤ δ * t := mul_nonneg hδ.le ht0
  have hpos : 0 < 1 + δ * t := by linarith
  exact ⟨(le_div_iff₀ hpos).2 (by linarith),
    (div_le_iff₀ hpos).2 (by nlinarith)⟩

private lemma ext_quot {t v Zs : ℝ} (ht : 2 * Zs ≤ t) (ht0 : 0 < t)
    (hv1 : t - Zs ≤ v) (hv2 : v ≤ 2 * t + Zs) : (5 / 2 : ℝ)⁻¹ ≤ t / v ∧ t / v ≤ 5 / 2 := by
  have hv : 0 < v := by linarith
  exact ⟨(le_div_iff₀ hv).2 (by linarith), (div_le_iff₀ hv).2 (by linarith)⟩

private lemma norm_le_sum {N : ℕ} {z : Fin N → ℂ} {Zs : ℝ} (hz : ∑ j, ‖z j‖ ≤ Zs) (j : Fin N) :
    ‖z j‖ ≤ Zs :=
  (Finset.single_le_sum (f := fun i => ‖z i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)).trans hz

/-- Near a finite root the single-chart weight is the softened root singularity times a bounded
factor, uniformly over bounded parameters. -/
theorem coulombCutoffWeight_le_root (partition : GMCChartPartition) (N : ℕ)
    {Zs E ρs Ri : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hρs : 0 < ρs) (hρs1 : ρs ≤ 1) (hRi : 1 ≤ Ri)
    (hsupp : ∀ u, partition.infinityWeight u ≠ 0 → ‖u‖ ≤ Ri) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (k : Fin N)
      (x : ℂ), 0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      (∀ j, j ≠ k → 2 * ρs ≤ ‖z j - z k‖) → x ∈ Metric.ball (z k) ρs → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤
        ENNReal.ofReal C * ENNReal.ofReal ((‖x - z k‖ + Real.exp (-r)) ^ (-γ * α k)) := by
  set L : ℝ := (3 * Zs + 3) * Ri / ρs
  have hLρ : Zs + 1 ≤ L * ρs := by rw [div_mul_cancel₀ _ hρs.ne']; nlinarith
  have hL3 : 3 * Zs + 3 ≤ L := (le_div_iff₀ hρs).2 (by nlinarith)
  have hLRi : (Zs + 1) * Ri ≤ L := (le_div_iff₀ hρs).2 (by nlinarith)
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  refine ⟨L ^ ((N : ℝ) * E + E + E), by positivity, fun γ α z αinf r k x hr hz hα hαinf hsep hx hx0 => ?_⟩
  have hzj := norm_le_sum hz
  have hd : ‖x - z k‖ < ρs := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  have ht : ‖x‖ ≤ Zs + 1 := by linarith [norm_sub_norm_le x (z k), hzj k]
  have hm1 : 1 ≤ normPlus x := le_max_left _ _
  have hmM : normPlus x ≤ Zs + 1 := max_le (by linarith) ht
  have hδ : 0 < Real.exp (-r) := Real.exp_pos _
  have hδ1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hDk : 0 < ‖x - z k‖ + Real.exp (-r) := by positivity
  have hRk : ENNReal.rpow (ENNReal.ofReal (‖x - z k‖ + Real.exp (-r))) (-(γ * α k)) =
      ENNReal.ofReal ((‖x - z k‖ + Real.exp (-r)) ^ (-γ * α k)) := by
    rw [coulombWeight_rpow_ofReal hDk, neg_mul]
  have ha_of : ∀ {δ' : ℝ}, 0 < δ' → δ' ≤ Zs + 1 → ∀ j, j ≠ k →
      L⁻¹ ≤ normPlus x / (‖x - z j‖ + δ') ∧ normPlus x / (‖x - z j‖ + δ') ≤ L := fun hδ'0 hδ'1 j hj => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (z j) x (z k); rw [norm_sub_rev] at h1
    exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM
      (by linarith [hsep j hj]) (by linarith [norm_sub_le x (z j), hzj j]) hLρ hL3
  refine weight_le_of_charts partition γ α z αinf r hx0 (fun _ => ?_) (fun hsup => ?_)
  · rw [← hRk]
    exact rootForm_le (fun j => normPlus x / (‖x - z j‖ + Real.exp (-r))) (fun j => γ * α j)
      (normPlus x) (‖x - z k‖ + Real.exp (-r)) (normPlus x) (γ * αinf) k hL1 hE hDk rfl
      ⟨(inv_le_one_of_one_le₀ hL1).trans hm1, by linarith⟩
      ⟨(inv_le_one_of_one_le₀ hL1).trans hm1, by linarith⟩
      (ha_of hδ (by linarith)) hα hαinf
  · have ht0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxRi : Ri⁻¹ ≤ ‖x‖ := by
      have := hsupp _ hsup; rw [norm_inv] at this; exact (inv_le_comm₀ ht0 (by linarith)).1 this
    have hRit : 1 ≤ Ri * ‖x‖ := by
      calc (1 : ℝ) = Ri * Ri⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
        _ ≤ Ri * ‖x‖ := mul_le_mul_of_nonneg_left hxRi (by linarith)
    have hδt0 : 0 < Real.exp (-r) * ‖x‖ := mul_pos hδ ht0
    have hδt : Real.exp (-r) * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left ht0.le hδ1
    have hden : 0 < ‖x - z k‖ + Real.exp (-r) * ‖x‖ := by positivity
    have htm : ‖x‖ ≤ normPlus x := le_max_right _ _
    have hc1 : 1 ≤ normPlus x * (‖x - z k‖ + Real.exp (-r)) / (‖x - z k‖ + Real.exp (-r) * ‖x‖) :=
      (le_div_iff₀ hden).2 (by nlinarith [norm_nonneg (x - z k)])
    have hc2 : normPlus x * (‖x - z k‖ + Real.exp (-r)) / (‖x - z k‖ + Real.exp (-r) * ‖x‖) ≤ L :=
      (div_le_iff₀ hden).2 (by
        have h1 : ‖x - z k‖ + Real.exp (-r) ≤ Ri * (‖x - z k‖ + Real.exp (-r) * ‖x‖) := by
          nlinarith [norm_nonneg (x - z k)]
        nlinarith)
    obtain ⟨hg1, hg2⟩ := infty_base_mem hm1 htm ht0.le hδ hδ1
    rw [infinityWeight_inv γ α z αinf r hx0, ← hRk]
    exact rootForm_le (fun j => normPlus x / (‖x - z j‖ + Real.exp (-r) * ‖x‖)) (fun j => γ * α j)
      (normPlus x * (‖x - z k‖ + Real.exp (-r)) / (‖x - z k‖ + Real.exp (-r) * ‖x‖))
      (‖x - z k‖ + Real.exp (-r)) (normPlus x / (1 + Real.exp (-r) * ‖x‖)) (γ * αinf) k hL1 hE hDk
      (by rw [div_div, mul_div_mul_right _ _ hDk.ne'])
      ⟨(inv_le_one_of_one_le₀ hL1).trans hc1, hc2⟩
      ⟨(inv_anti₀ two_pos hL2).trans hg1, by linarith⟩
      (ha_of hδt0 (by linarith)) hα hαinf

/-- Away from the roots, on a bounded set, the single-chart weight is bounded. -/
theorem coulombCutoffWeight_le_bulk (partition : GMCChartPartition) (N : ℕ)
    {Zs E ρs R0 : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hρs : 0 < ρs) (hρs1 : ρs ≤ 1) (hR0 : 0 ≤ R0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      ‖x‖ ≤ R0 → (∀ k, ρs ≤ ‖x - z k‖) → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤ ENNReal.ofReal C := by
  set L : ℝ := (2 * R0 + Zs + 2) / ρs
  have hLρ : 1 + R0 ≤ L * ρs := by rw [div_mul_cancel₀ _ hρs.ne']; linarith
  have hLB : 2 * R0 + Zs + 2 ≤ L := (le_div_iff₀ hρs).2 (by nlinarith)
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  refine ⟨L ^ ((N : ℝ) * E + E), by positivity, fun γ α z αinf r x hr hz hα hαinf hxR hxz hx0 => ?_⟩
  have hzj := norm_le_sum hz
  have hm1 : 1 ≤ normPlus x := le_max_left _ _
  have hmM : normPlus x ≤ 1 + R0 := max_le (by linarith) (by linarith)
  have hδ : 0 < Real.exp (-r) := Real.exp_pos _
  have hδ1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha_of : ∀ {δ' : ℝ}, 0 < δ' → δ' ≤ 1 + R0 → ∀ j,
      L⁻¹ ≤ normPlus x / (‖x - z j‖ + δ') ∧ normPlus x / (‖x - z j‖ + δ') ≤ L := fun hδ'0 hδ'1 j =>
    coulombWeight_quot_bounds hρs hρs1 hm1 hmM (by linarith [hxz j])
      (by linarith [norm_sub_le x (z j), hzj j]) hLρ hLB
  refine weight_le_of_charts partition γ α z αinf r hx0 (fun _ => ?_) (fun _ => ?_)
  · exact form_le (fun j => normPlus x / (‖x - z j‖ + Real.exp (-r))) (fun j => γ * α j)
      (normPlus x) (γ * αinf) hL1 hE (ha_of hδ (by linarith))
      ⟨(inv_le_one_of_one_le₀ hL1).trans hm1, by linarith⟩ hα hαinf
  · have ht0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hδt : Real.exp (-r) * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left ht0.le hδ1
    obtain ⟨hg1, hg2⟩ := infty_base_mem hm1 (le_max_right _ _) ht0.le hδ hδ1
    rw [infinityWeight_inv γ α z αinf r hx0]
    exact form_le (fun j => normPlus x / (‖x - z j‖ + Real.exp (-r) * ‖x‖)) (fun j => γ * α j)
      (normPlus x / (1 + Real.exp (-r) * ‖x‖)) (γ * αinf) hL1 hE (ha_of (mul_pos hδ ht0) (by linarith))
      ⟨(inv_anti₀ two_pos hL2).trans hg1, by linarith⟩ hα hαinf

/-- Far out the single-chart weight is at most a constant times the power at infinity. -/
theorem coulombCutoffWeight_le_exterior (partition : GMCChartPartition) (N : ℕ)
    {Zs E R0 : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hR0 : 2 * Zs + 2 ≤ R0)
    (hsuppf : ∀ x, partition.finiteWeight x ≠ 0 → ‖x‖ < R0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E → R0 ≤ ‖x‖ →
      coulombCutoffWeight partition γ α z αinf r x ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0) := by
  refine ⟨(5 / 2 : ℝ) ^ ((N : ℝ) * E) * 2 ^ E, by positivity, fun γ α z αinf r x hr hz hα hαinf hxR => ?_⟩
  have ht0 : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp ht0
  have hzj := norm_le_sum hz
  have hδ : 0 < Real.exp (-r) := Real.exp_pos _
  have hδ1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδt : Real.exp (-r) * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left ht0.le hδ1
  have hδt0 : 0 < Real.exp (-r) * ‖x‖ := mul_pos hδ ht0
  refine weight_le_of_charts partition γ α z αinf r hx0
    (fun h => absurd (hsuppf x h) (not_lt.2 hxR)) (fun _ => ?_)
  rw [infinityWeight_inv γ α z αinf r hx0, max_eq_right (by linarith : (1 : ℝ) ≤ ‖x‖),
    ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul' (prod_rpow_le Finset.univ (fun j => ‖x‖ / (‖x - z j‖ + Real.exp (-r) * ‖x‖))
    (fun j => γ * α j) (by norm_num) hE (fun j _ =>
      ext_quot (by linarith) ht0 (by linarith [norm_sub_norm_le x (z j), hzj j])
        (by linarith [norm_sub_le x (z j), hzj j])) fun j _ => hα j) ?_
  obtain ⟨hy1, hy2⟩ := infty_base_mem (m := ‖x‖) (by linarith) le_rfl ht0.le hδ hδ1
  have hy0 : 0 < ‖x‖ / (1 + Real.exp (-r) * ‖x‖) := lt_of_lt_of_le (by norm_num) hy1
  rw [coulombWeight_rpow_ofReal hy0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 (γ * αinf) with h0 | h0
  · rw [max_eq_left h0]
    exact (Real.rpow_le_rpow hy0.le hy2 h0).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) (Real.one_le_rpow one_le_two hE))
  · rw [max_eq_right h0, Real.rpow_zero, mul_one]
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hy1 h0).trans
      (by rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two ((neg_le_abs _).trans hαinf))

/-- On a fixed exterior disk the single-chart weight is bounded below. -/
theorem coulombCutoffWeight_ge_ball (partition : GMCChartPartition) (N : ℕ)
    {Zs E R0 : ℝ} (hZs : 0 ≤ Zs) (hR0 : 2 * Zs + 2 ≤ R0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      x ∈ Metric.ball (((R0 + 1 : ℝ)) : ℂ) (1 / 8) →
      ENNReal.ofReal c ≤ coulombCutoffWeight partition γ α z αinf r x := by
  refine ⟨(R0 + 2) ^ (-((N : ℝ) * E + E)), Real.rpow_pos_of_pos (by linarith) _,
    fun γ α z αinf r x hr hz hα hαinf hx => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖((R0 + 1 : ℝ) : ℂ)‖ = R0 + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 := norm_sub_norm_le x ((R0 + 1 : ℝ) : ℂ)
  have h2 := norm_sub_norm_le ((R0 + 1 : ℝ) : ℂ) x; rw [norm_sub_rev] at h2
  have ht1 : R0 + 7 / 8 < ‖x‖ := by linarith
  have ht2 : ‖x‖ < R0 + 9 / 8 := by linarith
  have ht0 : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp ht0
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  have hzj := norm_le_sum hz
  have hδ : 0 < Real.exp (-r) := Real.exp_pos _
  have hδ1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL : 1 ≤ R0 + 2 := by linarith
  have ha_of : ∀ {δ' : ℝ}, 0 < δ' → δ' ≤ ‖x‖ → ∀ j,
      (R0 + 2)⁻¹ ≤ ‖x‖ / (‖x - z j‖ + δ') ∧ ‖x‖ / (‖x - z j‖ + δ') ≤ R0 + 2 := fun hδ'0 hδ'1 j => by
    obtain ⟨q1, q2⟩ := ext_quot (Zs := Zs) (by linarith) ht0
      (by linarith [norm_sub_norm_le x (z j), hzj j]) (by linarith [norm_sub_le x (z j), hzj j])
    exact ⟨(inv_anti₀ (by norm_num) (by linarith : (5 / 2 : ℝ) ≤ R0 + 2)).trans q1, q2.trans (by linarith)⟩
  refine le_weight_of_charts partition γ α z αinf r hx0 ?_ ?_
  · unfold coulombCutoffFiniteWeight; rw [hnp]
    exact form_ge (fun j => ‖x‖ / (‖x - z j‖ + Real.exp (-r))) (fun j => γ * α j) ‖x‖ (γ * αinf) hL
      (ha_of hδ (by linarith)) ⟨(inv_le_one_of_one_le₀ hL).trans (by linarith), by linarith⟩ hα hαinf
  · rw [infinityWeight_inv γ α z αinf r hx0, hnp]
    obtain ⟨hg1, hg2⟩ := infty_base_mem (m := ‖x‖) (by linarith) le_rfl ht0.le hδ hδ1
    exact form_ge (fun j => ‖x‖ / (‖x - z j‖ + Real.exp (-r) * ‖x‖)) (fun j => γ * α j)
      (‖x‖ / (1 + Real.exp (-r) * ‖x‖)) (γ * αinf) hL
      (ha_of (mul_pos hδ ht0) (mul_le_of_le_one_left ht0.le hδ1))
      ⟨(inv_anti₀ two_pos (by linarith)).trans hg1, by linarith⟩ hα hαinf

end DOZZ.Proofs
