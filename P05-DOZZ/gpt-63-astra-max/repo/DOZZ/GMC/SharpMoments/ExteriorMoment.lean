/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CoulombCutoffLimit
public import DOZZ.GMC.SharpMoments.WeightedScale

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Pointwise bounds for the single-chart regularized Coulomb weight

Away from the origin both partition functions are at most one and add up to one, and the
inverted-chart weight at `x⁻¹` has a closed form in `x` with softened distances
`‖x - z k‖ + e^{-r} ‖x‖`. Near a root, in the bulk and in the exterior every base lies in a compact
subinterval of `(0, ∞)`, uniformly in the parameters, except the softened root factor; this gives
upper bounds in the three regions and a lower bound on a fixed exterior disk, with constants
depending only on the size of the parameters. -/

/-! ### Partition functions -/

/-- The single-chart weight is at most the sum of bounds for the two chart weights, each needed
only where the corresponding partition function does not vanish. -/
theorem coulombCutoffBound_weight_le (partition : GMCChartPartition) {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) {x : ℂ} (hx : x ≠ 0) {A B : ℝ≥0∞}
    (hf : partition.finiteWeight x ≠ 0 → coulombCutoffFiniteWeight γ α z αinf r x ≤ A)
    (hi : partition.infinityWeight x⁻¹ ≠ 0 →
      coulombCutoffInfinityWeight γ α z αinf r x⁻¹ ≤ B) :
    coulombCutoffWeight partition γ α z αinf r x ≤ A + B := by
  /- Away from the origin both partition functions are at most one. -/
  have partition_weights_le_one :
      (partition.finiteWeight x : ℝ≥0∞) ≤ 1 ∧ (partition.infinityWeight x⁻¹ : ℝ≥0∞) ≤ 1 := by
    have h : (partition.finiteWeight x : ℝ≥0∞) + partition.infinityWeight x⁻¹ = 1 := by
      exact_mod_cast partition.sum_one x hx
    exact ⟨le_of_le_of_eq le_self_add h, le_of_le_of_eq le_add_self h⟩
  obtain ⟨h1, h2⟩ := partition_weights_le_one
  refine add_le_add ?_ ?_
  · by_cases h0 : partition.finiteWeight x = 0
    · rw [h0, ENNReal.coe_zero, zero_mul]
      exact zero_le
    · exact (mul_le_mul' h1 (hf h0)).trans_eq (one_mul _)
  · by_cases h0 : partition.infinityWeight x⁻¹ = 0
    · rw [h0, ENNReal.coe_zero, zero_mul]
      exact zero_le
    · exact (mul_le_mul' h2 (hi h0)).trans_eq (one_mul _)

/-- A common lower bound for both chart weights is a lower bound for the single-chart weight. -/
theorem coulombCutoffBound_le_weight (partition : GMCChartPartition) {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) {x : ℂ} (hx : x ≠ 0) {c : ℝ≥0∞}
    (hf : c ≤ coulombCutoffFiniteWeight γ α z αinf r x)
    (hi : c ≤ coulombCutoffInfinityWeight γ α z αinf r x⁻¹) :
    c ≤ coulombCutoffWeight partition γ α z αinf r x := by
  refine le_of_eq_of_le (b := (partition.finiteWeight x + partition.infinityWeight x⁻¹) * c) ?_ ?_
  · conv_rhs => arg 1; equals 1 => exact_mod_cast partition.sum_one x hx
    rw [one_mul]
  exact le_of_eq_of_le (add_mul _ _ _) (add_le_add (mul_le_mul' le_rfl hf) (mul_le_mul' le_rfl hi))

/-! ### The inverted-chart weight in the original variable -/

/-- The inverted-chart root base in the original variable. -/
theorem coulombCutoffBound_inv_root_base {x z : ℂ} {δ : ℝ} (hx : x ≠ 0) :
    normPlus x⁻¹ / (‖1 - z * x⁻¹‖ + δ) = normPlus x / (‖x - z‖ + δ * ‖x‖) := by
  have hn := norm_pos_iff.mpr hx
  rw [normPlus_inv_identity hx]
  conv_lhs => arg 2; arg 1; equals ‖x - z‖ / ‖x‖ =>
    rw [← norm_div]
    congr 1
    field_simp
  rw [div_add' _ _ _ hn.ne', div_div_div_cancel_right₀ hn.ne']

/-- The inverted-chart base at infinity in the original variable. -/
theorem coulombCutoffBound_inv_infty_base {x : ℂ} {δ : ℝ} (hx : x ≠ 0) :
    normPlus x⁻¹ / (‖x⁻¹‖ + δ) = normPlus x / (1 + δ * ‖x‖) := by
  rw [normPlus_inv_identity hx]
  conv_lhs => arg 2; equals (1 + δ * ‖x‖) / ‖x‖ =>
    rw [norm_inv]
    field_simp
  rw [div_div_div_cancel_right₀ (norm_pos_iff.mpr hx).ne']

/-- The inverted-chart weight at `x⁻¹` in the original variable `x`. -/
theorem coulombCutoffBound_infinityWeight_inv {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) {x : ℂ} (hx : x ≠ 0) :
    coulombCutoffInfinityWeight γ α z αinf r x⁻¹ =
      (∏ k, ENNReal.rpow
          (ENNReal.ofReal (normPlus x / (‖x - z k‖ + Real.exp (-r) * ‖x‖))) (γ * α k)) *
        ENNReal.rpow (ENNReal.ofReal (normPlus x / (1 + Real.exp (-r) * ‖x‖))) (γ * αinf) := by
  unfold coulombCutoffInfinityWeight
  rw [coulombCutoffBound_inv_infty_base hx]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [coulombCutoffBound_inv_root_base hx]

/-! ### Products of powers with bounded bases and exponents -/

/-- A single power with base in `[L⁻¹, L]` and exponent of size at most `E`. -/
theorem coulombCutoffBound_rpow_le {L y e E : ℝ} (hL : 1 ≤ L) (hy1 : L⁻¹ ≤ y) (hy2 : y ≤ L)
    (he : |e| ≤ E) : ENNReal.rpow (ENNReal.ofReal y) e ≤ ENNReal.ofReal (L ^ E) :=
  (ennreal_rpow_ofReal_le_of_mem_Icc hL hy1 hy2 e).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL he))

/-- A product over a subset of `Fin N` of powers with bases in `[L⁻¹, L]`. -/
theorem coulombCutoffBound_prod_le {N : ℕ} (s : Finset (Fin N)) (a e : Fin N → ℝ) {L E : ℝ}
    (hL : 1 ≤ L) (hE : 0 ≤ E) (h : ∀ j ∈ s, L⁻¹ ≤ a j ∧ a j ≤ L)
    (he : ∀ j ∈ s, |e j| ≤ E) :
    ∏ j ∈ s, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) ≤
      ENNReal.ofReal (L ^ (N * E)) := by
  refine (coulombWeight_prod_le s a e hL h).trans (ENNReal.ofReal_le_ofReal ?_)
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  refine le_trans (Finset.sum_le_sum he) ?_
  simp
  refine mul_le_mul_of_nonneg_right ?_ hE
  exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)

/-- A product of bounded powers times the factor at infinity: upper bound. -/
theorem coulombCutoffBound_form_le {N : ℕ} (a e : Fin N → ℝ) (g eg : ℝ) {L E : ℝ} (hL : 1 ≤ L)
    (hE : 0 ≤ E) (ha : ∀ j, L⁻¹ ≤ a j ∧ a j ≤ L) (hg : L⁻¹ ≤ g ∧ g ≤ L)
    (he : ∀ j, |e j| ≤ E) (heg : |eg| ≤ E) :
    (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg ≤
      ENNReal.ofReal (L ^ (N * E + E)) := by
  exact (coulombWeight_ofReal_rpow_mul (lt_of_lt_of_le one_pos hL) _ _).symm ▸ mul_le_mul' (coulombCutoffBound_prod_le Finset.univ a e hL hE (fun j _ => ha j)
    fun j _ => he j) (coulombCutoffBound_rpow_le hL hg.1 hg.2 heg)

/-- A product of bounded powers times the factor at infinity: lower bound. -/
theorem coulombCutoffBound_form_ge {N : ℕ} (a e : Fin N → ℝ) (g eg : ℝ) {L E : ℝ} (hL : 1 ≤ L)
    (ha : ∀ j, L⁻¹ ≤ a j ∧ a j ≤ L) (hg : L⁻¹ ≤ g ∧ g ≤ L)
    (he : ∀ j, |e j| ≤ E) (heg : |eg| ≤ E) :
    ENNReal.ofReal (L ^ (-(N * E + E))) ≤
      (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg := by
  /- A product over `Fin N` of powers with bases in `[L⁻¹, L]`: lower bound. -/
  have coulombCutoffBound_prod_ge :
      ENNReal.ofReal (L ^ (-(N * E))) ≤
        ∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (coulombWeight_prod_ge Finset.univ a e hL fun j _ => ha j)
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    rw [neg_le_neg_iff]
    refine le_of_le_of_eq (Finset.sum_le_sum fun j _ => he j) ?_
    simp
  refine le_of_eq_of_le ?_ (mul_le_mul' (coulombCutoffBound_prod_ge)
    ((ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg heg))).trans
      (ennreal_ofReal_le_rpow_ofReal_of_mem_Icc hL hg.1 hg.2 eg)))
  rw [coulombWeight_ofReal_rpow_mul (lt_of_lt_of_le one_pos hL), neg_add]

/-- A product of bounded powers times the factor at infinity, with one root factor singled out:
the root factor contributes the softened root singularity. -/
theorem coulombCutoffBound_rootForm_le {N : ℕ} (a e : Fin N → ℝ) (c D g eg : ℝ) (k : Fin N)
    {L E : ℝ} (hL : 1 ≤ L) (hE : 0 ≤ E) (hD : 0 < D) (hak : a k = c / D)
    (hc : L⁻¹ ≤ c ∧ c ≤ L) (hg : L⁻¹ ≤ g ∧ g ≤ L)
    (ha : ∀ j, j ≠ k → L⁻¹ ≤ a j ∧ a j ≤ L) (he : ∀ j, |e j| ≤ E) (heg : |eg| ≤ E) :
    (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg ≤
      ENNReal.ofReal (L ^ (N * E + E + E)) * ENNReal.rpow (ENNReal.ofReal D) (-e k) := by
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hcpos := lt_of_lt_of_le (inv_pos.mpr hLpos) hc.1
  have hP : ∏ j ∈ Finset.univ.erase k, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) ≤
      ENNReal.ofReal (L ^ (N * E)) :=
    coulombCutoffBound_prod_le _ a e hL hE
      (fun j hj => ha j (Finset.ne_of_mem_erase hj)) fun j _ => he j
  have hC := coulombCutoffBound_rpow_le hL hc.1 hc.2 (he k)
  have hG := coulombCutoffBound_rpow_le hL hg.1 hg.2 heg
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hak,
    coulombWeight_rpow_ofReal_div hcpos hD]
  generalize ENNReal.rpow (ENNReal.ofReal D) (-e k) = R
  calc _ = (ENNReal.rpow (ENNReal.ofReal c) (e k) *
          (∏ j ∈ Finset.univ.erase k, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) *
            ENNReal.rpow (ENNReal.ofReal g) eg) * R := by ring
    _ ≤ (ENNReal.ofReal (L ^ E) * ENNReal.ofReal (L ^ (N * E)) *
          ENNReal.ofReal (L ^ E)) * R := by gcongr
    _ = (ENNReal.ofReal (L ^ (N * E)) * ENNReal.ofReal (L ^ E) *
          ENNReal.ofReal (L ^ E)) * R := by ac_rfl
  rw [coulombWeight_ofReal_rpow_mul hLpos, coulombWeight_ofReal_rpow_mul hLpos]

/-! ### Elementary real inequalities -/

/-- The softening `e^{-r}` for `r ≥ 0` lies in `(0, 1]`. -/
theorem coulombCutoffBound_exp_neg_mem {r : ℝ} (hr : 0 ≤ r) :
    0 < Real.exp (-r) ∧ Real.exp (-r) ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)⟩

/-- Each root has norm at most the sum of the norms. -/
theorem coulombCutoffBound_norm_le {N : ℕ} {z : Fin N → ℂ} {Zs : ℝ} (hz : ∑ j, ‖z j‖ ≤ Zs)
    (j : Fin N) : ‖z j‖ ≤ Zs :=
  (Finset.single_le_sum (f := fun i => ‖z i‖) (fun i _ => norm_nonneg (z i))
    (Finset.mem_univ j)).trans hz

/-- A point near the root `z k` is at distance between `ρs` and `2 Zs + 1` from every other
root. -/
theorem coulombCutoffBound_root_dist {Zs ρs : ℝ} {x zj zk : ℂ} (hzj : ‖zj‖ ≤ Zs)
    (hsep : 2 * ρs ≤ ‖zj - zk‖) (hd : ‖x - zk‖ < ρs) (hzk : ‖zk‖ ≤ Zs) (hρs1 : ρs ≤ 1) :
    ρs ≤ ‖x - zj‖ ∧ ‖x - zj‖ ≤ 2 * Zs + 1 := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub zj x zk
  rw [norm_sub_rev zj x] at h1
  have h2 := norm_sub_le x zj
  have h3 := norm_sub_norm_le x zk
  grind

/-- The root factor: the power of the softened distance is the singular power. -/
theorem coulombCutoffBound_root_rpow {D : ℝ} (hD : 0 < D) (γ a : ℝ) :
    ENNReal.rpow (ENNReal.ofReal D) (-(γ * a)) = ENNReal.ofReal (D ^ (-γ * a)) := by
  rw [coulombWeight_rpow_ofReal hD, neg_mul]

/-- A point `y ≥ 1` below `L ≥ 1` lies in `[L⁻¹, L]`. -/
theorem coulombCutoffBound_mem_of_one_le {L y : ℝ} (hL : 1 ≤ L) (hy1 : 1 ≤ y) (hyL : y ≤ L) :
    L⁻¹ ≤ y ∧ y ≤ L :=
  ⟨(inv_le_one_of_one_le₀ hL).trans hy1, hyL⟩

/-- Enlarging `L` enlarges the interval `[L⁻¹, L]`. -/
theorem coulombCutoffBound_mem_mono {L L' y : ℝ} (hL : 0 < L) (hLL' : L ≤ L')
    (h : L⁻¹ ≤ y ∧ y ≤ L) : L'⁻¹ ≤ y ∧ y ≤ L' :=
  ⟨(inv_anti₀ hL hLL').trans h.1, h.2.trans hLL'⟩

/-- The base at infinity of the inverted chart lies between `1/2` and `normPlus`. -/
theorem coulombCutoffBound_infty_base_mem {t m δ : ℝ} (hm1 : 1 ≤ m) (htm : t ≤ m) (ht0 : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 2⁻¹ ≤ m / (1 + δ * t) ∧ m / (1 + δ * t) ≤ m := by
  have hδt := mul_le_of_le_one_left ht0 hδ1
  have hδt0 := mul_nonneg hδ.le ht0
  have hpos : 0 < 1 + δ * t := by linarith
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    bound

/-- The numerator constant of the root factor in the inverted chart. -/
theorem coulombCutoffBound_root_numer {m t d δ M Ri : ℝ} (hm1 : 1 ≤ m) (htm : t ≤ m)
    (hmM : m ≤ M) (hd : 0 ≤ d) (hδ : 0 < δ) (hRi : 1 ≤ Ri) (ht : Ri⁻¹ ≤ t) :
    1 ≤ m * (d + δ) / (d + δ * t) ∧ m * (d + δ) / (d + δ * t) ≤ M * Ri := by
  have hRipos := lt_of_lt_of_le one_pos hRi
  have ht0 := lt_of_lt_of_le (inv_pos.mpr hRipos) ht
  have hpos : 0 < d + δ * t := by positivity
  have hRit := le_of_eq_of_le (mul_inv_cancel₀ hRipos.ne').symm (mul_le_mul_of_nonneg_left ht hRipos.le)
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    have h1 : d + δ ≤ Ri * (d + δ * t) := by
      nlinarith
    nlinarith

/-- Quotient bounds for the exterior: `t` against a point within `Zs` of `t` and `2 t + Zs`. -/
theorem coulombCutoffBound_ext_quot {t v Zs : ℝ} (ht : 2 * Zs ≤ t) (ht0 : 0 < t)
    (hv1 : t - Zs ≤ v) (hv2 : v ≤ 2 * t + Zs) :
    (5 / 2)⁻¹ ≤ t / v ∧ t / v ≤ 5 / 2 := by
  have hv : 0 < v := by linarith
  constructor
  · rw [le_div_iff₀ hv]
    conv_lhs => lhs; norm_num
    linarith
  · rw [div_le_iff₀ hv]
    linarith

/-- The factor at infinity of the inverted chart in the exterior. -/
theorem coulombCutoffBound_exterior_last {t δ e E : ℝ} (ht : 1 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : |e| ≤ E) :
    ENNReal.rpow (ENNReal.ofReal (t / (1 + δ * t))) e ≤
      ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (t ^ max e 0) := by
  have ht0 := lt_of_lt_of_le one_pos ht
  obtain ⟨hy1, hy2⟩ := coulombCutoffBound_infty_base_mem ht le_rfl ht0.le hδ hδ1
  have hy0 :=
    lt_of_lt_of_le (inv_pos.mpr two_pos) hy1
  rw [coulombWeight_rpow_ofReal hy0, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two E)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 e with he0 | he0
  · rw [max_eq_left he0]
    refine le_trans (Real.rpow_le_rpow hy0.le hy2 he0) ?_
    exact le_of_eq_of_le (one_mul _).symm (mul_le_mul_of_nonneg_right (Real.one_le_rpow one_le_two ((abs_nonneg e).trans he)) (Real.rpow_nonneg ht0.le e))
  · rw [max_eq_right he0, Real.rpow_zero, mul_one]
    refine le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hy1 he0) ?_
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two
      ((neg_le_abs e).trans he))
    rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]

/-! ### Near a finite root -/

/-- The finite-chart weight near a root. -/
theorem coulombCutoffBound_finite_root {N : ℕ} {Zs E ρs L : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E)
    (hρs : 0 < ρs) (hρs1 : ρs ≤ 1) (hLρ : Zs + 1 ≤ L * ρs) (hL2 : 2 * Zs + 2 ≤ L)
    {γ : ℝ} {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf r : ℝ} {k : Fin N} {x : ℂ}
    (hr : 0 ≤ r) (hz : ∑ j, ‖z j‖ ≤ Zs) (hα : ∀ j, |γ * α j| ≤ E) (hαinf : |γ * αinf| ≤ E)
    (hsep : ∀ j, j ≠ k → 2 * ρs ≤ ‖z j - z k‖) (hx : x ∈ Metric.ball (z k) ρs) :
    coulombCutoffFiniteWeight γ α z αinf r x ≤
      ENNReal.ofReal (L ^ (N * E + E + E)) *
        ENNReal.ofReal ((‖x - z k‖ + Real.exp (-r)) ^ (-γ * α k)) := by
  have hzj := coulombCutoffBound_norm_le hz
  have hd : ‖x - z k‖ < ρs := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  have ht : ‖x‖ ≤ Zs + 1 := by
    have h1 := norm_sub_norm_le x (z k)
    linarith only [h1, hd, hρs1, hzj k]
  have hm1 : 1 ≤ normPlus x := le_max_left _ _
  have hmM : normPlus x ≤ Zs + 1 := max_le (by linarith) ht
  obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
  have hL1 : 1 ≤ L := by linarith
  have hDk : 0 < ‖x - z k‖ + Real.exp (-r) := by positivity
  have hc :=
    coulombCutoffBound_mem_of_one_le hL1 hm1 (by linarith)
  unfold coulombCutoffFiniteWeight
  rw [← coulombCutoffBound_root_rpow hDk γ (α k)]
  exact coulombCutoffBound_rootForm_le _
    _ _ _ _ _ k hL1 hE
    hDk rfl hc hc (by
      intro j hj
      obtain ⟨h1, h3⟩ := coulombCutoffBound_root_dist (hzj j) (hsep j hj) hd (hzj k) hρs1
      exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM (by linarith)
        (by linarith) hLρ hL2) hα hαinf

/-- The inverted-chart weight near a root, where the inverted partition function is supported. -/
theorem coulombCutoffBound_infinity_root {N : ℕ} {Zs E ρs Ri L : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E)
    (hρs : 0 < ρs) (hρs1 : ρs ≤ 1) (hRi : 1 ≤ Ri) (hLρ : Zs + 1 ≤ L * ρs)
    (hL3 : 3 * Zs + 3 ≤ L) (hLRi : (Zs + 1) * Ri ≤ L)
    {γ : ℝ} {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf r : ℝ} {k : Fin N} {x : ℂ}
    (hr : 0 ≤ r) (hz : ∑ j, ‖z j‖ ≤ Zs) (hα : ∀ j, |γ * α j| ≤ E) (hαinf : |γ * αinf| ≤ E)
    (hsep : ∀ j, j ≠ k → 2 * ρs ≤ ‖z j - z k‖) (hx : x ∈ Metric.ball (z k) ρs)
    (hxRi : Ri⁻¹ ≤ ‖x‖) :
    coulombCutoffInfinityWeight γ α z αinf r x⁻¹ ≤
      ENNReal.ofReal (L ^ ((N : ℝ) * E + E + E)) *
        ENNReal.ofReal ((‖x - z k‖ + Real.exp (-r)) ^ (-γ * α k)) := by
  have hRipos := lt_of_lt_of_le one_pos hRi
  have ht0 := lt_of_lt_of_le (inv_pos.mpr hRipos) hxRi
  have hzj := coulombCutoffBound_norm_le hz
  have hd : ‖x - z k‖ < ρs := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  have ht : ‖x‖ ≤ Zs + 1 := by
    have h1 := norm_sub_norm_le x (z k)
    linarith only [h1, hd, hρs1, hzj k]
  have hm1 : 1 ≤ normPlus x := le_max_left _ _
  have htm : ‖x‖ ≤ normPlus x := le_max_right _ _
  have hmM : normPlus x ≤ Zs + 1 := max_le (by linarith) ht
  obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
  have hδt := mul_le_of_le_one_left ht0.le hδ1
  have hδt0 := mul_pos hδ ht0
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hDk : 0 < ‖x - z k‖ + Real.exp (-r) := by positivity
  obtain ⟨hc1, hc2⟩ := coulombCutoffBound_root_numer (d := ‖x - z k‖)
    hm1 htm hmM (norm_nonneg _) hδ hRi hxRi
  obtain ⟨hg1, hg2⟩ := coulombCutoffBound_infty_base_mem
    (δ := Real.exp (-r)) hm1 htm ht0.le hδ hδ1
  rw [coulombCutoffBound_infinityWeight_inv γ α z αinf r (norm_pos_iff.mp ht0), ← coulombCutoffBound_root_rpow hDk γ (α k)]
  exact coulombCutoffBound_rootForm_le
    _ _
    _
    _ _ _ k hL1 hE
    hDk (by grind) (coulombCutoffBound_mem_of_one_le hL1 hc1 (hc2.trans hLRi)) ⟨(inv_anti₀ two_pos hL2).trans hg1, hg2.trans (hmM.trans (by linarith))⟩ (by
      intro j hj
      obtain ⟨h1, h3⟩ := coulombCutoffBound_root_dist (hzj j) (hsep j hj) hd (hzj k) hρs1
      exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM (by linarith)
        (by linarith) hLρ hL3) hα hαinf

/-! ### The bulk -/

/-- The finite-chart weight is bounded in the bulk. -/
theorem coulombCutoffBound_finite_bulk {N : ℕ} {Zs E ρs R0 L : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E)
    (hρs : 0 < ρs) (hρs1 : ρs ≤ 1) (hR0 : 0 ≤ R0) (hLρ : 1 + R0 ≤ L * ρs)
    (hLB : 2 * R0 + Zs + 2 ≤ L) {γ : ℝ} {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf r : ℝ} {x : ℂ}
    (hr : 0 ≤ r) (hz : ∑ j, ‖z j‖ ≤ Zs) (hα : ∀ j, |γ * α j| ≤ E) (hαinf : |γ * αinf| ≤ E)
    (hxR : ‖x‖ ≤ R0) (hxz : ∀ k, ρs ≤ ‖x - z k‖) :
    coulombCutoffFiniteWeight γ α z αinf r x ≤ ENNReal.ofReal (L ^ (N * E + E)) := by
  have hzj := coulombCutoffBound_norm_le hz
  have hm1 : 1 ≤ normPlus x := le_max_left _ _
  have hmM : normPlus x ≤ 1 + R0 := max_le (by linarith) (by linarith)
  obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  exact coulombCutoffBound_form_le _
    _ _ _ hL1 hE (by
      intro j
      have h3 : ‖x - z j‖ ≤ R0 + Zs := by
        have := norm_sub_le x (z j)
        linarith only [this, hxR, hzj j]
      exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM (by grind)
        (by linarith) hLρ hLB) (coulombCutoffBound_mem_of_one_le hL1 hm1 (hmM.trans (hLρ.trans (mul_le_of_le_one_right hLpos.le hρs1)))) hα hαinf

/-- The inverted-chart weight is bounded in the bulk. -/
theorem coulombCutoffBound_infinity_bulk {N : ℕ} {Zs E ρs R0 L : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E)
    (hρs : 0 < ρs) (hρs1 : ρs ≤ 1) (hLρ : 1 + R0 ≤ L * ρs) (hLB : 2 * R0 + Zs + 2 ≤ L)
    {γ : ℝ} {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf r : ℝ} {x : ℂ}
    (hr : 0 ≤ r) (hz : ∑ j, ‖z j‖ ≤ Zs) (hα : ∀ j, |γ * α j| ≤ E) (hαinf : |γ * αinf| ≤ E)
    (hxR : ‖x‖ ≤ R0) (hxz : ∀ k, ρs ≤ ‖x - z k‖) (hx0 : x ≠ 0) :
    coulombCutoffInfinityWeight γ α z αinf r x⁻¹ ≤ ENNReal.ofReal (L ^ (N * E + E)) := by
  have hzj := coulombCutoffBound_norm_le hz
  have ht0 := norm_pos_iff.mpr hx0
  have hm1 : 1 ≤ normPlus x := le_max_left _ _
  have hmM : normPlus x ≤ 1 + R0 := max_le (by linarith) (by linarith)
  obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
  have hδt := mul_le_of_le_one_left ht0.le hδ1
  have hδt0 := mul_pos hδ ht0
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨hg1, hg2⟩ := coulombCutoffBound_infty_base_mem
    hm1 (le_max_right _ _) ht0.le hδ hδ1
  rw [coulombCutoffBound_infinityWeight_inv γ α z αinf r hx0]
  exact coulombCutoffBound_form_le
    _ _
    _ _ hL1 hE (by
      intro j
      have h3 : ‖x - z j‖ ≤ R0 + Zs := by
        have := norm_sub_le x (z j)
        linarith only [this, hxR, hzj j]
      exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM (by grind)
        (by linarith) hLρ hLB) ⟨(inv_anti₀ two_pos hL2).trans hg1, hg2.trans (hmM.trans (hLρ.trans (mul_le_of_le_one_right hLpos.le hρs1)))⟩ hα hαinf

/-! ### The exterior -/

/-- The inverted-chart weight in the exterior is at most a constant times the power at infinity. -/
theorem coulombCutoffBound_infinity_exterior {N : ℕ} {Zs E R0 : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E)
    (hR0 : 2 * Zs + 2 ≤ R0) {γ : ℝ} {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf r : ℝ} {x : ℂ}
    (hr : 0 ≤ r) (hz : ∑ j, ‖z j‖ ≤ Zs) (hα : ∀ j, |γ * α j| ≤ E) (hαinf : |γ * αinf| ≤ E)
    (hxR : R0 ≤ ‖x‖) :
    coulombCutoffInfinityWeight γ α z αinf r x⁻¹ ≤
      ENNReal.ofReal ((5 / 2) ^ (N * E)) *
        (ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0)) := by
  have hzj := coulombCutoffBound_norm_le hz
  have ht0 : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp ht0
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
  have hδt := mul_le_of_le_one_left ht0.le hδ1
  have hδt0 := mul_pos hδ ht0
  have ha : ∀ j, ((5 / 2 : ℝ))⁻¹ ≤ ‖x‖ / (‖x - z j‖ + Real.exp (-r) * ‖x‖) ∧
      ‖x‖ / (‖x - z j‖ + Real.exp (-r) * ‖x‖) ≤ 5 / 2 := by
    intro j
    have h1 := norm_sub_norm_le x (z j)
    have h2 := norm_sub_le x (z j)
    exact coulombCutoffBound_ext_quot (Zs := Zs) (by linarith) ht0
      (by grind)
      (by grind)
  rw [coulombCutoffBound_infinityWeight_inv γ α z αinf r hx0, hnp]
  exact mul_le_mul' (coulombCutoffBound_prod_le Finset.univ
    _ _
    (by norm_num) hE (fun j _ => ha j) fun j _ => hα j)
    (coulombCutoffBound_exterior_last (by linarith) hδ hδ1 hαinf)

/-! ### The fixed exterior disk -/

/-- The norm on the fixed exterior disk. -/
theorem coulombCutoffBound_ball_norm {R0 : ℝ} (hR0 : 0 ≤ R0) {x : ℂ}
    (hx : x ∈ Metric.ball (((R0 + 1 : ℝ)) : ℂ) (1 / 8)) :
    R0 + 7 / 8 < ‖x‖ ∧ ‖x‖ < R0 + 9 / 8 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 := norm_sub_norm_le x (((R0 + 1 : ℝ)) : ℂ)
  have h2 := norm_sub_norm_le (((R0 + 1 : ℝ)) : ℂ) x
  have h3 : ‖(((R0 + 1 : ℝ)) : ℂ)‖ = R0 + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [norm_sub_rev] at h2
  grind

/-- The finite-chart weight on the fixed exterior disk is bounded below. -/
theorem coulombCutoffBound_finite_ball {N : ℕ} {Zs E R0 : ℝ} (hZs : 0 ≤ Zs)
    (hR0 : 2 * Zs + 2 ≤ R0) {γ : ℝ} {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf r : ℝ} {x : ℂ}
    (hr : 0 ≤ r) (hz : ∑ j, ‖z j‖ ≤ Zs) (hα : ∀ j, |γ * α j| ≤ E) (hαinf : |γ * αinf| ≤ E)
    (hx : x ∈ Metric.ball (((R0 + 1 : ℝ)) : ℂ) (1 / 8)) :
    ENNReal.ofReal ((R0 + 2) ^ (-(N * E + E))) ≤
      coulombCutoffFiniteWeight γ α z αinf r x := by
  have hzj := coulombCutoffBound_norm_le hz
  obtain ⟨ht1, ht2⟩ := coulombCutoffBound_ball_norm (by linarith) hx
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
  have hL : 1 ≤ R0 + 2 := by linarith
  unfold coulombCutoffFiniteWeight
  rw [hnp]
  exact coulombCutoffBound_form_ge _
    _ ‖x‖ (γ * αinf) hL (by
      intro j
      have h1 := norm_sub_norm_le x (z j)
      have h2 := norm_sub_le x (z j)
      exact coulombCutoffBound_mem_mono two_pos (by linarith)
        (coulombWeight_exterior_quot_bounds (w := Zs + 1) (by linarith)
          (by linarith)
          (by grind)
          (by grind))) (coulombCutoffBound_mem_of_one_le hL (by linarith)
      (by linarith)) hα hαinf

/-- The inverted-chart weight on the fixed exterior disk is bounded below. -/
theorem coulombCutoffBound_infinity_ball {N : ℕ} {Zs E R0 : ℝ} (hZs : 0 ≤ Zs)
    (hR0 : 2 * Zs + 2 ≤ R0) {γ : ℝ} {α : Fin N → ℝ} {z : Fin N → ℂ} {αinf r : ℝ} {x : ℂ}
    (hr : 0 ≤ r) (hz : ∑ j, ‖z j‖ ≤ Zs) (hα : ∀ j, |γ * α j| ≤ E) (hαinf : |γ * αinf| ≤ E)
    (hx : x ∈ Metric.ball (((R0 + 1 : ℝ)) : ℂ) (1 / 8)) :
    ENNReal.ofReal ((R0 + 2) ^ (-(N * E + E))) ≤
      coulombCutoffInfinityWeight γ α z αinf r x⁻¹ := by
  have hzj := coulombCutoffBound_norm_le hz
  obtain ⟨ht1, ht2⟩ := coulombCutoffBound_ball_norm (by linarith) hx
  have ht0 : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp ht0
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
  have hδt := mul_le_of_le_one_left ht0.le hδ1
  have hδt0 := mul_pos hδ ht0
  rw [coulombCutoffBound_infinityWeight_inv γ α z αinf r hx0, hnp]
  refine coulombCutoffBound_form_ge _
    _ (‖x‖ / (1 + Real.exp (-r) * ‖x‖)) (γ * αinf) ?_ (by
      intro j
      have h1 := norm_sub_norm_le x (z j)
      have h2 := norm_sub_le x (z j)
      exact coulombCutoffBound_mem_mono (by norm_num) (by linarith)
        (coulombCutoffBound_ext_quot (Zs := Zs) (by linarith) ht0
          (by grind)
          (by grind))) (by
      obtain ⟨hg1, hg2⟩ := coulombCutoffBound_infty_base_mem
        (by linarith) le_rfl ht0.le hδ hδ1
      exact ⟨(inv_anti₀ two_pos (by linarith)).trans hg1,
        hg2.trans (by linarith)⟩) hα hαinf
  linarith

/-! ### The pointwise bounds -/

/-- On the support of the inverted partition function, a bound on `‖x⁻¹‖` is a lower bound on
`‖x‖`. -/
theorem coulombCutoffBound_le_norm_of_inv {x : ℂ} {Ri : ℝ} (hRi : 0 < Ri) (hx : x ≠ 0)
    (h : ‖x⁻¹‖ ≤ Ri) : Ri⁻¹ ≤ ‖x‖ := by
  rw [norm_inv] at h
  exact (inv_le_comm₀ (norm_pos_iff.mpr hx) hRi).1 h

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
  /- The scale `L` used near a finite root. -/
  have coulombCutoffBound_root_const : ∃ L : ℝ, Zs + 1 ≤ L * ρs ∧ 3 * Zs + 3 ≤ L ∧ (Zs + 1) * Ri ≤ L := by
    refine ⟨(3 * Zs + 3) * Ri / ρs, ?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hρs.ne']
      linarith only [mul_nonneg hZs (sub_nonneg.2 hRi), hZs, hRi]
    · rw [le_div_iff₀ hρs]
      bound
    · rw [le_div_iff₀ hρs]
      have hZ1 : 0 ≤ Zs + 1 := by linarith
      have hRi0 : 0 ≤ Ri := by linarith
      linarith only [mul_nonneg hZ1 hRi0, mul_nonneg (mul_nonneg hZ1 hRi0) (sub_nonneg.2 hρs1)]
  obtain ⟨L, hLρ, hL3, hLRi⟩ := coulombCutoffBound_root_const
  have hLpos : 0 < L := by linarith
  refine ⟨L ^ (N * E + E + E) + L ^ (N * E + E + E), by positivity, ?_⟩
  intro γ α z αinf r k x hr hz hα hαinf hsep hx hx0
  have key := coulombCutoffBound_weight_le partition γ α z αinf r hx0
   
   
    (fun _ => coulombCutoffBound_finite_root hZs hE hρs hρs1 hLρ (by linarith) hr
      hz hα hαinf hsep hx)
    (fun h => coulombCutoffBound_infinity_root hZs hE hρs hρs1 hRi hLρ hL3 hLRi hr hz hα hαinf
      hsep hx (coulombCutoffBound_le_norm_of_inv (lt_of_lt_of_le one_pos hRi) hx0 (hsupp _ h)))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)] at key
  exact key

/-- Away from the roots, on a bounded set, the single-chart weight is bounded. -/
theorem coulombCutoffWeight_le_bulk (partition : GMCChartPartition) (N : ℕ)
    {Zs E ρs R0 : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hρs : 0 < ρs) (hρs1 : ρs ≤ 1)
    (hR0 : 0 ≤ R0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      ‖x‖ ≤ R0 → (∀ k, ρs ≤ ‖x - z k‖) → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤ ENNReal.ofReal C := by
  /- The scale `L` used in the bulk. -/
  have coulombCutoffBound_bulk_const : ∃ L : ℝ, 1 + R0 ≤ L * ρs ∧ 2 * R0 + Zs + 2 ≤ L := by
    refine ⟨(2 * R0 + Zs + 2) / ρs, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hρs.ne']
      linarith
    · rw [le_div_iff₀ hρs]
      bound
  obtain ⟨L, hLρ, hLB⟩ := coulombCutoffBound_bulk_const
  have hLpos : 0 < L := by linarith
  refine ⟨L ^ (N * E + E) + L ^ (N * E + E), by positivity, ?_⟩
  intro γ α z αinf r x hr hz hα hαinf hxR hxz hx0
  have key := coulombCutoffBound_weight_le partition γ α z αinf r hx0
   
    (fun _ => coulombCutoffBound_finite_bulk hZs hE hρs hρs1 hR0 hLρ hLB hr hz hα hαinf hxR hxz)
    (fun _ => coulombCutoffBound_infinity_bulk hZs hE hρs hρs1 hLρ hLB hr hz hα hαinf hxR hxz
      hx0)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at key
  exact key

/-- Far out the single-chart weight is at most a constant times the power at infinity. -/
theorem coulombCutoffWeight_le_exterior (partition : GMCChartPartition) (N : ℕ)
    {Zs E R0 : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hR0 : 2 * Zs + 2 ≤ R0)
    (hsuppf : ∀ x, partition.finiteWeight x ≠ 0 → ‖x‖ < R0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E → R0 ≤ ‖x‖ →
      coulombCutoffWeight partition γ α z αinf r x ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0) := by
  refine ⟨(5 / 2 : ℝ) ^ ((N : ℝ) * E) * 2 ^ E, by positivity, ?_⟩
  intro γ α z αinf r x hr hz hα hαinf hxR
  have key := coulombCutoffBound_weight_le partition γ α z αinf r (norm_pos_iff.mp (by linarith)) (A := 0)
    (B := ENNReal.ofReal ((5 / 2) ^ ((N : ℝ) * E)) *
      (ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0)))
    (fun h => absurd (hsuppf x h) (not_lt.2 hxR))
    (fun _ => coulombCutoffBound_infinity_exterior hZs hE hR0 hr hz hα hαinf hxR)
  rw [zero_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at key
  exact key

/-- On a fixed exterior disk the single-chart weight is bounded below. -/
theorem coulombCutoffWeight_ge_ball (partition : GMCChartPartition) (N : ℕ)
    {Zs E R0 : ℝ} (hZs : 0 ≤ Zs) (hR0 : 2 * Zs + 2 ≤ R0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      x ∈ Metric.ball (((R0 + 1 : ℝ)) : ℂ) (1 / 8) →
      ENNReal.ofReal c ≤ coulombCutoffWeight partition γ α z αinf r x := by
  refine ⟨(R0 + 2) ^ (-(N * E + E)), Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  intro γ α z αinf r x hr hz hα hαinf hx
  obtain ⟨ht1, -⟩ := coulombCutoffBound_ball_norm (by linarith) hx
  exact coulombCutoffBound_le_weight partition γ α z αinf r (norm_pos_iff.mp (by linarith))
    (coulombCutoffBound_finite_ball hZs hR0 hr hz hα hαinf hx)
    (coulombCutoffBound_infinity_ball hZs hR0 hr hz hα hαinf hx)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Exact scaling of cutoff chaos outside the unit disk

Outside the unit disk the equator kernel gains `log c` under the dilation `x ↦ c x` with `c ≥ 1`,
and so does the covariance of circle averages whose circles stay outside the unit disk, with the
cutoff shifted by `log c`. Comparing the dilated cutoff field with the shifted cutoff field plus
an independent Gaussian scalar of variance `log c`, the two covariances agree, so Kahane's
inequalities in both directions give an exact identity for every moment of exterior cutoff
masses. -/

/-- Outside the unit disk the regular part of the circle potential gains `log c` under a
dilation by `c ≥ 1`. -/
theorem circleLogPotential_pin_scale_of_outside {c : ℝ} (hc : 1 ≤ c) {x : ℂ} {r : ℝ}
    (hout : 1 + Real.exp (-r) ≤ ‖x‖) :
    circleLogPotential ‖c * x‖₊ ⟨Real.exp (-(r - Real.log c)), Real.exp_pos _⟩
        ⟨1, by norm_num⟩ =
      Real.log c + circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  have hc0 : 0 < c := by linarith
  have hlogc := continuous_log_normPlus
  rw [← integral_log_normPlus_circleMeasure_eq_closed, ← integral_log_normPlus_circleMeasure_eq_closed,
    circleMeasure_scale hc0 x r,
    integral_map (by fun_prop : Measurable fun z : ℂ => (c : ℂ) * z).aemeasurable
      hlogc.measurable.aestronglyMeasurable]
  have hae : (fun z => Real.log (normPlus (c * z))) =ᵐ[circleMeasure x r]
      fun z => Real.log c + Real.log (normPlus z) := by
    filter_upwards [ae_mem_sphere_circleMeasure x r] with z hz
    rw [mem_sphere_iff_norm] at hz
    have hz1 : 1 ≤ ‖z‖ := by
      have := norm_sub_norm_le x z
      rw [norm_sub_rev] at this
      linarith
    have hnz : normPlus z = ‖z‖ := max_eq_right hz1
    conv_lhs => arg 1; equals c * ‖z‖ =>
      rw [normPlus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      exact max_eq_right (by nlinarith)
    rw [hnz, Real.log_mul hc0.ne' (by linarith)]
  have hint :=
    integrable_circleMeasure_of_circleIntegrable x r hlogc.measurable
      hlogc.continuousOn.circleIntegrable'
  have := circleMeasure_isProbability x r
  rw [integral_congr_ae hae, integral_add (integrable_const _) hint, integral_const,
    probReal_univ, one_smul]

/-- Outside the unit disk a common dilation by `c ≥ 1`, with the cutoffs shifted by `log c`,
adds `log c` to the covariance of two circle averages. -/
theorem circleField_covariance_exterior_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {c : ℝ} (hc : 1 ≤ c) (x y : ℂ)
    (r s : ℝ) (hx : 1 + Real.exp (-r) ≤ ‖x‖) (hy : 1 + Real.exp (-s) ≤ ‖y‖) :
    ∫ ω, Xc ω (c * x) (r - Real.log c) * Xc ω (c * y) (s - Real.log c) ∂P =
      ∫ ω, Xc ω x r * Xc ω y s ∂P + Real.log c := by
  change gaussianCovariance P _ _ = gaussianCovariance P _ _ + Real.log c
  rw [isCircleAverage_covariance P X hX Xc hXc ((c : ℂ) * x) ((c : ℂ) * y)
    (r - Real.log c) (s - Real.log c), isCircleAverage_covariance P X hX Xc hXc x y r s, ← circleAverage_covariance_integral P X Xc hX hXc ((c : ℂ) * x) ((c : ℂ) * y)
    (r - Real.log c) (s - Real.log c), ← circleAverage_covariance_integral P X Xc hX hXc x y r s, circleAverage_covariance P X Xc hX hXc ((c : ℂ) * x) ((c : ℂ) * y)
    (r - Real.log c) (s - Real.log c), circleAverage_covariance P X Xc hX hXc x y r s, circleLogPotential_scale (by linarith) x y r s,
    circleLogPotential_pin_scale_of_outside hc hx, circleLogPotential_pin_scale_of_outside hc hy]
  ring

/-- Circle averages at dilated points form a centered Gaussian field. -/
theorem circleAverage_scale_isCenteredGaussianField
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ) (c : ℂ) :
    IsCenteredGaussianField P (fun ω y => Xc ω (c * y) r) :=
  ⟨(hXc.1 r).comp (measurable_fst.prodMk (measurable_snd.const_mul c)),
    fun _ y => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
      (fun i => (c * y i, r))⟩

/-- Integrals over a planar dilation: `∫ f = c² ∫ f (c ·)`. -/
theorem lintegral_eq_sq_mul_lintegral_comp_dilation {c : ℝ} (hc : 0 < c) (f : ℂ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ y, f y = ENNReal.ofReal (c ^ 2) * ∫⁻ x, f (c * x) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) hc.ne'
  rw [Complex.finrank_real_complex] at hmap
  conv_rhs => rhs; rhs; equals fun x => f (c • x) =>
    funext x
    rw [Complex.real_smul]
  rw [← lintegral_map hf (measurable_const_smul c), hmap, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- An exterior dilated cutoff mass is a scaled continuum Wick mass of the dilated circle
field. -/
theorem cutoff_dilated_mass_eq_fieldChaosMass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) {c : ℝ} (hc : 1 ≤ c)
    (A : Set ℂ) (hA : MeasurableSet A) (hA1 : ∀ x ∈ A, 1 ≤ ‖x‖) (w : ℂ → ℝ≥0)
    (hw : Measurable w) (ω : Ω) :
    (∫⁻ y in {y : ℂ | (c : ℂ)⁻¹ * y ∈ A}, (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ r ω) =
      ENNReal.ofReal (c ^ (-2 : ℝ)) *
        fieldChaosMass P (fun ω x => Xc ω ((c : ℂ) * x) r) (gmcReferenceMeasure.restrict A) w γ
          ω := by
  let _ := hX.1
  have hc0 : 0 < c := by linarith
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  set E : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))
    with hE
  have hV : Measurable (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    have hf : Measurable (fun q : ℂ × Ω => Xc q.2 q.1 r ^ 2) :=
      ((hXc.1 r).comp measurable_swap).pow_const 2
    exact hf.stronglyMeasurable.integral_prod_right.measurable
  have hX1 : Measurable (Xc ω · r) :=
    (hXc.1 r).comp (measurable_const.prodMk measurable_id)
  have hEm : Measurable E := by
    exact hE ▸ ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      ((hX1.const_mul γ).sub (hV.const_mul _))).mul (measurable_normPlus.pow_const _))
  set S : Set ℂ := {y : ℂ | (c : ℂ)⁻¹ * y ∈ A} with hS
  have hSm : MeasurableSet S := (measurable_const_mul _) hA
  have hwS : Measurable (fun y : ℂ => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)) :=
    (hw.comp (measurable_const_mul _)).coe_nnreal_ennreal
  have hdens : Measurable fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_normPlus.pow_const _)
  set W : ℂ → ℝ≥0∞ := fun x => w x * ENNReal.ofReal (Real.exp (γ * Xc ω (c * x) r -
    γ ^ 2 / 2 * ∫ ω', Xc ω' (c * x) r ^ 2 ∂P)) with hW
  have hVc : Measurable (fun x => ∫ ω', Xc ω' (c * x) r ^ 2 ∂P) :=
    hV.comp (measurable_const_mul _)
  have hWm : Measurable W := by
    exact hW ▸ hw.coe_nnreal_ennreal.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((hX1.comp (measurable_const_mul _)).const_mul γ).sub (hVc.const_mul _))))
  have hpt : ∀ x, S.indicator (fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y) ((c : ℂ) * x) =
      ENNReal.ofReal (c ^ (-4 : ℝ)) *
        A.indicator (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) * W x) x := by
    intro x
    have hcx : (c : ℂ)⁻¹ * (c * x) = x := by field_simp
    by_cases hx : x ∈ A
    · have hxS : c * x ∈ S := by
        show (c : ℂ)⁻¹ * (c * x) ∈ A
        rw [hcx]
        exact hx
      have hx1 : 1 ≤ ‖x‖ := hA1 x hx
      have hnx : 0 ≤ normPlus x := le_trans zero_le_one (le_max_left _ _)
      simp only [Set.indicator_of_mem hxS, Set.indicator_of_mem hx, hcx, hE]
      rw [show normPlus (c * x) = c * normPlus x by
        rw [normPlus, normPlus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
          max_eq_right hx1, max_eq_right (by nlinarith)],
        Real.mul_rpow hc0.le hnx, hW]
      conv_lhs => rhs; rhs; equals c ^ (-4 : ℝ) * (normPlus x ^ (-4 : ℝ) * Real.exp (γ * Xc ω (c * x) r -
        γ ^ 2 / 2 * ∫ ω', Xc ω' (c * x) r ^ 2 ∂P)) =>
        ring
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hnx _)]
      ring
    · have hxS : c * x ∉ S := by
        show (c : ℂ)⁻¹ * (c * x) ∉ A
        rw [hcx]
        exact hx
      rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hx, mul_zero]
  have hprod : Measurable (fun y => w ((c : ℂ)⁻¹ * y) * E y) := hwS.mul hEm
  have hprodA : Measurable (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) * W x) :=
    hdens.mul hWm
  conv_lhs => rw [regularizedGMC, restrict_withDensity hSm, lintegral_withDensity_eq_lintegral_mul _ hEm hwS,
    ← lintegral_indicator hSm]; rw [show (E * fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)) =
    fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y by
    funext y
    exact mul_comm (E y) _]
  rw [lintegral_eq_sq_mul_lintegral_comp_dilation hc0 _ (hprod.indicator hSm),
    lintegral_congr hpt, lintegral_const_mul _ (hprodA.indicator hA)]
  conv_rhs => rhs; equals ∫⁻ x, A.indicator (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) * W x) x =>
    rw [fieldChaosMass, gmcReferenceMeasure, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul _ hdens hWm, lintegral_indicator hA]
    rfl
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show c ^ 2 = c ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hc0]
  norm_num

/-- Exact scaling of exterior cutoff moments: dilating a set outside the disk of radius two by
`c ≥ 1` multiplies every moment by `c ^ (-2p) e^{γ² log c (p² - p) / 2}` and shifts the cutoff
by `log c`. -/
theorem cutoff_exterior_scale_moment_eq
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {c : ℝ} (hc : 1 ≤ c) (A : Set ℂ) (hA : MeasurableSet A) (hA2 : ∀ x ∈ A, 2 ≤ ‖x‖)
    (w : ℂ → ℝ≥0) (hw : Measurable w) (hwb : ∃ b : ℝ≥0, ∀ x, w x ≤ b) (p : ℝ) :
    ∫⁻ ω, (∫⁻ y in {y : ℂ | (c : ℂ)⁻¹ * y ∈ A}, (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ r ω) ^ p ∂P =
      ENNReal.ofReal (c ^ (-2 * p) * Real.exp (γ ^ 2 * Real.log c / 2 * (p ^ 2 - p))) *
        ∫⁻ ω, (∫⁻ x in A, (w x : ℝ≥0∞) ∂regularizedGMC P Xc γ (r + Real.log c) ω) ^ p ∂P := by
  let _ : IsProbabilityMeasure P := hX.1
  have hc0 : 0 < c := by linarith
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  set ν : Measure ℂ := gmcReferenceMeasure.restrict A with hν
  set G : Measure ℝ := gaussianReal 0 1 with hG
  set Φ : Ω → ℂ → ℝ := fun ω x => Xc ω (c * x) r with hΦ
  set Ψ : Ω → ℂ → ℝ := fun ω x => Xc ω x (r + Real.log c) with hΨ
  set Ψ' : Ω × ℝ → ℂ → ℝ := fun ω x => Ψ ω.1 x + Real.sqrt (Real.log c) * ω.2 with hΨ'
  have hΦg :=
    circleAverage_scale_isCenteredGaussianField P X hX Xc hXc r c
  have hΨg : IsCenteredGaussianField P Ψ :=
    circleAverage_isCenteredGaussianField P X hX Xc hXc (r + Real.log c)
  have hΨ'g : IsCenteredGaussianField (P.prod G) Ψ' :=
    independent_common_scalar_add_isCenteredGaussianField P Ψ hΨg _
  -- the two covariances agree on `A`
  have hcovpt : ∀ x ∈ A, ∀ y ∈ A,
      ∫ ω, Φ ω x * Φ ω y ∂P = ∫ ω, Ψ' ω x * Ψ' ω y ∂(P.prod G) := by
    intro x hx y hy
    have hexp : Real.exp (-(r + Real.log c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h := circleField_covariance_exterior_scale P X hX Xc hXc hc x y (r + Real.log c)
      (r + Real.log c) (by linarith [hA2 x hx]) (by linarith [hA2 y hy])
    conv at h => lhs; rhs; ring
    have h2 := gaussianCovariance_field_independent_common_scalar_add P Ψ hΨg
      (Real.sqrt (Real.log c)) x y
    rw [Real.sq_sqrt hlogc] at h2
    change _ = gaussianCovariance _ _ _
    exact h2 ▸ h
  have hAA : ∀ᵐ q ∂ν.prod ν, q.1 ∈ A ∧ q.2 ∈ A := by
    rw [hν, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hA.prod hA)] with q hq
    exact hq
  have hAν : ∀ᵐ x ∂ν, x ∈ A := ae_restrict_mem hA
  have hcov₁ : ∀ᵐ q ∂ν.prod ν,
      ∫ ω, Φ ω q.1 * Φ ω q.2 ∂P ≤ ∫ ω, Ψ' ω q.1 * Ψ' ω q.2 ∂(P.prod G) := by
    filter_upwards [hAA] with q hq
    exact (hcovpt _ hq.1 _ hq.2).le
  have hcov₂ : ∀ᵐ q ∂ν.prod ν,
      ∫ ω, Ψ' ω q.1 * Ψ' ω q.2 ∂(P.prod G) ≤ ∫ ω, Φ ω q.1 * Φ ω q.2 ∂P := by
    filter_upwards [hAA] with q hq
    exact (hcovpt _ hq.1 _ hq.2).ge
  have hdiag₁ : ∀ᵐ x ∂ν, ∫ ω, Φ ω x ^ 2 ∂P ≤ ∫ ω, Ψ' ω x ^ 2 ∂(P.prod G) := by
    filter_upwards [hAν] with x hx
    simpa only [pow_two] using (hcovpt x hx x hx).le
  have hdiag₂ : ∀ᵐ x ∂ν, ∫ ω, Ψ' ω x ^ 2 ∂(P.prod G) ≤ ∫ ω, Φ ω x ^ 2 ∂P := by
    filter_upwards [hAν] with x hx
    simpa only [pow_two] using (hcovpt x hx x hx).ge
  -- Kahane in both directions
  have hfac := fieldChaosMoment_independent_common_scalar_factor P Ψ hΨg ν w hw hwb γ
    (Real.sqrt (Real.log c)) p
  rw [Real.sq_sqrt hlogc] at hfac
  -- the cutoff masses as chaos masses
  have hlhs : ∀ ω, (∫⁻ y in {y : ℂ | (c : ℂ)⁻¹ * y ∈ A}, (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)
      ∂regularizedGMC P Xc γ r ω) = ENNReal.ofReal (c ^ (-2 : ℝ)) * fieldChaosMass P Φ ν w γ ω :=
    fun ω => cutoff_dilated_mass_eq_fieldChaosMass P X hX Xc hXc γ r hc A hA
      (fun x hx => le_trans one_le_two (hA2 x hx)) w hw ω
  have hc2 : ENNReal.ofReal (c ^ (-2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc0 _)).ne'
  simp only [hlhs, regularizedGMC_weighted_eq_fieldChaosMass P X hX Xc hXc γ (r + Real.log c) A hA w hw]
  rw [lintegral_congr fun ω => ennreal_mul_rpow_of_ne_zero_ne_top _ _ hc2 ENNReal.ofReal_ne_top p,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hc2 ENNReal.ofReal_ne_top)]
  conv_lhs => rhs; equals ∫⁻ ω, fieldChaosMass (P.prod G) Ψ' ν w γ ω ^ p ∂(P.prod G) =>
    by_cases hp : p ≤ 0 ∨ 1 ≤ p
    · exact le_antisymm
        (kahane_field_power_convex P (P.prod G) Φ Ψ' hΦg hΨ'g ν w hw hwb γ p hp hcov₁ hdiag₁)
        (kahane_field_power_convex (P.prod G) P Ψ' Φ hΨ'g hΦg ν w hw hwb γ p hp hcov₂ hdiag₂)
    · push Not at hp
      exact le_antisymm
        (kahane_field_power_concave (P.prod G) P Ψ' Φ hΨ'g hΦg ν w hw hwb γ p ⟨hp.1, hp.2⟩
          hcov₂ hdiag₂)
        (kahane_field_power_concave P (P.prod G) Φ Ψ' hΦg hΨ'g ν w hw hwb γ p ⟨hp.1, hp.2⟩
          hcov₁ hdiag₁)
  rw [hfac, ← mul_assoc, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc0 _),
    ← Real.rpow_mul hc0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le _)]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Cutoff moments of exterior power weights

Outside a disk of radius `R₀ ≥ 2`, split the plane into the dyadic annuli
`2ⁿ R₀ ≤ |x| < 2ⁿ⁺¹ R₀`. By exact exterior scaling the `t`th cutoff moment of the `n`th annulus
is `2^{-n ξ(t)}` times a cutoff moment of the base annulus, so a power weight `|x|^β` with
`ξ(t) > β t` gives a geometric series, which is summed by subadditivity for `t ≤ 1` and by
Minkowski's inequality for `t > 1`. The bound is explicit and uniform in the cutoff. -/

/-- A quantitative moment bound for a series with geometrically decaying moments. -/
theorem lintegral_tsum_rpow_le_of_geometric
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) P) {t : ℝ} (ht : 0 < t)
    {K q : ℝ≥0∞} (hbound : ∀ n, ∫⁻ ω, f n ω ^ t ∂P ≤ K * q ^ n) :
    ∫⁻ ω, (∑' n, f n ω) ^ t ∂P ≤ K * ((1 - q ^ (1 / max 1 t)) ^ max 1 t)⁻¹ := by
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [max_eq_left ht1, div_one, ENNReal.rpow_one, ENNReal.rpow_one, ← ENNReal.tsum_geometric,
      ← ENNReal.tsum_mul_left]
    refine le_trans ?_ (ENNReal.tsum_le_tsum hbound)
    exact le_of_le_of_eq (lintegral_mono fun ω => ennreal_rpow_tsum_le_tsum_rpow _ ht ht1) (lintegral_tsum fun n => (hf n).pow_const t)
  · rw [max_eq_right ht1.le]
    have hinv := one_div_pos.2 ht
    have hroot (n : ℕ) :=
      calc (∫⁻ ω, f n ω ^ t ∂P) ^ (1 / t) ≤ (K * q ^ n) ^ (1 / t) :=
            ENNReal.rpow_le_rpow (hbound n) hinv.le
        _ = K ^ (1 / t) * (q ^ n) ^ (1 / t) := ENNReal.mul_rpow_of_nonneg _ _ hinv.le
        _ = K ^ (1 / t) * (q ^ (1 / t)) ^ n := by rw [weightedDyadicSum_pow_rpow_comm]
    refine le_trans (ennreal_lintegral_rpow_tsum_le_of_roots_summable f t ht1.le hf) ?_
    refine le_of_le_of_eq (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum hroot) ht.le) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel ht.ne', ENNReal.rpow_one, ENNReal.inv_rpow]

/-- The dyadic exterior annuli `2ⁿ R₀ ≤ |x| < 2ⁿ⁺¹ R₀`. -/
def exteriorAnnulus (R0 : ℝ) (n : ℕ) : Set ℂ :=
  {x : ℂ | 2 ^ n * R0 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ (n + 1) * R0}

theorem measurableSet_exteriorAnnulus (R0 : ℝ) (n : ℕ) :
    MeasurableSet (exteriorAnnulus R0 n) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem exteriorAnnulus_eq_preimage (R0 : ℝ) (n : ℕ) :
    exteriorAnnulus R0 n =
      {y : ℂ | ((2 ^ n : ℝ) : ℂ)⁻¹ * y ∈ exteriorAnnulus R0 0} := by
  ext y
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  change (2 ^ n * R0 ≤ ‖y‖ ∧ ‖y‖ < 2 ^ (n + 1) * R0) ↔
    (2 ^ 0 * R0 ≤ ‖((((2 : ℝ) ^ n : ℝ)) : ℂ)⁻¹ * y‖ ∧
      ‖((((2 : ℝ) ^ n : ℝ)) : ℂ)⁻¹ * y‖ < 2 ^ (0 + 1) * R0)
  rw [show ‖((2 ^ n : ℝ) : ℂ)⁻¹ * y‖ = ‖y‖ / 2 ^ n by
    simp [inv_mul_eq_div], pow_zero,
    one_mul, zero_add, pow_one, le_div_iff₀ h2, div_lt_iff₀ h2]
  ring

theorem exteriorAnnulus_disjoint (R0 : ℝ) (hR0 : 0 < R0) :
    Pairwise (Function.onFun Disjoint (exteriorAnnulus R0)) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with h | h
  · have hle : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
    have := hxm.2
    have := hxn.1
    nlinarith
  · have hle : (2 : ℝ) ^ (n + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
    have := hxn.2
    have := hxm.1
    nlinarith

theorem iUnion_exteriorAnnulus (R0 : ℝ) (hR0 : 0 < R0) :
    (⋃ n, exteriorAnnulus R0 n) = {x : ℂ | R0 ≤ ‖x‖} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn1, _⟩
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    exact le_trans (le_mul_of_one_le_left hR0.le this) hn1
  · intro hx
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hR0).mpr hx)
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_, ?_⟩
    · rwa [le_div_iff₀ hR0] at hn1
    · rwa [div_lt_iff₀ hR0] at hn2

/-- The annulus coefficient: the weight bound and the exterior scaling factor combine into a
geometric factor. -/
theorem exteriorMoment_coeff_eq {R0 : ℝ} (hR0 : 0 < R0) (β t γ : ℝ) (n : ℕ) :
    ((2 ^ (n + 1) * R0) ^ β) ^ t * ((2 ^ n) ^ (-2 * t) *
        Real.exp (γ ^ 2 * Real.log (2 ^ n) / 2 * (t ^ 2 - t))) =
      (2 * R0) ^ (β * t) *
        ((1 / 2) ^ (2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t)) ^ n := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2R : 0 < 2 * R0 := by positivity
  conv_lhs => lhs; lhs; lhs; equals 2 * R0 * 2 ^ n => ring
  rw [← Real.rpow_mul (by positivity), Real.mul_rpow h2R.le h2n.le]
  conv_lhs => rhs; rhs; equals (2 ^ n) ^ (γ ^ 2 * (t ^ 2 - t) / 2) =>
    rw [Real.rpow_def_of_pos h2n]
    congr 1
    ring
  conv_rhs => rhs; equals (2 ^ n) ^ (-(2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t)) =>
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [mul_assoc, ← Real.rpow_add h2n, ← Real.rpow_add h2n]
  congr 2
  ring

/-- Exterior cutoff moments of a power weight, uniformly in the cutoff. -/
theorem cutoff_exterior_power_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) {R0 : ℝ} (hR0 : 2 ≤ R0)
    {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 < t) {K0 : ℝ≥0∞}
    (hK0 : ∀ r' : ℝ, 0 ≤ r' →
      ∫⁻ ω, regularizedGMC P Xc γ r' ω (exteriorAnnulus R0 0) ^ t ∂P ≤ K0)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, (∫⁻ x in {x : ℂ | R0 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β)
        ∂regularizedGMC P Xc γ r ω) ^ t ∂P ≤
      ENNReal.ofReal ((2 * R0) ^ (β * t)) * K0 *
        ((1 - ENNReal.ofReal ((1 / 2) ^ (2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t)) ^
          (1 / max 1 t)) ^ max 1 t)⁻¹ := by
  let _ : IsProbabilityMeasure P := hX.1
  have hR0pos : 0 < R0 := by linarith
  set ζ : ℝ := 2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t with hζ
  set A : ℕ → Set ℂ := exteriorAnnulus R0 with hA
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((2 ^ (n + 1) * R0) ^ β) * regularizedGMC P Xc γ r ω (A n) with hf
  have hAm := measurableSet_exteriorAnnulus R0
  -- the pointwise dyadic bound
  have hpt : ∀ ω, (∫⁻ x in {x : ℂ | R0 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β)
      ∂regularizedGMC P Xc γ r ω) ≤ ∑' n, f n ω := by
    intro ω
    rw [← iUnion_exteriorAnnulus R0 hR0pos, lintegral_iUnion hAm (exteriorAnnulus_disjoint R0
      hR0pos)]
    refine ENNReal.tsum_le_tsum fun n => ?_
    refine le_of_le_of_eq ?_ (setLIntegral_const _ _)
    refine setLIntegral_mono' (hAm n) fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow (norm_nonneg _) hx.2.le hβ
  -- moments of the annulus terms
  have hmom : ∀ n, ∫⁻ ω, f n ω ^ t ∂P ≤
      (ENNReal.ofReal ((2 * R0) ^ (β * t)) * K0) * ENNReal.ofReal ((1 / 2) ^ ζ) ^ n := by
    intro n
    have hc : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hscale := cutoff_exterior_scale_moment_eq P X hX Xc hXc γ hr hc (A 0) (hAm 0)
      (fun x hx => le_trans hR0 (by simpa using hx.1)) (fun _ => 1)
      measurable_const ⟨1, fun _ => le_rfl⟩ t
    have hone : ∀ (μ : Measure ℂ) (S : Set ℂ),
        (∫⁻ y in S, ((fun _ => (1 : ℝ≥0)) y : ℝ≥0∞) ∂μ) = μ S := fun μ S => by simp
    simp only [hone] at hscale
    rw [← exteriorAnnulus_eq_preimage R0 n] at hscale
    refine le_of_eq_of_le (b := ENNReal.ofReal ((2 ^ (n + 1) * R0) ^ β) ^ t *
      ∫⁻ ω, regularizedGMC P Xc γ r ω (A n) ^ t ∂P) ?_ ?_
    · have hMm : AEMeasurable (fun ω => regularizedGMC P Xc γ r ω (A n) ^ t) P :=
        ((Measure.measurable_coe (hAm n)).comp
          (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable.pow_const t
      rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ ht.le,
        lintegral_const_mul'' _ hMm]
    rw [hscale]
    refine le_of_le_of_eq (b := ENNReal.ofReal ((2 ^ (n + 1) * R0) ^ β) ^ t *
      (ENNReal.ofReal ((2 ^ n) ^ (-2 * t) * Real.exp (γ ^ 2 * Real.log (2 ^ n) / 2 *
        (t ^ 2 - t))) * K0)) ?_ ?_
    · gcongr
      bound
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      exteriorMoment_coeff_eq hR0pos β t γ n, ENNReal.ofReal_mul (by positivity)]
    ring
  exact le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpt ω) ht.le) (lintegral_tsum_rpow_le_of_geometric f (fun n =>
    aemeasurable_const.mul (((Measure.measurable_coe (hAm n)).comp
      (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable)) ht hmom)

end DOZZ.Proofs
