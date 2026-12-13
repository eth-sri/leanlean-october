/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.Moments.RhoCoulomb
public import DOZZ.GMC.SharpMoments.InverseGamma

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Deterministic bounds for the Coulomb weight

The Coulomb weight is the integrand of `coulombMass`. Near a finite root it is a bounded multiple
of the root singularity, on a bulk region away from the finite roots and from infinity it is
bounded, and on an exterior region it is comparable to the power at infinity. Every point lies
near a root, in the bulk, or in the exterior, which gives a covering inequality. -/

/-- The Coulomb weight integrated by `coulombMass`. -/
def coulombWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    (x : ℂ) : ℝ≥0∞ :=
  (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z k‖)) (γ * α k)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf)

theorem coulombMass_eq_lintegral_coulombWeight {N : ℕ} (γ : ℝ) (μ : Measure ℂ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) :
    coulombMass γ μ α z αinf = ∫⁻ x, coulombWeight γ α z αinf x ∂μ := rfl

theorem measurable_coulombWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) :
    Measurable (coulombWeight γ α z αinf) := by
  have hn : Measurable normPlus := measurable_const.max measurable_norm
  unfold coulombWeight
  measurability

/-! ### Real power bounds on an interval -/

/-- The real power of a point of `[L⁻¹, L]` is at most `L ^ |e|`. -/
theorem coulombWeight_rpow_le {L y : ℝ} (hL : 1 ≤ L) (hy1 : L⁻¹ ≤ y) (hy2 : y ≤ L) (e : ℝ) :
    y ^ e ≤ L ^ |e| := by
  have hLpos := lt_of_lt_of_le one_pos hL
  have hypos := lt_of_lt_of_le (inv_pos.mpr hLpos) hy1
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    gcongr
  · rw [abs_of_nonpos he]
    have h2 : y⁻¹ ≤ L := by
      have := inv_anti₀ (inv_pos.mpr hLpos) hy1
      rwa [inv_inv] at this
    rw [show y ^ e = y⁻¹ ^ (-e) by
      rw [Real.inv_rpow hypos.le, Real.rpow_neg hypos.le, inv_inv]]
    bound

/-- The real power of a point of `[L⁻¹, L]` is at least `L ^ (-|e|)`. -/
theorem coulombWeight_le_rpow {L y : ℝ} (hL : 1 ≤ L) (hy1 : L⁻¹ ≤ y) (hy2 : y ≤ L) (e : ℝ) :
    L ^ (-|e|) ≤ y ^ e := by
  have hLpos := lt_of_lt_of_le one_pos hL
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    conv_lhs => equals L⁻¹ ^ e => rw [Real.inv_rpow hLpos.le, Real.rpow_neg hLpos.le]
    gcongr
  · rw [abs_of_nonpos he, neg_neg]
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (inv_pos.mpr hLpos) hy1) hy2 he

/-- `ENNReal.rpow` of `ENNReal.ofReal` of a positive real. -/
theorem coulombWeight_rpow_ofReal {y : ℝ} (hy : 0 < y) (e : ℝ) :
    ENNReal.rpow (ENNReal.ofReal y) e = ENNReal.ofReal (y ^ e) := by
  rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hy]

/-- On a positive interval `[L⁻¹, L]`, real powers are bounded above by `L ^ |e|`. -/
theorem ennreal_rpow_ofReal_le_of_mem_Icc {L y : ℝ} (hL : 1 ≤ L) (hy1 : L⁻¹ ≤ y) (hy2 : y ≤ L)
    (e : ℝ) : ENNReal.rpow (ENNReal.ofReal y) e ≤ ENNReal.ofReal (L ^ |e|) := by
  rw [coulombWeight_rpow_ofReal (lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le one_pos hL)) hy1)]
  exact ENNReal.ofReal_le_ofReal (coulombWeight_rpow_le hL hy1 hy2 e)

/-- On a positive interval `[L⁻¹, L]`, real powers are bounded below by `L ^ (-|e|)`. -/
theorem ennreal_ofReal_le_rpow_ofReal_of_mem_Icc {L y : ℝ} (hL : 1 ≤ L) (hy1 : L⁻¹ ≤ y)
    (hy2 : y ≤ L) (e : ℝ) : ENNReal.ofReal (L ^ (-|e|)) ≤ ENNReal.rpow (ENNReal.ofReal y) e := by
  rw [coulombWeight_rpow_ofReal (lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le one_pos hL)) hy1)]
  exact ENNReal.ofReal_le_ofReal (coulombWeight_le_rpow hL hy1 hy2 e)

/-- The singular factor splits off the distance to a root. -/
theorem coulombWeight_rpow_ofReal_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : ℝ) :
    ENNReal.rpow (ENNReal.ofReal (a / b)) e =
      ENNReal.rpow (ENNReal.ofReal a) e * ENNReal.rpow (ENNReal.ofReal b) (-e) := by
  rw [coulombWeight_rpow_ofReal (div_pos ha hb), coulombWeight_rpow_ofReal ha,
    coulombWeight_rpow_ofReal hb, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le e),
    Real.div_rpow ha.le hb.le, Real.rpow_neg hb.le, div_eq_mul_inv]

/-- Powers of a common base multiply by adding exponents. -/
theorem coulombWeight_ofReal_rpow_mul {L : ℝ} (hL : 0 < L) (s t : ℝ) :
    ENNReal.ofReal (L ^ s) * ENNReal.ofReal (L ^ t) = ENNReal.ofReal (L ^ (s + t)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le s), ← Real.rpow_add hL]

/-- A finite product of powers with bases in `[L⁻¹, L]`: upper bound. -/
theorem coulombWeight_prod_le {ι : Type*} (s : Finset ι) (a e : ι → ℝ) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ j ∈ s, L⁻¹ ≤ a j ∧ a j ≤ L) :
    ∏ j ∈ s, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) ≤
      ENNReal.ofReal (L ^ ∑ j ∈ s, |e j|) := by
  have hLpos := lt_of_lt_of_le one_pos hL
  rw [Real.rpow_sum_of_pos hLpos]
  exact le_of_le_of_eq (Finset.prod_le_prod fun j hj =>
    ennreal_rpow_ofReal_le_of_mem_Icc hL (h j hj).1 (h j hj).2 _) (ENNReal.ofReal_prod_of_nonneg fun j _ => Real.rpow_nonneg hLpos.le _).symm

/-- A finite product of powers with bases in `[L⁻¹, L]`: lower bound. -/
theorem coulombWeight_prod_ge {ι : Type*} (s : Finset ι) (a e : ι → ℝ) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ j ∈ s, L⁻¹ ≤ a j ∧ a j ≤ L) :
    ENNReal.ofReal (L ^ (-∑ j ∈ s, |e j|)) ≤
      ∏ j ∈ s, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) := by
  have hLpos := lt_of_lt_of_le one_pos hL
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hLpos,
    ENNReal.ofReal_prod_of_nonneg fun j _ => Real.rpow_nonneg hLpos.le _]
  exact Finset.prod_le_prod fun j hj =>
    ennreal_ofReal_le_rpow_ofReal_of_mem_Icc hL (h j hj).1 (h j hj).2 _

/-! ### Elementary real inequalities -/

/-- Bounds `1 ≤ a ≤ A ≤ L δ` with `δ ≤ 1` put `a` in `[L⁻¹, L]`. -/
theorem coulombWeight_base_bounds {a A L δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha1 : 1 ≤ a)
    (haA : a ≤ A) (hAL : A ≤ L * δ) : 1 ≤ L ∧ L⁻¹ ≤ a ∧ a ≤ L := by
  have hL0 : 0 < L := by
    by_contra hneg
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) hδ.le]
  have hLδ := mul_le_of_le_one_right hL0.le hδ1
  have hL1 := (ha1.trans (haA.trans hAL)).trans hLδ
  exact ⟨hL1, (inv_le_one_of_one_le₀ hL1).trans ha1, haA.trans (hAL.trans hLδ)⟩

/-- Quotient `a / b` with `1 ≤ a ≤ A ≤ L δ` and `δ ≤ b ≤ B ≤ L` lies in `[L⁻¹, L]`. -/
theorem coulombWeight_quot_bounds {a b A B L δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha1 : 1 ≤ a)
    (haA : a ≤ A) (hδb : δ ≤ b) (hbB : b ≤ B) (hAL : A ≤ L * δ) (hBL : B ≤ L) :
    L⁻¹ ≤ a / b ∧ a / b ≤ L := by
  obtain ⟨hL1, -, -⟩ := coulombWeight_base_bounds hδ hδ1 ha1 haA hAL
  have hL0 := lt_of_lt_of_le one_pos hL1
  have hb := lt_of_lt_of_le hδ hδb
  constructor
  · rw [le_div_iff₀ hb]
    refine le_trans (mul_le_mul_of_nonneg_left (hbB.trans hBL) (inv_nonneg.mpr hL0.le)) ?_
    exact le_of_eq_of_le (inv_mul_cancel₀ hL0.ne') ha1
  · rw [div_le_iff₀ hb]
    nlinarith

/-- Quotient bounds far from the origin: `v` is within `w` of `u` and `2 w < u`. -/
theorem coulombWeight_exterior_quot_bounds {u v w : ℝ} (hw0 : 0 ≤ w) (hwu : 2 * w < u)
    (hv1 : u - w ≤ v) (hv2 : v ≤ u + w) : 2⁻¹ ≤ u / v ∧ u / v ≤ 2 := by
  have hv : 0 < v := by linarith
  constructor
  · rw [le_div_iff₀ hv]
    linarith
  · rw [div_le_iff₀ hv]
    linarith

/-! ### Bounds for the Coulomb weight -/

/-- Near a finite root the Coulomb weight is the root singularity times a bounded factor. -/
theorem coulombWeight_le_root {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    (k : Fin N) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ j, j ≠ k → 2 * δ ≤ ‖z j - z k‖) {x : ℂ} (hx : x ∈ Metric.ball (z k) δ)
    (hxk : x ≠ z k) :
    coulombWeight γ α z αinf x ≤
      ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) *
        ENNReal.rpow (ENNReal.ofReal ‖x - z k‖) (-γ * α k) := by
  classical
  set S : ℝ := ∑ j, ‖z j‖ with hS_def
  set L : ℝ := (2 + 2 * S) / δ with hL_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hzS : ∀ j, ‖z j‖ ≤ S := fun j =>
    Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  have hr0 : 0 < ‖x - z k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxk)
  have hrδ : ‖x - z k‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  have hxn : ‖x‖ ≤ 1 + S := by
    have h1 := norm_sub_norm_le x (z k)
    linarith [hzS k]
  have ha1 : 1 ≤ normPlus x := le_max_left _ _
  have haA : normPlus x ≤ 1 + S := max_le (by linarith) hxn
  have hLδ : L * δ = 2 + 2 * S := div_mul_cancel₀ _ hδ.ne'
  have hAL : 1 + S ≤ L * δ := by linarith
  have hBL : 1 + 2 * S ≤ L := by
    rw [hL_def, le_div_iff₀ hδ]
    nlinarith
  obtain ⟨hL1, hLa1, hLa2⟩ := coulombWeight_base_bounds hδ hδ1 ha1 haA hAL
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hP : ∏ j ∈ Finset.univ.erase k,
        ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z j‖)) (γ * α j) ≤
      ENNReal.ofReal (L ^ ∑ j ∈ Finset.univ.erase k, |γ * α j|) := by
    refine coulombWeight_prod_le _ _ _ hL1 ?_
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hδb : δ ≤ ‖x - z j‖ := by
      have h1 := hsep j hjk
      have h2 : ‖z j - z k‖ ≤ ‖x - z j‖ + ‖x - z k‖ :=
        calc ‖z j - z k‖ = ‖(z j - x) + (x - z k)‖ := by ring
          _ ≤ ‖z j - x‖ + ‖x - z k‖ := norm_add_le _ _
          _ = ‖x - z j‖ + ‖x - z k‖ := by rw [norm_sub_rev]
      linarith
    have hbB : ‖x - z j‖ ≤ 1 + 2 * S := by
      have h1 := norm_sub_le x (z j)
      linarith [hzS j]
    exact coulombWeight_quot_bounds hδ hδ1 ha1 haA hδb hbB hAL hBL
  have hA : ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * α k) ≤
      ENNReal.ofReal (L ^ |γ * α k|) :=
    ennreal_rpow_ofReal_le_of_mem_Icc hL1 hLa1 hLa2 _
  have hI : ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf) ≤
      ENNReal.ofReal (L ^ |γ * αinf|) :=
    ennreal_rpow_ofReal_le_of_mem_Icc hL1 hLa1 hLa2 _
  have hexp : ∑ j, |γ * α j| + |γ * αinf| =
      |γ * α k| + ∑ j ∈ Finset.univ.erase k, |γ * α j| + |γ * αinf| := by
    simp
  unfold coulombWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  conv_lhs => lhs; lhs; equals ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * α k) *
    ENNReal.rpow (ENNReal.ofReal ‖x - z k‖) (-γ * α k) =>
    rw [coulombWeight_rpow_ofReal_div (lt_of_lt_of_le one_pos ha1) hr0, neg_mul]
  generalize ENNReal.rpow (ENNReal.ofReal ‖x - z k‖) (-γ * α k) = R
  refine le_of_le_of_eq (b := (ENNReal.ofReal (L ^ |γ * α k|) *
    ENNReal.ofReal (L ^ ∑ j ∈ Finset.univ.erase k, |γ * α j|) *
    ENNReal.ofReal (L ^ |γ * αinf|)) * R) ?_ ?_
  · refine le_of_le_of_eq (b := ((ENNReal.ofReal (L ^ |γ * α k|) * R) *
      ENNReal.ofReal (L ^ ∑ j ∈ Finset.univ.erase k, |γ * α j|)) *
      ENNReal.ofReal (L ^ |γ * αinf|)) ?_ ?_
    · gcongr
    ring
  simp [coulombWeight_ofReal_rpow_mul hL0]

/-- Away from the finite roots and from infinity the Coulomb weight is bounded. -/
theorem coulombWeight_le_bulk {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    {δ Rr : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hRr : 0 ≤ Rr) {x : ℂ} (hx : ‖x‖ ≤ Rr)
    (hxz : ∀ k, δ ≤ ‖x - z k‖) :
    coulombWeight γ α z αinf x ≤
      ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) := by
  set S : ℝ := ∑ j, ‖z j‖ with hS_def
  set L : ℝ := (1 + Rr + S) / δ with hL_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have ha1 : 1 ≤ normPlus x := le_max_left _ _
  have haA : normPlus x ≤ 1 + Rr := max_le (by linarith) (by linarith)
  have hAL : 1 + Rr ≤ L * δ := by rw [div_mul_cancel₀ _ hδ.ne']; linarith
  obtain ⟨hL1, hLa1, hLa2⟩ := coulombWeight_base_bounds hδ hδ1 ha1 haA hAL
  rw [← coulombWeight_ofReal_rpow_mul (lt_of_lt_of_le one_pos hL1) _ _]
  refine mul_le_mul' ?_ (ennreal_rpow_ofReal_le_of_mem_Icc hL1 hLa1 hLa2 _)
  refine coulombWeight_prod_le Finset.univ _
    (fun j => γ * α j) hL1 ?_
  intro j _
  have hbB : ‖x - z j‖ ≤ Rr + S := by
    have h1 := norm_sub_le x (z j)
    linarith [(fun j =>
      Finset.single_le_sum (fun i _ => norm_nonneg (z i)) (Finset.mem_univ j)) j]
  exact coulombWeight_quot_bounds hδ hδ1 ha1 haA (hxz j) hbB hAL (by
    rw [hL_def, le_div_iff₀ hδ]
    nlinarith)

/-- Far out the Coulomb weight is comparable to the power at infinity: upper bound. -/
theorem coulombWeight_le_exterior {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    {Rr : ℝ} (hRr : 1 ≤ Rr) (hz : ∀ j, 2 * ‖z j‖ ≤ Rr) {x : ℂ} (hx : Rr < ‖x‖) :
    coulombWeight γ α z αinf x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (∑ j, |γ * α j|)) *
        ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) := by
  have hnp : normPlus x = ‖x‖ := max_eq_right (hRr.trans hx.le)
  have hprod := coulombWeight_prod_le Finset.univ _
    (fun j => γ * α j) (L := 2) one_le_two fun j _ =>
    coulombWeight_exterior_quot_bounds (norm_nonneg (z j)) (by linarith [hz j])
      (by linarith [norm_sub_norm_le x (z j)]) (norm_sub_le x _)
  unfold coulombWeight
  rw [hnp]
  gcongr

/-- Far out the Coulomb weight is comparable to the power at infinity: lower bound. -/
theorem coulombWeight_ge_exterior {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    {Rr : ℝ} (hRr : 1 ≤ Rr) (hz : ∀ j, 2 * ‖z j‖ ≤ Rr) {x : ℂ} (hx : Rr < ‖x‖) :
    ENNReal.ofReal ((2 : ℝ) ^ (-∑ j, |γ * α j|)) *
        ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ≤
      coulombWeight γ α z αinf x := by
  have hnp : normPlus x = ‖x‖ := max_eq_right (hRr.trans hx.le)
  have hprod := coulombWeight_prod_ge Finset.univ _
    (fun j => γ * α j) (L := 2) one_le_two fun j _ =>
    coulombWeight_exterior_quot_bounds (norm_nonneg (z j)) (by linarith [hz j])
      (by linarith [norm_sub_norm_le x (z j)]) (norm_sub_le x _)
  unfold coulombWeight
  rw [hnp]
  gcongr

/-- Every point lies near a root, in the bulk, or in the exterior. -/
theorem coulombWeight_le_pieces {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    (δ Rr : ℝ) (x : ℂ) :
    coulombWeight γ α z αinf x ≤
      ∑ k, (Metric.ball (z k) δ).indicator (coulombWeight γ α z αinf) x +
        {y : ℂ | ‖y‖ ≤ Rr ∧ ∀ k, δ ≤ ‖y - z k‖}.indicator (coulombWeight γ α z αinf) x +
        {y : ℂ | Rr < ‖y‖}.indicator (coulombWeight γ α z αinf) x := by
  by_cases hext : Rr < ‖x‖
  · have hmem : x ∈ {y : ℂ | Rr < ‖y‖} := hext
    have h3 : {y : ℂ | Rr < ‖y‖}.indicator (coulombWeight γ α z αinf) x =
        coulombWeight γ α z αinf x := Set.indicator_of_mem hmem _
    exact h3 ▸ le_add_self
  · by_cases hroot : ∃ k, ‖x - z k‖ < δ
    · obtain ⟨k, hk⟩ := hroot
      have h2 :=
        calc coulombWeight γ α z αinf x
            = (Metric.ball (z k) δ).indicator (coulombWeight γ α z αinf) x := (Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_eq_norm]) _).symm
          _ ≤ ∑ k, (Metric.ball (z k) δ).indicator (coulombWeight γ α z αinf) x :=
              Finset.single_le_sum
                (f := fun k => (Metric.ball (z k) δ).indicator (coulombWeight γ α z αinf) x)
                (fun _ _ => zero_le) (Finset.mem_univ k)
      exact h2.trans (le_self_add.trans le_self_add)
    · have hmem : x ∈ {y : ℂ | ‖y‖ ≤ Rr ∧ ∀ k, δ ≤ ‖y - z k‖} :=
        ⟨not_lt.mp hext, fun k => not_lt.mp (hroot ⟨k, ·⟩)⟩
      rw [Set.indicator_of_mem hmem _]
      exact le_add_self.trans le_self_add

/-! # Decomposition of the Coulomb mass

For a measure without atoms at the finite roots, the Coulomb mass is bounded by constant
multiples of the weighted local masses at the roots, of the mass of a bounded disk, and of the
power weight at infinity integrated over the exterior of a large disk. A fixed exterior disk gives
a lower bound by a positive multiple of its mass. -/

/-- Distinct roots are uniformly separated: some radius `δ ∈ (0, 1/8]` has `2δ` below every
distance between distinct roots. -/
theorem exists_root_separation {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ := by
  have h : ∀ j k : Fin N, ∀ᶠ δ in 𝓝[>] 0, j ≠ k → 2 * δ ≤ ‖z j - z k‖ := by
    intro j k
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ h => absurd hjk h
    · filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hjk))))] with δ hδ _
      linarith [hδ.2]
  have hall : ∀ᶠ δ in 𝓝[>] 0, ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ := by
    rw [eventually_all]
    intro j
    simpa using h j
  obtain ⟨δ, hδ1, hδ2⟩ := (hall.and (Ioo_mem_nhdsGT (show 0 < 1 / 8 by norm_num))).exists
  grind

theorem measurableSet_coulombBulk {N : ℕ} (z : Fin N → ℂ) (δ Rr : ℝ) :
    MeasurableSet {y : ℂ | ‖y‖ ≤ Rr ∧ ∀ k, δ ≤ ‖y - z k‖} := by
  measurability

/-- The exterior radius used in the decomposition. -/
theorem coulomb_exterior_radius_bounds {N : ℕ} (z : Fin N → ℂ) :
    1 ≤ 1 + 2 * ∑ j, ‖z j‖ ∧ ∀ j, 2 * ‖z j‖ ≤ 1 + 2 * ∑ j, ‖z j‖ := by
  have hsum : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨by linarith, fun j => ?_⟩
  have := Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg _)
    (Finset.mem_univ j)
  linarith

/-- For a measure without atoms at the roots, the Coulomb mass is bounded by its root, bulk and
exterior pieces. -/
theorem coulombMass_le_pieces {N : ℕ} (μ : Measure ℂ) (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖) (hatom : ∀ k, μ {z k} = 0)
    {Rr : ℝ} (hRr1 : 1 ≤ Rr) (hzRr : ∀ j, 2 * ‖z j‖ ≤ Rr) :
    coulombMass γ μ α z αinf ≤
      ∑ k, ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) *
          weightedGmcBallMass γ μ (α k) (z k) δ +
        ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) *
          μ (Metric.closedBall 0 Rr) +
        ENNReal.ofReal (2 ^ (∑ j, |γ * α j|)) *
          ∫⁻ x in {x : ℂ | Rr < ‖x‖}, ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂μ := by
  set F : ℂ → ℝ≥0∞ := coulombWeight γ α z αinf with hF
  have hFm : Measurable F := measurable_coulombWeight γ α z αinf
  set K : Set ℂ := {y : ℂ | ‖y‖ ≤ Rr ∧ ∀ k, δ ≤ ‖y - z k‖} with hK
  set E : Set ℂ := {y : ℂ | Rr < ‖y‖} with hE
  have hKm : MeasurableSet K := measurableSet_coulombBulk z δ Rr
  have hEm : MeasurableSet E := measurableSet_lt measurable_const measurable_norm
  have hBm : ∀ k, MeasurableSet (Metric.ball (z k) δ) := fun k =>
    Metric.isOpen_ball.measurableSet
  have hg : Measurable fun x : ℂ => ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) :=
    (ENNReal.continuous_rpow_const).measurable.comp
      (ENNReal.measurable_ofReal.comp measurable_norm)
  rw [coulombMass_eq_lintegral_coulombWeight]
  trans ∫⁻ x, ((∑ k, (Metric.ball (z k) δ).indicator F x + K.indicator F x) +
    E.indicator F x) ∂μ
  · exact lintegral_mono (coulombWeight_le_pieces γ α z αinf δ Rr)
  refine le_of_eq_of_le (b := ∑ k, ∫⁻ x in Metric.ball (z k) δ, F x ∂μ + ∫⁻ x, K.indicator F x ∂μ +
    ∫⁻ x, E.indicator F x ∂μ) ?_ ?_
  · have hS : Measurable fun x => ∑ k, (Metric.ball (z k) δ).indicator F x :=
      Finset.measurable_fun_sum _ fun k _ => hFm.indicator (hBm k)
    have hSK : Measurable fun x => ∑ k, (Metric.ball (z k) δ).indicator F x +
        K.indicator F x := hS.add (hFm.indicator hKm)
    simp [lintegral_add_left hSK, lintegral_add_left hS,
      lintegral_finsetSum _ fun k _ => hFm.indicator (hBm k), lintegral_indicator (hBm _)]
  gcongr with k hk
  · have hB : MeasurableSet (Metric.ball (z k) δ) := Metric.isOpen_ball.measurableSet
    have hw : Measurable fun x => ENNReal.rpow (ENNReal.ofReal ‖x - z k‖) (-γ * α k) :=
      (ENNReal.continuous_rpow_const).measurable.comp
        (ENNReal.measurable_ofReal.comp (measurable_id.sub_const _).norm)
    unfold weightedGmcBallMass
    rw [← lintegral_const_mul _ hw]
    apply lintegral_mono_ae
    filter_upwards [(ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hatom k))), ae_restrict_mem hB] with x hxk hx
    exact coulombWeight_le_root γ α z αinf k hδ hδ1 (fun j => hsep j k) hx hxk
  · rw [← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · have hxb : x ∈ Metric.closedBall 0 Rr := by
        simpa using hx.1
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxb]
      exact coulombWeight_le_bulk γ α z αinf hδ hδ1 (by linarith) hx.1 hx.2
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  · rw [← lintegral_const_mul _ hg, ← lintegral_indicator hEm]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact coulombWeight_le_exterior γ α z αinf hRr1 hzRr hx
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- A fixed exterior disk bounds the Coulomb mass from below by a positive multiple of its
mass. -/
theorem coulombMass_ge_exterior_ball {N : ℕ} (μ : Measure ℂ) (γ : ℝ) (α : Fin N → ℝ)
    (z : Fin N → ℂ) (αinf : ℝ) {Rr : ℝ} (hRr1 : 1 ≤ Rr) (hzRr : ∀ j, 2 * ‖z j‖ ≤ Rr) :
    ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) * ENNReal.ofReal ((Rr + 2) ^ (-|γ * αinf|)) *
        μ (Metric.ball (Rr + 1 : ℝ) (1 / 8)) ≤
      coulombMass γ μ α z αinf := by
  set B : Set ℂ := Metric.ball (Rr + 1 : ℝ) (1 / 8) with hB
  have hnorm : ∀ x ∈ B, Rr + 7 / 8 < ‖x‖ ∧ ‖x‖ < Rr + 9 / 8 := by
    intro x hx
    rw [hB, Metric.mem_ball, dist_eq_norm] at hx
    have hc : ‖(((Rr + 1 : ℝ)) : ℂ)‖ = Rr + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 := norm_sub_norm_le x (((Rr + 1 : ℝ)) : ℂ)
    have h2 := norm_sub_norm_le (((Rr + 1 : ℝ)) : ℂ) x
    rw [norm_sub_rev] at h2
    rw [hc] at h1 h2
    constructor <;> linarith
  rw [coulombMass_eq_lintegral_coulombWeight, (setLIntegral_const _ _).symm]
  trans ∫⁻ x in B, coulombWeight γ α z αinf x ∂μ
  · apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
    intro x hx
    obtain ⟨h1, h2⟩ := hnorm x hx
    refine le_trans ?_ (coulombWeight_ge_exterior γ α z αinf hRr1 hzRr
      (show Rr < ‖x‖ by linarith))
    gcongr
    refine ennreal_ofReal_le_rpow_ofReal_of_mem_Icc (by linarith) ?_ (by linarith) _
    calc (Rr + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      _ ≤ ‖x‖ := by linarith
  exact setLIntegral_le_lintegral _ _

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! # Cameron–Martin tilt for the field, one cutoff chaos and the limit chaos

At a fixed radius the circle cutoff chaos is almost surely a measurable function of the test
field, through its countably many box coordinates. Combined with the finite-cutoff tilt, which
identifies the shifted coordinates, this reduces the joint tilt of the field, one cutoff chaos
and the limit chaos to the field/limit tilt `equatorGFF_GMC_tilt`. -/

/-- Box coordinates of an arbitrary planar measure: total mass and rational lower-box masses. -/
def gmcBoxEval (μ : Measure ℂ) : Option (ℚ × ℚ) → ℝ≥0∞ :=
  fun j => μ (gmcTiltCoordinateSet j)

theorem measurable_gmcBoxEval : Measurable gmcBoxEval := by
  rw [measurable_pi_iff]
  intro j
  exact Measure.measurable_coe (by
      cases j with
      | none => exact MeasurableSet.univ
      | some i => exact gmcLowerBox_measurableSet i)

theorem gmcBoxEval_eq_finiteMeasureEval (μ : FiniteMeasure ℂ) :
    gmcBoxEval μ = gmcFiniteMeasureEval μ := by
  rfl

/-- Weighting a measure by a fixed measurable density is a measurable operation. -/
theorem measurable_measure_withDensity (w : ℂ → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun μ : Measure ℂ => μ.withDensity w) := by
  refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
  conv => rhs; ext μ; rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  fun_prop

/-- A measurable functional of a parameter and a finite measure factors measurably through the
parameter and the box coordinates of the measure. -/
theorem gmc_measurable_factor_finiteEval_param {α : Type*} [MeasurableSpace α]
    (H : α → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun p : α × Measure ℂ => H p.1 p.2)) :
    ∃ G : α × (Option (ℚ × ℚ) → ℝ≥0∞) → ℝ≥0∞, Measurable G ∧
      ∀ (a : α) (μ : FiniteMeasure ℂ), H a (μ : Measure ℂ) = G (a, gmcFiniteMeasureEval μ) := by
  let mA : MeasurableSpace α := inferInstance
  let mFM : MeasurableSpace (FiniteMeasure ℂ) := inferInstance
  let mCoord : MeasurableSpace (Option (ℚ × ℚ) → ℝ≥0∞) := MeasurableSpace.pi
  let j : α × FiniteMeasure ℂ → α × (Option (ℚ × ℚ) → ℝ≥0∞) :=
    fun p => (p.1, gmcFiniteMeasureEval p.2)
  have hSigma : MeasurableSpace.comap j (mA.prod mCoord) = mA.prod mFM := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod,
      show mFM = MeasurableSpace.comap gmcFiniteMeasureEval mCoord from gmcFiniteMeasure_sigma_eq,
      MeasurableSpace.comap_comp]
    rfl
  have hInput : Measurable (fun p : α × FiniteMeasure ℂ => (p.1, (p.2 : Measure ℂ))) :=
    Measurable.prodMk measurable_fst (measurable_subtype_coe.comp measurable_snd)
  have hPull' : @Measurable (α × FiniteMeasure ℂ) ℝ≥0∞
      (MeasurableSpace.comap j (mA.prod mCoord)) _
      (fun p => H p.1 p.2) := by
    exact hSigma ▸ hH.comp hInput
  obtain ⟨G, hG, hGfactor⟩ := hPull'.exists_eq_measurable_comp
  exact ⟨G, hG, fun a μ => congrFun hGfactor (a, μ)⟩

/-- A measurable functional of a parameter and two finite measures factors measurably through
the parameter and the box coordinates of both measures. -/
theorem gmc_measurable_factor_two_finiteEval {α : Type*} [MeasurableSpace α]
    (H : α → Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : α × Measure ℂ × Measure ℂ => H q.1 q.2.1 q.2.2)) :
    ∃ G : α × (Option (ℚ × ℚ) → ℝ≥0∞) × (Option (ℚ × ℚ) → ℝ≥0∞) → ℝ≥0∞, Measurable G ∧
      ∀ (a : α) (μ ν : FiniteMeasure ℂ),
        H a (μ : Measure ℂ) (ν : Measure ℂ) =
          G (a, gmcFiniteMeasureEval μ, gmcFiniteMeasureEval ν) := by
  obtain ⟨G₁, hG₁, hfac₁⟩ := gmc_measurable_factor_finiteEval_param
    (α := α × Measure ℂ) (fun p => H p.1 p.2) (hH.comp (f := fun q : (α × Measure ℂ) × Measure ℂ => (q.1.1, q.1.2, q.2)) (by fun_prop))
  obtain ⟨G₂, hG₂, hfac₂⟩ := gmc_measurable_factor_finiteEval_param
    (α := α × (Option (ℚ × ℚ) → ℝ≥0∞)) (fun p μ => G₁ ((p.1, μ), p.2)) (hG₁.comp (by fun_prop))
  refine ⟨fun q => G₂ ((q.1, q.2.2), q.2.1),
    hG₂.comp (by fun_prop), ?_⟩
  intro a μ ν
  rw [hfac₁ (a, μ) ν, hfac₂ (a, gmcFiniteMeasureEval ν) μ]

/-- Weighting a finite measure by the exponential of a bounded continuous function keeps it
finite. -/
theorem isFiniteMeasure_withDensity_exp_bcf (μ : Measure ℂ) [IsFiniteMeasure μ]
    (γ : ℝ) (c : BoundedContinuousFunction ℂ ℝ) :
    IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) := by
  apply isFiniteMeasure_withDensity
  have hpoint : ∀ x, ENNReal.ofReal (Real.exp (γ * c x)) ≤
      ENNReal.ofReal (Real.exp (|γ| * ‖c‖)) := by
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul _ _]
    gcongr
    exact (Real.norm_eq_abs (c x)).symm.le.trans (c.norm_coe_le_norm x)
  exact ne_of_lt (lt_of_le_of_lt ((lintegral_mono hpoint).trans (lintegral_const _).le)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)))

/-- Cameron–Martin for joint functionals of the test coordinates, one cutoff chaos and the limit
chaos: tilting by `L` multiplies the cutoff chaos by `exp (γ Cov(X_r(x), L))` and the limit chaos
by `exp (γ c)`. With `L = γ X_r(u)` and Tonelli this gives finite-cutoff rooting. -/
theorem equatorGFF_GMC_tilt_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun (r : ℝ) (x : ℂ) => gaussianCovariance P (fun ω => Xc ω x r) L) c atTop)
    (r : ℝ) (H : (TestFn → ℝ) → Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ × Measure ℂ =>
      H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H (fun f => X ω f) (regularizedGMC P Xc γ r ω) (M ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal (Real.exp
          (γ * gaussianCovariance P (fun ω => Xc ω x r) L))))
        ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) ∂P := by
  classical
  /- The box coordinates of a fixed-radius circle cutoff are almost surely a measurable function
of the test field. -/
  have regularizedGMC_boxEval_field_proxy :
      ∃ E : (TestFn → ℝ) → (Option (ℚ × ℚ) → ℝ≥0∞), Measurable E ∧
        ∀ᵐ ω ∂P, gmcBoxEval (regularizedGMC P Xc γ r ω) = E (fun f => X ω f) := by
    obtain ⟨Xr, hXr, hRaw⟩ := exists_raw_equatorGFF_circle_average_witness X hX
    obtain ⟨E, hE, hfac⟩ := (@Measurable.comp Ω (Measure ℂ) (Option (ℚ × ℚ) → ℝ≥0∞)
      (equatorGFFRawDistributionSigma X) _ _ gmcBoxEval _ measurable_gmcBoxEval (regularizedGMC_raw_measurable_of_joint P X hX Xr hXr γ r (hRaw r))).exists_eq_measurable_comp
    refine ⟨E, hE, ?_⟩
    filter_upwards [regularizedGMC_ae_eq_of_circleAverage P X hX Xc Xr hXc hXr γ r] with ω hω
    exact hω ▸ congrFun hfac ω
  obtain ⟨G, hG, hGfac⟩ := gmc_measurable_factor_two_finiteEval H hH
  obtain ⟨E, hE, hEae⟩ := regularizedGMC_boxEval_field_proxy
  let H' : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun φ μ => G (φ, E φ, gmcBoxEval μ)
  have htilt := equatorGFF_GMC_tilt P X hX γ hγ hγ2 M hM Xc hXc L hL c hc H' (hG.comp (measurable_fst.prodMk ((hE.comp measurable_fst).prodMk
    (measurable_gmcBoxEval.comp measurable_snd))))
  /- Under the Cameron–Martin shift the field proxy of the cutoff box coordinates computes the
coordinates of the tilted cutoff chaos, which is moreover almost surely finite. -/
  have hShift :
      ∀ᵐ ω ∂P,
        gmcBoxEval ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
            (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L)))) =
          E (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L) ∧
        (regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
            (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L))) Set.univ ≠ ⊤ := by
    classical
    let _ : IsProbabilityMeasure P := hX.1
    let S : Set ((TestFn → ℝ) × Measure ℂ) :=
      {q | gmcBoxEval q.2 = E q.1} ∩ {q | q.2 Set.univ ≠ ⊤}
    have hS : MeasurableSet S := by
      refine (measurableSet_eq_fun (measurable_gmcBoxEval.comp measurable_snd)
        (hE.comp measurable_fst)).inter ?_
      exact (measurableSet_singleton ⊤).compl.preimage
        ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd)
    let H₀ : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun φ μ => Sᶜ.indicator 1 (φ, μ)
    have hH₀ : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H₀ q.1 q.2) :=
      measurable_one.indicator hS.compl
    have hTilt := equatorGFF_tilted_test_regularizedGMC_cutoff_lintegral
      P X hX Xc hXc γ r L hL H₀ hH₀
    conv at hTilt => lhs; equals 0 =>
      rw [lintegral_eq_zero_iff']
      · filter_upwards [hEae, regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω hfin
        have hmem : ((fun f => X ω f), regularizedGMC P Xc γ r ω) ∈ S :=
          ⟨hω, measure_ne_top _ _⟩
        simp [H₀, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      · exact (Real.measurable_exp.comp_aemeasurable
          (hL.1.aestronglyMeasurable.aemeasurable.sub_const _)).ennreal_ofReal.mul (hH₀.comp ((measurable_pi_iff.mpr (fun f => (hX.2 f).1)).prodMk
          (regularizedGMC_measurable P X hX Xc hXc γ r))).aemeasurable
    have hRightMeas : Measurable (fun ω => H₀
        (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L))))) := by
      exact hH₀.comp ((measurable_pi_iff.mpr (fun f => (hX.2 f).1.add_const _)).prodMk ((measurable_measure_withDensity _ (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((continuous_gaussianCovariance_circle_of_IsGaussianL2Limit P X hX Xc hXc L hL r).measurable.const_mul γ)))).comp
        (regularizedGMC_measurable P X hX Xc hXc γ r)))
    filter_upwards [((lintegral_eq_zero_iff hRightMeas).mp hTilt.symm)] with ω hω
    have hmem : ((fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L),
        (regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L)))) ∈ S := by
      by_contra hnot
      have hone : H₀ (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
          ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
            (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L)))) = 1 := by
        simp [H₀, Set.indicator_of_mem (Set.mem_compl hnot)]
      have h0 := hω
      simp only [Pi.zero_apply] at h0
      rw [h0] at hone
      exact zero_ne_one hone
    exact hmem
  have hMfin := hM.1
  have hleft : ∀ᵐ ω ∂P,
      ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
          H (fun f => X ω f) (regularizedGMC P Xc γ r ω) (M ω) =
        ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
          H' (fun f => X ω f) (M ω) := by
    filter_upwards [hEae, regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω hfin
    congr 1
    have h1 : H (fun f => X ω f) (regularizedGMC P Xc γ r ω) (M ω) =
        G ((fun f => X ω f), gmcFiniteMeasureEval ⟨regularizedGMC P Xc γ r ω, hfin⟩,
          gmcFiniteMeasureEval ⟨M ω, hMfin ω⟩) :=
      hGfac (fun f => X ω f) ⟨regularizedGMC P Xc γ r ω, hfin⟩ ⟨M ω, hMfin ω⟩
    have e1 : gmcFiniteMeasureEval ⟨regularizedGMC P Xc γ r ω, hfin⟩ =
        E (fun f => X ω f) := by
      exact hω.symm ▸ (gmcBoxEval_eq_finiteMeasureEval _).symm
    have e2 : gmcFiniteMeasureEval ⟨M ω, hMfin ω⟩ = gmcBoxEval (M ω) :=
      (gmcBoxEval_eq_finiteMeasureEval _).symm
    rw [h1, e1, e2]
  refine lintegral_congr_ae hleft ▸ Eq.trans htilt (lintegral_congr_ae ?_)
  filter_upwards [hShift] with ω hω
  have hfinR : IsFiniteMeasure ((regularizedGMC P Xc γ r ω).withDensity
      (fun x => ENNReal.ofReal (Real.exp
        (γ * gaussianCovariance P (fun ω => Xc ω x r) L)))) := ⟨hω.2.lt_top⟩
  have hfinM : IsFiniteMeasure ((M ω).withDensity
      (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) := by
    have := hMfin ω
    exact isFiniteMeasure_withDensity_exp_bcf _ γ c
  have h1 : H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
      ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal (Real.exp
        (γ * gaussianCovariance P (fun ω => Xc ω x r) L))))
      ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) =
      G ((fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L),
        gmcFiniteMeasureEval ⟨_, hfinR⟩, gmcFiniteMeasureEval ⟨_, hfinM⟩) :=
    hGfac _ ⟨_, hfinR⟩ ⟨_, hfinM⟩
  have e2 : gmcFiniteMeasureEval ⟨_, hfinM⟩ =
      gmcBoxEval ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) :=
    (gmcBoxEval_eq_finiteMeasureEval _).symm
  rw [h1, show gmcFiniteMeasureEval ⟨_, hfinR⟩ =
      E (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L) by
    exact hω.1.symm ▸ (gmcBoxEval_eq_finiteMeasureEval _).symm,
    e2]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The regularized Coulomb mass as a single-chart integral

The inverted-chart cutoff chaos is the image of the circle-average cutoff chaos under complex
inversion, so the regularized Coulomb mass is the integral of one explicit weight against the
circle-average cutoff chaos: the finite-chart weight times the finite partition function plus the
inverted-chart weight, evaluated at the inverted point, times the inverted partition function. -/

/-- The finite-chart softened Coulomb weight at cutoff `r`. -/
def coulombCutoffFiniteWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) (x : ℂ) : ℝ≥0∞ :=
  (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x / (‖x - z k‖ + Real.exp (-r)))) (γ * α k)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf)

/-- The inverted-chart softened Coulomb weight at cutoff `r`. -/
def coulombCutoffInfinityWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) (u : ℂ) : ℝ≥0∞ :=
  (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus u / (‖1 - z k * u‖ + Real.exp (-r))))
      (γ * α k)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus u / (‖u‖ + Real.exp (-r)))) (γ * αinf)

/-- The single-chart regularized Coulomb weight. -/
def coulombCutoffWeight (partition : GMCChartPartition) {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ) : ℝ≥0∞ :=
  (partition.finiteWeight x : ℝ≥0∞) * coulombCutoffFiniteWeight γ α z αinf r x +
    (partition.infinityWeight x⁻¹ : ℝ≥0∞) * coulombCutoffInfinityWeight γ α z αinf r x⁻¹

theorem measurable_coulombCutoffFiniteWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) : Measurable (coulombCutoffFiniteWeight γ α z αinf r) := by
  unfold coulombCutoffFiniteWeight
  simp only [ENNReal.rpow_eq_pow]
  refine Measurable.mul (Finset.measurable_prod _ fun k _ => ?_) ?_
  · exact (ENNReal.measurable_ofReal.comp (measurable_normPlus.div
      ((measurable_id.sub_const (z k)).norm.add_const _))).pow_const _
  · exact (ENNReal.measurable_ofReal.comp measurable_normPlus).pow_const _

theorem measurable_coulombCutoffInfinityWeight {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) : Measurable (coulombCutoffInfinityWeight γ α z αinf r) := by
  unfold coulombCutoffInfinityWeight
  simp only [ENNReal.rpow_eq_pow]
  refine Measurable.mul (Finset.measurable_prod _ fun k _ => ?_) ?_
  · exact (ENNReal.measurable_ofReal.comp (measurable_normPlus.div
      ((measurable_const.sub (measurable_const.mul measurable_id)).norm.add_const _))).pow_const _
  · exact (ENNReal.measurable_ofReal.comp (measurable_normPlus.div
      (measurable_norm.add_const _))).pow_const _

theorem measurable_coulombCutoffWeight (partition : GMCChartPartition) {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) :
    Measurable (coulombCutoffWeight partition γ α z αinf r) := by
  refine Measurable.add ?_ ?_
  · exact (partition.finiteWeight.continuous.measurable.coe_nnreal_ennreal).mul
      (measurable_coulombCutoffFiniteWeight γ α z αinf r)
  · exact ((partition.infinityWeight.continuous.measurable.comp measurable_inv).coe_nnreal_ennreal).mul
      ((measurable_coulombCutoffInfinityWeight γ α z αinf r).comp measurable_inv)

/-- The regularized Coulomb mass integrates the single-chart weight against the circle-average
cutoff chaos. -/
theorem regularizedCoulombMass_eq_lintegral
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (partition : GMCChartPartition) {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ)
    (ω : Ω) :
    regularizedCoulombMass P Xc γ partition α z αinf r ω =
      ∫⁻ x, coulombCutoffWeight partition γ α z αinf r x ∂regularizedGMC P Xc γ r ω := by
  /- The finite-cutoff chaos after complex inversion is exactly the cutoff chaos formed from the
inverted circle-average profile. The field input is abstract here; the pulled-circle covariance
and admissibility estimates are separate. -/
  have regularizedGMC_map_complexInv
      (hwick : Measurable (fun x => ENNReal.ofReal
        (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))) ) :
      (regularizedGMC P Xc γ r ω).map (fun x : ℂ => x⁻¹) =
        regularizedGMC P (fun ω y s => Xc ω y⁻¹ s) γ r ω := by
    let φ : ℂ → ℂ := fun x => x⁻¹
    have hmeas : Measurable φ := by fun_prop
    let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))
    rw [regularizedGMC_eq_reference_withDensity P Xc γ r ω hwick,
      regularizedGMC_eq_reference_withDensity P _ γ r ω (by
        exact hwick.comp hmeas),
      measurePreserving_involutive_map_withDensity φ gmcReferenceMeasure ⟨hmeas, gmcReferenceMeasure_map_complexInv⟩ (by
        intro x
        simp [φ]) w hwick]
  let _ := hX.1
  have hV : Measurable (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    have hf : Measurable (fun q : ℂ × Ω => Xc q.2 q.1 r ^ 2) :=
      ((hXc.1 r).comp measurable_swap).pow_const 2
    exact hf.stronglyMeasurable.integral_prod_right.measurable
  have hX1 : Measurable (Xc ω · r) :=
    (hXc.1 r).comp (measurable_const.prodMk measurable_id)
  have hfin : Measurable fun x => partition.finiteWeight x *
      coulombCutoffFiniteWeight γ α z αinf r x :=
    (partition.finiteWeight.continuous.measurable.coe_nnreal_ennreal).mul
      (measurable_coulombCutoffFiniteWeight γ α z αinf r)
  have hinf : Measurable fun u => partition.infinityWeight u *
      coulombCutoffInfinityWeight γ α z αinf r u :=
    (partition.infinityWeight.continuous.measurable.coe_nnreal_ennreal).mul
      (measurable_coulombCutoffInfinityWeight γ α z αinf r)
  unfold regularizedCoulombMass
  rw [← regularizedGMC_map_complexInv (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((hX1.const_mul γ).sub (hV.const_mul _))))]
  conv_lhs => lhs; equals ∫⁻ x, (partition.finiteWeight x : ℝ≥0∞) * coulombCutoffFiniteWeight γ α z αinf r x
    ∂regularizedGMC P Xc γ r ω =>
    apply lintegral_congr
    intro x
    rw [coulombCutoffFiniteWeight, mul_assoc]
  conv_lhs => rhs; equals ∫⁻ x, (partition.infinityWeight x⁻¹ : ℝ≥0∞) * coulombCutoffInfinityWeight γ α z αinf r x⁻¹
    ∂regularizedGMC P Xc γ r ω =>
    rw [lintegral_map _ measurable_inv]
    · apply lintegral_congr
      intro x
      rw [coulombCutoffInfinityWeight, mul_assoc]
    · convert hinf using 1
      simp [coulombCutoffInfinityWeight, mul_assoc]
  rw [← lintegral_add_left hfin]
  rfl

/-! # Convergence of the single-chart regularized Coulomb weight

With the cutoff removed, the inverted-chart weight at `x⁻¹` is the Coulomb weight at `x`, so by the
partition of unity the single-chart regularized weight converges to the Coulomb weight. On a set
away from the roots and from infinity every softened factor is the unsoftened factor times
`exp w` with `|w|` controlled by `exp (-r)`, which gives the uniform convergence with an explicit
rate. -/

/-! ### Inversion identities -/

/-- The norm of `1 - w * x⁻¹` in terms of `‖x - w‖`. -/
theorem coulombCutoffLimit_norm_one_sub_mul_inv {x w : ℂ} (hx : x ≠ 0) :
    ‖1 - w * x⁻¹‖ = ‖x - w‖ / ‖x‖ := by
  conv_lhs => arg 1; equals (x - w) / x => field_simp
  rw [norm_div]

/-! ### Softening multiplies a factor by an exponential -/

/-- `|exp w - 1| ≤ |w| exp |w|`. -/
theorem coulombCutoffLimit_abs_exp_sub_one_le (w : ℝ) :
    |Real.exp w - 1| ≤ |w| * Real.exp |w| := by
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    have h1 := Real.one_le_exp hw
    have h2 : (-w + 1) * Real.exp w ≤ 1 := by
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos w).le) ?_
      simp [← Real.exp_add]
    grind
  · rw [abs_of_nonpos hw]
    have h1 := Real.exp_le_one_iff.mpr hw
    have h2 := Real.add_one_le_exp w
    have h3 : 1 ≤ Real.exp (-w) := Real.one_le_exp (by linarith)
    rw [abs_of_nonpos (by linarith)]
    nlinarith

/-- Softening one factor `n / d` to `n / (d + δ)` multiplies it by an exponential `exp w` with
`|w| ≤ |e| δ / ρ2` as soon as `d ≥ ρ2 > 0`. -/
theorem coulombCutoffLimit_factor {n d δ ρ2 : ℝ} (e : ℝ) (hn : 0 < n) (hρ2 : 0 < ρ2)
    (hd : ρ2 ≤ d) (hδ : 0 < δ) :
    ∃ w : ℝ, |w| ≤ |e| * (δ / ρ2) ∧
      ENNReal.rpow (ENNReal.ofReal (n / (d + δ))) e =
        ENNReal.rpow (ENNReal.ofReal (n / d)) e * ENNReal.ofReal (Real.exp w) := by
  have hd0 := lt_of_lt_of_le hρ2 hd
  refine ⟨-(e * Real.log (1 + δ / d)), ?_, ?_⟩
  · rw [abs_neg, abs_mul]
    have ht : 0 ≤ δ / d := by positivity
    have hlog1 : Real.log (1 + δ / d) ≤ δ / d := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ / d)
      linarith
    have hdd := div_le_div_of_nonneg_left hδ.le hρ2 hd
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    bound
  · have h1 : 0 < n / (d + δ) := by positivity
    have h2 : 0 < n / d := by positivity
    rw [coulombWeight_rpow_ofReal h1, coulombWeight_rpow_ofReal h2,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h2.le e)]
    congr 1
    conv_lhs => arg 1; equals n / d * (d / (d + δ)) => field_simp
    rw [Real.mul_rpow h2.le (by positivity), show (d / (d + δ)) ^ e = Real.exp (-(e * Real.log (1 + δ / d))) by
      conv_lhs => arg 1; equals (1 + δ / d)⁻¹ => field_simp
      rw [Real.rpow_def_of_pos (by positivity), Real.log_inv]
      congr 1
      ring]

/-- Softening a finite product of factors multiplies it by one exponential. -/
theorem coulombCutoffLimit_prod {N : ℕ} {n δ ρ2 E : ℝ} (d e : Fin N → ℝ) (hn : 0 < n)
    (hρ2 : 0 < ρ2) (hd : ∀ k, ρ2 ≤ d k) (hδ : 0 < δ) (he : ∀ k, |e k| ≤ E) :
    ∃ w : ℝ, |w| ≤ N * E * (δ / ρ2) ∧
      ∏ k, ENNReal.rpow (ENNReal.ofReal (n / (d k + δ))) (e k) =
        (∏ k, ENNReal.rpow (ENNReal.ofReal (n / d k)) (e k)) * ENNReal.ofReal (Real.exp w) := by
  choose w hw hprod using fun k =>
    coulombCutoffLimit_factor (e k) hn hρ2 (hd k) hδ
  refine ⟨∑ k, w k, ?_, ?_⟩
  · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_of_le_of_eq (Finset.sum_le_sum fun k _ =>
      (hw k).trans (mul_le_mul_of_nonneg_right (he k) (by positivity))) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [Finset.prod_congr rfl fun k _ => hprod k, Finset.prod_mul_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le]

/-- The finite-chart softened weight is the Coulomb weight times an exponential. -/
theorem coulombCutoffLimit_finite_eq {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) {E ρ2 : ℝ} (hρ2 : 0 < ρ2) (hα : ∀ j, |γ * α j| ≤ E) {x : ℂ}
    (hxz : ∀ k, ρ2 ≤ ‖x - z k‖) :
    ∃ w : ℝ, |w| ≤ N * E * (Real.exp (-r) / ρ2) ∧
      coulombCutoffFiniteWeight γ α z αinf r x =
        coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp w) := by
  obtain ⟨w, hw, hprod⟩ := coulombCutoffLimit_prod (n := normPlus x) _
    _ (lt_of_lt_of_le one_pos (le_max_left _ _)) hρ2 hxz (Real.exp_pos (-r)) hα
  refine ⟨w, hw, ?_⟩
  unfold coulombCutoffFiniteWeight coulombWeight
  rw [hprod, mul_right_comm]

/-- The inverted-chart softened weight at `x⁻¹` is the Coulomb weight at `x` times an
exponential. -/
theorem coulombCutoffLimit_infinity_eq {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf r : ℝ) {E ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : ∀ j, |γ * α j| ≤ E)
    (hαinf : |γ * αinf| ≤ E) {x : ℂ} (hx : x ≠ 0) (hxρ : ‖x‖ ≤ 1 / ρ)
    (hxz : ∀ k, ρ ≤ ‖x - z k‖) :
    ∃ w : ℝ, |w| ≤ (N + 1) * E * (Real.exp (-r) / ρ ^ 2) ∧
      coulombCutoffInfinityWeight γ α z αinf r x⁻¹ =
        coulombWeight γ α z αinf x * ENNReal.ofReal (Real.exp w) := by
  have hxpos := norm_pos_iff.mpr hx
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρρ : ρ * ‖x‖ ≤ 1 := by
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hxρ hρ.le) ?_
    field_simp
  have hn : 0 < normPlus x⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨w₁, hw₁, hprod⟩ := coulombCutoffLimit_prod (n := normPlus x⁻¹)
    (fun k => ‖1 - z k * x⁻¹‖) (fun k => γ * α k) hn hρ2 (by
      intro k
      rw [coulombCutoffLimit_norm_one_sub_mul_inv hx, le_div_iff₀ hxpos]
      trans ρ * 1
      · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hρρ hρ.le)
        ring
      simpa using hxz k) (Real.exp_pos (-r)) hα
  obtain ⟨w₂, hw₂, hfac⟩ := coulombCutoffLimit_factor (n := normPlus x⁻¹) (d := ‖x⁻¹‖)
    (δ := Real.exp (-r)) (ρ2 := ρ ^ 2) (γ * αinf) hn hρ2 (by
      rw [norm_inv, ← one_div, le_div_iff₀ hxpos]
      trans ρ * 1
      · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hρρ hρ.le)
        ring
      linarith) (Real.exp_pos (-r))
  refine ⟨w₁ + w₂, ?_, ?_⟩
  · refine le_trans (abs_add_le _ _) ?_
    refine le_of_le_of_eq (add_le_add hw₁ ((hw₂).trans (mul_le_mul_of_nonneg_right hαinf (by positivity)))) ?_
    ring
  · unfold coulombCutoffInfinityWeight
    rw [hprod, hfac]
    conv_rhs => lhs; equals (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x⁻¹ / ‖1 - z k * x⁻¹‖)) (γ * α k)) *
      ENNReal.rpow (ENNReal.ofReal (normPlus x⁻¹ / ‖x⁻¹‖)) (γ * αinf) =>
      symm
      have h1 : ∀ k, normPlus x⁻¹ / ‖1 - z k * x⁻¹‖ = normPlus x / ‖x - z k‖ := by
        intro k
        rw [coulombCutoffLimit_norm_one_sub_mul_inv hx, normPlus_inv_identity hx]
        exact div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hx) _ _
      have h2 : normPlus x⁻¹ / ‖x⁻¹‖ = normPlus x := by
        rw [normPlus_inv_identity hx, norm_inv]
        field_simp
      unfold coulombWeight
      simp only [h1, h2]
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring

/-! ### Combining the two charts -/

/-- A convex combination of two softened copies of `W` is bounded by the bound for `W` times
`exp c`. -/
theorem coulombCutoffLimit_combine_le {W : ℝ≥0∞} {Wb c δ wF wG : ℝ} {fw iw : ℝ≥0}
    (hW : W ≤ ENNReal.ofReal Wb) (hWb : 0 ≤ Wb) (hc : 0 ≤ c) (hδ1 : δ ≤ 1)
    (hfi : fw + iw = 1) (hF : |wF| ≤ c * δ) (hG : |wG| ≤ c * δ) :
    fw * (W * ENNReal.ofReal (Real.exp wF)) +
        iw * (W * ENNReal.ofReal (Real.exp wG)) ≤ ENNReal.ofReal (Wb * Real.exp c) := by
  have hcδ := mul_le_of_le_one_right hc hδ1
  have hwF := (le_abs_self wF).trans (hF.trans hcδ)
  have hwG := (le_abs_self wG).trans (hG.trans hcδ)
  trans W * ENNReal.ofReal (Real.exp c)
  · refine le_of_le_of_eq (b := (fw : ℝ≥0∞) * (W * ENNReal.ofReal (Real.exp c)) +
      (iw : ℝ≥0∞) * (W * ENNReal.ofReal (Real.exp c))) ?_ ?_
    · gcongr
    rw [← add_mul, ← ENNReal.coe_add, hfi, ENNReal.coe_one, one_mul]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul hWb).symm
  gcongr

/-- A convex combination of two softened copies of `W` is within `Wb * (c * exp c) * δ` of `W`. -/
theorem coulombCutoffLimit_combine_sub {W : ℝ≥0∞} {Wb c δ wF wG : ℝ} {fw iw : ℝ≥0}
    (hW : W ≤ ENNReal.ofReal Wb) (hWb : 0 ≤ Wb) (hc : 0 ≤ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfi : fw + iw = 1) (hF : |wF| ≤ c * δ) (hG : |wG| ≤ c * δ) :
    |(fw * (W * ENNReal.ofReal (Real.exp wF)) +
        iw * (W * ENNReal.ofReal (Real.exp wG))).toReal - W.toReal| ≤
      Wb * (c * Real.exp c) * δ := by
  have hWtop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hWtop ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hWtop ENNReal.ofReal_ne_top)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hfi' : (fw : ℝ) + iw = 1 := by exact_mod_cast hfi
  have hkey : ∀ w : ℝ, |w| ≤ c * δ → |Real.exp w - 1| ≤ c * δ * Real.exp c := fun w hw =>
    (coulombCutoffLimit_abs_exp_sub_one_le w).trans
      (mul_le_mul hw (Real.exp_le_exp.mpr (hw.trans (mul_le_of_le_one_right hc hδ1))) (Real.exp_pos _).le
        ((abs_nonneg _).trans hw))
  conv_lhs => rhs; equals fw * W.toReal * (Real.exp wF - 1) +
    iw * W.toReal * (Real.exp wG - 1) =>
    linear_combination W.toReal * hfi'
  refine le_trans (abs_add_le _ _) ?_
  simp
  trans fw * W.toReal * (c * δ * Real.exp c) +
    iw * W.toReal * (c * δ * Real.exp c)
  · bound
  refine le_of_eq_of_le (b := W.toReal * (c * δ * Real.exp c)) ?_ ?_
  · linear_combination (W.toReal * (c * δ * Real.exp c)) * hfi'
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hWb hW) (by positivity)) ?_
  ring

/-! ### Uniform convergence -/

/-- Uniform convergence of the single-chart weight to the Coulomb weight on sets away from the
roots and from infinity. -/
theorem coulombCutoffWeight_sub_coulombWeight_le (partition : GMCChartPartition) (N : ℕ)
    {Zs E ρ : ℝ} (hZs : 0 ≤ Zs) (hE : 0 ≤ E) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ),
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      ‖x‖ ≤ 1 / ρ → (∀ k, ρ ≤ ‖x - z k‖) → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤ ENNReal.ofReal L ∧
      coulombWeight γ α z αinf x ≤ ENNReal.ofReal L ∧
      |(coulombCutoffWeight partition γ α z αinf r x).toReal -
          (coulombWeight γ α z αinf x).toReal| ≤ L * Real.exp (-r) := by
  set S : ℝ := (N + 1) * E with hS
  set c : ℝ := S / ρ ^ 2 with hc
  set L₀ : ℝ := (1 + 1 / ρ + Zs) / ρ with hL₀
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hL₀1 : 1 ≤ L₀ := by
    rw [hL₀, le_div_iff₀ hρ]
    have : 0 ≤ 1 / ρ := by positivity
    linarith
  have hexp1 := Real.one_le_exp hc0
  have hK : 0 ≤ c * Real.exp c := by positivity
  have hL₀0 : 0 ≤ L₀ ^ S := by positivity
  refine ⟨L₀ ^ S * (Real.exp c + c * Real.exp c), by positivity, ?_⟩
  intro γ α z αinf r x hr hz hα hαinf hxρ hxz hx0
  have hδ1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hW : coulombWeight γ α z αinf x ≤ ENNReal.ofReal (L₀ ^ S) := by
    refine (coulombWeight_le_bulk γ α z αinf hρ hρ1 (by positivity) hxρ
      hxz).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hL₀1 (by
      calc ∑ j, |γ * α j| + |γ * αinf| ≤ ∑ _j : Fin N, E + E :=
            add_le_add (Finset.sum_le_sum fun j _ => hα j) hαinf
        _ = S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS]
          ring))
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [hL₀]
    gcongr
  obtain ⟨wF, hwF, hF⟩ := coulombCutoffLimit_finite_eq γ α z αinf r hρ2 hα
    (fun k => (pow_le_of_le_one hρ.le hρ1 two_ne_zero).trans (hxz k))
  obtain ⟨wG, hwG, hG⟩ := coulombCutoffLimit_infinity_eq γ α z αinf r hρ hρ1 hα hαinf hx0 hxρ
    hxz
  have hwF' : |wF| ≤ c * Real.exp (-r) := by
    refine hwF.trans ?_
    rw [hc, hS]
    have : N * E ≤ (N + 1) * E := by linarith
    refine le_of_le_of_eq (b := (N + 1) * E * (Real.exp (-r) / ρ ^ 2)) ?_ ?_
    · gcongr
    ring
  have hwG' : |wG| ≤ c * Real.exp (-r) := by
    refine hwG.trans (le_of_eq ?_)
    ring
  have hfi :=
    partition.sum_one x hx0
  have h2 := coulombCutoffLimit_combine_sub hW hL₀0 hc0 (Real.exp_pos _) hδ1 hfi hwF' hwG'
  unfold coulombCutoffWeight
  rw [hF, hG]
  refine ⟨(coulombCutoffLimit_combine_le hW hL₀0 hc0 hδ1 hfi hwF' hwG').trans (ENNReal.ofReal_le_ofReal ?_), hW.trans (ENNReal.ofReal_le_ofReal ?_),
    h2.trans ?_⟩
  · bound
  · bound
  · bound

end DOZZ.Proofs
