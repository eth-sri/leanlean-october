module

public import RequestProject.HerglotzSchur

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real InnerProductSpace Interval

noncomputable section

namespace PolyaNeumann

def schurKernel (W : ℝ → Ell2 →L[ℂ] Ell2) (θ s : ℝ) : ℂ :=
  (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) -
    (smallB W θ - 2) * conj (smallB W s - 2) / (smallA W : ℂ)

lemma intervalIntegrable_conj' {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => conj (f t)) volume a b :=
  ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2⟩

section SchurPrivate

variable {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}

private def schurRho (γ : ℝ → ℂ) (E : ℝ) (W : ℝ → Ell2 →L[ℂ] Ell2) (θ t : ℝ) : ℂ :=
  (if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)) -
    (smallB W θ - 2) * conj (smallBDer γ E W t) / (smallA W : ℂ)

private lemma volterraKernel_diag (hK : LipschitzWith K γ) (hW : IsTransport γ E W) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) : volterraKernel W θ θ = 1 := by
  have hu := transport_mem_unitary hK hW hθ
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hu
  rw [volterraKernel, ← ContinuousLinearMap.mul_apply, hu.2, ContinuousLinearMap.one_apply]; simp [basisVec]

private lemma conj_volterraKernel (W : ℝ → Ell2 →L[ℂ] Ell2) (θ s : ℝ) :
    conj (volterraKernel W s θ) = volterraKernel W θ s := by
  rw [volterraKernel, volterraKernel, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left]

private lemma smallB_end_sub (hK : LipschitzWith K γ) (hW : IsTransport γ E W) :
    smallB W (2 * π) - smallB W 0 = Complex.I * smallA W := by
  have hu := transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hu
  have h1 : W (2 * π) (ContinuousLinearMap.adjoint (W (2 * π)) (basisVec 0)) = basisVec 0 := by
    rw [← ContinuousLinearMap.mul_apply, hu.2, ContinuousLinearMap.one_apply]
  have h2 : (ContinuousLinearMap.adjoint (W (2 * π)) (basisVec 0) : ℕ → ℂ) 0 = conj ((W (2 * π) (basisVec 0) : ℕ → ℂ) 0) := by
    rw [← inner_basisVec, ← inner_basisVec, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  unfold smallB radialVec smallA
  rw [transport_zero_eq hW, ContinuousLinearMap.one_apply, map_add, h1]
  simp only [lp.coeFn_add, Pi.add_apply, h2, basisVec_coord]; apply Complex.ext <;> simp <;> ring

private lemma kernelRho_ii (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (θ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) : IntervalIntegrable (kernelRho γ E W θ) volume 0 t := by
  have h := transport_coord_intervalIntegrable' hK hW (ContinuousLinearMap.adjoint (W θ) (basisVec 0)) 0 ht
  simp only [transportCoeff_coord_zero] at h; exact intervalIntegrable_conj' h

private lemma smallBDer_ii (hK : LipschitzWith K γ) (hW : IsTransport γ E W)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) : IntervalIntegrable (smallBDer γ E W) volume 0 t := by
  have h := transport_coord_intervalIntegrable' hK hW (radialVec W) 0 ht
  simp only [transportCoeff_coord_zero] at h; exact h

private lemma schurRho0_ii (hK : LipschitzWith K γ) (hW : IsTransport γ E W) {θ s : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) (hs : s ∈ Icc 0 (2 * π)) :
    IntervalIntegrable (fun t => if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)) volume 0 s := by
  have hi := kernelRho_ii hK hW θ hs
  rcases le_or_gt s θ with hsθ | hθs
  · exact (hi.const_mul Complex.I).congr fun t ht => by rw [uIoc_of_le hs.1] at ht; exact (if_pos (ht.2.trans hsθ)).symm
  · have hiθ := kernelRho_ii hK hW θ hθ
    exact ((hiθ.const_mul Complex.I).congr fun t ht => by rw [uIoc_of_le hθ.1] at ht; exact (if_pos ht.2).symm).trans
      (((hiθ.symm.trans hi).const_mul Complex.I).neg.congr fun t ht => by rw [uIoc_of_le hθs.le] at ht; exact (if_neg (not_le.mpr ht.1)).symm)

private lemma schurKernel_props (hK : LipschitzWith K γ) (hE : 0 ≤ E) (hW : IsTransport γ E W)
    (ha : smallA W ≠ 0) {B : ℝ} (hB : ∀ t ∈ Icc 0 (2 * π), ‖smallBDer γ E W t‖ ≤ B) :
    (∀ θ ∈ Icc 0 (2 * π), AEStronglyMeasurable (schurRho γ E W θ) (volume.restrict (Icc 0 (2 * π)))) ∧
    (∀ θ ∈ Icc 0 (2 * π), ∀ t ∈ Icc 0 (2 * π), ‖schurRho γ E W θ t‖ ≤
      K * (shiftConst * K) * E * (2 * π) + (‖smallB W 0 - 2‖ + B * (2 * π)) * B / |smallA W|) ∧
    (∀ θ ∈ Icc 0 (2 * π), ∀ s ∈ Icc 0 (2 * π),
      schurKernel W θ s = schurKernel W θ 0 + ∫ t in (0 : ℝ)..s, schurRho γ E W θ t) ∧
    (∀ θ₁ ∈ Icc 0 (2 * π), ∀ θ₂ ∈ Icc 0 (2 * π), ∀ t ∈ Icc 0 (2 * π),
      ‖schurRho γ E W θ₁ t - schurRho γ E W θ₂ t‖ ≤ (K * (shiftConst * K) * E + B * B / |smallA W|) * |θ₁ - θ₂|) ∧
    (∀ θ ∈ Icc 0 (2 * π), schurKernel W θ (2 * π) = schurKernel W θ 0) ∧
    (∀ s ∈ Icc 0 (2 * π), schurKernel W (2 * π) s = schurKernel W 0 s) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  have hL : (2 * π) ∈ Icc 0 (2 * π) := ⟨by positivity, le_rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  have hβsub {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc 0 (2 * π)) (h₂ : θ₂ ∈ Icc 0 (2 * π)) :
      ‖(smallB W θ₁ - 2) - (smallB W θ₂ - 2)‖ ≤ B * |θ₁ - θ₂| := by
    rw [show (smallB W θ₁ - 2) - (smallB W θ₂ - 2) = ∫ t in θ₂..θ₁, smallBDer γ E W t by
      rw [smallB_eq hK hW h₁, smallB_eq hK hW h₂, ← intervalIntegral.integral_interval_sub_left (smallBDer_ii hK hW h₁) (smallBDer_ii hK hW h₂)]; ring]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hB t (by
      rcases mem_uIcc.mp (uIoc_subset_uIcc ht) with h | h <;> exact ⟨by linarith [h₁.1, h₂.1, h.1], by linarith [h₁.2, h₂.2, h.2]⟩)
  have hadd (θ : ℝ) : volterraKernel W θ (2 * π) + volterraKernel W θ 0 = smallB W θ := by
    rw [volterraKernel, volterraKernel, transport_zero_eq hW, smallB, ← inner_basisVec, ← inner_add_right, ← map_add, radialVec,
      ← ContinuousLinearMap.star_eq_adjoint (1 : Ell2 →L[ℂ] Ell2), star_one, ContinuousLinearMap.one_apply, add_comm]
  have hk0_le {θ s : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hθs : θ ≤ s) :
      (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) =
      -(Complex.I * (volterraKernel W θ s - 1)) := by
    split_ifs with h
    · have := le_antisymm h hθs; subst this; rw [volterraKernel_diag hK hW hθ]; ring
    · rfl
  refine ⟨fun θ hθ => ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
      ((schurRho0_ii hK hW hθ hL).sub (((intervalIntegrable_conj' (smallBDer_ii hK hW hL)).const_mul _).div_const _))).aestronglyMeasurable,
    fun θ hθ t ht => ?_, fun θ hθ s hs => ?_, fun θ₁ h₁ θ₂ h₂ t ht => ?_, fun θ hθ => ?_, fun s hs => ?_⟩
  · have hdist : |θ - t| ≤ 2 * π := abs_le.mpr ⟨by linarith [hθ.1, ht.2], by linarith [hθ.2, ht.1]⟩
    have hk : ‖kernelRho γ E W θ t‖ ≤ K * (shiftConst * K) * E * (2 * π) := by
      have h := norm_kernelRho_sub_le hK hE hW hθ ht ht; rw [kernelRho_diag hK hW ht, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hdist (by have := shiftConst_nonneg; positivity))
    have h0' : ‖if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)‖ ≤ K * (shiftConst * K) * E * (2 * π) := by
      split_ifs <;> simpa [norm_mul, Complex.norm_I] using hk
    have hβ : ‖smallB W θ - 2‖ ≤ ‖smallB W 0 - 2‖ + B * (2 * π) := by
      have h := hβsub hθ h0; rw [sub_zero, abs_of_nonneg hθ.1] at h
      have h3 := norm_add_le (smallB W 0 - 2) ((smallB W θ - 2) - (smallB W 0 - 2)); rw [add_sub_cancel] at h3; nlinarith [hθ.2]
    have h1 : ‖(smallB W θ - 2) * conj (smallBDer γ E W t) / (smallA W : ℂ)‖ ≤ (‖smallB W 0 - 2‖ + B * (2 * π)) * B / |smallA W| := by
      rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (mul_le_mul hβ (hB t ht) (norm_nonneg _) (by positivity)) (abs_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add h0' h1)
  · have hi0 := schurRho0_ii hK hW hθ hs
    have hi1 : IntervalIntegrable (fun t => (smallB W θ - 2) * conj (smallBDer γ E W t) / (smallA W : ℂ)) volume 0 s :=
      ((intervalIntegrable_conj' (smallBDer_ii hK hW hs)).const_mul _).div_const _
    have hint : ∫ t in (0 : ℝ)..s, schurRho γ E W θ t =
        (∫ t in (0 : ℝ)..s, if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)) -
          (smallB W θ - 2) * conj (∫ t in (0 : ℝ)..s, smallBDer γ E W t) / (smallA W : ℂ) := by
      unfold schurRho; rw [intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, intervalIntegral_conj]
    have hk0 : (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) =
        (if (0 : ℝ) ≤ θ then Complex.I * (volterraKernel W θ 0 - 1) else -(Complex.I * (volterraKernel W θ 0 - 1))) +
        ∫ t in (0 : ℝ)..s, if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t) := by
      rw [if_pos hθ.1]
      rcases le_or_gt s θ with hsθ | hθs
      · rw [if_pos hsθ, intervalIntegral.integral_congr (g := fun t => Complex.I * kernelRho γ E W θ t) fun t ht => by rw [uIcc_of_le hs.1] at ht; exact if_pos (ht.2.trans hsθ),
          intervalIntegral.integral_const_mul, volterraKernel_eq_integral hK hW θ hs]; ring
      · have hi := kernelRho_ii hK hW θ hs; have hiθ := kernelRho_ii hK hW θ hθ
        have i1 : IntervalIntegrable (fun t => if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)) volume 0 θ :=
          (hiθ.const_mul Complex.I).congr fun t ht => by rw [uIoc_of_le hθ.1] at ht; exact (if_pos ht.2).symm
        have i2 : IntervalIntegrable (fun t => if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)) volume θ s :=
          ((hiθ.symm.trans hi).const_mul Complex.I).neg.congr fun t ht => by rw [uIoc_of_le hθs.le] at ht; exact (if_neg (not_le.mpr ht.1)).symm
        have c1 : ∫ t in (0 : ℝ)..θ, (if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)) =
            ∫ t in (0 : ℝ)..θ, Complex.I * kernelRho γ E W θ t :=
          intervalIntegral.integral_congr fun t ht => by rw [uIcc_of_le hθ.1] at ht; exact if_pos ht.2
        have c2 : ∫ t in θ..s, (if t ≤ θ then Complex.I * kernelRho γ E W θ t else -(Complex.I * kernelRho γ E W θ t)) =
            ∫ t in θ..s, -(Complex.I * kernelRho γ E W θ t) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le hθs.le] at ht
            rcases eq_or_lt_of_le ht.1 with rfl | h
            · simp [kernelRho_diag hK hW hθ]
            · exact if_neg (not_le.mpr h)
        have e2 := volterraKernel_eq_integral hK hW θ hθ; rw [volterraKernel_diag hK hW hθ] at e2
        rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, c1, c2, intervalIntegral.integral_neg,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, if_neg (not_le.mpr hθs),
          ← intervalIntegral.integral_interval_sub_left hi hiθ, volterraKernel_eq_integral hK hW θ hs]
        linear_combination (2 * Complex.I) * e2
    rw [hint, schurKernel, schurKernel, hk0, show smallB W s - 2 = (smallB W 0 - 2) + ∫ t in (0 : ℝ)..s, smallBDer γ E W t by rw [smallB_eq hK hW hs]; ring, map_add]; ring
  · rw [show schurRho γ E W θ₁ t - schurRho γ E W θ₂ t =
      ((if t ≤ θ₁ then Complex.I * kernelRho γ E W θ₁ t else -(Complex.I * kernelRho γ E W θ₁ t)) -
        (if t ≤ θ₂ then Complex.I * kernelRho γ E W θ₂ t else -(Complex.I * kernelRho γ E W θ₂ t))) -
      ((smallB W θ₁ - 2) - (smallB W θ₂ - 2)) * conj (smallBDer γ E W t) / (smallA W : ℂ) by unfold schurRho; ring]
    refine (norm_sub_le _ _).trans ?_
    have h1' : ‖(if t ≤ θ₁ then Complex.I * kernelRho γ E W θ₁ t else -(Complex.I * kernelRho γ E W θ₁ t)) -
        (if t ≤ θ₂ then Complex.I * kernelRho γ E W θ₂ t else -(Complex.I * kernelRho γ E W θ₂ t))‖ ≤ K * (shiftConst * K) * E * |θ₁ - θ₂| := by
      have hd (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) : ‖kernelRho γ E W θ t‖ ≤ K * (shiftConst * K) * E * |θ - t| := by
        have h := norm_kernelRho_sub_le hK hE hW hθ ht ht; rwa [kernelRho_diag hK hW ht, sub_zero] at h
      split_ifs with ha' hb' hb'
      · rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]; exact norm_kernelRho_sub_le hK hE hW h₁ h₂ ht
      · push Not at hb'
        calc _ ≤ ‖kernelRho γ E W θ₁ t‖ + ‖kernelRho γ E W θ₂ t‖ := by rw [sub_neg_eq_add, ← mul_add, norm_mul, Complex.norm_I, one_mul]; exact norm_add_le _ _
          _ ≤ K * (shiftConst * K) * E * |θ₁ - t| + K * (shiftConst * K) * E * |θ₂ - t| := add_le_add (hd θ₁ h₁) (hd θ₂ h₂)
          _ = K * (shiftConst * K) * E * |θ₁ - θ₂| := by rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; ring
      · push Not at ha'
        calc _ ≤ ‖kernelRho γ E W θ₁ t‖ + ‖kernelRho γ E W θ₂ t‖ := by rw [← neg_add', ← mul_add, norm_neg, norm_mul, Complex.norm_I, one_mul]; exact norm_add_le _ _
          _ ≤ K * (shiftConst * K) * E * |θ₁ - t| + K * (shiftConst * K) * E * |θ₂ - t| := add_le_add (hd θ₁ h₁) (hd θ₂ h₂)
          _ = K * (shiftConst * K) * E * |θ₁ - θ₂| := by rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; ring
      · rw [neg_sub_neg, ← mul_sub, norm_mul, Complex.norm_I, one_mul, norm_sub_rev]; exact norm_kernelRho_sub_le hK hE hW h₁ h₂ ht
    have h2' : ‖((smallB W θ₁ - 2) - (smallB W θ₂ - 2)) * conj (smallBDer γ E W t) / (smallA W : ℂ)‖ ≤ B * B / |smallA W| * |θ₁ - θ₂| := by
      rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (abs_pos.mpr ha)]
      exact (mul_le_mul (hβsub h₁ h₂) (hB t ht) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    linarith
  · have ha' : (smallA W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hcb : conj (smallB W (2 * π) - 2) = conj (smallB W 0 - 2) - Complex.I * smallA W := by
      rw [show smallB W (2 * π) - 2 = (smallB W 0 - 2) + Complex.I * smallA W by linear_combination smallB_end_sub hK hW,
        map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    unfold schurKernel; rw [hk0_le hθ hθ.2, if_pos hθ.1, hcb]; field_simp; linear_combination (-(Complex.I * smallA W)) * hadd θ
  · have ha' : (smallA W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hk : volterraKernel W (2 * π) s + volterraKernel W 0 s = conj (smallB W s) := by
      rw [← conj_volterraKernel W (2 * π) s, ← conj_volterraKernel W 0 s, ← map_add, hadd]
    unfold schurKernel; rw [hk0_le h0 hs.1, if_pos hs.2]; field_simp; rw [map_sub, map_ofNat]
    linear_combination (Complex.I * smallA W) * hk - (conj (smallB W s) - 2) * smallB_end_sub hK hW

theorem norm_schurKernel_form_le (hK : LipschitzWith K γ) (hE : 0 ≤ E) (hW : IsTransport γ E W)
    (ha : smallA W ≠ 0) {B : ℝ} (hB : ∀ t ∈ Icc 0 (2 * π), ‖smallBDer γ E W t‖ ≤ B)
    {g : ℝ → ℂ} {Bg : ℝ} (hg : AEStronglyMeasurable g volume) (hgB : ∀ t, ‖g t‖ ≤ Bg)
    (hG : ∫ t in (0 : ℝ)..(2 * π), g t = 0) (c : ℂ) :
    ‖∫ θ in (0 : ℝ)..(2 * π), conj (g θ) * ∫ s in (0 : ℝ)..(2 * π), schurKernel W θ s * g s‖ ≤
      (K * (shiftConst * K) * E + B * B / |smallA W|) *
        (∫ t in (0 : ℝ)..(2 * π), ‖(∫ u in (0 : ℝ)..t, g u) - c‖) ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by positivity⟩)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := schurKernel_props hK hE hW ha hB
  exact norm_kernel_form_le (by positivity) (by have := shiftConst_nonneg; positivity) hg hgB h1 h2 h3 h4 h5 h6 hG c

theorem re_volterra_sub_schur_eq (hK : LipschitzWith K γ) (hE : 0 ≤ E)
    (hW : IsTransport γ E W) (ha : smallA W ≠ 0) {g : ℝ → ℂ} {Bg : ℝ}
    (hg : AEStronglyMeasurable g volume) (hgB : ∀ t, ‖g t‖ ≤ Bg)
    (hG : ∫ t in (0 : ℝ)..(2 * π), g t = 0) {h : ℝ → ℂ}
    (hh : IntervalIntegrable (fun θ => conj (g θ) * h θ) volume 0 (2 * π)) :
    (∫ θ in (0 : ℝ)..(2 * π), conj (g θ) *
        (2 * h θ + Complex.I * (volterraOp W g θ - volterraOpAdj W g θ))).re -
      ‖∫ θ in (0 : ℝ)..(2 * π), conj (smallB W θ) * g θ‖ ^ 2 / smallA W =
    (∫ θ in (0 : ℝ)..(2 * π), conj (g θ) *
        (2 * h θ + Complex.I * (2 * ∫ s in (0 : ℝ)..θ, g s))).re +
      (∫ θ in (0 : ℝ)..(2 * π), conj (g θ) *
        ∫ s in (0 : ℝ)..(2 * π), schurKernel W θ s * g s).re := by
  have hL : (0 : ℝ) ≤ 2 * π := by positivity
  have hgi : IntervalIntegrable g volume 0 (2 * π) := intervalIntegrable_of_norm_le hg hgB _ _
  have hcg := intervalIntegrable_conj' hgi
  have hBcont : ContinuousOn (smallB W) (Icc 0 (2 * π)) :=
    (show ContinuousOn (fun s => ⟪basisVec 0, W s (radialVec W)⟫_ℂ) (Icc 0 (2 * π)) from
      continuousOn_const.inner (hW.1.clm_apply continuousOn_const)).congr fun s _ => by beta_reduce; rw [smallB, inner_basisVec]
  have hbc : ContinuousOn (fun s => conj (smallB W s)) (uIcc 0 (2 * π)) := by rw [uIcc_of_le hL]; exact Complex.continuous_conj.comp_continuousOn hBcont
  have hB1 : IntervalIntegrable (fun s => conj (smallB W s) * g s) volume 0 (2 * π) := hgi.continuousOn_mul hbc
  let Y := ∫ θ in (0 : ℝ)..(2 * π), conj (smallB W θ) * g θ
  let Φ := fun θ => ∫ s in (0 : ℝ)..(2 * π), schurKernel W θ s * g s
  have hB : ∀ t ∈ Icc 0 (2 * π), ‖smallBDer γ E W t‖ ≤ Real.sqrt E * K * 2 := fun t ht =>
    (norm_coeffTerm_le (norm_deriv_le_of_lipschitz hK)).trans (by
      have h1 : ‖(W t (radialVec W) : ℕ → ℂ) 1‖ ≤ 2 := (norm_coord_le _ _).trans (((W t).le_opNorm _).trans
        ((mul_le_mul (norm_transport_le_one hK hW ht) (norm_radialVec_le hK hW) (norm_nonneg _) zero_le_one).trans (by norm_num)))
      gcongr)
  obtain ⟨hp1, hp2, hp3, hp4, hp5, _⟩ := schurKernel_props hK hE hW ha hB
  let B := Real.sqrt E * K * 2
  let M := (K : ℝ) * (shiftConst * K) * E + B * B / |smallA W|
  have hGc : ContinuousOn (fun θ => ∫ s in (0 : ℝ)..θ, g s) (Icc 0 (2 * π)) := continuousOn_primitive_of_bound hL hg.restrict fun _ _ => hgB _
  have hΦc : ContinuousOn Φ (uIcc 0 (2 * π)) := by
    rw [uIcc_of_le hL]
    have hBg : 0 ≤ Bg := (norm_nonneg _).trans (hgB 0)
    have hM0 : 0 ≤ M := by have := shiftConst_nonneg; positivity
    have hrep (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) : Φ θ = -∫ t in (0 : ℝ)..(2 * π), schurRho γ E W θ t * ((∫ u in (0 : ℝ)..t, g u) - 0) :=
      kernel_integral_eq hL hg.restrict (fun _ _ => hgB _) (hp1 θ hθ) (hp2 θ hθ) (hp3 θ hθ) (hp5 θ hθ) hG 0
    have hint (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) : IntervalIntegrable (fun t => schurRho γ E W θ t * ((∫ u in (0 : ℝ)..t, g u) - 0)) volume 0 (2 * π) :=
      intervalIntegrable_of_restrict_bound ((hp1 θ hθ).mul ((hGc.sub continuousOn_const).aestronglyMeasurable measurableSet_Icc))
        (B := (K * (shiftConst * K) * E * (2 * π) + (‖smallB W 0 - 2‖ + B * (2 * π)) * B / |smallA W|) * (Bg * (2 * π)))
        (fun t ht => by simp only [Pi.mul_apply, Pi.sub_apply, sub_zero, norm_mul]; exact mul_le_mul (hp2 θ hθ t ht) (norm_primitive_le (fun _ _ => hgB _) ht) (norm_nonneg _) ((norm_nonneg _).trans (hp2 θ hθ t ht)))
        ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩
    refine (LipschitzOnWith.of_dist_le_mul (K := (M * (Bg * (2 * π)) * (2 * π)).toNNReal) fun θ₁ h₁ θ₂ h₂ => ?_).continuousOn
    rw [hrep θ₁ h₁, hrep θ₂ h₂, dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity), neg_sub_neg, ← intervalIntegral.integral_sub (hint θ₂ h₂) (hint θ₁ h₁)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * |θ₁ - θ₂| * (Bg * (2 * π))) fun t ht => ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hL]; ring)
    rw [uIoc_of_le hL] at ht; rw [← sub_mul, norm_mul, sub_zero, norm_sub_rev]
    exact mul_le_mul (hp4 θ₁ h₁ θ₂ h₂ t ⟨ht.1.le, ht.2⟩) (norm_primitive_le (fun _ _ => hgB _) ⟨ht.1.le, ht.2⟩) (norm_nonneg _) (by positivity)
  have hGc' : ContinuousOn (fun θ => ∫ s in (0 : ℝ)..θ, g s) (uIcc 0 (2 * π)) := by rwa [uIcc_of_le hL]
  have i1 : IntervalIntegrable (fun θ => conj (g θ) * (2 * h θ + Complex.I * (2 * ∫ s in (0 : ℝ)..θ, g s))) volume 0 (2 * π) :=
    ((hh.const_mul 2).add (hcg.mul_continuousOn ((hGc'.const_smul (2 : ℂ)).const_smul Complex.I))).congr fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have i2 : IntervalIntegrable (fun θ => conj (g θ) * Φ θ) volume 0 (2 * π) := hcg.mul_continuousOn hΦc
  have i3 : IntervalIntegrable (fun θ => conj (g θ) * (smallB W θ - 2) * Y / (smallA W : ℂ)) volume 0 (2 * π) :=
    ((hcg.mul_continuousOn (by rw [uIcc_of_le hL]; exact hBcont.sub continuousOn_const)).mul_const Y).div_const _
  have hpt (θ : ℝ) (hθ : θ ∈ uIcc 0 (2 * π)) : conj (g θ) * (2 * h θ + Complex.I * (volterraOp W g θ - volterraOpAdj W g θ)) =
      conj (g θ) * (2 * h θ + Complex.I * (2 * ∫ s in (0 : ℝ)..θ, g s)) + conj (g θ) * Φ θ + conj (g θ) * (smallB W θ - 2) * Y / (smallA W : ℂ) := by
    rw [uIcc_of_le hL] at hθ
    have hsub1 : uIcc 0 θ ⊆ uIcc 0 (2 * π) := by rw [uIcc_of_le hθ.1, uIcc_of_le hL]; exact Icc_subset_Icc le_rfl hθ.2
    have hsub2 : uIcc θ (2 * π) ⊆ uIcc 0 (2 * π) := by rw [uIcc_of_le hθ.2, uIcc_of_le hL]; exact Icc_subset_Icc hθ.1 le_rfl
    have hwc : ContinuousOn (volterraKernel W θ) (uIcc 0 (2 * π)) := by
      rw [uIcc_of_le hL]
      exact continuousOn_const.inner ((W θ).continuous.comp_continuousOn (((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Ell2) (F := Ell2)).continuous.comp_continuousOn hW.1).clm_apply continuousOn_const))
    have hg1 := hgi.mono_set hsub1; have hg2 := hgi.mono_set hsub2
    have hw1 := hg1.continuousOn_mul (hwc.mono hsub1); have hw2 := hg2.continuousOn_mul (hwc.mono hsub2)
    have A1 : IntervalIntegrable (fun s => (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) * g s) volume 0 θ :=
      ((hw1.sub hg1).const_mul Complex.I).congr fun s hs => by rw [uIoc_of_le hθ.1] at hs; simp only [if_pos hs.2]; ring
    have A2 : IntervalIntegrable (fun s => (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) * g s) volume θ (2 * π) :=
      ((hw2.sub hg2).const_mul Complex.I).neg.congr fun s hs => by rw [uIoc_of_le hθ.2] at hs; simp only [if_neg (not_le.mpr hs.1), Pi.neg_apply]; ring
    have I1 : ∫ s in (0 : ℝ)..θ, (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) * g s =
        Complex.I * (volterraOp W g θ - ∫ s in (0 : ℝ)..θ, g s) := by
      rw [intervalIntegral.integral_congr (g := fun s => Complex.I * (volterraKernel W θ s * g s - g s)) fun s hs => by rw [uIcc_of_le hθ.1] at hs; simp only [if_pos hs.2]; ring,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hw1 hg1]; rfl
    have I2 : ∫ s in θ..(2 * π), (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) * g s =
        -(Complex.I * (volterraOpAdj W g θ - ∫ s in θ..(2 * π), g s)) := by
      rw [intervalIntegral.integral_congr (g := fun s => -(Complex.I * (volterraKernel W θ s * g s - g s))) fun s hs => by
          rw [uIcc_of_le hθ.2] at hs
          split_ifs with h
          · have := le_antisymm h hs.1; subst this; simp [volterraKernel_diag hK hW hθ]
          · ring,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hw2 hg2]
      unfold volterraOpAdj; simp only [conj_volterraKernel]
    have hsplit : ∫ s in θ..(2 * π), g s = -∫ s in (0 : ℝ)..θ, g s := by
      have := intervalIntegral.integral_add_adjacent_intervals hg1 hg2; rw [hG] at this; linear_combination this
    have hB2 : IntervalIntegrable (fun s => (smallB W θ - 2) * (conj (smallB W s - 2) * g s) / (smallA W : ℂ)) volume 0 (2 * π) :=
      (((((hB1.sub (hgi.const_mul 2)).const_mul (smallB W θ - 2)).div_const (smallA W : ℂ) :
        IntervalIntegrable (fun s => (smallB W θ - 2) * (conj (smallB W s) * g s - 2 * g s) / (smallA W : ℂ)) volume 0 (2 * π))).congr
        fun _ _ => by simp only [map_sub, map_ofNat]; ring)
    have hrk : ∫ s in (0 : ℝ)..(2 * π), (smallB W θ - 2) * (conj (smallB W s - 2) * g s) / (smallA W : ℂ) = (smallB W θ - 2) * Y / (smallA W : ℂ) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]; congr 2
      rw [intervalIntegral.integral_congr (g := fun s => conj (smallB W s) * g s - 2 * g s) fun _ _ => by simp only [map_sub, map_ofNat]; ring,
        intervalIntegral.integral_sub hB1 (hgi.const_mul 2), intervalIntegral.integral_const_mul, hG, mul_zero, sub_zero]
    have hΦeq : Φ θ = Complex.I * (volterraOp W g θ - volterraOpAdj W g θ) - 2 * Complex.I * (∫ s in (0 : ℝ)..θ, g s) - (smallB W θ - 2) * Y / (smallA W : ℂ) := by
      dsimp [Φ]
      rw [intervalIntegral.integral_congr (g := fun s => (if s ≤ θ then Complex.I * (volterraKernel W θ s - 1) else -(Complex.I * (volterraKernel W θ s - 1))) * g s -
          (smallB W θ - 2) * (conj (smallB W s - 2) * g s) / (smallA W : ℂ)) fun _ _ => by unfold schurKernel; ring,
        intervalIntegral.integral_sub (A1.trans A2) hB2, hrk, ← intervalIntegral.integral_add_adjacent_intervals A1 A2, I1, I2, hsplit]; ring
    rw [hΦeq]; ring
  have h3 : ∫ θ in (0 : ℝ)..(2 * π), conj (g θ) * (smallB W θ - 2) * Y / (smallA W : ℂ) = conj Y * Y / (smallA W : ℂ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const]; congr 2
    rw [intervalIntegral.integral_congr (g := fun θ => conj (conj (smallB W θ) * g θ) - 2 * conj (g θ)) fun _ _ => by simp only [map_mul, Complex.conj_conj]; ring,
      intervalIntegral.integral_sub (intervalIntegrable_conj' hB1) (hcg.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral_conj, intervalIntegral_conj, hG, map_zero, mul_zero, sub_zero]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    h3, Complex.conj_mul', Complex.add_re, Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]; ring

end SchurPrivate

end PolyaNeumann

end
