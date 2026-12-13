/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.FourPointWard

/-! # Wirtinger derivatives of the Ward-identity weights -/

@[expose] public section

namespace DOZZ.Proofs

/-- The rational function of the Ward identity (same as in GCutoff, defined here independently). -/
noncomputable def bpzGfun (z x : ℂ) : ℂ := x * (x - 1) / (z - x)

private theorem bpz_conj_mul_self (u : ℂ) :
    ((u.re : ℂ) - Complex.I * (u.im : ℂ)) * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; apply Complex.ext <;> simp <;> ring

/-- The derivative of `k̃`, its Wirtinger form and a bound. -/
theorem bpz_tildeWeight_hasFDerivAt {γ χ α₁ α₂ : ℝ} {z x : ℂ} (hx : x ∈ bpzRegular z) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (bpzTildeWeight γ χ α₁ α₂ z) L x ∧
      ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2 =
        (bpzTildeWeight γ χ α₁ α₂ z x : ℂ) *
          ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1)) ∧
      ‖L‖ ≤ bpzTildeWeight γ χ α₁ α₂ z x *
        (|γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖) := by
  have hpow (c : ℂ) (p : ℝ) (hxc : x ≠ c) :
      let D := (p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)
      HasFDerivAt (fun y => ‖y - c‖ ^ p) D x ∧
      ((D 1 : ℂ) - Complex.I * (D Complex.I : ℂ)) / 2 = ((p / 2 * ‖x - c‖ ^ p : ℝ) : ℂ) / (x - c) ∧
      ‖D‖ = |p| * ‖x - c‖ ^ p / ‖x - c‖ := by
    have hu := sub_ne_zero.mpr hxc
    have hn : 0 < ‖x - c‖ := norm_pos_iff.mpr hu
    refine ⟨?_, ?_, ?_⟩
    · have h2 : HasFDerivAt (fun y : ℂ => ‖y - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x := by
        simpa [ContinuousLinearMap.comp_id] using ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).sub_const c)
      have h3 := h2.rpow_const (p := p / 2) (Or.inl (pow_ne_zero 2 hn.ne'))
      have he (y : ℂ) : ‖y - c‖ ^ p = (‖y - c‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
      have he2 : (‖x - c‖ ^ 2) ^ (p / 2 - 1) = ‖x - c‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
      rw [show (fun y : ℂ => ‖y - c‖ ^ p) = fun y => (‖y - c‖ ^ 2) ^ (p / 2) from funext he]
      refine h3.congr_fderiv (by rw [he2]; ext h; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]; ring)
    · have hp : ‖x - c‖ ^ p = ‖x - c‖ ^ (p - 2) * ‖x - c‖ ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn]; congr 1; push_cast; ring
      simp only [smul_apply, smul_eq_mul, bpzSoft_innerSL_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      rw [hp, eq_div_iff hu]
      have key := bpz_conj_mul_self (x - c); push_cast at key ⊢
      linear_combination ((p : ℂ) * ((‖x - c‖ ^ (p - 2) : ℝ) : ℂ) / 2) * key
    · rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hn _), Real.rpow_sub hn, Real.rpow_two]; field_simp
  obtain ⟨h0, h1, hz⟩ := hx
  obtain ⟨hA, wA, nA⟩ := hpow z (γ * χ) hz
  obtain ⟨hB, wB, nB⟩ := hpow 0 (-(γ * α₁)) h0
  obtain ⟨hC, wC, nC⟩ := hpow 1 (-(γ * α₂)) h1
  simp only [sub_zero, abs_neg] at hB wB nB
  simp only [abs_neg] at nC
  set DA := (γ * χ * ‖x - z‖ ^ (γ * χ - 2)) • innerSL ℝ (x - z)
  set DB := (-(γ * α₁) * ‖x‖ ^ (-(γ * α₁) - 2)) • innerSL ℝ x
  set DC := (-(γ * α₂) * ‖x - 1‖ ^ (-(γ * α₂) - 2)) • innerSL ℝ (x - 1)
  set a := ‖x - z‖ ^ (γ * χ)
  set b := ‖x‖ ^ (-(γ * α₁))
  set c := ‖x - 1‖ ^ (-(γ * α₂))
  have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (norm_nonneg _) _
  have hc : 0 ≤ c := Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨(a * b) • DC + c • (a • DB + b • DA), (hA.mul hB).mul hC, ?_, ?_⟩
  · have hw (L : ℂ →L[ℝ] ℝ) : ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2 = ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2 := rfl
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hsplit : (((a * b * DC 1 + c * (a * DB 1 + b * DA 1) : ℝ) : ℂ) -
        Complex.I * ((a * b * DC Complex.I + c * (a * DB Complex.I + b * DA Complex.I) : ℝ) : ℂ)) / 2 =
        ((a * b : ℝ) : ℂ) * (((DC 1 : ℂ) - Complex.I * (DC Complex.I : ℂ)) / 2) +
        (c : ℂ) * ((a : ℂ) * (((DB 1 : ℂ) - Complex.I * (DB Complex.I : ℂ)) / 2) +
          (b : ℂ) * (((DA 1 : ℂ) - Complex.I * (DA Complex.I : ℂ)) / 2)) := by push_cast; ring
    rw [hsplit, wA, wB, wC]; unfold bpzTildeWeight; push_cast; ring
  · have htri : ‖(a * b) • DC + c • (a • DB + b • DA)‖ ≤ a * b * ‖DC‖ + c * (a * ‖DB‖ + b * ‖DA‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ha hb), norm_smul, Real.norm_of_nonneg hc]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    refine htri.trans (le_of_eq ?_)
    rw [nA, nB, nC]; unfold bpzTildeWeight; ring

/-- The four real directional derivatives of `Re g · k̃`, `Im g · k̃` combine into the Wirtinger
derivative of `g k̃`. -/
theorem bpz_wirtinger_g_tildeWeight {γ χ α₁ α₂ : ℝ} {z x : ℂ} (hx : x ∈ bpzRegular z) :
    (((fderiv ℝ (fun y => (bpzGfun z y).re * bpzTildeWeight γ χ α₁ α₂ z y) x 1 : ℝ) : ℂ) +
        Complex.I * (fderiv ℝ (fun y => (bpzGfun z y).im * bpzTildeWeight γ χ α₁ α₂ z y) x 1 : ℝ) -
        Complex.I * (fderiv ℝ (fun y => (bpzGfun z y).re * bpzTildeWeight γ χ α₁ α₂ z y) x
          Complex.I : ℝ) +
        (fderiv ℝ (fun y => (bpzGfun z y).im * bpzTildeWeight γ χ α₁ α₂ z y) x Complex.I : ℝ)) / 2 =
      (bpzTildeWeight γ χ α₁ α₂ z x : ℂ) *
        ((-1 + z * (z - 1) / (z - x) ^ 2) + bpzGfun z x *
          ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1))) := by
  obtain ⟨L, hL, hW, -⟩ := bpz_tildeWeight_hasFDerivAt (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx
  set d : ℂ := -1 + z * (z - 1) / (z - x) ^ 2
  have hg : HasDerivAt (bpzGfun z) d x := by
    have hzx : z - x ≠ 0 := sub_ne_zero.mpr hx.2.2.symm
    have h := ((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)).div ((hasDerivAt_id x).const_sub z) hzx
    unfold bpzGfun; convert h using 1; dsimp [d]; field_simp; ring
  have hg' := hg.hasFDerivAt.restrictScalars ℝ
  have hF := (Complex.reCLM.hasFDerivAt.comp x hg').mul hL
  have hG := (Complex.imCLM.hasFDerivAt.comp x hg').mul hL
  rw [hF.fderiv, hG.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have halg : ∀ (t L1 LI : ℝ),
      ((((bpzGfun z x).re * L1 + t * (1 * d).re : ℝ) : ℂ) +
        Complex.I * (((bpzGfun z x).im * L1 + t * (1 * d).im : ℝ) : ℂ) -
        Complex.I * (((bpzGfun z x).re * LI + t * (Complex.I * d).re : ℝ) : ℂ) +
        (((bpzGfun z x).im * LI + t * (Complex.I * d).im : ℝ) : ℂ)) / 2 =
      (t : ℂ) * d + bpzGfun z x * (((L1 : ℂ) - Complex.I * (LI : ℂ)) / 2) := fun t L1 LI => by
    apply Complex.ext <;> simp <;> ring
  rw [halg, hW]; ring

/-- The coefficient identity. -/
theorem bpz_g_coefficients {γ χ α₁ α₂ : ℝ} {z x : ℂ} (hx : x ∈ bpzRegular z) :
    (-1 + z * (z - 1) / (z - x) ^ 2) + bpzGfun z x *
        ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1)) =
      ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) +
        (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
          ((γ * α₂ / 2 : ℝ) : ℂ) * z) / (z - x) +
        ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) / (z - x) ^ 2 := by
  obtain ⟨h0, h1, hz⟩ := hx
  have h1' : x - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hz' : x - z ≠ 0 := sub_ne_zero.mpr hz
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr hz.symm
  unfold bpzGfun; push_cast; field_simp; ring

/-- The real kernels of `Re g`, `Im g` combine into the difference quotient of `g`. -/
theorem bpz_g_kern_combination {z x y : ℂ} (hxy : x ≠ y) :
    (((((bpzGfun z x).re - (bpzGfun z y).re) * bpzKern 1 (x - y) : ℝ) : ℂ) +
        Complex.I * (((bpzGfun z x).im - (bpzGfun z y).im) * bpzKern 1 (x - y) : ℝ) -
        Complex.I * (((bpzGfun z x).re - (bpzGfun z y).re) * bpzKern Complex.I (x - y) : ℝ) +
        (((bpzGfun z x).im - (bpzGfun z y).im) * bpzKern Complex.I (x - y) : ℝ)) / 2 =
      -(bpzGfun z x - bpzGfun z y) / (2 * (x - y)) := by
  have hw := sub_ne_zero.mpr hxy
  have hk : (((bpzKern 1 (x - y) : ℝ) : ℂ) - Complex.I * (bpzKern Complex.I (x - y) : ℝ)) / 2 = -1 / (2 * (x - y)) := by
    have hn : ((‖x - y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    have key := bpz_conj_mul_self (x - y)
    unfold bpzKern; simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    push_cast at key ⊢; field_simp; linear_combination (-1 : ℂ) * key
  have halg (D : ℂ) (k₁ k₂ : ℝ) :
      (((D.re * k₁ : ℝ) : ℂ) + Complex.I * ((D.im * k₁ : ℝ) : ℂ) -
        Complex.I * ((D.re * k₂ : ℝ) : ℂ) + ((D.im * k₂ : ℝ) : ℂ)) / 2 =
      D * (((k₁ : ℂ) - Complex.I * (k₂ : ℂ)) / 2) := by apply Complex.ext <;> simp <;> ring
  rw [← Complex.sub_re, ← Complex.sub_im, halg, hk]; ring

/-- The difference quotient of `g`. -/
theorem bpz_g_diff_quot {z x y : ℂ} (hxy : x ≠ y) (hx : x ≠ z) (hy : y ≠ z) :
    (bpzGfun z x - bpzGfun z y) / (x - y) = -1 + z * (z - 1) / ((z - x) * (z - y)) := by
  unfold bpzGfun; field_simp; ring

end DOZZ.Proofs
