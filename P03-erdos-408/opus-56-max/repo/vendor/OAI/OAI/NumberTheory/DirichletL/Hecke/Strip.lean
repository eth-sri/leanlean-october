module

public import OAI.NumberTheory.DirichletL.ThetaRegularity
public import Mathlib.Analysis.Complex.PhragmenLindelof

@[expose] public noncomputable section

namespace OAI

open Filter Asymptotics Set

namespace SevenEighths.HeckeStrip

def gammaConstant  := Real.Gamma (11 / 10) / Real.Gamma (19 / 10)

theorem gammaConstant_pos : 0 < gammaConstant :=
  div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))

section
variable (Q : ℝ)

def completionScale  := Real.sqrt (3 * Q) / (2 * Real.pi)

theorem completionScale_pos (hQ : 0 < Q) : 0 < completionScale Q := by
  unfold completionScale
  positivity

end

def leftConstant  :=
  (Real.sqrt 3 / (2 * Real.pi)) ^ (6 / 5 : ℝ) * gammaConstant

theorem leftConstant_pos : 0 < leftConstant :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) gammaConstant_pos

theorem left_boundary_of_functional_equation (Q D) (hQ : 0 < Q) (_hD : 0 ≤ D)
    (L Ldual : ℂ → ℂ) (ε) (hε : ‖ε‖ = 1)
    (hfe : ∀ z : ℂ, z.re = -(1 / 10) → L z =
      ε * (completionScale Q : ℂ) ^ (1 - 2 * z) *
        (Complex.Gamma (1 - z) / Complex.Gamma z) * Ldual (1 - z))
    (hdual : ∀ z : ℂ, z.re = 11 / 10 → ‖Ldual z‖ ≤ D)
    (z : ℂ) (hz : z.re = -(1 / 10)) :
    ‖L z‖ ≤ leftConstant * D * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2 := by
  have hscale : ‖(completionScale Q : ℂ) ^ (1 - 2 * z)‖ =
      (Real.sqrt 3 / (2 * Real.pi)) ^ (6 / 5 : ℝ) * Q ^ (3 / 5 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (completionScale_pos Q hQ)]
    have hre : (1 - 2 * z).re = 6 / 5 := by simp [hz]; norm_num
    rw [hre, show completionScale Q ^ (6 / 5 : ℝ) = (Real.sqrt 3 / (2 * Real.pi)) ^ (6 / 5 : ℝ) * Q ^ (3 / 5 : ℝ) by
        rw [show completionScale Q = Real.sqrt 3 / (2 * Real.pi) * Real.sqrt Q by
            unfold completionScale
            rw [Real.sqrt_mul (by norm_num)]
            ring, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
        congr 1
        rw [Real.sqrt_eq_rpow Q, ← Real.rpow_mul hQ.le]
        norm_num]
  rw [hfe z hz, norm_mul, norm_mul, norm_mul, hε, one_mul, hscale]
  have hc := gammaConstant_pos
  calc
    _ ≤ (Real.sqrt 3 / (2 * Real.pi)) ^ (6 / 5 : ℝ) * Q ^ (3 / 5 : ℝ) *
        (gammaConstant * (3 + |z.im|) ^ 2) * D := mul_le_mul
              (mul_le_mul_of_nonneg_left (by
                  simpa only [by
                      simpa only [hz, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
                        Complex.ofReal_ofNat] using Complex.re_add_im z] using show ‖Complex.Gamma (1 - ((-(1 / 10) : ℂ) + z.im * Complex.I)) / Complex.Gamma ((-(1 / 10) : ℂ) + z.im * Complex.I)‖ ≤ gammaConstant * (3 + |z.im|) ^ 2 by
                            let s : ℂ := -(1 / 10) + z.im * Complex.I
                            have hb := CubicReflectionKernel.Gamma_shifted_pair_bound
                              (1 / 2) (3 / 5) (-z.im) 2 (by norm_num) (by norm_num)
                            simp only [Complex.ofReal_neg] at hb
                            rw [show (1 / 2 : ℝ) + ((3 / 5 : ℝ) + -z.im * Complex.I) = 1 - s by
                                push_cast
                                ring, show (1 / 2 : ℝ) - ((3 / 5 : ℝ) + -z.im * Complex.I) + (2 : ℕ) = s + 2 by
                                    push_cast
                                    ring] at hb
                            norm_num only [show (1 / 2 : ℝ) + 3 / 5 = 11 / 10 by norm_num,
                              show (1 / 2 : ℝ) - 3 / 5 + (2 : ℕ) = 19 / 10 by norm_num] at hb
                            have heq : Complex.Gamma (1 - s) / Complex.Gamma s =
                                (∏ k ∈ Finset.range 2, (s + k)) *
                                  (Complex.Gamma (1 - s) / Complex.Gamma (s + 2)) := by
                              rw [div_eq_mul_inv, CubicReflectionKernel.inverse_Gamma_shift s 2]
                              ring
                            have hs : ‖s‖ ≤ 1 / 10 + |z.im| := by
                              simpa [s, norm_mul] using norm_add_le (-(1 / 10) : ℂ) (z.im * Complex.I)
                            change ‖Complex.Gamma (1 - s) / Complex.Gamma s‖ ≤ _
                            rw [heq, norm_mul]
                            exact (mul_le_mul (by
                                exact (CubicReflectionKernel.norm_Gamma_shift_factor s 2).trans (pow_le_pow_left₀ (by positivity) (show ‖s‖ + 2 ≤ 3 + |z.im| by linarith) 2)) hb (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _)) (by positivity)) (show ‖Ldual (1 - z)‖ ≤ D from hdual _ (by simp [hz]; norm_num)) (norm_nonneg _)
              (by positivity)
    _ = _ := by unfold leftConstant; ring

def strip  := Complex.re ⁻¹' Ioo (-(1 / 10)) (11 / 10)

def closedStrip  := Complex.re ⁻¹' Icc (-(1 / 10)) (11 / 10)

theorem vertical_strip_of_exp_bound (F : ℂ → ℂ) (C)
    (hF : DiffContOnCl ℂ F strip)
    (hgrowth : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ z ∈ strip, ‖F z‖ ≤ A * Real.exp (B * |z.im|))
    (hleft : ∀ z, z.re = -(1 / 10) → ‖F z‖ ≤ C)
    (hright : ∀ z, z.re = 11 / 10 → ‖F z‖ ≤ C)
    (z) (hz : z ∈ closedStrip) : ‖F z‖ ≤ C := by
  obtain ⟨A, B, hA, hB, hgrowth⟩ := hgrowth
  apply PhragmenLindelof.vertical_strip hF ?_ hleft hright hz.1 hz.2
  refine ⟨1, ?_, B, ?_⟩
  · apply (lt_div_iff₀ (by norm_num)).mpr
    linarith [Real.two_le_pi]
  · apply isBigO_iff.mpr
    refine ⟨A, eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply (hgrowth z hz).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    simp only [one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |z.im|]) hB

theorem closure_strip_subset : closure strip ⊆ closedStrip :=
  closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
    (isClosed_Icc.preimage Complex.continuous_re)

section
variable (z : ℂ) (hz : z ∈ closedStrip)
include hz

theorem shift_norm_lower : 1 ≤ ‖z + 2‖ := by
  have h := Complex.re_le_norm (z + 2)
  norm_num at h
  linarith [hz.1]

theorem shift_ne_zero : z + 2 ≠ 0 := by
  have h := shift_norm_lower z hz
  intro hzero
  rw [hzero, norm_zero] at h
  norm_num at h

end

section
variable (Q : ℝ)

def normalized (L : ℂ → ℂ) (z)  :=
  L z / ((Q ^ (3 / 5 : ℝ) : ℝ) * (z + 2) ^ 2)

theorem norm_normalized (hQ : 0 < Q) (L) (z) :
    ‖normalized Q L z‖ = ‖L z‖ / (Q ^ (3 / 5 : ℝ) * ‖z + 2‖ ^ 2) := by
  simp [normalized, norm_pow,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hQ _)]

section
variable (C : ℝ)

section
variable (hQ : 0 < Q) (hC : 0 ≤ C) (L : ℂ → ℂ)
include hQ hC

theorem normalized_boundary_bound (z) (hz : z ∈ closedStrip)
    (hL : ‖L z‖ ≤ C * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2) :
    ‖normalized Q L z‖ ≤ 9 * C := by
  have hq := Real.rpow_pos_of_pos hQ (3 / 5)
  have hh := show 3 + |z.im| ≤ 3 * ‖z + 2‖ by
      have hr := Complex.re_le_norm (z + 2)
      have hi := Complex.abs_im_le_norm (z + 2)
      norm_num at hr hi
      linarith [hz.1]
  rw [norm_normalized Q hQ]
  apply (div_le_iff₀ (mul_pos hq (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (shift_norm_lower z hz))))).mpr
  apply hL.trans
  have h := mul_le_mul_of_nonneg_left (show (3 + |z.im|) ^ 2 ≤ 9 * ‖z + 2‖ ^ 2 by nlinarith [abs_nonneg z.im, norm_nonneg (z + 2)]) (mul_nonneg hC hq.le)
  nlinarith

theorem uniform_strip_bound_of_edges (hL : DiffContOnCl ℂ L strip)
    (hgrowth : ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ z ∈ strip, ‖L z‖ ≤ A * Real.exp (B * |z.im|))
    (hleft : ∀ z, z.re = -(1 / 10) →
      ‖L z‖ ≤ C * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2)
    (hright : ∀ z, z.re = 11 / 10 →
      ‖L z‖ ≤ C * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2)
    (z) (hz : z ∈ closedStrip) :
    ‖L z‖ ≤ 36 * C * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2 := by
  have hn : ‖normalized Q L z‖ ≤ 9 * C := by
    apply vertical_strip_of_exp_bound _ _ (by
        have hqn : ((Q ^ (3 / 5 : ℝ) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.rpow_pos_of_pos hQ (3 / 5)).ne'
        have hd : Differentiable ℂ (fun z => ((Q ^ (3 / 5 : ℝ) : ℝ) : ℂ) * (z + 2) ^ 2) := by
          fun_prop
        refine ⟨hL.differentiableOn.div hd.differentiableOn ?_, hL.continuousOn.div hd.continuous.continuousOn ?_⟩
        · intro z hz
          exact mul_ne_zero hqn (pow_ne_zero _ (shift_ne_zero z ⟨hz.1.le, hz.2.le⟩))
        grind [shift_ne_zero, closure_strip_subset])
      (by
          obtain ⟨A, B, hA, hB, hg⟩ := hgrowth
          have hq := Real.rpow_pos_of_pos hQ (3 / 5)
          refine ⟨A / Q ^ (3 / 5), B, div_nonneg hA hq.le, hB, ?_⟩
          intro z hz
          have hn := shift_norm_lower z ⟨hz.1.le, hz.2.le⟩
          have hn2 : 1 ≤ ‖z + 2‖ ^ 2 := by nlinarith
          rw [norm_normalized Q hQ]
          calc
            _ ≤ _ :=
              div_le_div_of_nonneg_left (norm_nonneg _) hq (by nlinarith)
            _ ≤ _ :=
              div_le_div_of_nonneg_right (hg z hz) hq.le
            _ = _ := by ring) ?_ ?_ z hz
    · intro w hw
      apply normalized_boundary_bound Q C hQ hC L w
        (⟨by rw [hw], by rw [hw]; norm_num⟩) (hleft w hw)
    · intro w hw
      apply normalized_boundary_bound Q C hQ hC L w
        (⟨by linarith, by linarith⟩) (hright w hw)
  have hq := Real.rpow_pos_of_pos hQ (3 / 5)
  have hnz : 0 < ‖z + 2‖ := lt_of_lt_of_le zero_lt_one (shift_norm_lower z hz)
  rw [norm_normalized Q hQ] at hn
  have hb := (div_le_iff₀ (mul_pos hq (sq_pos_of_pos hnz))).mp hn
  have hh := show ‖z + 2‖ ≤ 2 * (3 + |z.im|) by
      have h := Complex.norm_le_abs_re_add_abs_im (z + 2)
      norm_num [abs_of_nonneg (show 0 ≤ z.re + 2 by linarith [hz.1])] at h
      linarith [hz.2, abs_nonneg z.im]
  have hh2 : ‖z + 2‖ ^ 2 ≤ 4 * (3 + |z.im|) ^ 2 := by
    nlinarith
  have h := mul_le_mul_of_nonneg_left hh2 (mul_nonneg (by positivity) hq.le)
  nlinarith

end

theorem uniform_strip_bound (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (L : ℂ → ℂ) (hL : DiffContOnCl ℂ L strip)
    (hgrowth : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ z ∈ strip, ‖L z‖ ≤ A * Real.exp (B * |z.im|))
    (hleft : ∀ z, z.re = -(1 / 10) →
      ‖L z‖ ≤ C * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2)
    (hright : ∀ z, z.re = 11 / 10 → ‖L z‖ ≤ C)
    (z) (hz : z ∈ closedStrip) :
    ‖L z‖ ≤ 36 * C * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2 := by
  apply uniform_strip_bound_of_edges Q C (lt_of_lt_of_le zero_lt_one hQ) hC L hL
    hgrowth hleft ?_ z hz
  intro w hw
  apply (hright w hw).trans
  have hq : 1 ≤ Q ^ (3 / 5 : ℝ) := Real.one_le_rpow hQ (by norm_num)
  calc
    C ≤ _ := le_mul_of_one_le_right hC hq
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hC (le_trans zero_le_one hq)) (by nlinarith [abs_nonneg w.im])

end

theorem uniform_strip_bound_of_functional_equation (D) (hQ : 1 ≤ Q) (hD : 0 ≤ D) (L Ldual : ℂ → ℂ)
    (ε) (hε : ‖ε‖ = 1) (hL : DiffContOnCl ℂ L strip)
    (hgrowth : ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ z ∈ strip, ‖L z‖ ≤ A * Real.exp (B * |z.im|))
    (hfe : ∀ z : ℂ, z.re = -(1 / 10) → L z =
      ε * (completionScale Q : ℂ) ^ (1 - 2 * z) *
        (Complex.Gamma (1 - z) / Complex.Gamma z) * Ldual (1 - z))
    (hright : ∀ z, z.re = 11 / 10 → ‖L z‖ ≤ D)
    (hdual : ∀ z : ℂ, z.re = 11 / 10 → ‖Ldual z‖ ≤ D)
    (z) (hz : z ∈ closedStrip) :
    ‖L z‖ ≤ 36 * ((1 + leftConstant) * D) * Q ^ (3 / 5 : ℝ) * (3 + |z.im|) ^ 2 := by
  have hQ0 := lt_of_lt_of_le zero_lt_one hQ
  have hc := leftConstant_pos
  apply uniform_strip_bound Q _ hQ (by positivity) L hL hgrowth ?_ ?_ z hz
  · intro w hw
    apply (left_boundary_of_functional_equation Q D hQ0 hD L Ldual ε hε hfe hdual w hw).trans
    have hbase : leftConstant * D ≤ (1 + leftConstant) * D := by nlinarith
    gcongr
  · intro w hw
    apply (hright w hw).trans
    nlinarith

end

theorem uncompleted_exp_bound (a : ℝ) (ha : 0 < a) (F : ℂ → ℂ)
    (hF : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedStrip, ‖F z‖ ≤ C) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ strip,
      ‖(a : ℂ) ^ (-z) * (Complex.Gamma z)⁻¹ * F z‖ ≤
        A * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, hF⟩ := hF
  obtain ⟨G, hG, hg⟩ := CubicGammaExponential.inverse_Gamma_strip_exp_bound_complex
    (-(1 / 10)) (11 / 10)
  let S : ℝ := a ^ (-(11 / 10) : ℝ) + a ^ (1 / 10 : ℝ)
  have hS : 0 ≤ S := by positivity
  refine ⟨S * G * C, Real.pi, by positivity, Real.pi_pos.le, ?_⟩
  intro z hz
  have hzc : z ∈ closedStrip := ⟨hz.1.le, hz.2.le⟩
  rw [norm_mul, norm_mul]
  have hprod := mul_le_mul (mul_le_mul (show ‖(a : ℂ) ^ (-z)‖ ≤ S by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.neg_re]
      exact VerticalContourShift.rpow_between_endpoints a (-(11 / 10)) (1 / 10) (-z.re)
        ha (by linarith [hz.2]) (by linarith [hz.1])) (hg z hzc) (norm_nonneg _) hS)
    (hF z hzc) (norm_nonneg _) (mul_nonneg hS (mul_nonneg hG.le (Real.exp_nonneg _)))
  nlinarith
