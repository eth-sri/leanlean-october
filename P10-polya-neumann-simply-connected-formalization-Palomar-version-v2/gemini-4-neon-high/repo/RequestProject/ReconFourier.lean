module

public import RequestProject.ReconFourierBasic

@[expose] public section

open MeasureTheory Set Filter FourierTransform
open scoped ComplexConjugate Real FourierTransform

noncomputable section

namespace PolyaNeumann

theorem exists_helmholtz_solution {E : ℝ} (hE : 0 < E) {G : ℂ → ℂ} {G' : Fin 2 → ℂ → ℂ}
    (hG : MemLp G 2 volume) (hGc : HasCompactSupport G) (hG' : ∀ i, MemLp (G' i) 2 volume)
    (hG'c : ∀ i, HasCompactSupport (G' i))
    (hvan : ∀ ξ : ℂ, 4 * π ^ 2 * ‖ξ‖ ^ 2 = E →
      ∫ z, (G z * lap (ePlane ξ) z + ∑ i : Fin 2, G' i z * dirD (ePlane ξ) (coordDir i) z) = 0) :
    ∃ (w : ℂ → ℂ) (gw : Fin 2 → ℂ → ℂ), MemLp w 2 volume ∧ (∀ i, MemLp (gw i) 2 volume) ∧
      IsWeakGradOn univ w gw ∧
      ∀ φ : ℂ → ℂ, TestFunction univ φ →
        ∫ z, (G z + w z) * (lap φ z + E * φ z) =
          ∫ z, (G z * lap φ z + ∑ i : Fin 2, G' i z * dirD φ (coordDir i) z) := by
  let cdir (i : Fin 2) (ξ : ℂ) : ℝ := (conj (coordDir i) * ξ).re
  have hcdir_abs (i : Fin 2) (ξ : ℂ) : |cdir i ξ| ≤ ‖ξ‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, norm_coordDir, one_mul])
  have hcdir_c (i : Fin 2) : Continuous (cdir i) := by unfold cdir; fun_prop
  have h2pi (x : ℝ) : ‖-(2 * π * Complex.I) * (x : ℂ)‖ = 2 * π * |x| := by
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
  -- Data & their Fourier transforms
  have hG1 : Integrable G := integrable_of_memLp_two_hasCompactSupport hG hGc
  have hG'1 (i : Fin 2) : Integrable (G' i) := integrable_of_memLp_two_hasCompactSupport (hG' i) (hG'c i)
  have hGm := integrable_norm_mul_of_hasCompactSupport hG1 hGc
  have hG'm (i : Fin 2) := integrable_norm_mul_of_hasCompactSupport (hG'1 i) (hG'c i)
  let F : ℂ → ℂ := 𝓕 G; let F' : Fin 2 → ℂ → ℂ := fun i => 𝓕 (G' i)
  have hFc : Continuous F := continuous_fourier_of_moment hG1 hGm
  have hF'c (i : Fin 2) : Continuous (F' i) := continuous_fourier_of_moment (hG'1 i) (hG'm i)
  have hF2 : MemLp F 2 volume := memLp_fourier hG hG1 hGm
  have hF'2 (i : Fin 2) : MemLp (F' i) 2 volume := memLp_fourier (hG' i) (hG'1 i) (hG'm i)
  let B := (∫ x, ‖G x‖) + ∑ i, ∫ x, ‖G' i x‖
  let K := 2 * π * ((∫ x, ‖x‖ * ‖G x‖) + ∑ i, ∫ x, ‖x‖ * ‖G' i x‖)
  have hI0 : 0 ≤ ∫ x, ‖G x‖ := integral_nonneg fun _ => norm_nonneg _
  have hI'0 (i : Fin 2) : 0 ≤ ∫ x, ‖G' i x‖ := integral_nonneg fun _ => norm_nonneg _
  have hJ0 : 0 ≤ ∫ x, ‖x‖ * ‖G x‖ := integral_nonneg fun _ => by positivity
  have hJ'0 (i : Fin 2) : 0 ≤ ∫ x, ‖x‖ * ‖G' i x‖ := integral_nonneg fun _ => by positivity
  have hS0 : 0 ≤ ∑ i, ∫ x, ‖G' i x‖ := Finset.sum_nonneg fun i _ => hI'0 i
  have hT0 : 0 ≤ ∑ i, ∫ x, ‖x‖ * ‖G' i x‖ := Finset.sum_nonneg fun i _ => hJ'0 i
  have hB : 0 ≤ B := by positivity
  have hK : 0 ≤ K := by positivity
  have hFb (ξ : ℂ) : ‖F ξ‖ ≤ B := (norm_fourier_le G ξ).trans (by dsimp [B]; linarith)
  have hF'b (i : Fin 2) (ξ : ℂ) : ‖F' i ξ‖ ≤ B := (norm_fourier_le (G' i) ξ).trans
    (by have := Finset.single_le_sum (f := fun i => ∫ x, ‖G' i x‖) (fun i _ => hI'0 i) (Finset.mem_univ i); dsimp [B]; linarith)
  have hFl (ξ η : ℂ) : ‖F ξ - F η‖ ≤ K * ‖ξ - η‖ := (norm_fourier_sub_le hG1 hGm ξ η).trans
    (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [Real.pi_pos]) (norm_nonneg _))
  have hF'l (i : Fin 2) (ξ η : ℂ) : ‖F' i ξ - F' i η‖ ≤ K * ‖ξ - η‖ := (norm_fourier_sub_le (hG'1 i) (hG'm i) ξ η).trans
    (mul_le_mul_of_nonneg_right (by
      have := Finset.single_le_sum (f := fun i => ∫ x, ‖x‖ * ‖G' i x‖) (fun i _ => hJ'0 i) (Finset.mem_univ i)
      dsimp [K]; nlinarith [Real.pi_pos]) (norm_nonneg _))
  -- Symbols `N`, `S`, `D` and vanishing on the energy circle `|ξ| = k`
  let symN (ξ : ℂ) : ℂ := -((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ + ∑ i, (-(2 * π * Complex.I) * cdir i ξ) * F' i ξ
  let symS (ξ : ℂ) : ℂ := -(E : ℂ) * F ξ + ∑ i, (-(2 * π * Complex.I) * cdir i ξ) * F' i ξ
  let symD (ξ : ℂ) : ℂ := ((E - 4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hSeq (ξ : ℂ) : symS ξ = symN ξ - symD ξ * F ξ := by dsimp [symS, symN, symD]; push_cast; ring
  have hDnorm (ξ : ℂ) : ‖symD ξ‖ = |E - 4 * π ^ 2 * ‖ξ‖ ^ 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
  let k := Real.sqrt E / (2 * π)
  have hk0 : 0 < k := by positivity
  have hk : 4 * π ^ 2 * k ^ 2 = E := by dsimp [k]; rw [div_pow, Real.sq_sqrt hE.le]; field_simp; ring
  have hN (ξ : ℂ) (hξ : ‖ξ‖ = k) : symN ξ = 0 := by
    have hepl {f : ℂ → ℂ} (hf : Integrable f) : Integrable fun x => ePlane ξ x * f x :=
      hf.bdd_mul (c := 1) (continuous_ePlane_prod.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => (norm_ePlane ξ x).le)
    have hint : ∫ z, (G z * lap (ePlane ξ) z + ∑ i : Fin 2, G' i z * dirD (ePlane ξ) (coordDir i) z) = symN ξ := by
      simp_rw [show ∀ z, G z * lap (ePlane ξ) z + ∑ i : Fin 2, G' i z * dirD (ePlane ξ) (coordDir i) z =
        -((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (ePlane ξ z * G z) +
          ((-(2 * π * Complex.I) * cdir 0 ξ) * (ePlane ξ z * G' 0 z) + (-(2 * π * Complex.I) * cdir 1 ξ) * (ePlane ξ z * G' 1 z)) from
        fun z => by rw [lap_ePlane, Fin.sum_univ_two, dirD_ePlane, dirD_ePlane]; simp only [cdir]; push_cast; ring]
      have h0 : Integrable fun z => (-(2 * π * Complex.I) * cdir 0 ξ) * (ePlane ξ z * G' 0 z) := (hepl (hG'1 0)).const_mul _
      have h1 : Integrable fun z => (-(2 * π * Complex.I) * cdir 1 ξ) * (ePlane ξ z * G' 1 z) := (hepl (hG'1 1)).const_mul _
      have h01 : Integrable fun z => (-(2 * π * Complex.I) * cdir 0 ξ) * (ePlane ξ z * G' 0 z) + (-(2 * π * Complex.I) * cdir 1 ξ) * (ePlane ξ z * G' 1 z) := h0.add h1
      rw [integral_add ((hepl hG1).const_mul _) h01, integral_add h0 h1,
        integral_const_mul, integral_const_mul, integral_const_mul, ← fourier_eq_ePlane, ← fourier_eq_ePlane, ← fourier_eq_ePlane]
      simp [symN, F, F', Fin.sum_univ_two]; ring
    exact hint.symm.trans (hvan ξ (by rw [hξ, hk]))
  -- Global bound `‖wh ξ‖ * (1 + ‖ξ‖) ≤ M * (1_{closedBall (2k)} + ‖F‖ + ∑ ‖F'ᵢ‖)`
  let wh : ℂ → ℂ := fun ξ => symS ξ / symD ξ
  obtain ⟨M, hwhD⟩ : ∃ M : ℝ, ∀ ξ, ‖wh ξ‖ * (1 + ‖ξ‖) ≤
      M * ((Metric.closedBall (0 : ℂ) (2 * k)).indicator (fun _ => (1 : ℝ)) ξ + ‖F ξ‖ + ∑ i, ‖F' i ξ‖) := by
    let L := (8 * π ^ 2 * (2 * k) * B + 4 * π ^ 2 * (2 * k) ^ 2 * K) + 2 * (2 * π * B + 2 * π * (2 * k) * K)
    let C1 := L / (4 * π ^ 2 * k)
    let M2 := (E / (4 * k ^ 2) + E / (2 * k) + π / k + 2 * π) / (3 * π ^ 2)
    refine ⟨(1 + 2 * k) * C1 + (1 + 2 * k) + M2, fun ξ => ?_⟩
    have hC1 : 0 ≤ C1 := by positivity
    have hM2 : 0 ≤ M2 := by positivity
    have hs0 : 0 ≤ ‖F ξ‖ := norm_nonneg _
    have ht0 : 0 ≤ ∑ i, ‖F' i ξ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_cases hξ : ‖ξ‖ ≤ 2 * k
    · rw [show (Metric.closedBall (0 : ℂ) (2 * k)).indicator (fun _ => (1 : ℝ)) ξ = 1 from indicator_of_mem (by simpa using hξ) _]
      have hw : ‖wh ξ‖ ≤ C1 + ‖F ξ‖ := by
        by_cases hD0 : symD ξ = 0
        · simp [wh, hD0]; positivity
        · rw [show wh ξ = symN ξ / symD ξ - F ξ by dsimp [wh]; rw [hSeq, sub_div, mul_div_cancel_left₀ _ hD0]]
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          obtain ⟨ξ₀, h0, hd⟩ : ∃ ξ₀ : ℂ, ‖ξ₀‖ = k ∧ ‖ξ - ξ₀‖ = |‖ξ‖ - k| := by
            by_cases hz : ξ = 0
            · exact ⟨(k : ℂ), by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0], by rw [hz, zero_sub, norm_neg, norm_zero, zero_sub, abs_neg, Complex.norm_real, Real.norm_eq_abs]⟩
            · have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hz
              refine ⟨((k / ‖ξ‖ : ℝ) : ℂ) * ξ, by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hk0, abs_norm, div_mul_cancel₀ _ hn], ?_⟩
              rw [show ξ - ((k / ‖ξ‖ : ℝ) : ℂ) * ξ = (((‖ξ‖ - k) / ‖ξ‖ : ℝ) : ℂ) * ξ by push_cast; field_simp [show (‖ξ‖ : ℂ) ≠ 0 by exact_mod_cast hn],
                norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hn]
          have hη : ‖ξ₀‖ ≤ 2 * k := by rw [h0]; linarith
          have hprod {a f : ℂ → ℂ} {A B' Ka Kf : ℝ} (ha : ‖a ξ - a ξ₀‖ ≤ Ka * ‖ξ - ξ₀‖) (hf : ‖f ξ - f ξ₀‖ ≤ Kf * ‖ξ - ξ₀‖) (haη : ‖a ξ₀‖ ≤ A) (hfξ : ‖f ξ‖ ≤ B') :
              ‖a ξ * f ξ - a ξ₀ * f ξ₀‖ ≤ (Ka * B' + A * Kf) * ‖ξ - ξ₀‖ := by
            rw [show a ξ * f ξ - a ξ₀ * f ξ₀ = (a ξ - a ξ₀) * f ξ + a ξ₀ * (f ξ - f ξ₀) by ring]
            refine (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; linarith [mul_le_mul ha hfξ (norm_nonneg _) ((norm_nonneg _).trans ha), mul_le_mul haη hf (norm_nonneg _) ((norm_nonneg _).trans haη)])
          let a : ℂ → ℂ := fun ζ => -((4 * π ^ 2 * ‖ζ‖ ^ 2 : ℝ) : ℂ)
          let b : Fin 2 → ℂ → ℂ := fun i ζ => -(2 * π * Complex.I) * cdir i ζ
          have ha : ‖a ξ - a ξ₀‖ ≤ (8 * π ^ 2 * (2 * k)) * ‖ξ - ξ₀‖ := by
            rw [show a ξ - a ξ₀ = ((-(4 * π ^ 2) * ((‖ξ‖ - ‖ξ₀‖) * (‖ξ‖ + ‖ξ₀‖)) : ℝ) : ℂ) by dsimp [a]; push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ + ‖ξ₀‖)]
            have h3 := mul_le_mul (abs_norm_sub_norm_le ξ ξ₀) (by linarith : ‖ξ‖ + ‖ξ₀‖ ≤ 2 * (2 * k)) (by positivity) (norm_nonneg _)
            linarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)]
          have haη : ‖a ξ₀‖ ≤ 4 * π ^ 2 * (2 * k) ^ 2 := by
            dsimp [a]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have := pow_le_pow_left₀ (norm_nonneg _) hη 2; nlinarith [Real.pi_pos]
          have hb (i : Fin 2) : ‖b i ξ - b i ξ₀‖ ≤ (2 * π) * ‖ξ - ξ₀‖ := by
            rw [show b i ξ - b i ξ₀ = -(2 * π * Complex.I) * (cdir i (ξ - ξ₀) : ℂ) by dsimp [b, cdir]; rw [mul_sub, Complex.sub_re]; push_cast; ring, h2pi]
            exact mul_le_mul_of_nonneg_left (hcdir_abs i _) (by positivity)
          have hbη (i : Fin 2) : ‖b i ξ₀‖ ≤ 2 * π * (2 * k) := by dsimp [b]; rw [h2pi]; exact mul_le_mul_of_nonneg_left ((hcdir_abs i _).trans hη) (by positivity)
          have hNlip : ‖symN ξ‖ ≤ L * |‖ξ‖ - k| := by
            rw [← sub_zero (symN ξ), ← hN ξ₀ h0, ← hd, show symN ξ - symN ξ₀ = (a ξ * F ξ - a ξ₀ * F ξ₀) + ((b 0 ξ * F' 0 ξ - b 0 ξ₀ * F' 0 ξ₀) + (b 1 ξ * F' 1 ξ - b 1 ξ₀ * F' 1 ξ₀)) by simp only [symN, Fin.sum_univ_two, a, b]; ring]
            have t1 := hprod ha (hFl ξ ξ₀) haη (hFb ξ)
            have t2 := hprod (hb 0) (hF'l 0 ξ ξ₀) (hbη 0) (hF'b 0 ξ)
            have t3 := hprod (hb 1) (hF'l 1 ξ ξ₀) (hbη 1) (hF'b 1 ξ)
            refine (norm_add_le _ _).trans ((add_le_add t1 (norm_add_le _ _)).trans (by dsimp [L]; nlinarith [norm_nonneg (ξ - ξ₀)]))
          have hDlow : 4 * π ^ 2 * k * |‖ξ‖ - k| ≤ ‖symD ξ‖ := by
            rw [hDnorm, ← hk, show 4 * π ^ 2 * k ^ 2 - 4 * π ^ 2 * ‖ξ‖ ^ 2 = 4 * π ^ 2 * ((k - ‖ξ‖) * (k + ‖ξ‖)) by ring,
              abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k + ‖ξ‖), abs_sub_comm k ‖ξ‖]
            linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ξ] : k ≤ k + ‖ξ‖) (abs_nonneg (‖ξ‖ - k))) (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)]
          rw [norm_div]
          exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (hNlip.trans (by
            rw [show L * |‖ξ‖ - k| = C1 * (4 * π ^ 2 * k * |‖ξ‖ - k|) by dsimp [C1]; field_simp]
            exact mul_le_mul_of_nonneg_left hDlow (by positivity)))
      have hmul : ‖wh ξ‖ * (1 + ‖ξ‖) ≤ (C1 + ‖F ξ‖) * (1 + 2 * k) := mul_le_mul hw (by linarith) (by positivity) (by positivity)
      have ha : 0 ≤ 1 + 2 * k := by linarith
      have h1 := mul_nonneg (mul_nonneg ha hC1) hs0
      have h2 := mul_nonneg (mul_nonneg ha hC1) ht0
      have h3 := mul_nonneg ha ht0
      have h4 := mul_nonneg hM2 (show 0 ≤ 1 + ‖F ξ‖ + ∑ i, ‖F' i ξ‖ by positivity)
      nlinarith only [hmul, ha, h1, h2, h3, h4]
    · push Not at hξ
      rw [show (Metric.closedBall (0 : ℂ) (2 * k)).indicator (fun _ => (1 : ℝ)) ξ = 0 from indicator_of_notMem (by rw [Metric.mem_closedBall, dist_zero_right]; linarith) _, zero_add]
      let r := ‖ξ‖; let s := ‖F ξ‖; let t := ‖F' 0 ξ‖ + ‖F' 1 ξ‖
      have hr0 : 0 < r := by dsimp [r]; linarith
      have hS : ‖symS ξ‖ ≤ E * s + 2 * π * r * t := by
        simp only [symS, Fin.sum_univ_two]
        refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
        rw [norm_mul (-(E : ℂ)), norm_mul _ (F' 0 ξ), norm_mul _ (F' 1 ξ), norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE, h2pi, h2pi]
        have h0' : 2 * π * |cdir 0 ξ| * ‖F' 0 ξ‖ ≤ 2 * π * r * ‖F' 0 ξ‖ := by gcongr; exact hcdir_abs 0 ξ
        have h1' : 2 * π * |cdir 1 ξ| * ‖F' 1 ξ‖ ≤ 2 * π * r * ‖F' 1 ξ‖ := by gcongr; exact hcdir_abs 1 ξ
        dsimp [t]; nlinarith only [h0', h1']
      have hDlow : 3 * π ^ 2 * r ^ 2 ≤ ‖symD ξ‖ := by
        rw [hDnorm, ← hk, abs_sub_comm]
        have : 4 * k ^ 2 ≤ r ^ 2 := by dsimp [r]; nlinarith only [hξ, hk0]
        exact le_trans (by nlinarith only [this, Real.pi_pos]) (le_abs_self _)
      have hfar : ‖wh ξ‖ * (1 + r) ≤ M2 * (s + t) := by
        rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hDlow)]
        have h1 : 1 ≤ r ^ 2 / (4 * k ^ 2) := (le_div_iff₀ (by positivity)).mpr (by dsimp [r]; nlinarith only [hξ, hk0])
        have h2 : r ≤ r ^ 2 / (2 * k) := (le_div_iff₀ (by positivity)).mpr (by dsimp [r]; nlinarith only [hξ, hk0])
        have hkey : (E * s + 2 * π * r * t) * (1 + r) ≤ ((E / (4 * k ^ 2) + E / (2 * k)) * s + (π / k + 2 * π) * t) * r ^ 2 := by
          have a1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ E * s)
          have a2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ E * s)
          have a3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * π * t)
          have e1 : E * s * (r ^ 2 / (4 * k ^ 2)) + E * s * (r ^ 2 / (2 * k)) + 2 * π * t * (r ^ 2 / (2 * k)) + 2 * π * t * r ^ 2 =
            ((E / (4 * k ^ 2) + E / (2 * k)) * s + (π / k + 2 * π) * t) * r ^ 2 := by field_simp; ring
          nlinarith only [a1, a2, a3, e1]
        calc ‖symS ξ‖ * (1 + r) ≤ ((E / (4 * k ^ 2) + E / (2 * k)) * s + (π / k + 2 * π) * t) * r ^ 2 := (mul_le_mul_of_nonneg_right hS (by positivity)).trans hkey
          _ ≤ (E / (4 * k ^ 2) + E / (2 * k) + π / k + 2 * π) * (s + t) * r ^ 2 := by
            gcongr; nlinarith only [Real.pi_pos, show 0 ≤ E / (4 * k ^ 2) + E / (2 * k) by positivity, show 0 ≤ π / k + 2 * π by positivity, show 0 ≤ s by positivity, show 0 ≤ t by positivity]
          _ = M2 * (s + t) * (3 * π ^ 2 * r ^ 2) := by dsimp [M2]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hDlow (by positivity)
      rw [Fin.sum_univ_two] at ht0 ⊢
      dsimp [r, s, t] at hfar
      have hM0 : 0 ≤ (1 + 2 * k) * C1 + (1 + 2 * k) := by positivity
      nlinarith only [hfar, hs0, ht0, hM0]
  -- `wh` and `gwh` lie in `L²`
  let D : ℂ → ℝ := fun ξ => M * ((Metric.closedBall (0 : ℂ) (2 * k)).indicator (fun _ => (1 : ℝ)) ξ + ‖F ξ‖ + ∑ i, ‖F' i ξ‖)
  let gwh : Fin 2 → ℂ → ℂ := fun i ξ => (2 * π * Complex.I * cdir i ξ) * wh ξ
  have hD2 : MemLp D 2 volume := (((memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet (1 : ℝ) (Or.inr measure_closedBall_lt_top.ne)).add hF2.norm).add
    (memLp_finsetSum _ fun i _ => (hF'2 i).norm)).const_mul M
  have hwhm : AEStronglyMeasurable wh volume :=
    ((((continuous_const.mul hFc).add (continuous_finsetSum _ fun i _ => (continuous_const.mul (Complex.continuous_ofReal.comp (hcdir_c i))).mul (hF'c i))).measurable).div
      (by unfold symD; fun_prop : Continuous symD).measurable).aestronglyMeasurable
  have hwh2 : MemLp wh 2 volume := hD2.of_le hwhm (Eventually.of_forall fun ξ =>
    (by nlinarith only [norm_nonneg (wh ξ), norm_nonneg ξ] : ‖wh ξ‖ ≤ ‖wh ξ‖ * (1 + ‖ξ‖)).trans ((hwhD ξ).trans (Real.le_norm_self _)))
  have hgwh2 (i : Fin 2) : MemLp (gwh i) 2 volume := (hD2.const_mul (2 * π)).of_le
    (((continuous_const.mul (Complex.continuous_ofReal.comp (hcdir_c i))).aestronglyMeasurable).mul hwhm)
    (Eventually.of_forall fun ξ => le_trans (by
      dsimp [gwh]
      rw [show (2 * π * Complex.I * (cdir i ξ : ℂ)) = -(-(2 * π * Complex.I) * (cdir i ξ : ℂ)) by ring, norm_mul, norm_neg, h2pi]
      have h4 : |cdir i ξ| * ‖wh ξ‖ ≤ ‖wh ξ‖ * (1 + ‖ξ‖) := by nlinarith only [hcdir_abs i ξ, norm_nonneg (wh ξ), norm_nonneg ξ]
      nlinarith only [hwhD ξ, h4, Real.pi_pos]) (Real.le_norm_self _))
  -- Construct `W = 𝓕⁻ wh` and `GW = 𝓕⁻ gwh`
  let W : Lp ℂ 2 (volume : Measure ℂ) := 𝓕⁻ (hwh2.toLp wh)
  let GW : Fin 2 → Lp ℂ 2 (volume : Measure ℂ) := fun i => 𝓕⁻ ((hgwh2 i).toLp (gwh i))
  have hpair (A : ℂ → ℂ) (hA : MemLp A 2 volume) {ψ : ℂ → ℂ} (hψ : TestFunction univ ψ) :
      ∫ x, (𝓕⁻ (hA.toLp A) : Lp ℂ 2 (volume : Measure ℂ)) x * ψ x = ∫ ξ, A ξ * 𝓕⁻ ψ ξ := by
    rw [integral_fourierInv_Lp_mul _ hψ]; exact integral_congr_ae (by filter_upwards [hA.coeFn_toLp] with ξ hξ; rw [hξ])
  refine ⟨W, fun i => GW i, Lp.memLp _, fun i => Lp.memLp _, fun φ hφ i => ?_, fun φ hφ => ?_⟩
  · change ∫ z, W z * dirD φ (coordDir i) z = -∫ z, GW i z * φ z
    rw [show ∫ z, W z * dirD φ (coordDir i) z = ∫ ξ, wh ξ * 𝓕⁻ (dirD φ (coordDir i)) ξ from hpair wh hwh2 (hφ.dirD _),
      show ∫ z, GW i z * φ z = ∫ ξ, gwh i ξ * 𝓕⁻ φ ξ from hpair (gwh i) (hgwh2 i) hφ, ← integral_neg]
    congr 1; funext ξ; rw [fourierInv_dirD hφ]; simp only [gwh, cdir]; ring
  · have hiT {ψ : ℂ → ℂ} (hψ : TestFunction univ ψ) : Integrable (𝓕⁻ ψ) := by
      rw [show 𝓕⁻ ψ = ((𝓕⁻ hψ.schwartz : SchwartzMap ℂ ℂ) : ℂ → ℂ) by rw [SchwartzMap.fourierInv_coe]; rfl]; exact (𝓕⁻ hψ.schwartz).integrable
    have h2T {ψ : ℂ → ℂ} (hψ : TestFunction univ ψ) : MemLp (𝓕⁻ ψ) 2 volume := by
      rw [show 𝓕⁻ ψ = ((𝓕⁻ hψ.schwartz : SchwartzMap ℂ ℂ) : ℂ → ℂ) by rw [SchwartzMap.fourierInv_coe]; rfl]; exact (𝓕⁻ hψ.schwartz).memLp 2 volume
    let H : ℂ → ℂ := fun z => lap φ z + E * φ z
    have hH : TestFunction univ H := hφ.helm E
    have hFH : Integrable fun ξ => F ξ * 𝓕⁻ H ξ := (hiT hH).bdd_mul (c := B) hFc.aestronglyMeasurable (Eventually.of_forall hFb)
    have hwH : Integrable fun ξ => wh ξ * 𝓕⁻ H ξ := hwh2.integrable_mul (h2T hH)
    have hFL : Integrable fun ξ => F ξ * 𝓕⁻ (lap φ) ξ := (hiT hφ.lap).bdd_mul (c := B) hFc.aestronglyMeasurable (Eventually.of_forall hFb)
    have hF'd (i : Fin 2) : Integrable fun ξ => F' i ξ * 𝓕⁻ (dirD φ (coordDir i)) ξ := (hiT (hφ.dirD _)).bdd_mul (c := B) (hF'c i).aestronglyMeasurable (Eventually.of_forall (hF'b i))
    have hG'd (i : Fin 2) : Integrable fun z => G' i z * dirD φ (coordDir i) z := integrable_mul_test (hG' i) (hφ.dirD _)
    have eL : ∫ z, (G z + W z) * H z = ∫ ξ, (F ξ * 𝓕⁻ H ξ + wh ξ * 𝓕⁻ H ξ) := by
      simp_rw [add_mul]
      rw [integral_add (integrable_mul_test hG hH) (integrable_mul_test (Lp.memLp _) hH),
        integral_add hFH hwH, show ∫ z, W z * H z = ∫ ξ, wh ξ * 𝓕⁻ H ξ from hpair wh hwh2 hH,
        ← integral_fourier_mul_fourierInv hG1 hH]
    have eR : ∫ z, (G z * lap φ z + ∑ i : Fin 2, G' i z * dirD φ (coordDir i) z) =
        ∫ ξ, (F ξ * 𝓕⁻ (lap φ) ξ + (F' 0 ξ * 𝓕⁻ (dirD φ (coordDir 0)) ξ + F' 1 ξ * 𝓕⁻ (dirD φ (coordDir 1)) ξ)) := by
      simp only [Fin.sum_univ_two]
      have hs1 : Integrable fun z => G' 0 z * dirD φ (coordDir 0) z + G' 1 z * dirD φ (coordDir 1) z := (hG'd 0).add (hG'd 1)
      have hs2 : Integrable fun ξ => F' 0 ξ * 𝓕⁻ (dirD φ (coordDir 0)) ξ + F' 1 ξ * 𝓕⁻ (dirD φ (coordDir 1)) ξ := (hF'd 0).add (hF'd 1)
      rw [integral_add (integrable_mul_test hG hφ.lap) hs1, integral_add (hG'd 0) (hG'd 1),
        integral_add hFL hs2, integral_add (hF'd 0) (hF'd 1),
        ← integral_fourier_mul_fourierInv hG1 hφ.lap, ← integral_fourier_mul_fourierInv (hG'1 0) (hφ.dirD _), ← integral_fourier_mul_fourierInv (hG'1 1) (hφ.dirD _)]
    change ∫ z, (G z + W z) * H z = _
    rw [eL, eR]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hFH' : 𝓕⁻ H ξ = symD ξ * 𝓕⁻ φ ξ := by
      have hce {f : ℂ → ℂ} (hf : Integrable f) : Integrable fun x => conj (ePlane ξ x) * f x :=
        hf.bdd_mul (c := 1) (Complex.continuous_conj.comp (continuous_ePlane_prod.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [Complex.norm_conj, norm_ePlane])
      have hi1 : Integrable (lap φ) volume := hφ.lap.1.continuous.integrable_of_hasCompactSupport hφ.lap.2.1
      have hi2 : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
      have e : 𝓕⁻ H ξ = 𝓕⁻ (lap φ) ξ + E * 𝓕⁻ φ ξ := by
        rw [fourierInv_eq_ePlane, fourierInv_eq_ePlane, fourierInv_eq_ePlane, ← integral_const_mul, ← integral_add (hce hi1) ((hce hi2).const_mul _)]
        congr 1; funext x; dsimp [H]; ring
      rw [e, fourierInv_lap hφ]; dsimp [symD]; push_cast; ring
    have hwD : wh ξ * symD ξ = symS ξ := by
      by_cases hD0 : symD ξ = 0
      · have h0 : E - 4 * π ^ 2 * ‖ξ‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hD0
        have hn : ‖ξ‖ = k := (sq_eq_sq₀ (norm_nonneg ξ) hk0.le).mp (by nlinarith [Real.pi_pos])
        rw [hSeq, hN ξ hn, hD0]; simp [wh]
      · exact div_mul_cancel₀ _ hD0
    dsimp only
    rw [hFH', fourierInv_lap hφ, fourierInv_dirD hφ, fourierInv_dirD hφ, ← mul_assoc (wh ξ), hwD, hSeq]
    simp only [symN, symD, Fin.sum_univ_two, cdir]; push_cast; ring

end PolyaNeumann

end
