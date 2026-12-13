module

public import RequestProject.FractionalInterp
public import RequestProject.CorrectedKernelSymm
public import RequestProject.CorrectedKernelCont

/-!
# Continuity in the energy of the `H^{1+δ}` bound (Lemma 6.6, last part)
-/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open Real Filter MeasureTheory Topology Set
open scoped InnerProductSpace ComplexConjugate

local instance factTwoPiPosCKE : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

private lemma norm_fc_le {f : ℝ → ℂ} {M : ℝ} (hM : ∀ x ∈ Icc 0 (2 * π), ‖f x‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn two_pi_pos f n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x : ℝ => fourier (-n) (x : AddCircle (2 * π - 0)) • f x) (C := M) fun x hx => by
    rw [Set.uIoc_of_le two_pi_pos.le] at hx
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]; exact hM x (Ioc_subset_Icc_self hx)
  rw [abs_of_pos (by linarith [two_pi_pos] : (0 : ℝ) < 2 * π - 0)] at h1
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by have := two_pi_pos; positivity)]; field_simp

private lemma fc_sub {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) (n : ℤ) :
    fourierCoeffOn two_pi_pos (fun x => f x - g x) n =
      fourierCoeffOn two_pi_pos f n - fourierCoeffOn two_pi_pos g n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, ← smul_sub]
  congr 1; simp_rw [smul_sub]
  have hc : ContinuousOn (fun x : ℝ => fourier (-n) (x : AddCircle (2 * π - 0))) (uIcc 0 (2 * π)) :=
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn
  exact intervalIntegral.integral_sub (hf.continuousOn_mul hc) (hg.continuousOn_mul hc)

/-- Double Fourier coefficients of a kernel on `[0, 2π]²`. -/
def doubleCoeff (k : ℝ → ℝ → ℂ) (p : ℤ × ℤ) : ℂ :=
  fourierCoeffOn two_pi_pos (fun θ => fourierCoeffOn two_pi_pos (k θ) p.1) p.2

variable {γ : ℝ → ℂ} {K K' : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}

/-- The corrected kernel, restricted to `[0, 2π)` in `θ` and extended periodically, with `t`
clamped to `[0, 2π]`. -/
def ckPer (W : ℝ → Ell2 →L[ℂ] Ell2) (θ t : ℝ) : ℂ :=
  periodize (fun θ' => correctedKernel W θ' (clampTwoPi t)) θ

private lemma toIcoMod_mem_Icc (θ : ℝ) : toIcoMod two_pi_pos 0 θ ∈ Icc 0 (2 * π) := by
  have := toIcoMod_mem_Ico two_pi_pos 0 θ; simp only [zero_add] at this; exact ⟨this.1, this.2.le⟩

lemma measurable_ckPer (hW : IsTransport γ E W) (θ : ℝ) : Measurable (ckPer W θ) :=
  measurable_correctedKernel_clamp hW _

lemma norm_ckPer_le (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (θ t : ℝ) :
    ‖ckPer W θ t‖ ≤ 4 + ‖cutBE W‖ :=
  norm_correctedKernel_le hK hW (toIcoMod_mem_Icc θ) (clampTwoPi_mem t)

lemma ckPer_eq (hK : LipschitzWith K γ) (hW : IsTransport γ E W)
    (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0) {θ t : ℝ} (hθ : θ ∈ Icc 0 (2 * π))
    (ht : t ∈ Icc 0 (2 * π)) : ckPer W θ t = correctedKernel W θ t := by
  unfold ckPer
  rw [periodize_eqOn_Icc (correctedKernel_endpoint hK hW hc (clampTwoPi_mem t)) hθ, clampTwoPi_of_mem ht]

/-- The Lipschitz constant in `θ` of the corrected kernel. -/
def ckLip (K : NNReal) (E : ℝ) (W : ℝ → Ell2 →L[ℂ] Ell2) : NNReal :=
  ⟨Real.sqrt E * shiftConst * K * (2 + ‖cutBE W‖) + 1 / π, by have := shiftConst_nonneg; have := pi_pos; positivity⟩

lemma ckPer_lip (hK : LipschitzWith K γ) (hW : IsTransport γ E W)
    (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0) (θ θ' t : ℝ) :
    ‖ckPer W θ t - ckPer W θ' t‖ ≤ ckLip K E W * |θ - θ'| := by
  have h := (lipschitzWith_periodize (K := ckLip K E W)
    (fun x hx y hy => norm_correctedKernel_sub_le hK hW hx hy (clampTwoPi_mem t))
    (correctedKernel_endpoint hK hW hc (clampTwoPi_mem t))).dist_le_mul θ θ'
  rwa [dist_eq_norm, Real.dist_eq] at h

lemma doubleCoeff_ckPer (hK : LipschitzWith K γ) (hW : IsTransport γ E W)
    (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0) (p : ℤ × ℤ) :
    doubleCoeff (ckPer W) p = doubleCoeff (correctedKernel W) p := by
  unfold doubleCoeff
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]; congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le two_pi_pos.le] at hθ; congr 1
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]; congr 1
  exact intervalIntegral.integral_congr fun t ht => by
    rw [Set.uIcc_of_le two_pi_pos.le] at ht; rw [ckPer_eq hK hW hc hθ ht]

variable {Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2}

/-- `c_E ≠ 0` for `E` near `E₀` if `c_{E₀} ≠ 0`. -/
lemma eventually_cutC_ne (hK : LipschitzWith K γ) (hWs : ∀ E, IsTransport γ E (Ws E)) (E₀ : ℝ)
    (hc : cutC (Ws E₀ (2 * π)) (basisVec 0) ≠ 0) :
    ∀ᶠ E in 𝓝 E₀, cutC (Ws E (2 * π)) (basisVec 0) ≠ 0 := by
  have hV := tendsto_transport_energy hK hWs E₀ ⟨by positivity, le_rfl⟩
  have hC : Tendsto (fun E => cutC (Ws E (2 * π)) (basisVec 0)) (𝓝 E₀) (𝓝 (cutC (Ws E₀ (2 * π)) (basisVec 0))) :=
    (((continuous_eval_const (basisVec 0)).tendsto _).comp
      (((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Ell2) (F := Ell2)).continuous.tendsto _).comp hV)).sub tendsto_const_nhds
  exact hC.eventually_ne hc

/-- **Lemma 6.7 (kernel part): continuity in the energy of the normalized remainder.** -/
theorem tendsto_correctedRemainder_energy (hK : LipschitzWith K γ)
    (hγ' : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), ‖deriv γ x - deriv γ y‖ ≤ K' * |x - y|)
    (hWs : ∀ E, IsTransport γ E (Ws E)) (E₀ : ℝ)
    (hc : cutC (Ws E₀ (2 * π)) (basisVec 0) ≠ 0) {δ s : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (∀ᶠ E in 𝓝 E₀, Summable fun p => ‖correctedRemainderMatrix (Ws E) δ s p‖ ^ 2) ∧
    ∀ η, 0 < η → ∀ᶠ E in 𝓝 E₀,
      ∀ hE : Summable (fun p => ‖correctedRemainderMatrix (Ws E) δ s p‖ ^ 2),
        ‖hsMatrixOp (correctedRemainderMatrix (Ws E) δ s) hE -
          hsMatrixOp (correctedRemainderMatrix (Ws E₀) δ s)
            (summable_correctedRemainderMatrix hK hγ' (hWs E₀) hc hδ hδ' hs0 hs1)‖ < η := by
  refine ⟨(eventually_cutC_ne hK hWs E₀ hc).mono fun E hcE =>
    summable_correctedRemainderMatrix hK hγ' (hWs E) hcE hδ hδ' hs0 hs1, ?_⟩
  have hγc : ContinuousOn (deriv γ) (Icc 0 (2 * π)) :=
    (LipschitzOnWith.of_dist_le_mul (K := K') fun x hx y hy => by rw [dist_eq_norm, Real.dist_eq]; exact hγ' x hx y hy).continuousOn
  set b : ℝ := ‖cutBE (Ws E₀)‖ + 1
  have hb : 0 ≤ b := by positivity
  let ckSec (E : ℝ) (W : ℝ → Ell2 →L[ℂ] Ell2) : ℝ :=
    (Real.sqrt E * shiftConst * K' + (Real.sqrt E * shiftConst * K) ^ 2) * (1 + ‖cutBE W‖)
  set A : ℝ := 2 * ((Real.sqrt (E₀ + 1) * shiftConst * K' + (Real.sqrt (E₀ + 1) * shiftConst * K) ^ 2) * (1 + b))
  set Cbar : NNReal := ⟨Real.sqrt (E₀ + 1) * shiftConst * K * (2 + b) + 1 / π, by have := shiftConst_nonneg; have := pi_pos; positivity⟩
  have hsec (E : ℝ) (W : ℝ → Ell2 →L[ℂ] Ell2) (hW : IsTransport γ E W) (hcW : cutC (W (2 * π)) (basisVec 0) ≠ 0)
      {h : ℝ} (hh : 0 < h) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π - 2 * h)) (t : ℝ) :
      ‖secondDiff (fun θ => ckPer W θ t) h θ‖ ≤ ckSec E W * h ^ 2 := by
    have hend := correctedKernel_endpoint hK hW hcW (clampTwoPi_mem t)
    have hm (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 2 * h) : θ + c ∈ Icc 0 (2 * π) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have heq : secondDiff (fun θ => ckPer W θ t) h θ = secondDiff (fun θ => correctedKernel W θ (clampTwoPi t)) h θ := by
      simp only [secondDiff, ckPer]
      rw [periodize_eqOn_Icc hend (hm (2 * h) (by linarith) le_rfl), periodize_eqOn_Icc hend (hm h hh.le (by linarith)),
        periodize_eqOn_Icc hend (by simpa using hm 0 le_rfl (by linarith))]
    rw [heq]
    exact norm_secondDiff_le_of_lipschitz_deriv (fun x hx => hasDerivWithinAt_correctedKernel hK hγc hW (clampTwoPi_mem t) hx)
      (fun x hx y hy => norm_correctedKernelDeriv_sub_le hK hγ' hW (clampTwoPi_mem t) hx hy) hh hθ
  have hconst {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2} (hE : E ≤ E₀ + 1) (hB : ‖cutBE W‖ ≤ b) :
      ckSec E W ≤ A / 2 ∧ ckLip K E W ≤ Cbar := by
    have hκ := shiftConst_nonneg; have hs : Real.sqrt E ≤ Real.sqrt (E₀ + 1) := Real.sqrt_le_sqrt hE
    refine ⟨by dsimp [ckSec, A]; rw [mul_div_cancel_left₀ _ two_ne_zero]; gcongr,
      by rw [← NNReal.coe_le_coe]; change √E * shiftConst * K * (2 + ‖cutBE W‖) + 1 / π ≤ √(E₀ + 1) * shiftConst * K * (2 + b) + 1 / π; gcongr⟩
  have h0 := hconst (E := E₀) (W := Ws E₀) (by linarith) (by linarith)
  have hBE : ∀ᶠ E in 𝓝 E₀, ‖cutBE (Ws E)‖ ≤ b :=
    ((tendsto_cutBE_energy hK hWs E₀ hc).norm.eventually (gt_mem_nhds (by linarith : ‖cutBE (Ws E₀)‖ < b))).mono fun _ h => h.le
  have hEE : ∀ᶠ E in 𝓝 E₀, E ≤ E₀ + 1 :=
    ((tendsto_id (x := 𝓝 E₀)).eventually (gt_mem_nhds (by linarith : E₀ < E₀ + 1))).mono fun _ h => h.le
  -- Quantitative interpolation bound on `d = ckPer (Ws E) - ckPer (Ws E₀)`
  have hbounds (ε : ℝ) (hε : 0 < ε) : ∀ᶠ E in 𝓝 E₀,
      (Summable fun p : ℤ × ℤ => |(p.2 : ℝ)| ^ (2 + 2 * δ) * ‖doubleCoeff (correctedKernel (Ws E)) p - doubleCoeff (correctedKernel (Ws E₀)) p‖ ^ 2) ∧
      ∑' p : ℤ × ℤ, |(p.2 : ℝ)| ^ (2 + 2 * δ) * ‖doubleCoeff (correctedKernel (Ws E)) p - doubleCoeff (correctedKernel (Ws E₀)) p‖ ^ 2 ≤
        interpBound A ((2 * Cbar : NNReal) : ℝ) ε δ ∧
      ∀ p, ‖doubleCoeff (correctedKernel (Ws E)) p - doubleCoeff (correctedKernel (Ws E₀)) p‖ ≤ ε := by
    filter_upwards [eventually_cutC_ne hK hWs E₀ hc, hBE, hEE, tendsto_correctedKernel_energy hK hWs E₀ hc hε] with E hcE hB hEl hclose
    have hc1 := hconst hEl hB
    set d : ℝ → ℝ → ℂ := fun θ t => ckPer (Ws E) θ t - ckPer (Ws E₀) θ t
    have hbd (θ t : ℝ) : ‖d θ t‖ ≤ ε := (hclose _ (toIcoMod_mem_Icc θ) _ (clampTwoPi_mem t)).le
    have hlip (θ θ' t : ℝ) (_ : t ∈ Ico 0 (2 * π)) : ‖d θ t - d θ' t‖ ≤ ((2 * Cbar : NNReal) : ℝ) * |θ - θ'| := by
      have e1 := ckPer_lip hK (hWs E) hcE θ θ' t; have e2 := ckPer_lip hK (hWs E₀) hc θ θ' t
      have hC1 : (ckLip K E (Ws E) : ℝ) ≤ Cbar := hc1.2; have hC0 : (ckLip K E₀ (Ws E₀) : ℝ) ≤ Cbar := h0.2
      calc ‖d θ t - d θ' t‖ ≤ ‖ckPer (Ws E) θ t - ckPer (Ws E) θ' t‖ + ‖ckPer (Ws E₀) θ t - ckPer (Ws E₀) θ' t‖ := by
            rw [show d θ t - d θ' t = (ckPer (Ws E) θ t - ckPer (Ws E) θ' t) - (ckPer (Ws E₀) θ t - ckPer (Ws E₀) θ' t) by dsimp [d]; ring]; exact norm_sub_le _ _
        _ ≤ _ := by push_cast; nlinarith [abs_nonneg (θ - θ')]
    obtain ⟨hs, hle⟩ := kernelCoeff_interp (k := d) (A := A) (fun θ => (measurable_ckPer (hWs E) θ).sub (measurable_ckPer (hWs E₀) θ)) hbd
      (by dsimp only [A]; have := shiftConst_nonneg; positivity) hlip (fun θ t _ => by dsimp only [d, ckPer]; rw [periodic_periodize, periodic_periodize])
      (fun h hh _ θ hθ t _ => by
        rw [show secondDiff (fun θ => d θ t) h θ = secondDiff (fun θ => ckPer (Ws E) θ t) h θ - secondDiff (fun θ => ckPer (Ws E₀) θ t) h θ by unfold secondDiff; dsimp [d]; ring]
        exact (norm_sub_le _ _).trans (by nlinarith [hsec E (Ws E) (hWs E) hcE hh hθ t, hsec E₀ (Ws E₀) (hWs E₀) hc hh hθ t, hc1.1, h0.1, sq_nonneg h]))
      hδ hδ'
    have hcoeff (p : ℤ × ℤ) : doubleCoeff d p = doubleCoeff (correctedKernel (Ws E)) p - doubleCoeff (correctedKernel (Ws E₀)) p := by
      rw [← doubleCoeff_ckPer hK (hWs E) hcE, ← doubleCoeff_ckPer hK (hWs E₀) hc]
      have hii {E₁ : ℝ} {W₁ : ℝ → Ell2 →L[ℂ] Ell2} (hW₁ : IsTransport γ E₁ W₁) (θ : ℝ) : IntervalIntegrable (ckPer W₁ θ) volume 0 (2 * π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mpr
          (Measure.integrableOn_of_bounded (M := 4 + ‖cutBE W₁‖) measure_Ioc_lt_top.ne (measurable_ckPer hW₁ θ).aestronglyMeasurable (ae_of_all _ fun t => norm_ckPer_le hK hW₁ θ t))
      have hfc {E₁ : ℝ} {W₁ : ℝ → Ell2 →L[ℂ] Ell2} (hW₁ : IsTransport γ E₁ W₁) (hc₁ : cutC (W₁ (2 * π)) (basisVec 0) ≠ 0) :
          Continuous fun θ => fourierCoeffOn two_pi_pos (ckPer W₁ θ) p.1 :=
        (LipschitzWith.of_dist_le_mul (K := ckLip K E₁ W₁) fun θ θ' => by
          rw [dist_eq_norm, Real.dist_eq, ← fc_sub (hii hW₁ θ) (hii hW₁ θ')]; exact norm_fc_le (fun t _ => ckPer_lip hK hW₁ hc₁ θ θ' t) _).continuous
      unfold doubleCoeff
      rw [show (fun θ => fourierCoeffOn two_pi_pos (d θ) p.1) = fun θ => fourierCoeffOn two_pi_pos (ckPer (Ws E) θ) p.1 - fourierCoeffOn two_pi_pos (ckPer (Ws E₀) θ) p.1 from
        funext fun θ => fc_sub (hii (hWs E) θ) (hii (hWs E₀) θ) p.1]
      exact fc_sub ((hfc (hWs E) hcE).intervalIntegrable _ _) ((hfc (hWs E₀) hc).intervalIntegrable _ _) p.2
    change Summable (fun p : ℤ × ℤ => |(p.2 : ℝ)| ^ (2 + 2 * δ) * ‖doubleCoeff d p‖ ^ 2) at hs
    change ∑' p : ℤ × ℤ, |(p.2 : ℝ)| ^ (2 + 2 * δ) * ‖doubleCoeff d p‖ ^ 2 ≤ _ at hle
    simp only [hcoeff] at hs hle
    exact ⟨hs, hle, fun p => hcoeff p ▸ norm_fc_le (fun θ _ => norm_fc_le (fun t _ => hbd θ t) _) _⟩
  set a : ℝ → ℤ × ℤ → ℝ := fun E p => ‖doubleCoeff (correctedKernel (Ws E)) p - doubleCoeff (correctedKernel (Ws E₀)) p‖ ^ 2
  have hs2 : ∀ᶠ E in 𝓝 E₀, Summable fun p : ℤ × ℤ => |(p.2 : ℝ)| ^ (2 + 2 * δ) * a E p := (hbounds 1 one_pos).mono fun _ h => h.1
  have ht2 : Tendsto (fun E => ∑' p : ℤ × ℤ, |(p.2 : ℝ)| ^ (2 + 2 * δ) * a E p) (𝓝 E₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((tendsto_interpBound A ((2 * Cbar : NNReal) : ℝ) hδ').eventually (gt_mem_nhds hη))
    filter_upwards [hbounds (r / 2) (half_pos hr)] with E hE
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)]
    exact hE.2.1.trans_lt (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith))
  -- Symmetry `p ↦ (-p.2, -p.1)` gives the second variable
  let τ : ℤ × ℤ ≃ ℤ × ℤ := { toFun := fun p => (-p.2, -p.1), invFun := fun p => (-p.2, -p.1), left_inv := fun _ => by simp, right_inv := fun _ => by simp }
  have hsym (E : ℝ) (p : ℤ × ℤ) : |(p.1 : ℝ)| ^ (2 + 2 * δ) * a E p = |((τ p).2 : ℝ)| ^ (2 + 2 * δ) * a E (τ p) := by
    simp only [τ, Equiv.coe_fn_mk, Int.cast_neg, abs_neg, a, doubleCoeff]; congr 2
    rw [correctedKernelCoeff_conj_symm hK (hWs E) p.1 p.2, correctedKernelCoeff_conj_symm hK (hWs E₀) p.1 p.2, ← map_sub, Complex.norm_conj]
  have hs1' : ∀ᶠ E in 𝓝 E₀, Summable fun p : ℤ × ℤ => |(p.1 : ℝ)| ^ (2 + 2 * δ) * a E p :=
    hs2.mono fun E h => (τ.summable_iff.mpr h).congr fun p => (hsym E p).symm
  have ht1 : Tendsto (fun E => ∑' p : ℤ × ℤ, |(p.1 : ℝ)| ^ (2 + 2 * δ) * a E p) (𝓝 E₀) (𝓝 0) :=
    ht2.congr fun E => (Equiv.tsum_eq τ (fun p => |(p.2 : ℝ)| ^ (2 + 2 * δ) * a E p)).symm.trans (tsum_congr fun p => (hsym E p).symm)
  -- Mixed weight bound
  set m : ℝ → ℤ × ℤ → ℝ := fun E p => (1 + |(p.2 : ℝ)|) ^ (1 + 2 * s + 2 * δ) * (1 + |(p.1 : ℝ)|) ^ (1 - 2 * s) * a E p
  have hpt (E : ℝ) (p : ℤ × ℤ) : m E p ≤ 2 ^ (2 + 2 * δ) * (|(p.1 : ℝ)| ^ (2 + 2 * δ) * a E p + |(p.2 : ℝ)| ^ (2 + 2 * δ) * a E p + if p = 0 then a E 0 else 0) := by
    set x := |(p.1 : ℝ)|; set y := |(p.2 : ℝ)|; set M := max x y; set w := (2 + 2 * δ : ℝ)
    have hw : (1 + y) ^ (1 + 2 * s + 2 * δ) * (1 + x) ^ (1 - 2 * s) ≤ 2 ^ w * (max 1 M) ^ w := by
      have h1 : (1 + y) ^ (1 + 2 * s + 2 * δ) * (1 + x) ^ (1 - 2 * s) ≤ (1 + M) ^ w := by
        conv_rhs => rw [show w = (1 + 2 * s + 2 * δ) + (1 - 2 * s) by ring, Real.rpow_add (by positivity)]
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) (add_le_add (le_refl (1 : ℝ)) (le_max_right x y)) (show 0 ≤ 1 + 2 * s + 2 * δ by linarith))
          (Real.rpow_le_rpow (by positivity) (add_le_add (le_refl (1 : ℝ)) (le_max_left x y)) (show 0 ≤ 1 - 2 * s by linarith)) (by positivity) (by positivity)
      refine h1.trans ?_; rw [← Real.mul_rpow (by norm_num) (by positivity)]
      gcongr; linarith [le_max_left 1 M, le_max_right 1 M]
    have hcase : (max 1 M) ^ w ≤ x ^ w + y ^ w + if p = 0 then 1 else 0 := by
      by_cases hp : p = 0
      · subst hp; simp only [x, y, M, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, abs_zero, max_self, if_true, max_eq_left zero_le_one, Real.one_rpow]
        linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) w]
      · rw [if_neg hp, add_zero]
        have h1M : 1 ≤ M := by
          by_contra hlt; push_neg at hlt
          have hint (n : ℤ) (hn : |(n : ℝ)| < 1) : n = 0 := Int.abs_lt_one_iff.mp (by rw [← Int.cast_abs] at hn; exact_mod_cast hn)
          exact hp (Prod.ext (hint _ (lt_of_le_of_lt (le_max_left _ _) hlt)) (hint _ (lt_of_le_of_lt (le_max_right _ _) hlt)))
        rw [max_eq_right h1M]
        rcases le_total x y with h | h <;> [rw [show M = y from max_eq_right h]; rw [show M = x from max_eq_left h]] <;> linarith [Real.rpow_nonneg (abs_nonneg (p.1 : ℝ)) w, Real.rpow_nonneg (abs_nonneg (p.2 : ℝ)) w]
    calc m E p ≤ 2 ^ w * (x ^ w + y ^ w + if p = 0 then 1 else 0) * a E p :=
          mul_le_mul_of_nonneg_right (hw.trans (mul_le_mul_of_nonneg_left hcase (by positivity))) (sq_nonneg _)
      _ = _ := by split_ifs with h <;> [subst h; skip] <;> ring
  have hsing : Summable fun p : ℤ × ℤ => (if p = 0 then (1 : ℝ) else 0) := summable_of_ne_finset_zero (s := {0}) fun p hp => by simp_all
  have hbs (E : ℝ) (h1 : Summable fun p : ℤ × ℤ => |(p.1 : ℝ)| ^ (2 + 2 * δ) * a E p) (h2 : Summable fun p : ℤ × ℤ => |(p.2 : ℝ)| ^ (2 + 2 * δ) * a E p) :
      Summable fun p : ℤ × ℤ => 2 ^ (2 + 2 * δ) * (|(p.1 : ℝ)| ^ (2 + 2 * δ) * a E p + |(p.2 : ℝ)| ^ (2 + 2 * δ) * a E p + if p = 0 then a E 0 else 0) :=
    ((h1.add h2).add ((hsing.mul_left (a E 0)).congr fun p => by split_ifs <;> simp)).mul_left _
  have hsm : ∀ᶠ E in 𝓝 E₀, Summable (m E) := (hs1'.and hs2).mono fun E h => Summable.of_nonneg_of_le (fun _ => by positivity) (hpt E) (hbs E h.1 h.2)
  have hzero : Tendsto (fun E => a E 0) (𝓝 E₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [hbounds (Real.sqrt (η / 2)) (Real.sqrt_pos.mpr (half_pos hη))] with E hE
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hE.2.2 0) 2).trans_lt (by rw [Real.sq_sqrt (by positivity)]; linarith)
  have htm : Tendsto (fun E => ∑' p, m E p) (𝓝 E₀) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun _ => by positivity)
      ((hs1'.and hs2).mono fun E h =>
        ((Summable.of_nonneg_of_le (fun _ => by positivity) (hpt E) (hbs E h.1 h.2)).tsum_le_tsum (hpt E) (hbs E h.1 h.2)).trans_eq
          (by rw [tsum_mul_left, Summable.tsum_add (h.1.add h.2) ((hsing.mul_left (a E 0)).congr fun p => by split_ifs <;> simp), Summable.tsum_add h.1 h.2, tsum_ite_eq]))
      (by simpa using ((ht1.add ht2).add hzero).const_mul ((2 : ℝ) ^ (2 + 2 * δ)))
  -- Operator norm convergence
  intro η hη
  let σ : ℤ × ℤ ≃ ℤ × ℤ := { toFun := fun p => (-p.2, p.1), invFun := fun p => (p.2, -p.1), left_inv := fun _ => by simp, right_inv := fun _ => by simp }
  have he (E : ℝ) : (fun p => ‖correctedRemainderMatrix (Ws E) δ s p - correctedRemainderMatrix (Ws E₀) δ s p‖ ^ 2) = fun p => (2 * π) ^ 2 * m E (σ p) := by
    funext p
    have hsq (x : ℝ) (hx : 0 ≤ x) (c : ℝ) : (x ^ (c / 2)) ^ 2 = x ^ c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    rw [correctedRemainderMatrix, correctedRemainderMatrix, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow, mul_pow, mul_pow, hsq _ (by positivity), hsq _ (by positivity)]
    simp only [m, a, σ, Equiv.coe_fn_mk, Int.cast_neg, abs_neg, doubleCoeff]; ring
  have hsqrt : Tendsto (fun E => Real.sqrt ((2 * π) ^ 2 * ∑' p, m E p)) (𝓝 E₀) (𝓝 0) := by
    simpa using (htm.const_mul ((2 * π) ^ 2)).sqrt
  filter_upwards [hsm, hsqrt.eventually (gt_mem_nhds hη)] with E hmE hE hsumE
  have hab : Summable fun p => ‖correctedRemainderMatrix (Ws E) δ s p - correctedRemainderMatrix (Ws E₀) δ s p‖ ^ 2 := by
    rw [he E]; exact (σ.summable_iff.mpr hmE).mul_left _
  have hsub : hsMatrixOp (correctedRemainderMatrix (Ws E) δ s) hsumE -
      hsMatrixOp (correctedRemainderMatrix (Ws E₀) δ s) (summable_correctedRemainderMatrix hK hγ' (hWs E₀) hc hδ hδ' hs0 hs1) =
      hsMatrixOp (fun p => correctedRemainderMatrix (Ws E) δ s p - correctedRemainderMatrix (Ws E₀) δ s p) hab := by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun k => ?_)
    rw [ContinuousLinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply]
    change ⟪hsRow _ hsumE k, f⟫_ℂ - ⟪hsRow _ _ k, f⟫_ℂ = ⟪hsRow _ hab k, f⟫_ℂ
    rw [show hsRow _ hab k = hsRow _ hsumE k - hsRow _ (summable_correctedRemainderMatrix hK hγ' (hWs E₀) hc hδ hδ' hs0 hs1) k from
      lp.ext (funext fun n => by rw [lp.coeFn_sub, Pi.sub_apply, hsRow_apply, hsRow_apply, hsRow_apply, map_sub]), inner_sub_left]
  rw [hsub]
  refine (norm_hsMatrixOp_le _ hab).trans_lt (lt_of_eq_of_lt ?_ hE)
  congr 1; rw [he E, tsum_mul_left]; congr 1; exact Equiv.tsum_eq σ (m E)

end PolyaNeumann