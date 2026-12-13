module

public import RequestProject.ObservationHS
public import RequestProject.CorrectedKernelCont

/-!
# Lemma 6.3: continuity in the energy of the projected observation in Hilbert–Schmidt norm
-/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-- **`L²` Hilbert–Schmidt bound for bounded continuous rows.** If `r` is continuous with
`‖r(θ)‖ ≤ B` on `[0, 2π]` and `(vⱼ)` is orthonormal, the Fourier coefficients `cⱼ(n)` of
`θ ↦ ⟨r(θ), vⱼ⟩` satisfy `∑ⱼ ∑ₙ |cⱼ(n)|² ≤ B²`. -/
theorem tsum_sq_fourierCoeff_rows_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ι → H} {r : ℝ → H} (hv : Orthonormal ℂ v) (hr : Continuous r) {B : ℝ}
    (hB : ∀ θ ∈ Icc 0 (2 * π), ‖r θ‖ ≤ B) :
    Summable (fun p : ι × ℤ => ‖fourierCoeffOn two_pi_pos (fun θ => ⟪r θ, v p.1⟫_ℂ) p.2‖ ^ 2) ∧
    ∑' p : ι × ℤ, ‖fourierCoeffOn two_pi_pos (fun θ => ⟪r θ, v p.1⟫_ℂ) p.2‖ ^ 2 ≤ B ^ 2 := by
  have hcont (j : ι) : Continuous fun θ => ⟪r θ, v j⟫_ℂ := hr.inner continuous_const
  have hrow (j : ι) := hasSum_sq_fourierCoeffOn_of_continuous (hcont j)
  have hfin (J : Finset ι) : ∑ j ∈ J, (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖⟪r θ, v j⟫_ℂ‖ ^ 2 ≤ B ^ 2 := by
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (f := fun j θ => ‖⟪r θ, v j⟫_ℂ‖ ^ 2)
      fun j _ => ((hcont j).norm.pow 2).intervalIntegrable _ _]
    have hint : ∫ θ in (0 : ℝ)..(2 * π), ∑ j ∈ J, ‖⟪r θ, v j⟫_ℂ‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..(2 * π), B ^ 2 :=
      intervalIntegral.integral_mono_on two_pi_pos.le
        ((continuous_finset_sum _ fun j _ => (hcont j).norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const fun θ hθ =>
        ((Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]).trans_le (hv.sum_inner_products_le (r θ))).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hB θ hθ) 2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have hpi := two_pi_pos
    calc _ ≤ (2 * π)⁻¹ * (2 * π * B ^ 2) := by gcongr
      _ = B ^ 2 := by field_simp
  have hsr : Summable fun j : ι => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖⟪r θ, v j⟫_ℂ‖ ^ 2 :=
    summable_of_sum_le (c := B ^ 2) (fun j => (hrow j).nonneg fun _ => by positivity) hfin
  have hS : Summable fun p : ι × ℤ => ‖fourierCoeffOn two_pi_pos (fun θ => ⟪r θ, v p.1⟫_ℂ) p.2‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ => by positivity).mpr ⟨fun j => (hrow j).summable, by simpa only [fun j => (hrow j).tsum_eq] using hsr⟩
  exact ⟨hS, by rw [hS.tsum_prod]; simp only [fun j => (hrow j).tsum_eq]; exact hsr.tsum_le_of_sum_le hfin⟩

variable {γ : ℝ → ℂ} {K : NNReal} {Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2}

private lemma projObsRowDiff_data (hK : LipschitzWith K γ) (hWs : ∀ E, IsTransport γ E (Ws E))
    (E₀ : ℝ) (hc : cutC (Ws E₀ (2 * π)) (basisVec 0) ≠ 0) :
    ∃ Lf Bf : ℝ → ℝ, Tendsto Lf (𝓝 E₀) (𝓝 0) ∧ Tendsto Bf (𝓝 E₀) (𝓝 0) ∧
      (∀ E x n, fourierCoeffOn two_pi_pos
        (fun θ => observation (Ws E) (cutProj (cutC (Ws E (2 * π)) (basisVec 0)) x) θ -
          observation (Ws E₀) (cutProj (cutC (Ws E₀ (2 * π)) (basisVec 0)) x) θ) n =
        fourierCoeffOn two_pi_pos (fun θ => ⟪periodize (fun θ => projObsRow (Ws E) θ - projObsRow (Ws E₀) θ) θ, x⟫_ℂ) n) ∧
      ∀ E, LipschitzWith (Lf E).toNNReal (periodize fun θ => projObsRow (Ws E) θ - projObsRow (Ws E₀) θ) ∧
        ∀ θ ∈ Icc 0 (2 * π), ‖periodize (fun θ => projObsRow (Ws E) θ - projObsRow (Ws E₀) θ) θ‖ ≤ Bf E := by
  have hend (E : ℝ) : projObsRow (Ws E) (2 * π) - projObsRow (Ws E₀) (2 * π) = projObsRow (Ws E) 0 - projObsRow (Ws E₀) 0 := by
    simp only [projObsRow_endpoint (hWs E), projObsRow_endpoint (hWs E₀)]
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π)) (f := fun θ => γ θ - γ 0) (hK.continuous.sub continuous_const).continuousOn
  set P : ℝ → Ell2 →L[ℂ] Ell2 := fun E => cutProj (cutC (Ws E (2 * π)) (basisVec 0))
  set pf : ℝ → ℝ := fun E => ‖P E - P E₀‖
  have hp : Tendsto pf (𝓝 E₀) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp <| by
    have hV := tendsto_transport_energy hK hWs E₀ ⟨by positivity, le_rfl⟩
    have hC : Tendsto (fun E => cutC (Ws E (2 * π)) (basisVec 0)) (𝓝 E₀) (𝓝 (cutC (Ws E₀ (2 * π)) (basisVec 0))) :=
      (((continuous_eval_const (basisVec 0)).tendsto _).comp
        (((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Ell2) (F := Ell2)).continuous.tendsto _).comp hV)).sub tendsto_const_nhds
    have h0 : ((‖cutC (Ws E₀ (2 * π)) (basisVec 0)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have := norm_pos_iff.mpr hc; exact_mod_cast (by positivity : (0 : ℝ) < ‖cutC (Ws E₀ (2 * π)) (basisVec 0)‖ ^ 2).ne'
    exact tendsto_const_nhds.sub ((((Complex.continuous_ofReal.tendsto _).comp (hC.norm.pow 2)).inv₀ h0).smul (tendsto_rankOne hC hC))
  have hadj (X : Ell2 →L[ℂ] Ell2) : ‖ContinuousLinearMap.adjoint X (basisVec 0)‖ ≤ ‖X‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [LinearIsometryEquiv.norm_map, norm_basisVec_zero, mul_one])
  have hD := tendsto_transportDist K R E₀
  have hsq : Tendsto (fun E => |Real.sqrt E - Real.sqrt E₀|) (𝓝 E₀) (𝓝 0) := by
    simpa using (show Continuous fun E => |Real.sqrt E - Real.sqrt E₀| by fun_prop).tendsto E₀
  refine ⟨fun E => |Real.sqrt E - Real.sqrt E₀| * shiftConst * K + Real.sqrt E₀ * shiftConst * K * transportDist K R E₀ E + pf E * (Real.sqrt E₀ * shiftConst * K),
    fun E => transportDist K R E₀ E + pf E,
    by simpa only [zero_mul, mul_zero, add_zero, add_assoc] using ((hsq.mul_const shiftConst).mul_const (K : ℝ)).add ((hD.const_mul _).add (hp.mul_const _)),
    by simpa only [add_zero] using hD.add hp, fun E x n => ?_, fun E => ⟨?_, ?_⟩⟩
  · rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]; congr 1
    exact intervalIntegral.integral_congr fun θ hθ => by
      rw [Set.uIcc_of_le two_pi_pos.le] at hθ
      simp only [observation_cutProj_eq,
        periodize_eqOn_Icc (f := fun θ => projObsRow (Ws E) θ - projObsRow (Ws E₀) θ) (hend E) hθ, inner_sub_left]
  · refine lipschitzWith_periodize (fun θ₁ h₁ θ₂ h₂ => ?_) (hend E)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
    have hκ := shiftConst_nonneg
    have htd : ‖(Ws E θ₁ - Ws E₀ θ₁) - (Ws E θ₂ - Ws E₀ θ₂)‖ ≤ (|Real.sqrt E - Real.sqrt E₀| * shiftConst * K + Real.sqrt E₀ * shiftConst * K * transportDist K R E₀ E) * |θ₁ - θ₂| := by
      have a1 := intervalIntegrable_mul_of_continuousOn (transportCoeff_aestronglyMeasurable γ E₀) (transportCoeff_norm_le γ E₀ hK) (hWs E₀).1 h₁
      have a2 := intervalIntegrable_mul_of_continuousOn (transportCoeff_aestronglyMeasurable γ E₀) (transportCoeff_norm_le γ E₀ hK) (hWs E₀).1 h₂
      have b1 := intervalIntegrable_mul_of_continuousOn (transportCoeff_aestronglyMeasurable γ E) (transportCoeff_norm_le γ E hK) (hWs E).1 h₁
      have b2 := intervalIntegrable_mul_of_continuousOn (transportCoeff_aestronglyMeasurable γ E) (transportCoeff_norm_le γ E hK) (hWs E).1 h₂
      rw [show (Ws E θ₁ - Ws E₀ θ₁) - (Ws E θ₂ - Ws E₀ θ₂) = (Ws E θ₁ - Ws E θ₂) - (Ws E₀ θ₁ - Ws E₀ θ₂) by abel,
        (hWs E₀).2 θ₁ h₁, (hWs E₀).2 θ₂ h₂, (hWs E).2 θ₁ h₁, (hWs E).2 θ₂ h₂, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left a1 a2, intervalIntegral.integral_interval_sub_left b1 b2,
        ← intervalIntegral.integral_sub (b2.symm.trans b1) (a2.symm.trans a1)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht' : t ∈ Icc 0 (2 * π) := by rcases mem_uIcc.mp (uIoc_subset_uIcc ht) with h | h <;> exact ⟨by linarith [h₁.1, h₂.1, h.1], by linarith [h₁.2, h₂.2, h.2]⟩
      rw [show transportCoeff γ E t * Ws E t - transportCoeff γ E₀ t * Ws E₀ t =
        (transportCoeff γ E t - transportCoeff γ E₀ t) * Ws E t + transportCoeff γ E₀ t * (Ws E t - Ws E₀ t) by rw [sub_mul, mul_sub]; abel]
      have hCC : ‖transportCoeff γ E t - transportCoeff γ E₀ t‖ ≤ |Real.sqrt E - Real.sqrt E₀| * shiftConst * K := by
        rw [transportCoeff_eq_coeffOf, transportCoeff_eq_coeffOf]
        exact (norm_coeffOf_sub_coeffOf_le E E₀ _).trans (by have := norm_deriv_le_of_lipschitz hK (x₀ := t); gcongr)
      exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ((mul_le_mul hCC (norm_transport_le_one hK (hWs E) ht') (norm_nonneg _) (by positivity)).trans_eq (mul_one _)))
        ((norm_mul_le _ _).trans (mul_le_mul (norm_transportCoeff_le_const hK E₀ t) (norm_transport_sub_le hK hR (hWs E₀) (hWs E) ht') (norm_nonneg _) (by positivity))))
    have he : (projObsRow (Ws E) θ₁ - projObsRow (Ws E₀) θ₁) - (projObsRow (Ws E) θ₂ - projObsRow (Ws E₀) θ₂) =
        P E (ContinuousLinearMap.adjoint ((Ws E θ₁ - Ws E₀ θ₁) - (Ws E θ₂ - Ws E₀ θ₂)) (basisVec 0)) +
          (P E - P E₀) (ContinuousLinearMap.adjoint (Ws E₀ θ₁ - Ws E₀ θ₂) (basisVec 0)) := by
      simp only [projObsRow, P, map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [he]
    have t1 := (norm_cutProj_apply_le (cutC (Ws E (2 * π)) (basisVec 0)) _).trans ((hadj _).trans htd)
    have t2 := (ContinuousLinearMap.le_opNorm (P E - P E₀) _).trans (mul_le_mul_of_nonneg_left ((hadj _).trans (norm_transport_sub_le_lip hK (hWs E₀) h₁ h₂)) (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
  · intro θ hθ; rw [periodize_eqOn_Icc (f := fun θ => projObsRow (Ws E) θ - projObsRow (Ws E₀) θ) (hend E) hθ]; dsimp only
    rw [show projObsRow (Ws E) θ - projObsRow (Ws E₀) θ = P E (ContinuousLinearMap.adjoint (Ws E θ - Ws E₀ θ) (basisVec 0)) +
      (P E - P E₀) (ContinuousLinearMap.adjoint (Ws E₀ θ) (basisVec 0)) by simp only [projObsRow, P, map_sub, ContinuousLinearMap.sub_apply]; abel]
    have t1 := (norm_cutProj_apply_le (cutC (Ws E (2 * π)) (basisVec 0)) _).trans ((hadj _).trans (norm_transport_sub_le hK hR (hWs E₀) (hWs E) hθ))
    have t2 := (ContinuousLinearMap.le_opNorm (P E - P E₀) _).trans ((mul_le_mul_of_nonneg_left ((hadj _).trans (norm_transport_le_one hK (hWs E₀) hθ)) (norm_nonneg _)).trans_eq (mul_one _))
    exact (norm_add_le _ _).trans (add_le_add t1 t2)

/-- **Lemma 6.3 (continuity in `E`, `H¹` part).** If `c_{E₀} ≠ 0`, then for every orthonormal
family `(vⱼ)` of `ℓ²`, `∑ⱼ ∑ₙ n² |cⱼ^E(n) - cⱼ^{E₀}(n)|² → 0` as `E → E₀`, where `cⱼ^E(n)` are
the Fourier coefficients on `[0, L]` of `O_E Π^c_E vⱼ`. -/
theorem tendsto_projected_observation_H1_energy (hK : LipschitzWith K γ)
    (hWs : ∀ E, IsTransport γ E (Ws E)) (E₀ : ℝ) (hc : cutC (Ws E₀ (2 * π)) (basisVec 0) ≠ 0)
    {ι : Type*} {v : ι → Ell2} (hv : Orthonormal ℂ v) :
    Tendsto (fun E => ∑' p : ι × ℤ, ((p.2 : ℝ)) ^ 2 * ‖fourierCoeffOn two_pi_pos
      (fun θ => observation (Ws E) (cutProj (cutC (Ws E (2 * π)) (basisVec 0)) (v p.1)) θ -
        observation (Ws E₀) (cutProj (cutC (Ws E₀ (2 * π)) (basisVec 0)) (v p.1)) θ) p.2‖ ^ 2)
      (𝓝 E₀) (𝓝 0) := by
  obtain ⟨Lf, _, hL, _, hfc, hdat⟩ := projObsRowDiff_data hK hWs E₀ hc
  simp only [hfc]
  have h1 : Tendsto (fun E => ((Lf E).toNNReal : ℝ)) (𝓝 E₀) (𝓝 0) := by
    simpa [Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp ((continuous_real_toNNReal.tendsto 0).comp hL)
  exact squeeze_zero (fun _ => tsum_nonneg fun _ => by positivity)
    (fun E => tsum_sq_mul_fourierCoeff_le hv (hdat E).1 (periodic_periodize _))
    (by simpa using ((h1.pow 2).const_mul (π ^ 2)).div_const 4)

/-- **Lemma 6.3 (continuity in `E`, `L²` part).** If `c_{E₀} ≠ 0`, then for every orthonormal
family `(vⱼ)` of `ℓ²`, `∑ⱼ ∑ₙ |cⱼ^E(n) - cⱼ^{E₀}(n)|² → 0` as `E → E₀`. -/
theorem tendsto_projected_observation_L2_energy (hK : LipschitzWith K γ)
    (hWs : ∀ E, IsTransport γ E (Ws E)) (E₀ : ℝ) (hc : cutC (Ws E₀ (2 * π)) (basisVec 0) ≠ 0)
    {ι : Type*} {v : ι → Ell2} (hv : Orthonormal ℂ v) :
    Tendsto (fun E => ∑' p : ι × ℤ, ‖fourierCoeffOn two_pi_pos
      (fun θ => observation (Ws E) (cutProj (cutC (Ws E (2 * π)) (basisVec 0)) (v p.1)) θ -
        observation (Ws E₀) (cutProj (cutC (Ws E₀ (2 * π)) (basisVec 0)) (v p.1)) θ) p.2‖ ^ 2)
      (𝓝 E₀) (𝓝 0) := by
  obtain ⟨_, Bf, _, hB, hfc, hdat⟩ := projObsRowDiff_data hK hWs E₀ hc
  simp only [hfc]
  exact squeeze_zero (fun _ => tsum_nonneg fun _ => by positivity)
    (fun E => (tsum_sq_fourierCoeff_rows_le hv (hdat E).1.continuous (hdat E).2).2)
    (by simpa using hB.pow 2)

end PolyaNeumann
