module

public import RequestProject.CurveContinuity

/-!
# Energy derivative of the monodromy (Lemma 4.7, curvature formula)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- The signed area density `b(θ) = Im(conj(γ(θ) - γ(0)) γ'(θ))`. -/
def areaDensity (γ : ℝ → ℂ) (θ : ℝ) : ℝ := (conj (γ θ - γ 0) * deriv γ θ).im

/-- The curvature operator `Q_E = (1/4) ∫₀^L b W^* D_N W dθ`. -/
def curvatureOp (γ : ℝ → ℂ) (W : ℝ → Ell2 →L[ℂ] Ell2) : Ell2 →L[ℂ] Ell2 :=
  (1 / 4 : ℝ) • ∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ • (star (W θ) * diagN * W θ)

private lemma coeffOf_eq_sqrt (E : ℝ) (z : ℂ) : coeffOf E z = Real.sqrt E • coeffOf 1 z := by
  unfold coeffOf; rw [Real.sqrt_one, real_smul_eq_coe_smul_clm, smul_smul]; congr 1; push_cast; ring

lemma norm_transportCoeff_le_const {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (E s : ℝ) :
    ‖transportCoeff γ E s‖ ≤ Real.sqrt E * shiftConst * K := by
  rw [transportCoeff_eq_coeffOf]
  have := norm_deriv_le_of_lipschitz hK (x₀ := s); have := shiftConst_nonneg
  exact (norm_coeffOf_le E _).trans (by gcongr)

/-- Uniform continuity of the transport in the energy. -/
lemma norm_transport_sub_le {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {R : ℝ}
    (hR : ∀ θ ∈ Icc 0 (2 * π), ‖γ θ - γ 0‖ ≤ R) {E E' : ℝ} {W W' : ℝ → Ell2 →L[ℂ] Ell2}
    (hW : IsTransport γ E W) (hW' : IsTransport γ E' W') {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    ‖W' θ - W θ‖ ≤ |Real.sqrt E - Real.sqrt E'| * shiftConst * R *
      (1 + 2 * π * ((Real.sqrt E' + Real.sqrt E) * shiftConst * K)) := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have hκ := shiftConst_nonneg
  set ε := |Real.sqrt E - Real.sqrt E'| * shiftConst * R
  set F : ℝ → Ell2 →L[ℂ] Ell2 := fun θ => coeffOf E (γ θ - γ 0) - coeffOf E' (γ θ - γ 0)
  have hFb (s : ℝ) (hs : s ∈ Icc 0 (2 * π)) : ‖F s‖ ≤ ε :=
    (norm_coeffOf_sub_coeffOf_le E E' _).trans (by dsimp [ε]; have := hR s hs; gcongr)
  have hvar := volterra_variation_at (transportCoeff_aestronglyMeasurable γ E)
    (transportCoeff_norm_le γ E hK) hW.1 hW.2 (transportCoeff_aestronglyMeasurable γ E')
    (transportCoeff_norm_le γ E' hK) (transportCoeff_star γ E') hW'.1 hW'.2 hπ
    ((lipschitzWith_coeffOf hK E (γ 0)).sub (lipschitzWith_coeffOf hK E' (γ 0))).lipschitzOnWith
    (by filter_upwards [hK.ae_differentiableAt (μ := volume)] with s h1 _; exact (hasDerivAt_coeffOf h1.hasDerivAt E (γ 0)).sub (hasDerivAt_coeffOf h1.hasDerivAt E' (γ 0)))
    (by simp [F, coeffOf_zero]) θ hθ
  have hsub : Icc 0 θ ⊆ Icc 0 (2 * π) := Icc_subset_Icc le_rfl hθ.2
  have hint := norm_volterra_variation_le (transportCoeff_aestronglyMeasurable γ E)
    (transportCoeff_norm_le γ E hK) (transportCoeff_aestronglyMeasurable γ E')
    (transportCoeff_norm_le γ E' hK) hθ.1 (fun s hs => hFb s (hsub hs))
    (fun s hs => norm_le_one_of_mem_unitary (transport_mem_unitary hK hW (hsub hs)))
    (fun s hs => norm_le_one_of_mem_unitary (Unitary.star_mem (transport_mem_unitary hK hW' (hsub hs))))
  have hU := transport_mem_unitary hK hW hθ; have hU' := transport_mem_unitary hK hW' hθ
  have hn1 : ‖W θ‖ ≤ 1 := norm_le_one_of_mem_unitary hU
  have hn1' : ‖W' θ‖ ≤ 1 := norm_le_one_of_mem_unitary hU'
  have hn1s : ‖star (W' θ)‖ ≤ 1 := norm_le_one_of_mem_unitary (Unitary.star_mem hU')
  have hcoef : ∫ s in (0 : ℝ)..θ, (‖transportCoeff γ E' s‖ + ‖transportCoeff γ E s‖) ≤
      2 * π * ((Real.sqrt E' + Real.sqrt E) * shiftConst * K) := by
    calc ∫ s in (0 : ℝ)..θ, (‖transportCoeff γ E' s‖ + ‖transportCoeff γ E s‖)
        ≤ ∫ s in (0 : ℝ)..θ, ((Real.sqrt E' + Real.sqrt E) * shiftConst * K) :=
          intervalIntegral.integral_mono_on hθ.1
            ((intervalIntegrable_of_bounded (transportCoeff_aestronglyMeasurable _ _).norm (fun s => by rw [norm_norm]; exact transportCoeff_norm_le _ _ hK s) _ _).add
             (intervalIntegrable_of_bounded (transportCoeff_aestronglyMeasurable _ _).norm (fun s => by rw [norm_norm]; exact transportCoeff_norm_le _ _ hK s) _ _))
            intervalIntegrable_const fun s _ => by linarith [norm_transportCoeff_le_const hK E' s, norm_transportCoeff_le_const hK E s]
      _ = θ * ((Real.sqrt E' + Real.sqrt E) * shiftConst * K) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ _ := by gcongr; exact hθ.2
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hFb 0 ⟨le_rfl, hπ⟩)
  have hkey : ‖star (W' θ) * W θ - 1‖ ≤ ε * (1 + 2 * π * ((Real.sqrt E' + Real.sqrt E) * shiftConst * K)) := by
    rw [hvar]
    have h1 : ‖star (W' θ) * F θ * W θ‖ ≤ ε := ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (by have := hFb θ hθ; calc ‖star (W' θ)‖ * ‖F θ‖ * ‖W θ‖ ≤ 1 * ε * 1 := by gcongr
            _ = ε := by ring)
    exact (norm_add_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hcoef hε0])
  rw [show W' θ - W θ = -(W' θ * (star (W' θ) * W θ - 1)) by rw [mul_sub, ← mul_assoc, (Unitary.mem_iff.mp hU').2, one_mul, mul_one, neg_sub], norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hn1' (norm_nonneg _)).trans (by rwa [one_mul]))

/-- Continuity of the transport in the energy, uniformly on `[0, L]`. -/
lemma tendsto_transport_energy {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    {Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2} (hWs : ∀ E, IsTransport γ E (Ws E)) (E : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) : Tendsto (fun E' => Ws E' θ) (𝓝 E) (𝓝 (Ws E θ)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π))
    (f := fun θ => γ θ - γ 0) (hK.continuous.sub continuous_const).continuousOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb := (by fun_prop : Continuous fun E' => |Real.sqrt E - Real.sqrt E'| * shiftConst * R *
      (1 + 2 * π * ((Real.sqrt E' + Real.sqrt E) * shiftConst * K))).tendsto E
  simp only [sub_self, abs_zero, zero_mul] at hb
  exact squeeze_zero (fun _ => norm_nonneg _) (fun E' => norm_transport_sub_le hK hR (hWs E) (hWs E') hθ) hb

private def energyIntegrand (γ : ℝ → ℂ) (E E' : ℝ) (W W' : ℝ → Ell2 →L[ℂ] Ell2) (θ : ℝ) : Ell2 →L[ℂ] Ell2 :=
  star (W' θ) * (Real.sqrt E' • (coeffOf 1 (deriv γ θ) * coeffOf 1 (γ θ - γ 0)) -
    Real.sqrt E • (coeffOf 1 (γ θ - γ 0) * coeffOf 1 (deriv γ θ))) * W θ

private lemma aesm_energy {μ : Measure ℝ} {W W' C G : ℝ → Ell2 →L[ℂ] Ell2}
    (h4 : AEStronglyMeasurable (fun θ => star (W' θ)) μ) (hC : AEStronglyMeasurable C μ)
    (hG : AEStronglyMeasurable G μ) (hW : AEStronglyMeasurable W μ) (a b : ℝ) :
    AEStronglyMeasurable (fun θ => star (W' θ) * (a • (C θ * G θ) - b • (G θ * C θ)) * W θ) μ :=
  (h4.mul (((hC.mul hG).const_smul a).sub ((hG.mul hC).const_smul b))).mul hW

/-- **Lemma 4.7 (curvature formula).** -/
theorem hasDerivAt_transport_energy {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2}
    (hWs : ∀ E, IsTransport γ E (Ws E)) {E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun E => Ws E (2 * π)) (-(Complex.I • (Ws E (2 * π) * curvatureOp γ (Ws E)))) E := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have h2π : (2 * π) ∈ Icc 0 (2 * π) := ⟨hπ, le_rfl⟩
  have hκ := shiftConst_nonneg
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π))
    (f := fun θ => γ θ - γ 0) (hK.continuous.sub continuous_const).continuousOn
  set s := Real.sqrt E
  have hs : 0 < s := Real.sqrt_pos.mpr hE
  let EI (E' : ℝ) (θ : ℝ) := energyIntegrand γ E E' (Ws E) (Ws E') θ
  have hmul_le (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) :
      ‖coeffOf 1 (deriv γ θ) * coeffOf 1 (γ θ - γ 0)‖ ≤ shiftConst * K * (shiftConst * R) ∧
      ‖coeffOf 1 (γ θ - γ 0) * coeffOf 1 (deriv γ θ)‖ ≤ shiftConst * K * (shiftConst * R) := by
    have hC1 : ‖coeffOf 1 (deriv γ θ)‖ ≤ shiftConst * K := (norm_coeffOf_le 1 _).trans (by rw [Real.sqrt_one, one_mul]; exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hK) hκ)
    have hG : ‖coeffOf 1 (γ θ - γ 0)‖ ≤ shiftConst * R := (norm_coeffOf_le 1 _).trans (by rw [Real.sqrt_one, one_mul]; exact mul_le_mul_of_nonneg_left (hR θ hθ) hκ)
    exact ⟨(norm_mul_le _ _).trans (mul_le_mul hC1 hG (norm_nonneg _) (by positivity)),
      by rw [mul_comm (shiftConst * K)]; exact (norm_mul_le _ _).trans (mul_le_mul hG hC1 (norm_nonneg _) ((norm_nonneg _).trans hG))⟩
  have hcore (E' : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
      ‖Real.sqrt E' • (coeffOf 1 (deriv γ θ) * coeffOf 1 (γ θ - γ 0)) - Real.sqrt E • (coeffOf 1 (γ θ - γ 0) * coeffOf 1 (deriv γ θ))‖ ≤
        (Real.sqrt E' + Real.sqrt E) * (shiftConst * K * (shiftConst * R)) := by
    obtain ⟨h1, h2⟩ := hmul_le θ hθ
    exact (norm_sub_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), add_mul]; gcongr)
  have hEIi (E' : ℝ) : IntervalIntegrable (EI E') volume 0 (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hπ]
    haveI : SecondCountableTopologyEither ℝ (Ell2 →L[ℂ] Ell2) := secondCountableTopologyEither_of_left _ _
    have hC1 : AEStronglyMeasurable (fun θ => coeffOf 1 (deriv γ θ)) (volume.restrict (Icc 0 (2 * π))) := (transportCoeff_aestronglyMeasurable γ 1).restrict
    have hGm : AEStronglyMeasurable (fun θ => coeffOf 1 (γ θ - γ 0)) (volume.restrict (Icc 0 (2 * π))) :=
      (lipschitzWith_coeffOf hK 1 (γ 0)).continuous.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hm : AEStronglyMeasurable (EI E') (volume.restrict (Icc 0 (2 * π))) :=
      aesm_energy ((hWs E').1.star.aestronglyMeasurable measurableSet_Icc) hC1 hGm ((hWs E).1.aestronglyMeasurable measurableSet_Icc) _ _
    refine Integrable.of_bound hm ((Real.sqrt E' + Real.sqrt E) * (shiftConst * K * (shiftConst * R))) ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun θ hθ => ?_))
    have hn1 : ‖Ws E θ‖ ≤ 1 := norm_le_one_of_mem_unitary (transport_mem_unitary hK (hWs E) hθ)
    have hn1s : ‖star (Ws E' θ)‖ ≤ 1 := norm_le_one_of_mem_unitary (Unitary.star_mem (transport_mem_unitary hK (hWs E') hθ))
    have hX := hcore E' hθ; have h0 := (norm_nonneg _).trans hX
    dsimp only [EI, energyIntegrand]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (by calc _ ≤ 1 * ((Real.sqrt E' + Real.sqrt E) * (shiftConst * K * (shiftConst * R))) * 1 := by gcongr
            _ = _ := by ring)
  -- Energy variation identity and slope formula
  have hslope (E' : ℝ) (hpos : 0 < E') (hne : E' ≠ E) :
      slope (fun E' => Ws E' (2 * π)) E E' = (Real.sqrt E' + s)⁻¹ • (Ws E' (2 * π) * ∫ θ in (0 : ℝ)..(2 * π), EI E' θ) := by
    have hvar : star (Ws E' (2 * π)) * Ws E (2 * π) - 1 = (Real.sqrt E - Real.sqrt E') • ∫ θ in (0 : ℝ)..(2 * π), EI E' θ := by
      set F : ℝ → Ell2 →L[ℂ] Ell2 := fun θ => coeffOf E (γ θ - γ 0) - coeffOf E' (γ θ - γ 0)
      rw [volterra_variation (transportCoeff_aestronglyMeasurable γ E) (transportCoeff_norm_le γ E hK) (hWs E).1 (hWs E).2
          (transportCoeff_aestronglyMeasurable γ E') (transportCoeff_norm_le γ E' hK) (transportCoeff_star γ E') (hWs E').1 (hWs E').2 hπ
          ((lipschitzWith_coeffOf hK E (γ 0)).sub (lipschitzWith_coeffOf hK E' (γ 0))).lipschitzOnWith
          (by filter_upwards [hK.ae_differentiableAt (μ := volume)] with θ h1 _; exact (hasDerivAt_coeffOf h1.hasDerivAt E (γ 0)).sub (hasDerivAt_coeffOf h1.hasDerivAt E' (γ 0)))
          (by simp [F, coeffOf_zero]) (by simp [F, hclosed, coeffOf_zero]), ← intervalIntegral.integral_smul]
      congr 1; funext θ; simp only [F, EI, energyIntegrand, transportCoeff_eq_coeffOf]
      rw [coeffOf_eq_sqrt E (γ θ - γ 0), coeffOf_eq_sqrt E' (γ θ - γ 0), coeffOf_eq_sqrt E (deriv γ θ), coeffOf_eq_sqrt E' (deriv γ θ), ← sub_smul]
      simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_sub, sub_mul]; congr 1; congr 1; ring
    have hVV : Ws E' (2 * π) * star (Ws E' (2 * π)) = 1 := (Unitary.mem_iff.mp (transport_mem_unitary hK (hWs E') h2π)).2
    have hdiff : Ws E' (2 * π) - Ws E (2 * π) = (Real.sqrt E' - s) • (Ws E' (2 * π) * ∫ θ in (0 : ℝ)..(2 * π), EI E' θ) := by
      rw [show Ws E' (2 * π) - Ws E (2 * π) = -(Ws E' (2 * π) * (star (Ws E' (2 * π)) * Ws E (2 * π) - 1)) by rw [mul_sub, ← mul_assoc, hVV, one_mul, mul_one, neg_sub],
        hvar, mul_smul_comm, ← neg_smul, neg_sub]
    rw [slope_def_module, hdiff, smul_smul]; congr 1
    have hne' : Real.sqrt E' - s ≠ 0 := fun h => hne (by have h2 := congrArg (· ^ 2) (sub_eq_zero.mp h); simp only [s, Real.sq_sqrt hpos.le, Real.sq_sqrt hE.le] at h2; exact h2)
    have hsum : Real.sqrt E' + s ≠ 0 := by positivity
    rw [show E' - E = (Real.sqrt E' - s) * (Real.sqrt E' + s) by dsimp [s]; ring_nf; rw [Real.sq_sqrt hpos.le, Real.sq_sqrt hE.le]]; field_simp
  -- Continuity of the integral in `E'`
  have hI : Tendsto (fun E' => ∫ θ in (0 : ℝ)..(2 * π), EI E' θ) (𝓝 E) (𝓝 (∫ θ in (0 : ℝ)..(2 * π), EI E θ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb := (by fun_prop : Continuous fun E' => |Real.sqrt E - Real.sqrt E'| * (shiftConst * K * (shiftConst * R)) *
        ((Real.sqrt E' + Real.sqrt E) * (shiftConst * R * (1 + 2 * π * ((Real.sqrt E' + Real.sqrt E) * shiftConst * K))) + 1) * (2 * π)).tendsto E
    simp only [sub_self, abs_zero, zero_mul] at hb
    refine squeeze_zero (fun _ => norm_nonneg _) (fun E' => ?_) hb
    rw [← intervalIntegral.integral_sub (hEIi E') (hEIi E)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_).trans (by rw [sub_zero, abs_of_nonneg hπ])
    have hθ' : θ ∈ Icc 0 (2 * π) := Ioc_subset_Icc_self (uIoc_of_le hπ ▸ hθ)
    set a := shiftConst * K * (shiftConst * R)
    set X' := Real.sqrt E' • (coeffOf 1 (deriv γ θ) * coeffOf 1 (γ θ - γ 0)) - Real.sqrt E • (coeffOf 1 (γ θ - γ 0) * coeffOf 1 (deriv γ θ))
    have hXX : EI E' θ - EI E θ = (star (Ws E' θ) - star (Ws E θ)) * X' * Ws E θ +
        star (Ws E θ) * ((Real.sqrt E' - Real.sqrt E) • (coeffOf 1 (deriv γ θ) * coeffOf 1 (γ θ - γ 0))) * Ws E θ := by
      simp only [EI, energyIntegrand, X', sub_smul, smul_sub, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; abel
    rw [hXX]
    have hd := norm_transport_sub_le hK hR (hWs E) (hWs E') hθ'
    have hn1 : ‖Ws E θ‖ ≤ 1 := norm_le_one_of_mem_unitary (transport_mem_unitary hK (hWs E) hθ')
    have hn1s : ‖star (Ws E θ)‖ ≤ 1 := norm_le_one_of_mem_unitary (Unitary.star_mem (transport_mem_unitary hK (hWs E) hθ'))
    have ha := (hmul_le θ hθ').1; have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
    have e1 : ‖(star (Ws E' θ) - star (Ws E θ)) * X' * Ws E θ‖ ≤ |Real.sqrt E - Real.sqrt E'| * shiftConst * R *
        (1 + 2 * π * ((Real.sqrt E' + Real.sqrt E) * shiftConst * K)) * ((Real.sqrt E' + Real.sqrt E) * a) :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (by
        rw [← star_sub, norm_star]
        exact (mul_le_mul_of_nonneg_left hn1 (by positivity)).trans (by rw [mul_one]; exact mul_le_mul hd (hcore E' hθ') (norm_nonneg _) ((norm_nonneg _).trans hd)))
    have e2 : ‖star (Ws E θ) * ((Real.sqrt E' - Real.sqrt E) • (coeffOf 1 (deriv γ θ) * coeffOf 1 (γ θ - γ 0))) * Ws E θ‖ ≤ |Real.sqrt E - Real.sqrt E'| * a :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        calc ‖star (Ws E θ)‖ * (|Real.sqrt E - Real.sqrt E'| * ‖coeffOf 1 (deriv γ θ) * coeffOf 1 (γ θ - γ 0)‖) * ‖Ws E θ‖
            ≤ 1 * (|Real.sqrt E - Real.sqrt E'| * a) * 1 := by gcongr
          _ = _ := by ring)
    exact (norm_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))
  -- Commutator evaluation at `E' = E`
  have hval : (s + s)⁻¹ • (Ws E (2 * π) * ∫ θ in (0 : ℝ)..(2 * π), EI E θ) = -(Complex.I • (Ws E (2 * π) * curvatureOp γ (Ws E))) := by
    have hcomm (a b : ℂ) : coeffOf 1 a * coeffOf 1 b - coeffOf 1 b * coeffOf 1 a = (-(Complex.I / 2) * ((a * conj b).im : ℂ)) • diagN := by
      rw [show ((a * conj b).im : ℂ) = (a * conj b - conj a * b) / (2 * Complex.I) by rw [Complex.im_eq_sub_conj]; simp [mul_comm], ← shift_commutator]
      unfold coeffOf; simp only [Real.sqrt_one, Complex.ofReal_one, mul_one, add_mul, mul_add, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
      match_scalars <;> field_simp <;> ring_nf <;> simp [Complex.I_sq]
    have hIE : ∫ θ in (0 : ℝ)..(2 * π), EI E θ = ((s : ℂ) * (-(Complex.I / 2))) • ∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ • (star (Ws E θ) * diagN * Ws E θ) := by
      rw [← intervalIntegral.integral_smul]; congr 1; funext θ; simp only [EI, energyIntegrand]
      rw [← smul_sub, hcomm, areaDensity, mul_comm (conj _) (deriv γ θ)]
      simp only [smul_mul_assoc, mul_smul_comm, real_smul_eq_coe_smul_clm, smul_smul]; congr 1; ring
    rw [hIE, curvatureOp]; simp only [mul_smul_comm, real_smul_eq_coe_smul_clm, smul_smul, ← neg_smul]; congr 1
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast; field_simp; ring
  rw [hasDerivAt_iff_tendsto_slope, ← hval]
  refine (((((Real.continuous_sqrt.tendsto E).add_const s).inv₀ (by positivity)).smul
    ((tendsto_transport_energy hK hWs E h2π).mul hI)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hE)] with E' hne hpos
  exact (hslope E' hpos hne).symm

lemma areaDensity_aestronglyMeasurable {γ : ℝ → ℂ} (hγ : Continuous γ) :
    AEStronglyMeasurable (areaDensity γ) volume :=
  Complex.continuous_im.comp_aestronglyMeasurable
    (((Complex.continuous_conj.comp (hγ.sub continuous_const)).aestronglyMeasurable).mul (measurable_deriv γ).aestronglyMeasurable)

lemma abs_areaDensity_le {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {R : ℝ}
    (hR : ∀ θ ∈ Icc 0 (2 * π), ‖γ θ - γ 0‖ ≤ R) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    |areaDensity γ θ| ≤ R * K :=
  (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hR θ hθ) (norm_deriv_le_of_lipschitz hK) (norm_nonneg _) ((norm_nonneg _).trans (hR θ hθ)))

lemma intervalIntegrable_conj_diagN {U : ℝ → Ell2 →L[ℂ] Ell2}
    (hU : ContinuousOn U (Icc 0 (2 * π)))
    (hunit : ∀ θ ∈ Icc 0 (2 * π), U θ ∈ unitary (Ell2 →L[ℂ] Ell2))
    {b : ℝ → ℝ} (hb : AEStronglyMeasurable b volume) {B : ℝ}
    (hbB : ∀ θ ∈ Icc 0 (2 * π), |b θ| ≤ B) :
    IntervalIntegrable (fun θ => b θ • (star (U θ) * diagN * U θ)) volume 0 (2 * π) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
  haveI : SecondCountableTopologyEither ℝ (Ell2 →L[ℂ] Ell2) := secondCountableTopologyEither_of_left _ _
  refine Integrable.of_bound (hb.restrict.smul (((hU.star.aestronglyMeasurable measurableSet_Icc).mul_const _).mul (hU.aestronglyMeasurable measurableSet_Icc))) (B * ‖diagN‖)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun θ hθ => ?_))
  have h1 : ‖U θ‖ ≤ 1 := norm_le_one_of_mem_unitary (hunit θ hθ)
  have h2 : ‖star (U θ)‖ ≤ 1 := norm_le_one_of_mem_unitary (Unitary.star_mem (hunit θ hθ))
  rw [norm_smul, Real.norm_eq_abs]; have hB : 0 ≤ B := (abs_nonneg _).trans (hbB θ hθ)
  gcongr
  · exact hbB θ hθ
  · exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (by calc ‖star (U θ)‖ * ‖diagN‖ * ‖U θ‖ ≤ 1 * ‖diagN‖ * 1 := by gcongr
            _ = _ := by ring)

/-- Lemma 4.7: the monodromy `U_E = V_E^*` is differentiable in `E > 0`, with `∂_E U_E = i Q_E U_E`. -/
theorem hasDerivAt_monodromy_energy {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2}
    (hWs : ∀ E, IsTransport γ E (Ws E)) {E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun E => monodromy (Ws E))
      (Complex.I • (curvatureOp γ (Ws E) * monodromy (Ws E))) E := by
  have hstar : star (curvatureOp γ (Ws E)) = curvatureOp γ (Ws E) := by
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π))
      (f := fun θ => γ θ - γ 0) (hK.continuous.sub continuous_const).continuousOn
    have hint := intervalIntegrable_conj_diagN (hWs E).1 (fun θ hθ => transport_mem_unitary hK (hWs E) hθ)
      (areaDensity_aestronglyMeasurable hK.continuous) (fun θ hθ => abs_areaDensity_le hK hR hθ)
    have hsd : star diagN = diagN := by
      rw [← shift_commutator, star_sub, star_mul, star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
    unfold curvatureOp; rw [star_smul, star_trivial]; congr 1
    have hcomm := (starL' ℝ (A := Ell2 →L[ℂ] Ell2)).toContinuousLinearMap.intervalIntegral_comp_comm hint
    simp only [ContinuousLinearEquiv.coe_coe, starL'_apply] at hcomm
    rw [← hcomm]; congr 1; funext θ; rw [star_smul, star_trivial, star_mul, star_mul, star_star, hsd, mul_assoc]
  have h := (hasDerivAt_transport_energy hK hclosed hWs hE).star
  simp only [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
  convert h using 1
  rw [star_neg, star_smul, star_mul, hstar, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]

end PolyaNeumann

end