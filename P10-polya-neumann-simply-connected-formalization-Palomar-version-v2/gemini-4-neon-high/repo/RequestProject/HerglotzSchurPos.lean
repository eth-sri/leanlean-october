module

public import RequestProject.TraceIneq
public import RequestProject.HerglotzModes
public import RequestProject.HerglotzSchurBound

/-!
# Lemma 8.5: nonnegativity of the Schur complement on Herglotz data
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section
namespace PolyaNeumann

private lemma schur_num {E A I0 Im1 Im2 T0 T1 S G C₁ CT CS K : ℝ} (hE : 0 < E) (hE1 : E ≤ 1)
    (hC₁ : 0 ≤ C₁) (hCT : 0 ≤ CT) (hCS : 0 ≤ CS) (hA : 0 ≤ A) (hI0 : 0 ≤ I0) (hIm1 : 0 ≤ Im1) (hIm2 : 0 ≤ Im2)
    (hED : E * (6 * C₁ + 2 * (2 * π * K ^ 2 * (2 * CT * C₁)) +
      CS * (4 * π * (CT * (2 * C₁ + 1)) + 8 * π ^ 2 * (2 * π * K ^ 2 * (2 * CT * C₁))) + 1) ≤ 1)
    (hm0 : I0 ≤ C₁ * E * A) (hm12 : Im1 + Im2 ≤ C₁ * E ^ 2 * A)
    (hT0 : T0 ≤ CT * (I0 + E / 2 * (A + Im1))) (hT1 : T1 ≤ CT * (Im1 + E / 2 * (I0 + Im2)))
    (hS : S ^ 2 ≤ K ^ 2 * (2 * π * T1)) (hG : G ^ 2 ≤ 2 * (2 * π * T0) + 2 * (4 * π ^ 2 * E * S ^ 2)) :
    0 ≤ 2 * E * A - 6 * E * I0 - 2 * E * S ^ 2 - CS * E * G ^ 2 := by
  set b0 := CT * (2 * C₁ + 1); set cq := 2 * π * K ^ 2 * (2 * CT * C₁); set cG := 4 * π * b0 + 8 * π ^ 2 * cq
  have hE2 : E ^ 2 ≤ E := by nlinarith
  have hE3 : E ^ 3 ≤ E ^ 2 := by nlinarith
  have hCA : 0 ≤ C₁ * A := by positivity
  have hcqA : 0 ≤ cq * A := by positivity
  have hT0' : T0 ≤ b0 * E * A := hT0.trans <| by
    have : I0 + E / 2 * (A + Im1) ≤ (2 * C₁ + 1) * E * A := by
      have := mul_le_mul_of_nonneg_left hE2 hCA; have := mul_le_mul_of_nonneg_left hE3 hCA
      nlinarith [mul_le_mul_of_nonneg_left (show Im1 ≤ C₁ * E ^ 2 * A by linarith) hE.le]
    nlinarith [mul_le_mul_of_nonneg_left this hCT]
  have hT1' : T1 ≤ 2 * CT * C₁ * E ^ 2 * A := hT1.trans <| by
    have : Im1 + E / 2 * (I0 + Im2) ≤ 2 * C₁ * E ^ 2 * A := by
      have := mul_le_mul_of_nonneg_left hE3 hCA
      nlinarith [mul_le_mul_of_nonneg_left hm0 hE.le, mul_le_mul_of_nonneg_left (show Im2 ≤ C₁ * E ^ 2 * A by linarith) hE.le]
    nlinarith [mul_le_mul_of_nonneg_left this hCT]
  have hSq : S ^ 2 ≤ cq * E ^ 2 * A := hS.trans <| by
    calc K ^ 2 * (2 * π * T1) ≤ K ^ 2 * (2 * π * (2 * CT * C₁ * E ^ 2 * A)) := by gcongr
      _ = cq * E ^ 2 * A := by dsimp [cq]; ring
  have hES2 : E * S ^ 2 ≤ cq * E ^ 2 * A := by
    have h1 := mul_le_mul_of_nonneg_left hSq hE.le
    have h2 := mul_le_mul_of_nonneg_left hE3 hcqA
    nlinarith [show cq * A * E ^ 3 = E * (cq * E ^ 2 * A) by ring, show cq * A * E ^ 2 = cq * E ^ 2 * A by ring]
  have hGsq : G ^ 2 ≤ cG * E * A := hG.trans <| by
    have h1 := mul_le_mul_of_nonneg_left hT0' (by positivity : (0 : ℝ) ≤ 4 * π)
    have h2' : E * S ^ 2 ≤ cq * E * A := hES2.trans (by
      have := mul_le_mul_of_nonneg_left hE2 hcqA
      linarith [show cq * A * E ^ 2 = cq * E ^ 2 * A by ring, show cq * A * E = cq * E * A by ring])
    have h2 := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : ℝ) ≤ 8 * π ^ 2)
    dsimp [cG]; linarith
  have h1 := mul_le_mul_of_nonneg_left hGsq (by positivity : 0 ≤ CS * E)
  have h2 := mul_le_mul_of_nonneg_right hED (by positivity : 0 ≤ E * A)
  have h3 := mul_le_mul_of_nonneg_left hm0 hE.le
  dsimp [b0, cq, cG] at h1 hES2
  nlinarith [mul_nonneg hE.le (by positivity : 0 ≤ E * A)]

/-- **Lemma 8.5 on Herglotz data.** Fix a disc `B(z₁, r) ⊆ Ω`. For small `E > 0`, the Schur
complement is nonnegative on the Herglotz vector of every density whose wave has zero mean over
`Ω` and whose negative coefficients `F_{-j}` (`j ≥ 1`) vanish at `z₁`. -/
theorem herglotz_imSchur_nonneg {Ω : Set ℂ} {γ : ℝ → ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) {z₁ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ball z₁ r ⊆ Ω) :
    ∃ δ > 0, ∀ E, 0 < E → E < δ → ∀ W : ℝ → Ell2 →L[ℂ] Ell2, IsTransport γ E W →
      ∀ a (ha : IsDirDensity a),
        (∀ j : ℕ, 1 ≤ j → herglotzCoeff (Real.sqrt E) a (-(j : ℤ)) z₁ = 0) →
        ∫ z in Ω, herglotzCoeff (Real.sqrt E) a 0 z = 0 →
          0 ≤ imSchur (monodromy W) (basisVec 0) (herglotzVec ha (Real.sqrt E) (γ 0)) := by
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hmodes⟩ := herglotz_modes_small hb hL hr hball
  obtain ⟨CT, hCT0, htrace⟩ := trace_sq_le hb hL hγ
  obtain ⟨CS, δS, hδS, hS⟩ := imSchur_herglotzVec_sub_principal_le hb hL hγ
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℝ, D = 6 * C₁ + 2 * (2 * π * (Kγ : ℝ) ^ 2 * (2 * CT * C₁)) +
      max CS 0 * (4 * π * (CT * (2 * C₁ + 1)) + 8 * π ^ 2 * (2 * π * (Kγ : ℝ) ^ 2 * (2 * CT * C₁))) + 1 ∧ 0 < D :=
    ⟨_, rfl, by positivity⟩
  refine ⟨min (min 1 δ₁) (min δS (1 / D)), by positivity, fun E hE hEδ W hW a ha hz hmean => ?_⟩
  have hE1 : E ≤ 1 := (hEδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hEδ₁ : E ≤ δ₁ := (hEδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hEδS : E < δS := hEδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hED : E * D ≤ 1 := (le_div_iff₀ hD0).mp (hEδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  rw [hD] at hED
  have hai := ha.intervalIntegrable
  set k := Real.sqrt E; have hk0 : 0 ≤ k := Real.sqrt_nonneg E; have hk2 : k ^ 2 = E := Real.sq_sqrt hE.le
  set F := herglotzCoeff k a; set q := herglotzQd k a γ; set Q := herglotzQ k a γ
  have hcs {g : ℝ → ℂ} (hg : Continuous g) :
      (∫ θ in (0 : ℝ)..(2 * π), ‖g θ‖) ^ 2 ≤ 2 * π * ∫ θ in (0 : ℝ)..(2 * π), ‖g θ‖ ^ 2 := by
    have h2π : (0 : ℝ) < 2 * π := by positivity
    set s := ∫ θ in (0 : ℝ)..(2 * π), ‖g θ‖; set m := s / (2 * π)
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), (‖g θ‖ - m) ^ 2 := intervalIntegral.integral_nonneg h2π.le fun _ _ => sq_nonneg _
    have h1 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2) volume 0 (2 * π) := (hg.norm.pow 2).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => 2 * m * ‖g θ‖) volume 0 (2 * π) := (continuous_const.mul hg.norm).intervalIntegrable _ _
    rw [show (fun θ => (‖g θ‖ - m) ^ 2) = fun θ => (‖g θ‖ ^ 2 - 2 * m * ‖g θ‖) + m ^ 2 by funext _; ring,
      intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    dsimp only [m] at hnn; field_simp at hnn; nlinarith
  have htr (m : ℤ) : ∫ θ in (0 : ℝ)..(2 * π), ‖F m (γ θ)‖ ^ 2 ≤
      CT * ((∫ z in Ω, ‖F m z‖ ^ 2) + E / 2 * ((∫ z in Ω, ‖F (m + 1) z‖ ^ 2) + ∫ z in Ω, ‖F (m - 1) z‖ ^ 2)) := by
    obtain ⟨⟨Kf, hKf⟩, hB⟩ := herglotzCoeff_bounded_lipschitz hai k m
    have h := htrace _ Kf hKf _ hB
    simp only [gradSq_herglotzCoeff hai, hk2] at h
    rwa [integral_const_mul, integral_add (integrable_herglotzCoeff_sq hb hai k _) (integrable_herglotzCoeff_sq hb hai k _)] at h
  obtain ⟨hm0, hm12⟩ := hmodes a ha k (by rwa [hk2]) hz hmean
  rw [hk2] at hm0; rw [show k ^ 4 = E ^ 2 by rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, hk2]] at hm12
  obtain ⟨hqm, hqB⟩ := herglotzQd_bounded hai k hKγ
  have hqi (b c : ℝ) : IntervalIntegrable (fun t => ‖q t‖) volume b c := (intervalIntegrable_of_norm_le hqm hqB _ _).norm
  have hQle {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) : ‖Q θ‖ ≤ ∫ t in (0 : ℝ)..(2 * π), ‖q t‖ :=
    (intervalIntegral.norm_integral_le_integral_norm hθ.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2 (Eventually.of_forall fun _ => norm_nonneg _) (hqi _ _))
  have hT0 := htr 0; have hT1 := htr (-1); norm_num at hT0 hT1
  have hSq : (∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2 ≤ Kγ ^ 2 * (2 * π * ∫ θ in (0 : ℝ)..(2 * π), ‖F (-1) (γ θ)‖ ^ 2) := by
    have hq1 : ∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖ ≤ Kγ * ∫ θ in (0 : ℝ)..(2 * π), ‖F (-1) (γ θ)‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity) (hqi _ _)
        ((continuous_const.mul ((continuous_herglotzCoeff hai k (-1)).comp hKγ.continuous).norm).intervalIntegrable _ _) fun θ _ => ?_
      rw [show q θ = conj (deriv γ θ) * F (-1) (γ θ) from rfl, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hKγ) (norm_nonneg _)
    have hS0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖ := intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
    calc _ ≤ (Kγ * ∫ θ in (0 : ℝ)..(2 * π), ‖F (-1) (γ θ)‖) ^ 2 := pow_le_pow_left₀ hS0 hq1 2
      _ = Kγ ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), ‖F (-1) (γ θ)‖) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hcs ((continuous_herglotzCoeff hai k (-1)).comp hKγ.continuous)
  have hGsq : (∫ θ in (0 : ℝ)..(2 * π), ‖(∫ s in (0 : ℝ)..θ, herglotzConormal k a γ s) - Complex.I * F 0 (γ 0)‖) ^ 2 ≤
      2 * (2 * π * ∫ θ in (0 : ℝ)..(2 * π), ‖F 0 (γ θ)‖ ^ 2) + 2 * (4 * π ^ 2 * E * (∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2) := by
    obtain ⟨hgm, _, hgB⟩ := herglotzConormal_bounded hai k hKγ
    have hh : Continuous fun θ => ‖F 0 (γ θ)‖ := ((continuous_herglotzCoeff hai k 0).comp hKγ.continuous).norm
    have hGc : Continuous fun θ => ‖(∫ s in (0 : ℝ)..θ, herglotzConormal k a γ s) - Complex.I * F 0 (γ 0)‖ :=
      ((intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_of_norm_le hgm hgB _ _) 0).sub continuous_const).norm
    have h1 : (∫ θ in (0 : ℝ)..(2 * π), ‖(∫ s in (0 : ℝ)..θ, herglotzConormal k a γ s) - Complex.I * F 0 (γ 0)‖) ≤
        (∫ θ in (0 : ℝ)..(2 * π), ‖F 0 (γ θ)‖) + 2 * π * k * ∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖ := by
      calc _ ≤ ∫ θ in (0 : ℝ)..(2 * π), (‖F 0 (γ θ)‖ + |k| * ∫ t in (0 : ℝ)..(2 * π), ‖q t‖) :=
            intervalIntegral.integral_mono_on (by positivity) (hGc.intervalIntegrable _ _)
              ((hh.add continuous_const).intervalIntegrable _ _) fun θ hθ => by
                rw [primitive_herglotzConormal_eq hai k hKγ θ,
                  show -Complex.I * (F 0 (γ θ) - F 0 (γ 0)) + k * Q θ - Complex.I * F 0 (γ 0) = -Complex.I * F 0 (γ θ) + k * Q θ by ring]
                refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hQle hθ) (abs_nonneg _)
        _ = _ := by rw [intervalIntegral.integral_add (hh.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_nonneg hk0]; ring
    have hG0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖(∫ s in (0 : ℝ)..θ, herglotzConormal k a γ s) - Complex.I * F 0 (γ 0)‖ :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
    have h2 : (∫ θ in (0 : ℝ)..(2 * π), ‖F 0 (γ θ)‖) ^ 2 ≤ 2 * π * ∫ θ in (0 : ℝ)..(2 * π), ‖F 0 (γ θ)‖ ^ 2 :=
      hcs ((continuous_herglotzCoeff hai k 0).comp hKγ.continuous)
    have h3 := pow_le_pow_left₀ hG0 h1 2
    have h4 : (2 * π * k * ∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2 = 4 * π ^ 2 * E * (∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2 := by
      rw [show (2 * π * k * ∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2 = 4 * π ^ 2 * k ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2 by ring, hk2]
    nlinarith [sq_nonneg ((∫ θ in (0 : ℝ)..(2 * π), ‖F 0 (γ θ)‖) - 2 * π * k * ∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖)]
  have hP : 2 * E * (∫ z in Ω, ‖F 1 z‖ ^ 2) - 6 * E * (∫ z in Ω, ‖F 0 z‖ ^ 2) -
      2 * E * (∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2 ≤ herglotzPrincipal Ω γ k a := by
    unfold herglotzPrincipal; rw [hk2]
    have i1 : Integrable (fun z => ‖F 1 z‖ ^ 2) (volume.restrict Ω) := integrable_herglotzCoeff_sq hb hai k 1
    have i2 : Integrable (fun z => 2 * ‖F (-1) z‖ ^ 2) (volume.restrict Ω) := (integrable_herglotzCoeff_sq hb hai k (-1)).const_mul 2
    have i3 : Integrable (fun z => 3 * ‖F 0 z‖ ^ 2) (volume.restrict Ω) := (integrable_herglotzCoeff_sq hb hai k 0).const_mul 3
    have i12 : Integrable (fun z => ‖F 1 z‖ ^ 2 + 2 * ‖F (-1) z‖ ^ 2) (volume.restrict Ω) := i1.add i2
    rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
    have hQint : ‖∫ θ in (0 : ℝ)..(2 * π), conj (q θ) * Q θ‖ ≤ (∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖) ^ 2 := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
      have hQc : Continuous Q := intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_of_norm_le hqm hqB _ _) 0
      calc _ ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖q θ‖ * ∫ t in (0 : ℝ)..(2 * π), ‖q t‖ :=
            intervalIntegral.integral_mono_on_of_le_Ioo (by positivity)
              (by simpa using ((intervalIntegrable_conj' (intervalIntegrable_of_norm_le hqm hqB 0 (2 * π))).mul_continuousOn hQc.continuousOn).norm)
              ((hqi _ _).mul_const _) fun θ hθ => by
                rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_left (hQle ⟨hθ.1.le, hθ.2.le⟩) (norm_nonneg _)
        _ = _ := by rw [intervalIntegral.integral_mul_const]; ring
    have hIm1 : 0 ≤ ∫ z in Ω, ‖F (-1) z‖ ^ 2 := integral_nonneg fun _ => by positivity
    nlinarith [(Complex.im_le_norm _).trans hQint]
  have hlow := (abs_le.mp (hS E hE hEδS W hW a ha hmean (Complex.I * F 0 (γ 0)))).1
  have hCS : CS * E * (∫ θ in (0 : ℝ)..(2 * π), ‖(∫ s in (0 : ℝ)..θ, herglotzConormal k a γ s) - Complex.I * F 0 (γ 0)‖) ^ 2 ≤
      max CS 0 * E * (∫ θ in (0 : ℝ)..(2 * π), ‖(∫ s in (0 : ℝ)..θ, herglotzConormal k a γ s) - Complex.I * F 0 (γ 0)‖) ^ 2 := by
    gcongr; exact le_max_left _ _
  have hnum := schur_num hE hE1 hC₁.le hCT0 (le_max_right CS 0) (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity) hED hm0 (by linarith) hT0 hT1 hSq hGsq
  linarith

end PolyaNeumann
