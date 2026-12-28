module

public import Mathlib.Analysis.Calculus.Rademacher
public import RequestProject.Observation

/-!
# Continuity of the monodromy under uniform convergence of curves (Lemma 10.6)

If closed Lipschitz curves `γₙ` converge uniformly to a closed Lipschitz curve `γ` with
uniformly bounded lengths `∫₀^L |γₙ'|`, and `Eₙ → E`, then `U_{γₙ}(Eₙ) → U_γ(E)` in operator
norm.

The proof is the paper's: with `Fₙ` a primitive of `C - Cₙ` vanishing at both endpoints,
the variation identity and an integration by parts give
`Vₙ^* V - I = ∫₀^L Wₙ^* (Cₙ Fₙ - Fₙ C) W`, whence
`‖Vₙ^* V - I‖ ≤ ‖Fₙ‖_∞ ∫₀^L (‖Cₙ‖ + ‖C‖) → 0`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

section Generic

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [StarModule ℝ A] [NormedStarGroup A]
variable {C C' : ℝ → A} {M M' L : ℝ} {W W' F : ℝ → A}

/-- A bounded strongly measurable function is interval integrable. -/
lemma intervalIntegrable_of_bounded {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (hf : AEStronglyMeasurable f volume) {B : ℝ} (hB : ∀ s, ‖f s‖ ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const hf.restrict
    (Eventually.of_forall hB)

/-- The variation identity with an integration by parts, at every point of `[0, L]`: if
`F' = C - C'` almost everywhere and `F(0) = 0`, then
`W'(θ)^* W(θ) - 1 = W'(θ)^* F(θ) W(θ) + ∫₀^θ W'^* (C' F - F C) W`. -/
theorem volterra_variation_at (hC : AEStronglyMeasurable C volume) (hM : ∀ s, ‖C s‖ ≤ M)
    (hW : ContinuousOn W (Icc 0 L))
    (eW : ∀ θ ∈ Icc 0 L, W θ = 1 + ∫ s in (0 : ℝ)..θ, C s * W s)
    (hC' : AEStronglyMeasurable C' volume) (hM' : ∀ s, ‖C' s‖ ≤ M')
    (hskew' : ∀ s, star (C' s) = -C' s) (hW' : ContinuousOn W' (Icc 0 L))
    (eW' : ∀ θ ∈ Icc 0 L, W' θ = 1 + ∫ s in (0 : ℝ)..θ, C' s * W' s)
    (hL : 0 ≤ L) {KF : NNReal} (hF : LipschitzOnWith KF F (Icc 0 L))
    (hFd : ∀ᵐ θ, θ ∈ Ioo 0 L → HasDerivAt F (C θ - C' θ) θ) (hF0 : F 0 = 0) :
    ∀ θ ∈ Icc 0 L, star (W' θ) * W θ - 1 = star (W' θ) * F θ * W θ +
      ∫ s in (0 : ℝ)..θ, star (W' s) * (C' s * F s - F s * C s) * W s := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hW0 : W 0 = 1 := by simpa using eW 0 ⟨le_rfl, hL⟩
  have hW0' : W' 0 = 1 := by simpa using eW' 0 ⟨le_rfl, hL⟩
  have hFc : ContinuousOn F (Icc 0 L) := hF.continuousOn
  obtain ⟨S1, hS1⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  obtain ⟨S2, hS2⟩ := isCompact_Icc.exists_bound_of_continuousOn hW'
  obtain ⟨S3, hS3⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hS1' : 0 ≤ S1 := (norm_nonneg _).trans (hS1 0 h0)
  have hS2' : 0 ≤ S2 := (norm_nonneg _).trans (hS2 0 h0)
  have hS3' : 0 ≤ S3 := (norm_nonneg _).trans (hS3 0 h0)
  set B : ℝ := (1 + S1 + S2 + S3) * (1 + S1 + S2 + S3) with hB
  have hB1 : 1 + S1 + S2 + S3 ≤ B := by nlinarith
  have hb1 : ∀ x ∈ Icc 0 L, ‖W x‖ ≤ B := fun x hx => by linarith [hS1 x hx]
  have hb2 : ∀ x ∈ Icc 0 L, ‖star (W' x)‖ ≤ B := fun x hx => by
    rw [norm_star]; linarith [hS2 x hx]
  have hb3 : ∀ x ∈ Icc 0 L, ‖F x‖ ≤ B := fun x hx => by linarith [hS3 x hx]
  have hb23 : ∀ x ∈ Icc 0 L, ‖star (W' x) * F x‖ ≤ B := fun x hx => by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    calc ‖W' x‖ * ‖F x‖ ≤ (1 + S1 + S2 + S3) * (1 + S1 + S2 + S3) :=
          mul_le_mul (by linarith [hS2 x hx]) (by linarith [hS3 x hx]) (norm_nonneg _)
            (by linarith)
      _ = B := rfl
  obtain ⟨K1, hK1⟩ := volterra_lipschitzOn hC hM hW eW
  obtain ⟨K2, hK2⟩ := volterra_lipschitzOn hC' hM' hW' eW'
  have hK2s : LipschitzOnWith K2 (fun θ => star (W' θ)) (Icc 0 L) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, ← star_sub, norm_star, ← dist_eq_norm]
      exact hK2.dist_le_mul x hx y hy
  have hd := volterra_ae_hasDerivAt hC hM hW eW
  have hd' := volterra_ae_hasDerivAt hC' hM' hW' eW'
  have hds : ∀ᵐ θ, θ ∈ Ioo 0 L →
      HasDerivAt (fun θ => star (W' θ)) (-(star (W' θ) * C' θ)) θ := by
    filter_upwards [hd'] with θ hθ hmem
    have := (hθ hmem).star
    rwa [star_mul, hskew', mul_neg] at this
  set G : ℝ → A := fun θ => star (W' θ) * W θ - star (W' θ) * F θ * W θ with hG
  have hGL : LipschitzOnWith _ G (Icc 0 L) :=
    (lipschitzOnWith_mul_of_bounded hK2s hK1 hb2 hb1).sub
      (lipschitzOnWith_mul_of_bounded (lipschitzOnWith_mul_of_bounded hK2s hF hb2 hb3) hK1
        hb23 hb1)
  set g : ℝ → A := fun s => star (W' s) * (C' s * F s - F s * C s) * W s with hg
  have hgm : AEStronglyMeasurable g (volume.restrict (Icc 0 L)) :=
    (((hW'.star).aestronglyMeasurable measurableSet_Icc).mul
      ((hC'.restrict.mul (hFc.aestronglyMeasurable measurableSet_Icc)).sub
        ((hFc.aestronglyMeasurable measurableSet_Icc).mul hC.restrict))).mul
      (hW.aestronglyMeasurable measurableSet_Icc)
  have hgB : ∀ x ∈ Icc 0 L, ‖g x‖ ≤ B * (M' * B + B * M) * B := fun x hx => by
    have hB0 : 0 ≤ B := by positivity
    calc ‖g x‖ ≤ ‖star (W' x)‖ * ‖C' x * F x - F x * C x‖ * ‖W x‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ B * (M' * B + B * M) * B := by
          gcongr
          · exact hb2 x hx
          · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · exact (norm_mul_le _ _).trans (mul_le_mul (hM' x) (hb3 x hx) (norm_nonneg _) hM0')
            · exact (norm_mul_le _ _).trans (mul_le_mul (hb3 x hx) (hM x) (norm_nonneg _) hB0)
          · exact hb1 x hx
  have hgi : IntegrableOn g (Icc 0 L) :=
    Integrable.of_bound hgm (B * (M' * B + B * M) * B)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hgB))
  have hP := eq_add_integral_of_ae_hasDerivAt hGL hgi hgB (by
    filter_upwards [hd, hds, hFd] with θ h1 h2 h3 hmem
    have := ((h2 hmem).mul (h1 hmem)).sub (((h2 hmem).mul (h3 hmem)).mul (h1 hmem))
    convert this using 1
    simp only [g, Pi.mul_apply]
    noncomm_ring)
  intro θ hθ
  have := hP θ hθ
  simp only [hG, hW0, hW0', hF0, star_one, one_mul, mul_zero, zero_mul, sub_zero] at this
  calc star (W' θ) * W θ - 1
      = (star (W' θ) * W θ - star (W' θ) * F θ * W θ) + star (W' θ) * F θ * W θ - 1 := by abel
    _ = _ := by rw [this]; abel

/-- The variation identity with an integration by parts: if `F' = C - C'` almost
everywhere and `F(0) = F(L) = 0`, then
`W'(L)^* W(L) - 1 = ∫₀^L W'^* (C' F - F C) W`. -/
theorem volterra_variation (hC : AEStronglyMeasurable C volume) (hM : ∀ s, ‖C s‖ ≤ M)
    (hW : ContinuousOn W (Icc 0 L))
    (eW : ∀ θ ∈ Icc 0 L, W θ = 1 + ∫ s in (0 : ℝ)..θ, C s * W s)
    (hC' : AEStronglyMeasurable C' volume) (hM' : ∀ s, ‖C' s‖ ≤ M')
    (hskew' : ∀ s, star (C' s) = -C' s) (hW' : ContinuousOn W' (Icc 0 L))
    (eW' : ∀ θ ∈ Icc 0 L, W' θ = 1 + ∫ s in (0 : ℝ)..θ, C' s * W' s)
    (hL : 0 ≤ L) {KF : NNReal} (hF : LipschitzOnWith KF F (Icc 0 L))
    (hFd : ∀ᵐ θ, θ ∈ Ioo 0 L → HasDerivAt F (C θ - C' θ) θ) (hF0 : F 0 = 0) (hFL : F L = 0) :
    star (W' L) * W L - 1 = ∫ s in (0 : ℝ)..L, star (W' s) * (C' s * F s - F s * C s) * W s := by
  rw [volterra_variation_at hC hM hW eW hC' hM' hskew' hW' eW' hL hF hFd hF0 L ⟨hL, le_rfl⟩,
    hFL, mul_zero, zero_mul, zero_add]

omit [CompleteSpace A] [StarModule ℝ A] [NormedStarGroup A] in
/-- The norm estimate in the variation identity. -/
theorem norm_volterra_variation_le (hC : AEStronglyMeasurable C volume) (hM : ∀ s, ‖C s‖ ≤ M)
    (hC' : AEStronglyMeasurable C' volume) (hM' : ∀ s, ‖C' s‖ ≤ M') (hL : 0 ≤ L)
    {ε : ℝ} (hFε : ∀ θ ∈ Icc 0 L, ‖F θ‖ ≤ ε) (hWn : ∀ θ ∈ Icc 0 L, ‖W θ‖ ≤ 1)
    (hW'n : ∀ θ ∈ Icc 0 L, ‖star (W' θ)‖ ≤ 1) :
    ‖∫ s in (0 : ℝ)..L, star (W' s) * (C' s * F s - F s * C s) * W s‖ ≤
      ε * ∫ s in (0 : ℝ)..L, (‖C' s‖ + ‖C s‖) := by
  have hi : IntervalIntegrable (fun s => ‖C' s‖ + ‖C s‖) volume 0 L :=
    intervalIntegrable_of_bounded (hC'.norm.add hC.norm)
      (B := M' + M) (fun s => by
        show ‖‖C' s‖ + ‖C s‖‖ ≤ M' + M
        rw [Real.norm_of_nonneg (by positivity)]; exact add_le_add (hM' s) (hM s)) 0 L
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hL
    (Eventually.of_forall fun t ht => ?_) (hi.const_mul ε)
  have ht' : t ∈ Icc 0 L := Ioc_subset_Icc_self ht
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hFε t ht')
  calc ‖star (W' t) * (C' t * F t - F t * C t) * W t‖
      ≤ ‖star (W' t)‖ * ‖C' t * F t - F t * C t‖ * ‖W t‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖C' t‖ * ε + ε * ‖C t‖) * 1 := by
        gcongr
        · exact hW'n t ht'
        · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hFε t ht') (norm_nonneg _))
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hFε t ht') (norm_nonneg _))
        · exact hWn t ht'
    _ = ε * (‖C' t‖ + ‖C t‖) := by ring

end Generic

/-! ### The boundary transport -/

/-- The matrix `-(i √E / 2) (z S_N^* + conj(z) S_N)`; the transport coefficient is
`C_E(θ) = coeffOf E (γ'(θ))`. -/
def coeffOf (E : ℝ) (z : ℂ) : Ell2 →L[ℂ] Ell2 :=
  (-(Complex.I * (Real.sqrt E : ℂ)) / 2) •
    (z • ContinuousLinearMap.adjoint shiftN + conj z • shiftN)

lemma transportCoeff_eq_coeffOf (γ : ℝ → ℂ) (E θ : ℝ) :
    transportCoeff γ E θ = coeffOf E (deriv γ θ) := rfl

/-- The constant `κ = (‖S_N^*‖ + ‖S_N‖) / 2`. -/
def shiftConst : ℝ := (‖(ContinuousLinearMap.adjoint shiftN : Ell2 →L[ℂ] Ell2)‖ + ‖shiftN‖) / 2

lemma shiftConst_nonneg : 0 ≤ shiftConst := by unfold shiftConst; positivity

lemma coeffOf_sub (E : ℝ) (z w : ℂ) : coeffOf E z - coeffOf E w = coeffOf E (z - w) := by
  unfold coeffOf
  rw [map_sub]
  module

lemma coeffOf_zero (E : ℝ) : coeffOf E 0 = 0 := by
  ext1 v
  simp [coeffOf]

lemma norm_I_mul_div_two (r : ℝ) : ‖(-(Complex.I * (r : ℂ)) / 2)‖ = |r| / 2 := by
  rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  simp

lemma norm_shiftPart_le (z : ℂ) :
    ‖z • ContinuousLinearMap.adjoint shiftN + conj z • shiftN‖ ≤ 2 * shiftConst * ‖z‖ := by
  unfold shiftConst
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_conj]
  linarith

lemma norm_coeffOf_le (E : ℝ) (z : ℂ) : ‖coeffOf E z‖ ≤ Real.sqrt E * shiftConst * ‖z‖ := by
  unfold coeffOf
  rw [norm_smul, norm_I_mul_div_two, abs_of_nonneg (Real.sqrt_nonneg E)]
  calc Real.sqrt E / 2 * ‖z • ContinuousLinearMap.adjoint shiftN + conj z • shiftN‖
      ≤ Real.sqrt E / 2 * (2 * shiftConst * ‖z‖) := by
        gcongr; exact norm_shiftPart_le z
    _ = _ := by ring

lemma norm_coeffOf_sub_coeffOf_le (E E' : ℝ) (z : ℂ) :
    ‖coeffOf E z - coeffOf E' z‖ ≤ |Real.sqrt E - Real.sqrt E'| * shiftConst * ‖z‖ := by
  have hsplit : coeffOf E z - coeffOf E' z =
      (-(Complex.I * ((Real.sqrt E - Real.sqrt E' : ℝ) : ℂ)) / 2) •
        (z • ContinuousLinearMap.adjoint shiftN + conj z • shiftN) := by
    unfold coeffOf; push_cast; module
  rw [hsplit, norm_smul, norm_I_mul_div_two]
  calc |Real.sqrt E - Real.sqrt E'| / 2 *
        ‖z • ContinuousLinearMap.adjoint shiftN + conj z • shiftN‖
      ≤ |Real.sqrt E - Real.sqrt E'| / 2 * (2 * shiftConst * ‖z‖) := by
        gcongr; exact norm_shiftPart_le z
    _ = _ := by ring

lemma hasDerivAt_coeffOf {γ : ℝ → ℂ} {γ' : ℂ} {θ : ℝ} (h : HasDerivAt γ γ' θ) (E : ℝ) (c : ℂ) :
    HasDerivAt (fun θ => coeffOf E (γ θ - c)) (coeffOf E γ') θ := by
  have h1 := h.sub_const c
  have h2 : HasDerivAt (fun θ => conj (γ θ - c)) (conj γ') θ := h1.star
  exact ((h1.smul_const (ContinuousLinearMap.adjoint shiftN)).add
    (h2.smul_const shiftN)).const_smul (-(Complex.I * (Real.sqrt E : ℂ)) / 2)

lemma lipschitzWith_coeffOf {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (E : ℝ) (c : ℂ) :
    LipschitzWith (Real.sqrt E * shiftConst * K).toNNReal (fun θ => coeffOf E (γ θ - c)) := by
  refine LipschitzWith.of_dist_le' fun x y => ?_
  rw [dist_eq_norm, coeffOf_sub, sub_sub_sub_cancel_right]
  refine (norm_coeffOf_le E _).trans ?_
  rw [mul_assoc _ (K : ℝ)]
  have := hK.dist_le_mul x y
  rw [dist_eq_norm] at this
  have h0 : 0 ≤ Real.sqrt E * shiftConst := mul_nonneg (Real.sqrt_nonneg E) shiftConst_nonneg
  exact mul_le_mul_of_nonneg_left this h0

/-- Unitary operators have norm at most one. -/
lemma norm_le_one_of_mem_unitary {U : Ell2 →L[ℂ] Ell2} (hU : U ∈ unitary (Ell2 →L[ℂ] Ell2)) :
    ‖U‖ ≤ 1 := by
  have h1 := CStarRing.norm_coe_unitary_mul (⟨U, hU⟩ : unitary (Ell2 →L[ℂ] Ell2)) 1
  simp only [mul_one] at h1
  rw [h1]
  exact ContinuousLinearMap.norm_id_le

/-- The values of the transport of a Lipschitz curve are unitary. -/
lemma transport_mem_unitary {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    W θ ∈ unitary (Ell2 →L[ℂ] Ell2) :=
  Unitary.mem_iff.mpr (volterra_unitary (transportCoeff_aestronglyMeasurable γ E)
    (transportCoeff_norm_le γ E hK) (transportCoeff_star γ E) hW.1 hW.2 θ hθ)

end PolyaNeumann

end
