module

public import RequestProject.RiemannMappingBoundaryOscillation
public import RequestProject.BoundaryConnected
public import Mathlib.Topology.Piecewise

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology Real

theorem jordanParam_eq_of_eq_of_abs_sub_lt {γ : ℝ → ℂ} (hper : Function.Periodic γ (2 * π))
    (hinj : InjOn γ (Ico 0 (2 * π))) {x y : ℝ} (hxy : γ x = γ y) (hlt : |x - y| < 2 * π) : x = y := by
  have hmem (z : ℝ) : toIcoMod Real.two_pi_pos 0 z ∈ Ico 0 (2 * π) := by simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 z
  have hval (z : ℝ) : γ (toIcoMod Real.two_pi_pos 0 z) = γ z := by rw [toIcoMod, hper.sub_zsmul_eq]
  have h := hinj (hmem x) (hmem y) (by rw [hval, hval, hxy])
  simp only [toIcoMod, zsmul_eq_mul] at h
  let n := toIcoDiv Real.two_pi_pos 0 x; let m := toIcoDiv Real.two_pi_pos 0 y
  have hd : x - y = ((n - m : ℤ) : ℝ) * (2 * π) := by push_cast; dsimp [n, m]; linarith
  have hk : n - m = 0 := Int.abs_lt_one_iff.mp (by
    rw [hd, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have h1 : |((n - m : ℤ) : ℝ)| < 1 := lt_of_not_ge fun hc => by nlinarith [Real.two_pi_pos]
    rw [← Int.cast_abs] at h1; exact_mod_cast h1)
  rw [hk, Int.cast_zero, zero_mul] at hd; linarith

theorem jordanParam_exists_short_arc {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hper : Function.Periodic γ (2 * π)) (hinj : InjOn γ (Ico 0 (2 * π))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ γ '' Icc 0 (2 * π), ∀ q ∈ γ '' Icc 0 (2 * π), ‖p - q‖ < δ →
      ∃ (A : ℝ → ℂ) (C : NNReal), LipschitzWith C A ∧ A 0 = p ∧ A 1 = q ∧
        MapsTo A (Icc 0 1) (γ '' Icc 0 (2 * π)) ∧
        (∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1, ‖A u - A v‖ < ε) ∧ (p ≠ q → InjOn A (Icc 0 1)) := by
  let η : ℝ := min π (ε / ((K : ℝ) + 1))
  have hη : 0 < η := lt_min Real.pi_pos (div_pos hε (by positivity))
  have hηπ : η < 2 * π := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  let S : Set (ℝ × ℝ) := (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) ∩ {p | η ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ 2 * π - η}
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs).inter
      (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const))
  have hpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < ‖γ p.1 - γ p.2‖ := norm_pos_iff.mpr fun he => by
    have heq := jordanParam_eq_of_eq_of_abs_sub_lt hper hinj (sub_eq_zero.mp he) (lt_of_le_of_lt hp.2.2 (by linarith))
    have ha := hp.2.1; rw [heq, sub_self, abs_zero] at ha; linarith
  obtain ⟨δ, hδ, hbound⟩ : ∃ δ > 0, ∀ p ∈ S, δ ≤ ‖γ p.1 - γ p.2‖ := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, zero_lt_one, by simp [he]⟩
    · obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hne (((hK.continuous.comp continuous_fst).sub (hK.continuous.comp continuous_snd)).norm).continuousOn
      exact ⟨_, hpos p hp, fun _ hq => hmin hq⟩
  refine ⟨δ, hδ, ?_⟩
  rintro p ⟨s, hs, hsp⟩ q ⟨t, ht, htq⟩ hpq
  have hst : ‖γ s - γ t‖ < δ := by simpa only [hsp, htq] using hpq
  obtain ⟨d, hd, hend⟩ : ∃ d : ℝ, |d| < η ∧ γ (s + d) = γ t := by
    have hshort : |s - t| < η ∨ 2 * π - |s - t| < η := by
      by_contra h; push Not at h; exact not_lt_of_ge (hbound (s, t) ⟨⟨hs, ht⟩, h.1, by linarith [h.2]⟩) hst
    rcases hshort with h | h
    · exact ⟨t - s, by simpa only [abs_sub_comm] using h, by congr 1; ring⟩
    · by_cases hle : s ≤ t
      · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hle)] at h
        exact ⟨t - s - 2 * π, by rw [abs_of_nonpos (by linarith [ht.2, hs.1])]; linarith, by rw [show s + (t - s - 2 * π) = t - 2 * π by ring]; exact hper.sub_eq t⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hle))] at h
        exact ⟨t - s + 2 * π, by rw [abs_of_nonneg (by linarith [hs.2, ht.1])]; linarith, by rw [show s + (t - s + 2 * π) = t + 2 * π by ring]; exact hper t⟩
  let A : ℝ → ℂ := fun u => γ (s + d * u); let C : NNReal := K * Real.toNNReal |d|
  have hAC : LipschitzWith C A := LipschitzWith.of_dist_le_mul fun u v => by
    simpa only [A, C, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg d), Real.dist_eq,
      show s + d * u - (s + d * v) = d * (u - v) by ring, abs_mul, mul_assoc] using hK.dist_le_mul (s + d * u) (s + d * v)
  have hsmall : (K : ℝ) * |d| < ε := (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ (K : ℝ) + 1) (abs_nonneg d)).trans_lt
    ((mul_lt_mul_of_pos_left hd (by positivity)).trans_le
      (by simpa only [mul_comm] using (le_div_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp (min_le_right π (ε / ((K : ℝ) + 1)))))
  have huv (u : ℝ) (hu : u ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Icc 0 1) : |u - v| ≤ 1 := abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  refine ⟨A, C, hAC, by simpa only [A, mul_zero, add_zero] using hsp, by simpa only [A, mul_one] using hend.trans htq,
    fun u _ => ⟨toIcoMod Real.two_pi_pos 0 (s + d * u), Ico_subset_Icc_self (by simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 _), by rw [toIcoMod, hper.sub_zsmul_eq]⟩,
    fun u hu v hv => ?_, fun hpq' u hu v hv heq => ?_⟩
  · have h := hAC.dist_le_mul u v
    rw [dist_eq_norm, Real.dist_eq, show (C : ℝ) = (K : ℝ) * |d| by simp [C]] at h
    exact (h.trans (mul_le_of_le_one_right (by positivity) (huv u hu v hv))).trans_lt hsmall
  · have hd0 : d ≠ 0 := fun he => hpq' (by rwa [he, add_zero, hsp, htq] at hend)
    have hdist : |(s + d * u) - (s + d * v)| < 2 * π := by
      rw [show (s + d * u) - (s + d * v) = d * (u - v) by ring, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg d) (huv u hu v hv)).trans_lt (hd.trans hηπ)
    exact mul_left_cancel₀ hd0 (add_left_cancel (jordanParam_eq_of_eq_of_abs_sub_lt hper hinj heq hdist))

theorem riemannMapping_cap_injOn_Ico (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) {ζ : ℂ} {r a b : ℝ} (hr : r ≠ 0) (hwidth : b - a ≤ 2 * π)
    (harc : MapsTo (circleMap ζ r) (Ioo a b) (ball (0 : ℂ) 1))
    {G : ℝ → ℂ} (hGeq : EqOn G (fun θ => F (circleMap ζ r θ)) (Ioo a b))
    (hGa : G a ∈ frontier (F '' ball (0 : ℂ) 1)) : InjOn G (Ico a b) := by
  have hnot : G a ∉ F '' ball (0 : ℂ) 1 := ((RiemannInterior.isOpen_image_of_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj Subset.rfl isOpen_ball).frontier_eq ▸ hGa).2
  intro x hx y hy heq
  rcases eq_or_lt_of_le hx.1 with hxa | hxa <;> rcases eq_or_lt_of_le hy.1 with hya | hya
  · exact hxa.symm.trans hya
  · exact (hnot ⟨_, harc ⟨hya, hy.2⟩, (hGeq ⟨hya, hy.2⟩).symm.trans (heq.symm.trans (congrArg G hxa.symm))⟩).elim
  · exact (hnot ⟨_, harc ⟨hxa, hx.2⟩, (hGeq ⟨hxa, hx.2⟩).symm.trans (heq.trans (congrArg G hya.symm))⟩).elim
  · exact injOn_circleMap_of_abs_sub_le' hr hwidth hx hy (hinj (harc ⟨hxa, hx.2⟩) (harc ⟨hya, hy.2⟩) ((hGeq ⟨hxa, hx.2⟩).symm.trans (heq.trans (hGeq ⟨hya, hy.2⟩))))

theorem riemannMapping_cap_injOn_Icc (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) {ζ : ℂ} {r a b : ℝ} (hr : r ≠ 0) (hwidth : b - a ≤ 2 * π)
    (harc : MapsTo (circleMap ζ r) (Ioo a b) (ball (0 : ℂ) 1))
    {G : ℝ → ℂ} (hGeq : EqOn G (fun θ => F (circleMap ζ r θ)) (Ioo a b))
    (hGa : G a ∈ frontier (F '' ball (0 : ℂ) 1)) (hGb : G b ∈ frontier (F '' ball (0 : ℂ) 1))
    (hab : G a ≠ G b) : InjOn G (Icc a b) := by
  have hnot : G b ∉ F '' ball (0 : ℂ) 1 := ((RiemannInterior.isOpen_image_of_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hF hinj Subset.rfl isOpen_ball).frontier_eq ▸ hGb).2
  have hi := riemannMapping_cap_injOn_Ico F hF hinj hr hwidth harc hGeq hGa
  intro x hx y hy heq
  rcases lt_or_eq_of_le hx.2 with hxb | hxb <;> rcases lt_or_eq_of_le hy.2 with hyb | hyb
  · exact hi ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ heq
  · rcases eq_or_lt_of_le hx.1 with hxa | hxa
    · exact (hab (by simpa only [← hxa, hyb] using heq)).elim
    · exact (hnot ⟨_, harc ⟨hxa, hxb⟩, (hGeq ⟨hxa, hxb⟩).symm.trans (heq.trans (congrArg G hyb))⟩).elim
  · rcases eq_or_lt_of_le hy.1 with hya | hya
    · exact (hab (by simpa only [hxb, ← hya] using heq.symm)).elim
    · exact (hnot ⟨_, harc ⟨hya, hyb⟩, (hGeq ⟨hya, hyb⟩).symm.trans (heq.symm.trans (congrArg G hxb))⟩).elim
  · exact hxb.trans hyb.symm

theorem windingNumber_eq_zero_of_image_ball {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {p z : ℂ} {R : ℝ}
    (hball : ∀ θ ∈ Icc 0 (2 * π), ‖γ θ - p‖ < R) (hfar : R ≤ ‖p - z‖) : windingNumber γ z = 0 := by
  have hdpos : 0 < ‖p - z‖ := ((norm_nonneg _).trans_lt (hball 0 ⟨le_rfl, Real.two_pi_pos.le⟩)).trans_le hfar
  have hd : p - z ≠ 0 := norm_pos_iff.mp hdpos
  have hi := integral_deriv_div_eq_log_sub hK Real.two_pi_pos.le (inv_ne_zero hd) fun θ hθ => by
    rw [show (p - z)⁻¹ * (γ θ - z) = 1 + (γ θ - p) / (p - z) by field_simp [hd]; ring]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_div]; exact (div_lt_one hdpos).mpr ((hball θ hθ).trans_le hfar))
  rw [hclosed, sub_self] at hi; simp only [windingNumber, hi, mul_zero]

end PolyaNeumann

end
