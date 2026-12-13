module
public import AdjacentWindow

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement
open Finset
theorem rational_upper_large_values {σ a p α δ : ℝ}
    (hσlo : 9/13 ≤ σ) (hσhi : σ ≤ 3/4) (hahi : a ≤ 4/5)
    (hp : p = 3*a*(1-σ)) (hmean_id : 1+α*(1-2*σ) = p)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ H → 2 ≤ N → H^α ≤ N → N ≤ H^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+H) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*H^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*H^(p+18*δ) := by
  let D : ℝ := Real.log 2+1/δ
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Real.log_nonneg (by norm_num)) (one_div_pos.mpr hδ)
  refine ⟨102*(1+D),by positivity,?_⟩
  intro H N t₀ b W hH hN hlo hhi hb hloc hsep hlarge
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  have hV : 0 < N^σ*H^(-2*δ) := by positivity
  have hsmall : N^δ ≤ H^(2*δ) := by
    calc _ ≤ (H^(3*a/2+δ))^δ := Real.rpow_le_rpow hN0.le hhi hδ.le
      _ = H^((3*a/2+δ)*δ) := (Real.rpow_mul hH0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH1 (by nlinarith [mul_nonneg hδ.le (show 0 ≤ 2-3*a/2-δ by linarith)])
  have hpos : N^(2-2*σ) ≤ H^(p+2*δ) := by
    calc _ ≤ (H^(3*a/2+δ))^(2-2*σ) := Real.rpow_le_rpow hN0.le hhi (by linarith)
      _ = H^((3*a/2+δ)*(2-2*σ)) := (Real.rpow_mul hH0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH1 (by nlinarith [mul_nonneg (show 0 ≤ 2*σ by linarith) hδ.le])
  have hmean1 : H*N^(1-2*σ) ≤ H^p := by
    calc _ ≤ H*(H^α)^(1-2*σ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)) hH0.le
      _ = H^(1+α*(1-2*σ)) := by rw [← Real.rpow_mul hH0.le]; nth_rw 1 [← Real.rpow_one H]; rw [← Real.rpow_add hH0]
      _ = _ := by rw [hmean_id]
  obtain ⟨_,_,hdivM⟩ := short_density_height_budgets hH0 hN0 σ δ
  have hcard : (W.card:ℝ)*(N^σ*H^(-2*δ))^2 ≤ 102*N*(H+N*Real.log (2*N)) := by
    calc _ = ∑ _t ∈ W, (N^σ*H^(-2*δ))^2 := by simp
      _ ≤ ∑ t ∈ W, ‖boundedPolynomial N b t‖^2 := sum_le_sum fun t ht => pow_le_pow_left₀ hV.le (hlarge t ht) 2
      _ ≤ _ := separated_second_moment hN hH0.le b hb W hloc hsep
  have hc : (W.card:ℝ) ≤ 102*((H*N^(1-2*σ)+N^(2-2*σ)*Real.log (2*N))*H^(4*δ)) := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hV)).mpr hcard
    rw [show 102*N*(H+N*Real.log (2*N))/(N^σ*H^(-2*δ))^2 = 102*(N*(H+N*Real.log (2*N))/(N^σ*H^(-2*δ))^2) by ring, hdivM] at hh
    exact hh
  have hlog : Real.log (2*N) ≤ D*H^(2*δ) :=
    (classical_log_budget (by linarith : 1 ≤ N) hδ).trans (mul_le_mul_of_nonneg_left hsmall hD.le)
  have hmean2 : N^(2-2*σ)*Real.log (2*N) ≤ D*H^(p+4*δ) := by
    calc _ ≤ H^(p+2*δ)*(D*H^(2*δ)) := mul_le_mul hpos hlog (Real.log_nonneg (by linarith)) (by positivity)
      _ = D*(H^(p+2*δ)*H^(2*δ)) := by ring
      _ = _ := by rw [← Real.rpow_add hH0]; congr 2; ring
  have hmean1' : H*N^(1-2*σ) ≤ H^(p+4*δ) :=
    hmean1.trans (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith))
  have hbudget : 102*((H*N^(1-2*σ)+N^(2-2*σ)*Real.log (2*N))*H^(4*δ)) ≤ (102*(1+D))*H^(p+18*δ) := by
    calc _ ≤ 102*(((1+D)*H^(p+4*δ))*H^(4*δ)) := by gcongr; nlinarith
      _ = (102*(1+D))*(H^(p+4*δ)*H^(4*δ)) := by ring
      _ = (102*(1+D))*H^(p+8*δ) := by rw [← Real.rpow_add hH0]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)) (by positivity)
  exact hc.trans hbudget

theorem adjacent_upper_large_values {σ a p α δ : ℝ}
    (hw : AdjacentWindow σ a p α) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ H → 2 ≤ N → H^α ≤ N → N ≤ H^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+H) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*H^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*H^(p+18*δ) :=
  rational_upper_large_values hw.sigma_low hw.sigma_high hw.a_high hw.p_identity hw.mean_identity hδ hδ'

theorem full_window_large_values_of_split {σ a p α δ : ℝ}
    (hlo : ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → T^a ≤ N → N ≤ T^α →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ))
    (hhi : ∃ D : ℝ, 0 < D ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → 2 ≤ N → T^α ≤ N → N ≤ T^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ D*T^(p+18*δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → 2 ≤ N → T^a ≤ N → N ≤ T^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) := by
  obtain ⟨C,hC,hlo⟩ := hlo
  obtain ⟨D,hD,hhi⟩ := hhi
  refine ⟨C+D,by positivity,fun T N t₀ b W hT hN hl hu hb hloc hsep hlarge => ?_⟩
  by_cases hm : N ≤ T^α
  · exact (hlo T N t₀ b W hT hl hm hb hloc hsep hlarge).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+D) (by positivity))
  · exact (hhi T N t₀ b W hT hN (le_of_not_ge hm) hu hb hloc hsep hlarge).trans
      (mul_le_mul_of_nonneg_right (by linarith : D ≤ C+D) (by positivity))

theorem lower_large_values_of_above {σ a p α δ K : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hstep : ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → 1 ≤ T → 0 < T → 1 ≤ N → 0 < N → T^a ≤ N → N ≤ T^α →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      T^p ≤ (W.card:ℝ) →
      (W.card:ℝ) ≤ K*(T^δ)^2*T^(16*δ)*T^p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → T^a ≤ N → N ≤ T^α →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) := by
  refine ⟨1+K, by positivity, fun T N t₀ b W hT hlo hhi hb hloc hsep hlarge => ?_⟩
  have ht : 1 ≤ T := by linarith
  have htp : 0 < T := by linarith
  have hn1 : 1 ≤ N := (Real.one_le_rpow ht ha).trans hlo
  have hn : 0 < N := by linarith
  have hp : 0 < T^p := by positivity
  by_cases hr : (W.card:ℝ) ≤ T^p
  · have hpow : 1 ≤ T^(18*δ) := Real.one_le_rpow ht (by positivity)
    calc _ ≤ T^p := hr
      _ ≤ (1+K)*(T^(18*δ)*T^p) := by
        nlinarith only [mul_le_mul_of_nonneg_right hpow hp.le, mul_nonneg hK (by positivity : 0 ≤ T^(18*δ)*T^p)]
      _ = _ := by rw [← Real.rpow_add htp]; congr 2; ring
  · have heq : (T^δ)^2*T^(16*δ)*T^p = T^(p+18*δ) := by
      rw [← Real.rpow_natCast (T^δ) 2,← Real.rpow_mul htp.le,← Real.rpow_add htp,← Real.rpow_add htp]
      congr 1; norm_num; ring
    calc _ ≤ K*(T^δ)^2*T^(16*δ)*T^p :=
          hstep T N t₀ b W hT ht htp hn1 hn hlo hhi hb hloc hsep hlarge (lt_of_not_ge hr).le
      _ = K*T^(p+18*δ) := by rw [← heq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Montgomery.RationalMoment
