module
public import FiniteCenteredCubic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

theorem finite_cubic_large_value_of_mixed (w : MathCollab.Density.ComparisonCutoff)
    {η : ℝ} (hη : 0 < η) (P : ℝ → ℝ → Finset ℝ → Prop) (Mfun : ℝ → ℝ → Finset ℝ → ℝ)
    (hM0 : ∀ T L W, 0 < T → 0 < L → 0 ≤ Mfun T L W)
    (hmix_ex : ∃ D : ℝ, 0 < D ∧ ∀ T t₀ L : ℝ, 1 < T → 1 ≤ L → ∀ W : Finset ℝ,
      P T L W → (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) → (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      ‖Matrix.trace (cutoffContinuousMatrix w.toReflectionCutoff L W *
        cutoffCenteredMatrix w.toReflectionCutoff L W *
        cutoffCenteredMatrix w.toReflectionCutoff L W)‖ ≤ D*T^(η/2)*L*Mfun T L W) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → T^((4:ℝ)/5) ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V → P T L W →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^3*V^6 ≤ C*T^η*((N*L)^3+
        (N^4*T^2/L)*(W.card:ℝ)*Real.sqrt (W.card:ℝ)+
        N^4*T*Real.sqrt (W.card:ℝ)*Real.sqrt (discreteAdditiveEnergy W:ℝ)+
        N^4*Mfun T L W) := by
  have hδ : 0 < η/2 := by positivity
  obtain ⟨A,hA,hamp⟩ := finite_signed_amplified_moment w hδ
  obtain ⟨B,hB,hcubic⟩ := centered_matrix_cubic_bound w.toReflectionCutoff hδ
  obtain ⟨D,hD,hmix⟩ := hmix_ex
  refine ⟨A*(1+B+D),by positivity,?_⟩
  intro T t₀ N L hT hN hNL hLl hLu a ha W V hV hP W_in hlarge hsep
  have hTp : 0 < T := by linarith
  have hLp : 0 < L := (show 0 < N by linarith).trans_le hNL
  have hL1 : 1 ≤ L := hN.trans hNL
  have hc := hcubic T L t₀ hT hLl hLu W W_in hsep
  have hm' : ‖Matrix.trace (cutoffContinuousMatrix w.toReflectionCutoff L W*
      cutoffCenteredMatrix w.toReflectionCutoff L W^2)‖ ≤ D*T^(η/2)*L*Mfun T L W := by
    simpa only [pow_two,mul_assoc] using hmix T t₀ L (by linarith) hL1 W hP W_in hsep
  let R : ℝ := W.card
  let E : ℝ := discreteAdditiveEnergy W
  let X := (N*L)^3+(N^4*T^2/L)*R*Real.sqrt R+N^4*T*Real.sqrt R*Real.sqrt E+N^4*Mfun T L W
  have hM := hM0 T L W hTp hLp
  have hTe : 1 ≤ T^(η/2) := Real.one_le_rpow (by linarith) hδ.le
  have hp : T^(η/2)*T^(η/2)=T^η := by rw [← Real.rpow_add hTp]; congr 1; ring
  have hsum : (N*L)^3+(N^4/L)*
      ((Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^3)).re+
        (Matrix.trace (cutoffContinuousMatrix w.toReflectionCutoff L W*
          cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re) ≤ (1+B+D)*T^(η/2)*X := by
    calc _ ≤ (N*L)^3+(N^4/L)*(B*T^(η/2)*(T^2*R*Real.sqrt R+T*L*Real.sqrt R*Real.sqrt E)+
            D*T^(η/2)*L*Mfun T L W) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (add_le_add ((Complex.re_le_norm _).trans hc) ((Complex.re_le_norm _).trans hm')) (by positivity))
      _ ≤ T^(η/2)*(N*L)^3+(N^4/L)*(B*T^(η/2)*(T^2*R*Real.sqrt R+T*L*Real.sqrt R*Real.sqrt E)+
            D*T^(η/2)*L*Mfun T L W) :=
          add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hTe (by positivity)) le_rfl
      _ = T^(η/2)*((N*L)^3+B*((N^4*T^2/L)*R*Real.sqrt R+N^4*T*Real.sqrt R*Real.sqrt E)+
            D*(N^4*Mfun T L W)) := by field_simp; ring
      _ ≤ (1+B+D)*T^(η/2)*X := by
          have hb := add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1+B+D) (by positivity : 0 ≤ (N*L)^3))
            (mul_le_mul_of_nonneg_right (by linarith : B ≤ 1+B+D) (by positivity : 0 ≤ (N^4*T^2/L)*R*Real.sqrt R+N^4*T*Real.sqrt R*Real.sqrt E)))
            (mul_le_mul_of_nonneg_right (by linarith : D ≤ 1+B+D) (by positivity : 0 ≤ N^4*Mfun T L W))
          have hh := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hTp.le (η/2))
          dsimp [X]; nlinarith only [hh]
  calc _ ≤ _ := hamp T N L (by linarith) hN hNL hLu a ha W V hV hlarge hsep
    _ ≤ A*T^(η/2)*((1+B+D)*T^(η/2)*X) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [← hp]; ring

theorem finite_cubic_large_value_bound (w : MathCollab.Density.ComparisonCutoff)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → T^((4:ℝ)/5) ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      T^(((K:ℝ)+1)/(2*K+1)) ≤ W.card → (T/L)^K ≤ W.card →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^3*V^6 ≤ C*T^η*((N*L)^3+
        (N^4*T^2/L)*(W.card:ℝ)*Real.sqrt (W.card:ℝ)+
        N^4*T*Real.sqrt (W.card:ℝ)*Real.sqrt (discreteAdditiveEnergy W:ℝ)+
        N^4*L*(W.card:ℝ)^2) := by
  obtain ⟨C,hC,hb⟩ := finite_cubic_large_value_of_mixed w hη
    (fun T L W => T^(((K:ℝ)+1)/(2*K+1)) ≤ W.card ∧ (T/L)^K ≤ W.card)
    (fun _ L W => L*(W.card:ℝ)^2) (fun _ _ _ _ hL => by positivity)
    (by
      obtain ⟨D,hD,hm⟩ := centered_mixed_trace_short_range w.toReflectionCutoff hK (by positivity : 0 < η/2)
      refine ⟨D,hD,fun T t₀ L hT hL W hP hW hsep => ?_⟩
      exact (hm T t₀ L hT hL W hP.1 hP.2 hW hsep).trans_eq (by ring))
  refine ⟨C,hC,fun T t₀ N L hT hN hNL hLl hLu a ha W V hV hR hlen hW hlarge hsep => ?_⟩
  exact (hb T t₀ N L hT hN hNL hLl hLu a ha W V hV ⟨hR,hlen⟩ hW hlarge hsep).trans_eq (by ring)

end Montgomery.RationalMoment
