module
public import MathCollab.Density.ZetaJensenInputs
public import MathCollab.Density.ZeroSeparation

@[expose] public section

open Complex Filter Set MeasureTheory
open scoped Topology BigOperators
open MathCollab.Density.ZetaGrowth

set_option autoImplicit false

noncomputable section
namespace MathCollab.Density

theorem zeta_unit_bin_sum_le_jensen_of {σ0 r : ℝ} (hr0 : 0 < r) (hr : r < 7/4)
    (hball : (2 - σ0)^2 + (1/2)^2 ≤ r^2) (σ T : ℝ) (z : ℤ)
    (hσLower : σ0 ≤ σ) (hT : 8 ≤ T) :
    ((∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter
        (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
        zetaMultiplicity ρ : ℕ) : ℝ) ≤
      Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) /
        Real.log ((7/4 : ℝ) / r) := by
  let S := (zetaZeroFinset σ T (2*T)).filter
    (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1)
  have hLogDen : 0 < Real.log ((7/4 : ℝ) / r) :=
    Real.log_pos ((one_lt_div hr0).mpr hr)
  have hM : 1 ≤ 100 * T ^ (3 : ℝ) := by
    norm_num [Real.rpow_natCast]
    have : 1 ≤ T ^ (2 : ℕ) := by nlinarith
    nlinarith
  by_cases hSEmpty : S = ∅
  · change ((∑ ρ ∈ S, zetaMultiplicity ρ : ℕ) : ℝ) ≤ _
    rw [hSEmpty]; simp only [Finset.sum_empty, Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg (by norm_num at hM ⊢; nlinarith)) hLogDen.le
  · obtain ⟨ρ₀, hρ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSEmpty
    have hρ₀Data := Finset.mem_filter.mp hρ₀
    obtain ⟨hz0, hs0, hlo0, hhi0⟩ := mem_zetaZeroFinset.mp hρ₀Data.1
    have hzRange : (z : ℝ) ∈ Set.Icc (T - 1) (2 * T) :=
      ⟨by linarith [hρ₀Data.2.2], by linarith [hρ₀Data.2.1]⟩
    let c : ℂ := 2 + I * (((z : ℝ) + 1/2 : ℝ) : ℂ)
    let U : Set ℂ := Metric.closedBall c (7/4 : ℝ)
    have hUAnalytic : AnalyticOnNhd ℂ riemannZeta U := by
      apply analyticOn_riemannZeta.mono
      intro w hw hwOne
      subst w
      have hwNorm : ‖(1 : ℂ) - c‖ ≤ 7/4 := by
        simpa [U, Metric.mem_closedBall, dist_eq_norm] using hw
      have hwImDiff : |(1 : ℂ).im - ((z : ℝ) + 1/2)| ≤ 7/4 :=
        (by simp [c] : |(1 : ℂ).im - ((z : ℝ) + 1/2)| = |((1 : ℂ) - c).im|) ▸
          (abs_im_le_norm _).trans hwNorm
      have := (abs_le.mp hwImDiff).1
      norm_num at this; linarith [hzRange.1]
    have hcLower : (0.6 : ℝ) ≤ ‖riemannZeta c‖ := by
      simpa [c] using euler_product_lower_bound_2 (z : ℝ)
    have hcNe : riemannZeta c ≠ 0 := fun h => by rw [h, norm_zero] at hcLower; norm_num at hcLower
    have hcOrder : analyticOrderAt riemannZeta c ≠ ⊤ := by
      rw [analyticOrderAt_eq_zero.mpr (Or.inr hcNe)]; exact ENat.natCast_ne_top 0
    let V : Set ℂ := Metric.closedBall c r
    have hSV : ∀ ρ ∈ S, ρ ∈ V := by
      intro ρ hρ
      have hρData := Finset.mem_filter.mp hρ
      obtain ⟨hz, hs, _, _⟩ := mem_zetaZeroFinset.mp hρData.1
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hreL : -(2 - σ0) ≤ (ρ - c).re := by norm_num [c]; linarith
      have hreU : (ρ - c).re ≤ 0 := by norm_num [c]; linarith [hz.2.2]
      have himL : -(1/2 : ℝ) ≤ (ρ - c).im := by norm_num [c]; linarith [hρData.2.1]
      have himU : (ρ - c).im ≤ 1/2 := by norm_num [c]; linarith [hρData.2.2]
      rw [mul_self_le_mul_self_iff (norm_nonneg _) hr0.le,
        Complex.norm_mul_self_eq_normSq, normSq_apply]
      nlinarith [sq_nonneg ((ρ - c).re + (2 - σ0)), sq_nonneg ((ρ - c).im + 1/2),
        sq_nonneg ((ρ - c).im - 1/2)]
    have hVAnalytic : AnalyticOnNhd ℂ riemannZeta V :=
      hUAnalytic.mono (Metric.closedBall_subset_closedBall hr.le)
    have hBridge := finset_analyticOrderNatAt_le_finsum_divisor hVAnalytic
      (isCompact_closedBall c r) (convex_closedBall c r).isPreconnected
      (by simp only [V, Metric.mem_closedBall, dist_self]; exact hr0.le) hcOrder S hSV
    have hUAnalyticAbs : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |(7/4 : ℝ)|) := by
      simpa [U, abs_of_pos (by norm_num : (0 : ℝ) < 7/4)] using hUAnalytic
    have hJensen := hUAnalyticAbs.sum_divisor_le
      (r := r) (R := (7/4 : ℝ)) (M := 100 * T ^ (3 : ℝ))
      (abs_pos.mpr hr0.ne') (by rw [abs_of_pos hr0, abs_of_pos (by norm_num)]; exact hr) hM hcNe
      (fun w hw => zeta_jensen_sphere_bound T (z : ℝ) hT hzRange w
        (by simpa [c, abs_of_pos (by norm_num : (0 : ℝ) < 7/4)] using hw))
    rw [abs_of_pos hr0] at hJensen
    change ((∑ ρ ∈ S, zetaMultiplicity ρ : ℕ) : ℝ) ≤ _
    refine hBridge.trans (le_trans (by simpa [c, V] using hJensen) ?_)
    apply div_le_div_of_nonneg_right _ hLogDen.le
    have hMPos : 0 < 100 * T ^ (3 : ℕ) := by positivity
    have hRatioLe : (100 * T ^ (3 : ℕ)) / ‖riemannZeta c‖ ≤ (100 * T ^ (3 : ℕ)) / (0.6 : ℝ) :=
      div_le_div_of_nonneg_left hMPos.le (by norm_num) hcLower
    exact Real.log_le_log (div_pos hMPos (by simpa [c] using norm_pos_iff.mpr hcNe))
      (by simpa [c] using hRatioLe)

theorem zeta_unit_bin_sum_le_jensen (σ T : ℝ) (z : ℤ)
    (hσLower : 7 / 10 ≤ σ) (hT : 8 ≤ T) :
    ((∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter
        (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
        zetaMultiplicity ρ : ℕ) : ℝ) ≤
      Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) /
        Real.log ((7/4 : ℝ) / (3/2 : ℝ)) :=
  zeta_unit_bin_sum_le_jensen_of (by norm_num) (by norm_num) (by norm_num) σ T z hσLower hT

theorem zeta_local_multiplicity_bound_of {σ0 r : ℝ} (hr0 : 0 < r) (hr : r < 7/4)
    (hball : (2 - σ0)^2 + (1/2)^2 ≤ r^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, σ0 ≤ σ → 2 ≤ T → ∀ k : ℤ,
      (∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter (fun ρ => ordinateBin ρ = k),
        (zetaMultiplicity ρ : ℝ)) ≤ C*Real.log (2*T) := by
  classical
  let D : ℝ := Real.log ((7/4 : ℝ)/r)
  let K : ℝ := 100/D
  let T₀ : ℝ := max (Real.exp 2) 8
  have hD : 0 < D := Real.log_pos ((one_lt_div hr0).mpr hr)
  have hK : 0 < K := div_pos (by norm_num) hD
  have hT₀ : 8 ≤ T₀ := le_max_right _ _
  have hlarge : ∀ σ T : ℝ, σ0 ≤ σ → T₀ ≤ T → ∀ k : ℤ,
      (∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter (fun ρ => ordinateBin ρ = k),
        (zetaMultiplicity ρ : ℝ)) ≤ K*Real.log (2*T) := by
    intro σ T hσ hT k
    have hTpos : 0 < T := by linarith
    have hlog : 2 ≤ Real.log T := by
      simpa using Real.log_le_log (Real.exp_pos 2) ((le_max_left _ _).trans hT)
    have hraw := zeta_unit_bin_sum_le_jensen_of hr0 hr hball σ T k hσ (hT₀.trans hT)
    have hnum : Real.log ((100*T^(3 : ℝ))/(0.6 : ℝ)) ≤ 100*Real.log T := by
      have hconst := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 500/3 by norm_num)
      calc
        Real.log ((100*T^(3 : ℝ))/(0.6 : ℝ)) = Real.log ((500/3 : ℝ)*T^(3 : ℝ)) := by congr 1; ring
        _ = Real.log (500/3 : ℝ)+3*Real.log T := by
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hTpos 3).ne', Real.log_rpow hTpos]
        _ ≤ _ := by nlinarith
    have hcast : (∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter (fun ρ => ordinateBin ρ = k),
        (zetaMultiplicity ρ : ℝ)) ≤ Real.log ((100*T^(3 : ℝ))/(0.6 : ℝ))/D := by
      simpa only [D, Nat.cast_sum, ordinateBin_eq_iff] using hraw
    calc _ ≤ Real.log ((100*T^(3 : ℝ))/(0.6 : ℝ))/D := hcast
      _ ≤ (100*Real.log T)/D := div_le_div_of_nonneg_right hnum hD.le
      _ = K*Real.log T := by dsimp [K]; ring
      _ ≤ K*Real.log (2*T) := mul_le_mul_of_nonneg_left (Real.log_le_log hTpos (by linarith)) hK.le
  let Q : ℝ := zetaDensityCount σ0 (2*T₀)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨K+Q/Real.log 4+1, by positivity, ?_⟩
  intro σ T hσ hT k
  have hloglow : Real.log 4 ≤ Real.log (2*T) := Real.log_le_log (by norm_num) (by linarith)
  have hlognonneg : 0 ≤ Real.log (2*T) := hlog4.le.trans hloglow
  by_cases hlargeT : T₀ ≤ T
  · exact (hlarge σ T hσ hlargeT k).trans
      (mul_le_mul_of_nonneg_right (by linarith [div_nonneg hQ hlog4.le]) hlognonneg)
  · have hTupper : T ≤ T₀ := (not_le.mp hlargeT).le
    have hsum : (∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter (fun ρ => ordinateBin ρ = k),
        (zetaMultiplicity ρ : ℝ)) ≤ Q := by
      dsimp [Q]
      exact_mod_cast (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        (zetaSlabCount_mono hσ (by linarith) (by linarith))
    calc _ ≤ Q := hsum
      _ = (Q/Real.log 4)*Real.log 4 := (div_mul_cancel₀ Q hlog4.ne').symm
      _ ≤ (Q/Real.log 4)*Real.log (2*T) := mul_le_mul_of_nonneg_left hloglow (div_nonneg hQ hlog4.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlognonneg

theorem zeta_local_multiplicity_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 3/4 ≤ σ → 2 ≤ T → ∀ k : ℤ,
      (∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter (fun ρ => ordinateBin ρ = k),
        (zetaMultiplicity ρ : ℝ)) ≤ C*Real.log (2*T) :=
  zeta_local_multiplicity_bound_of (r := 3/2) (by norm_num) (by norm_num) (by norm_num)

end MathCollab.Density
