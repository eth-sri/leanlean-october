module
public import Averaged.Clusters
public import LaterPairs.PhysicalSharpActualDensity
public import TraceAlternatives.UniversalPolynomialCount
public import QuadraticPolynomialCount

/-! The universal reflected trace suffices from the start of the
third dashed segment, including all the high-sigma trace windows.
Its fifteen inequalities reduce to two supporting lines. -/
@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
open Filter MathCollab.Density TaoTrudgianYang2025
namespace Montgomery.RationalMoment.RightDetector.Physical

private theorem universal {σ a η : ℝ} (hl : 163/198 ≤ σ) (hu : σ < 1) (ha : a < 2/3)
    (h₁ : 18 ≤ a*(73*σ-29)) (h₂ : 2 ≤ a*(σ+3))
    (he : 0 < η) (hs : η ≤ 1/1800) (he' : η ≤ (1-3*a/2)/2) :
    PolyBound σ a η (3*a*(1-σ)+144*η) := by
  have hap : 0 < a := pos_of_mul_pos_left (show 0 < a*(σ+3) by linarith) (by linarith)
  have h := mul_le_mul_of_nonneg_left hl hap.le
  have h' := mul_lt_mul_of_pos_left hu hap
  have hb : ∀ x : ℝ, a ≤ x → ∀ j i, 0 ≤ universalTraceEnergyMargin σ a x j i := by
    intro x hx j i
    have := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx)
    fin_cases j <;> fin_cases i <;>
      norm_num [universalTraceEnergyMargin,universalTraceA,universalTraceB,universalTraceG,
        universalTraceD,gmEnergyU,gmEnergyV,gmEnergyW,gmEnergyR] <;> linarith
  obtain ⟨C,T₀,hC,_,hf⟩ := universal_polynomial_count_loss (by linarith) hu (by linarith) ha he hs he' hb
    (fun x hx => by unfold universalLowMargin; linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx)])
  refine poly_of_bounded hC ?_
  filter_upwards [eventually_ge_atTop T₀] with T h N
  exact hf T T N h

theorem upper_line {σ ε N D k l : ℝ} (hp : ExponentPair k l) (hk : 0 < k)
    (hl : 7/9 ≤ σ) (hu : σ < 1) (hε : 0 < ε) (hN : 0 < N) (hD : 0 < D)
    (checks : ∀ a : ℝ, 0 < a → 3*a*D = N → a < 2/3 ∧
      1+l/k-(4+(2+4*l)/k)*((3*a/4)*(σ-1/2)) ≤ 3*a*(1-σ) ∧
      ((2 ≤ a*(3*σ+1) ∧ 1 ≤ a*(11*σ-7)) ∨
        (163/198 ≤ σ ∧ 18 ≤ a*(73*σ-29) ∧ 2 ≤ a*(σ+3)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(N*(1-σ)/D+ε) := by
  let a := N/(3*D)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ha',hsecond,hw⟩ := checks a ha (by unfold a; field_simp)
  have hs := mul_le_mul_of_nonneg_left hl ha.le
  have ht := mul_lt_mul_of_pos_left hu ha
  have hσ : 3/4 < σ := by linarith
  rw [show N*(1-σ)/D = 3*a*(1-σ) by unfold a; field_simp]
  rcases hw with ⟨h₁,h₂⟩|⟨hl',h₁,h₂⟩
  · refine density_of_pair_window hp hk ⟨hσ,hu,ha,ha',by linarith⟩ (m := 51) (by norm_num)
      ?_ (by linarith) hsecond hε
    intro η he _ he' hg
    obtain ⟨C,hC,hf⟩ := quadratic_polynomial_count_loss
      ⟨hσ,hu,by linarith,ha',h₁,h₂⟩ he he' hg
    refine poly_of_bounded hC ?_
    filter_upwards [hf] with T h N
    exact h N T
  · have := mul_le_mul_of_nonneg_left hl' ha.le
    exact density_of_pair_window hp hk ⟨hσ,hu,ha,ha',by linarith⟩ (m := 144) (by norm_num)
      (fun _ he hs he' _ => universal hl' hu ha' h₁ h₂ he hs he') (by linarith) hsecond hε

/-- The last six sharp windows use a mean row estimate instead of a worst-case exponent pair. -/
theorem averaged_line {σ ε N D : ℝ} (hl : 163/198 ≤ σ) (hu : σ ≤ 7/8) (hε : 0 < ε)
    (hN : 0 < N) (hD : 0 < D)
    (checks : ∀ a : ℝ, 0 < a → 3*a*D = N → 18 ≤ a*(73*σ-29) ∧ 2 ≤ a*(σ+3) ∧
      ∀ g, 3*a/2*(σ-1/2)-0.0000001 ≤ g → g ≤ 3*a/2*(σ-1/2) → Averaged.Profile (1-3*a/2) g) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(N*(1-σ)/D+ε) := by
  let a := N/(3*D)
  let η := min (ε/200) 0.00000002
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨h₁,h₂,hg⟩ := checks a ha (by unfold a; field_simp)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 0.00000002 := min_le_right _ _
  have heε : η ≤ ε/200 := min_le_left _ _
  have h := hg (3*a/2*(σ-1/2)-4*η) (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left hu ha.le
  have ha' := h.d0
  rw [show N*(1-σ)/D = 3*a*(1-σ) by unfold a; field_simp]
  refine density (by linarith) (by linarith) ha (by linarith) (y := 3*a/4-η) (by linarith)
    (by linarith) he (by linarith) he (blocks_of_cutoff (by linarith))
    (universal hl (by linarith) (by linarith) h₁ h₂ he (by linarith) (by linarith))
    (Averaged.mean_profile h (by linarith [mul_le_mul_of_nonneg_left hu he.le])
      (p := 3*a*(1-σ)+9*η) (by linarith)) (by linarith) (by linarith) (by linarith)

end Montgomery.RationalMoment.RightDetector.Physical
