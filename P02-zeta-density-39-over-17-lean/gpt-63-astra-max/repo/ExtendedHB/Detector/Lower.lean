module
public import ExtendedHB.Detector.Moments
public import GuthMaynard.Improvement.SeparatedSecondMoment
public import GuthMaynard.Improvement.MiddleLargeValues

/-! Below 3/4, both the contour estimate and the top end of the
polynomial range are classical. Only values below the second-moment
line need the shorter-polynomial estimates. Work in log coordinates,
so every power budget becomes a linear inequality. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open MathCollab.Density MathCollab.Density.Stronger GuthMaynard.Improvement
open Filter Finset
namespace Montgomery.RationalMoment.RightDetector

def LowerPoly (σ a p : ℝ) : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ, 2 ≤ T → 2 ≤ T^x → a ≤ x → p < 1+x*(1-2*σ) →
    ∀ b : ℕ → ℂ, (∀ n ∈ sourceRatioIndices (T^x), ‖b n‖ ≤ 1) → ∀ W : Finset ℝ,
    (∀ t ∈ W, t ∈ Set.Icc T (T+T)) → oneSeparated W →
    (∀ t ∈ W, T^(x*σ-2*δ) ≤ ‖boundedPolynomial (T^x) b t‖) →
    (W.card:ℝ) ≤ C*T^(p+18*δ)

theorem middle_density {σ a p ε : ℝ} (hs : 1/2 < σ) (hu : σ < 1) (ha : 2/3 ≤ a) (ha' : a < 1)
    (hp : p = 3*a*(1-σ)) (hε : 0 < ε) (poly : LowerPoly σ a p) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(p+ε) := by
  apply lower_density hs hu ha ha' hp hε (m := 18) (by norm_num)
  intro δ hd hd'
  obtain ⟨C,hC,h⟩ := poly δ hd
  refine poly_of_bounded (by positivity : 0 < C+204) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ),log_pow_eventually_le_rpow 1 (half_pos hd),
    (tendsto_rpow_atTop (half_pos hd)).eventually_ge_atTop 3,
    (tendsto_rpow_atTop (show 0 < a by linarith)).eventually_ge_atTop 2] with T ht hl h3 ht' N hlo hhi
  have hT : 1 < T := by linarith
  have ht0 : 0 < T := by linarith
  obtain ⟨x,rfl⟩ : ∃ x : ℝ, N = T^x :=
    ⟨Real.logb T N,(Real.rpow_logb ht0 (by linarith) (by linarith)).symm⟩
  have hn := ht'.trans hlo
  rw [Real.rpow_le_rpow_left_iff hT] at hlo hhi
  intro b hb W hW hw hg
  rw [← Real.rpow_mul ht0.le,← Real.rpow_add ht0,
    show x*σ+-2*δ = x*σ-2*δ by ring] at hg
  by_cases hx : p < 1+x*(1-2*σ)
  · exact (h T x ht hn hlo hx b hb W hW hw hg).trans (by gcongr; linarith)
  have hlog : Real.log (2*T^x) ≤ T^δ := by
    rw [pow_one] at hl
    calc
      _ ≤ Real.log (T^3) := Real.log_le_log (by positivity) (by
        rw [pow_succ, mul_comm _ T, ← Real.rpow_ofNat T 2]
        gcongr <;> linarith)
      _ = 3*Real.log T := by rw [Real.log_pow]; norm_num
      _ ≤ T^(δ/2)*T^(δ/2) := by gcongr; exact Real.log_nonneg hT.le
      _ = _ := by rw [← Real.rpow_add ht0,add_halves]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (Real.rpow_pos_of_pos ht0 (x*σ-2*δ)))
  calc
    _ = ∑ _t ∈ W, (T^(x*σ-2*δ))^2 := by simp
    _ ≤ ∑ t ∈ W, ‖boundedPolynomial (T^x) b t‖^2 := sum_le_sum fun t ht => by gcongr; exact hg t ht
    _ ≤ _ := separated_second_moment hn ht0.le b hb W hW hw
    _ ≤ 102*T^x*(T^((1:ℝ))+T^x*T^δ) := by rw [Real.rpow_one]; gcongr
    _ ≤ 204*T^(p+18*δ)*(T^(x*σ-2*δ))^2 := by
      rw [mul_add,show (204:ℝ) = 102+102 by norm_num,add_mul,add_mul]
      have := mul_le_mul_of_nonneg_right hhi (sub_pos.mpr hu).le
      have := mul_pos hd (show 0 < σ by linarith)
      apply add_le_add <;> simp only [mul_assoc,← Real.rpow_mul_natCast ht0.le,
        ← Real.rpow_add ht0,Nat.cast_ofNat] <;> gcongr _ * T ^ ?_ <;> linarith
    _ ≤ _ := by gcongr; linarith
end Montgomery.RationalMoment.RightDetector

namespace GuthMaynard.Improvement
open Montgomery.RationalMoment.RightDetector

theorem ingham_lower_density (σ : ℝ) (hs : 1/2 ≤ σ) (hu : σ ≤ 9/13) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(3*(1-σ)/(2-σ)+ε) := by
  rcases hs.eq_or_lt with rfl|hl
  · norm_num; exact half_density he
  let a := 1/(2-σ)
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have h : a*(2-σ) = 1 := one_div_mul_cancel (by linarith)
  have := mul_le_mul_of_nonneg_left hu ha.le
  have := mul_lt_mul_of_pos_left hl ha
  refine middle_density (p := 3*(1-σ)/(2-σ)) hl (by linarith) (a := a) (by linarith) (by linarith)
    (by unfold a; ring) he ?_
  intro δ _
  refine ⟨1,one_pos,?_⟩
  intro T x _ _ hx hp
  rw [show 3*(1-σ)/(2-σ) = 3*a*(1-σ) by unfold a; ring] at hp
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ 2*σ-1 by linarith)]

theorem short_density {σ ε : ℝ} (hs : 9/13 ≤ σ) (hu : σ ≤ 5/7) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T:ℝ) ≤ C*T^(18*(1-σ)/(7*σ+3)+ε) := by
  let a := 6/(7*σ+3)
  have ha : 0 < a := div_pos (by norm_num) (by linarith)
  have h : a*(7*σ+3) = 6 := div_mul_cancel₀ _ (by linarith)
  have hl := mul_le_mul_of_nonneg_left hs ha.le
  have hr := mul_le_mul_of_nonneg_left hu ha.le
  have ha' : 3/4 ≤ a := by linarith
  let p := 3*a*(1-σ)
  rw [show 18*(1-σ)/(7*σ+3) = p by unfold p a; ring]
  refine middle_density (σ := σ) (p := p) (by linarith) (by linarith) (by linarith : 2/3 ≤ a) (by linarith) rfl he ?_
  intro δ hd
  obtain ⟨C,hC,hf⟩ := middle_range_large_values δ hd
  refine ⟨2*C,by positivity,?_⟩
  intro T x ht hn hx hp b hb W hW hw hg
  have hT : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hm : 11/6-5*σ/3 ≤ p := by
    unfold p
    linarith only [hu,h,mul_nonpos_of_nonpos_of_nonneg (show σ-5/7 ≤ 0 by linarith) (sub_nonneg.mpr ha')]
  have hhi : x ≤ 5/6 := by
    by_contra! hu'
    linarith [mul_pos (sub_pos.mpr hu') (show 0 < 2*σ-1 by linarith)]
  have h1 : (T^x)^(6/5:ℝ) ≤ T := by
    rw [← Real.rpow_mul ht0.le]; exact Real.rpow_le_self_of_one_le hT (by linarith)
  have h2 : T ≤ (T^x)^(5/3:ℝ) := by
    rw [← Real.rpow_mul ht0.le]; exact Real.self_le_rpow_of_one_le hT (by linarith)
  refine (hf _ _ _ T b W hn h1 h2 (by positivity) hb hW hw hg).trans ?_
  rw [mul_add,show 2*C = C+C by ring,add_mul]
  have h3 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*σ-18/7 by linarith)
  have h4 := mul_le_mul_of_nonneg_right hhi hd.le
  have h5 := mul_le_mul_of_nonneg_right hs (show 0 ≤ x by linarith)
  unfold p
  apply add_le_add <;> simp only [mul_assoc,← Real.rpow_mul_natCast ht0.le,
    ← Real.rpow_mul ht0.le,← Real.rpow_add ht0,← Real.rpow_sub ht0,Nat.cast_ofNat] <;> gcongr _ * T ^ ?_ <;> linarith
end GuthMaynard.Improvement
