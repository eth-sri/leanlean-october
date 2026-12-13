module
public import MathCollab.Density.ZetaJensenInputs
public import MathCollab.Density.ZeroSeparation
public import MathCollab.Density.Stronger.LongScalarBudget
public import MathCollab.Density.DensityDyadicSummation

/- Jensen argument adapted from Scott McColm's ExtractSeparated (MIT).
The inner radius 13/8 covers each unit bin all the way to Re = 1/2. -/
@[expose] public section
noncomputable section
open Filter MathCollab.Density MathCollab.Density.Stronger MathCollab.Density.ZetaGrowth
namespace Montgomery.RationalMoment.RightDetector

set_option maxHeartbeats 800000 in
private theorem bin_bound {σ T : ℝ} (hs : 1/2 ≤ σ) (ht : 200 ≤ T) (z : ℤ) :
    (∑ ρ ∈ zetaZeroFinset σ T (2*T) with ordinateBin ρ = z,(zetaMultiplicity ρ:ℝ)) ≤
      (4*Real.log T)/Real.log ((7/4)/(13/8)) := by
  let S := (zetaZeroFinset σ T (2*T)).filter fun ρ => ordinateBin ρ = z
  have hd : 0 < Real.log ((7/4)/(13/8)) := Real.log_pos (by norm_num)
  have hp : 0 < T := by linarith
  have hl := Real.log_nonneg (show 1 ≤ T by linarith)
  change (∑ ρ ∈ S,_) ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨ρ,hρ⟩
  · rw [he,Finset.sum_empty]; positivity
  have hx {ρ : ℂ} (h : ρ ∈ S) := And.intro
    (mem_zetaZeroFinset.mp (Finset.mem_filter.mp h).1)
    (ordinateBin_eq_iff.mp (Finset.mem_filter.mp h).2)
  obtain ⟨⟨_,_,h₁,h₂⟩,h₃,h₄⟩ := hx hρ
  have hz : (z:ℝ) ∈ Set.Icc (T-1) (2*T) := ⟨by linarith,by linarith⟩
  let c : ℂ := 2+Complex.I*(((z:ℝ)+1/2:ℝ):ℂ)
  have ha : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c (7/4)) := by
    apply analyticOn_riemannZeta.mono
    intro w hw h
    change w = 1 at h
    subst w
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    have hi := (Complex.abs_im_le_norm (1-c)).trans hw
    simp [c,abs_le] at hi
    linarith
  have hc : 0.6 ≤ ‖riemannZeta c‖ := by simpa [c] using euler_product_lower_bound_2 (z:ℝ)
  have hn := norm_pos_iff.mp (show 0 < ‖riemannZeta c‖ by linarith)
  have hi := ha.mono (Metric.closedBall_subset_closedBall (by norm_num : (13/8:ℝ) ≤ 7/4))
  have hS := finset_analyticOrderNatAt_le_finsum_divisor hi (isCompact_closedBall _ _)
    (convex_closedBall ..).isPreconnected (Metric.mem_closedBall_self (by norm_num))
    (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hn)]; simp) S (by
      intro w hw
      obtain ⟨⟨⟨_,_,hu⟩,hx',_,_⟩,hy,hy'⟩ := hx hw
      rw [Metric.mem_closedBall,dist_eq_norm,mul_self_le_mul_self_iff (norm_nonneg _) (by norm_num),
        Complex.norm_mul_self_eq_normSq,Complex.normSq_apply]
      simp [c]
      nlinarith [mul_nonneg (show 0 ≤ w.re-1/2 by linarith) (show 0 ≤ 1-w.re by linarith),
        mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'.le)])
  have hm : 1 ≤ 100*T^(3:ℝ) := by norm_num; nlinarith [show 1 ≤ T^3 from one_le_pow₀ (by linarith)]
  have ha' : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |(7/4:ℝ)|) := by rw [abs_of_pos (by norm_num : (0:ℝ)<7/4)]; exact ha
  have hj := ha'.sum_divisor_le (r := 13/8) (R := 7/4) (by norm_num) (by norm_num) hm hn (by
    intro w hw
    exact zeta_jensen_sphere_bound T z (by linarith) hz w (by simpa [c,abs_of_pos (by norm_num : (0:ℝ)<7/4)] using hw))
  rw [abs_of_pos (by norm_num : (0:ℝ)<13/8)] at hj
  rw [← Nat.cast_sum]
  refine hS.trans (hj.trans (div_le_div_of_nonneg_right ?_ hd.le))
  rw [show 4*Real.log T = Real.log (T^(4:ℕ)) by rw [Real.log_pow]; norm_num]
  have hc' := norm_pos_iff.mpr hn
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hc']
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show 100 ≤ T*‖riemannZeta c‖ by nlinarith)
    (show 0 ≤ T^3 by positivity)]

theorem representatives {σ η : ℝ} (hs : 1/2 ≤ σ) (he : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∃ W : Finset ℝ, oneSeparated W ∧ (∀ t ∈ W, t ∈ Set.Icc T (T+T)) ∧
      (∀ t ∈ W, ∃ ρ ∈ zetaZeroFinset σ T (2*T), ρ.im = t) ∧
      (zetaSlabCount σ T (2*T):ℝ) ≤ T^η*W.card := by
  let D := Real.log ((7/4)/(13/8))
  have hd : 0 < D := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (200:ℝ),log_pow_eventually_le_rpow 1 (half_pos he),
    (tendsto_rpow_atTop (half_pos he)).eventually_ge_atTop (8/D)] with T ht hl hc
  have hp : 0 < T := by linarith
  have hh := Real.log_nonneg (show 1 ≤ T by linarith)
  rw [pow_one] at hl
  obtain ⟨R,hR,hcard,hsep,h⟩ := zetaSlab_separated_representatives σ _ _
    (by positivity : 0 ≤ (4*Real.log T)/D) (bin_bound hs ht)
  refine ⟨R.image Complex.im,hsep,?_,fun t ht => ?_,h.trans ?_⟩
  · intro t ht
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨_,_,h₁,h₂⟩ := mem_zetaZeroFinset.mp (hR hρ)
    exact ⟨h₁,by linarith⟩
  · obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨ρ,hR hρ,rfl⟩
  · rw [hcard,show 2*(4*Real.log T/D) = 8/D*Real.log T by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul hc hl hh (by positivity)).trans_eq
      (by rw [← Real.rpow_add hp,add_halves])) (by positivity)

theorem half_density {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount (1/2) T:ℝ) ≤ C*T^(1+ε) := by
  apply zetaDensity_bound_of_eventual_slabs (by positivity : 0 < 1+ε) (by norm_num : (0:ℝ)<3)
  filter_upwards [representatives le_rfl he,eventually_ge_atTop (1:ℝ)] with T hh ht
  obtain ⟨W,hW,hl,_,h⟩ := hh
  have hp : 0 < T := by linarith
  have hw : W.card ≤ ⌊T+T⌋₊+1 := by
    rw [← Finset.card_range (⌊T+T⌋₊+1)]
    refine Finset.card_le_card_of_injOn (fun t : ℝ => ⌊t⌋₊) (fun t hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hl t hm).2))) ?_
    intro t hm u hn eq
    by_contra ne
    have h₁ := Nat.floor_le (hp.le.trans (hl t hm).1)
    have h₂ := Nat.lt_floor_add_one t
    change ⌊t⌋₊ = ⌊u⌋₊ at eq
    rw [eq] at h₁ h₂
    exact (hW t hm u hn ne).not_gt (abs_lt.mpr (by
      constructor <;> linarith [Nat.floor_le (hp.le.trans (hl u hn).1),Nat.lt_floor_add_one u]))
  refine h.trans ((mul_le_mul_of_nonneg_left (show (W.card:ℝ) ≤ 3*T by
    have := (Nat.cast_le (α := ℝ)).mpr hw
    push_cast at this
    linarith [Nat.floor_le (show 0 ≤ T+T by positivity)]) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hp,Real.rpow_one]; ring
end Montgomery.RationalMoment.RightDetector
