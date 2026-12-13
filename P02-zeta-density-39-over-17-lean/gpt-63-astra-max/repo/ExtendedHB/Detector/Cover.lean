module
public import ExtendedHB.Detector.Contour
public import MathCollab.Density.Stronger.ShortPoweredHeight
public import MathCollab.Density.Stronger.LongScalarBudget
public import MathCollab.Density.Stronger.PowerScales

/-!
# One detector for both sides of the density curve

`y` sets the length in the contour shift; `a` sets the powered polynomial
window. Keeping these independent lets us use the very same family from
Ingham through the final high-sigma estimate.
-/
@[expose] public section
noncomputable section
open Filter MathCollab.Density MathCollab.Density.Stronger
set_option maxHeartbeats 1600000
namespace Montgomery.RationalMoment.RightDetector

/-- Every relevant block is short. Usually this is automatic by the
cutoff; on the last curve we instead prove cancellation on the long blocks. -/
def Blocks (σ a δ y : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, σ ≤ ρ.re → T ≤ ρ.im → ρ.im ≤ 2*T →
    ∀ j ∈ smoothScaleIndices (T^y*(Real.log T)^2),
    1/(24*Real.log T) ≤ ‖smoothDetectorBlock ρ (T^δ) (T^y) j‖ → (2:ℝ)^j ≤ T^(3*a/4)

theorem blocks_of_cutoff {σ a δ y : ℝ} (h : y < 3*a/4) : Blocks σ a δ y := by
  filter_upwards [log_pow_eventually_le_rpow 2 (sub_pos.mpr h),eventually_gt_atTop (0:ℝ)] with T hlog ht
  intro _ _ _ _ j hj _
  exact (mem_smoothScaleIndices.mp hj).2.trans
    ((mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ T^y)).trans_eq
      (by rw [← Real.rpow_add ht,add_sub_cancel]))

private theorem dichotomy {σ y δ : ℝ} (hs : 1/2 < σ) (hy : 0 < y) (hy' : y ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ zetaZeroFinset σ T (2*T),
      T^(y*(σ-1/2)-δ) ≤ weightedCriticalMean 128 ρ.im ∨ 1/2 ≤ ‖detectorTail ρ (T^δ) (T^y)‖ := by
  obtain ⟨C,hC,h⟩ := left_line hs (by norm_num : 3 ≤ 128)
  filter_upwards [residue_small,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop hy).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (half_pos hd)).eventually_ge_atTop (8*C)] with T hr hT h4 hc
  have ht : 0 < T := by linarith
  have hx := Real.one_le_rpow hT hd.le
  have hY : 1 ≤ T^y := by linarith
  intro ρ hρ
  obtain ⟨⟨hz,_,hu⟩,hβ,hγ,hγ'⟩ := mem_zetaZeroFinset.mp hρ
  obtain ⟨hi,hb⟩ := h ρ (T^δ) (T^y) hβ hu.le (by positivity) (by positivity)
  refine or_iff_not_imp_left.mpr fun hl => ?_
  have he : ‖detectorIntegral ρ (T^δ) (T^y)‖ ≤ 1/8 := by
    have hm := weightedCriticalMean_nonneg 128 ρ.im
    refine hb.trans ?_
    calc
      _ ≤ C*Real.sqrt (T^δ)*(T^y)^(1/2-σ)*T^(y*(σ-1/2)-δ) := by gcongr <;> linarith
      _ = C/T^(δ/2) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,← Real.rpow_mul ht.le,
          mul_assoc,mul_assoc,← Real.rpow_add ht,← Real.rpow_add ht,div_eq_mul_inv C,← Real.rpow_neg ht.le]
        congr 2; ring
      _ ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hi' := abs_of_pos (ht.trans_le hγ)
  have hr' := hr ρ _ _ (by linarith) hu.le (by rwa [hi']) (by rwa [hi']) (by positivity)
    (Real.rpow_le_self_of_one_le hT hd') hY (Real.rpow_le_self_of_one_le hT hy')
  have hid := (detectorTail_decomposition hx (by positivity : 0<T^y) (by linarith : 0 ≤ ρ.re)).trans
    (shifted hY (by linarith) hu hz hi)
  have hn := norm_sub_le (detectorResidue ρ (T^δ) (T^y)+detectorIntegral ρ (T^δ) (T^y))
    (detectorTail ρ (T^δ) (T^y))
  rw [← hid,add_sub_cancel_right,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hid] at hn
  have hle : -(1:ℝ)/4 ≤ -1/T^y := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith [Real.add_one_le_exp (-1/T^y),norm_add_le (detectorResidue ρ (T^δ) (T^y))
    (detectorIntegral ρ (T^δ) (T^y))]

abbrev Index := ℤ × ℕ × ℕ × ℕ × ℕ

def Detected (σ a η T : ℝ) (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : Prop :=
  T^a ≤ (N:ℝ) ∧ (N:ℝ) ≤ T^(3*a/2+η) ∧ (∀ n, ‖b n‖ ≤ 1) ∧
  (N:ℝ)^σ*T^(-2*η) ≤ ‖detectingPolynomial N b t‖

theorem cover {σ a δ y η : ℝ} (hs : 1/2 < σ) (hu : σ < 1) (ha : 0 < a) (ha' : a < 1)
    (hy : 0 < y) (hy' : y ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < η) (hw : Blocks σ a δ y) :
    ∀ᶠ T : ℝ in atTop, ∃ (J : Finset Index) (N : Index → ℕ) (b : Index → ℕ → ℂ),
      (J.card:ℝ) ≤ T^η ∧ ∀ ρ ∈ zetaZeroFinset σ T (2*T),
      T^(y*(σ-1/2)-δ) ≤ weightedCriticalMean 128 ρ.im ∨ ∃ i ∈ J, Detected σ a η T (N i) (b i) ρ.im := by
  let K := ⌈2*a/δ⌉₊
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 16,
    log_sq_eventually_le_height,dichotomy hs hy hy' hd hd',hw,
    shortTaylor_cutoff_error_eventually,short_scale_bounded_power ha hd,
    exists_normalizedSmoothPowered_height he K,normalizedSmoothPoweredCoefficient_eventually he K,
    (tendsto_rpow_atTop he).eventually_ge_atTop ((2:ℝ)^K),
    (tendsto_rpow_atTop (show 0 < 2-3*a/2 by linarith)).eventually_ge_atTop ((2:ℝ)^K),
    log_pow_eventually_le_rpow 2 (half_pos he),
    (tendsto_rpow_atTop (half_pos he)).eventually_ge_atTop (144*((K:ℝ)+1)*K)]
    with T h4 hlog hsq hz hB hsmall hp hh hn h2 hc hlog' hcost
  obtain ⟨hT,hL,he'⟩ := hsmall
  have ht : 0 < T := by linarith
  have hy1 := Real.one_le_rpow hT hy.le
  have hyT := Real.rpow_le_self_of_one_le hT hy'
  have hR : 1 ≤ T^y*(Real.log T)^2 := by nlinarith
  have huR : T^y*(Real.log T)^2 ≤ T^2 := by nlinarith
  let S := smoothScaleIndices (T^y*(Real.log T)^2)
  have hs' : (S.card:ℝ) ≤ 6*Real.log T := smoothScaleIndices_card_le_log hT hL hR huR
  let J := S ×ˢ (Finset.range 2 ×ˢ (Finset.range (detectorTaylorCutoff T+1) ×ˢ
    (Finset.range (K+1) ×ˢ Finset.range K)))
  refine ⟨J, fun (j,e,_,k,l) => 2^l*(smoothHalfScale j e)^k,
    fun (j,e,r,k,_) => normalizedSmoothPoweredCoefficient η T (T^δ) (T^y) j e r k,?_,?_⟩
  · simp only [J,Finset.card_product,Finset.card_range,Nat.cast_mul]
    calc
      _ ≤ (6*Real.log T)*(2*(12*Real.log T*(((K:ℝ)+1)*K))) := by
        have := detectorTaylorCutoff_le_log hL
        push_cast at *; gcongr
      _ = (144*((K:ℝ)+1)*K)*(Real.log T)^2 := by ring
      _ ≤ T^(η/2)*T^(η/2) := by gcongr
      _ = _ := by rw [← Real.rpow_add ht,add_halves]
  intro ρ hρ
  rcases hz ρ hρ with hm|hm
  · exact Or.inl hm
  right
  obtain ⟨⟨_,_,hu'⟩,hβ,hγ,hγ'⟩ := mem_zetaZeroFinset.mp hρ
  have hβ0 : 0 ≤ ρ.re := by linarith
  have hr := smoothDetectorBlock_scale_tail_le_two_rpow hT hlog (by positivity)
    (Real.rpow_le_self_of_one_le hT hd') hy1 hyT hβ0
  have hrs : 2*T^(-2:ℝ) ≤ (1/2:ℝ)/2 := by
    rw [Real.rpow_neg ht.le,Real.rpow_two,← div_eq_mul_inv,div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨j,hj,hx,hj'⟩ := exists_smoothDetectorBlock (by positivity) hβ0 hR (by norm_num) hm (hr.trans hrs)
  have hS : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr (smoothScaleIndices_nonempty hR)
  have hlarge : 1/(24*Real.log T) ≤ ‖smoothDetectorBlock ρ (T^δ) (T^y) j‖ :=
    le_trans ((div_le_div_iff₀ (by positivity) (by positivity : 0<2*(S.card:ℝ))).mpr (by linarith)) hj'
  obtain ⟨hj0,e,hej,r,hrj,hh'⟩ := exists_smoothBlock_Taylor_member (by positivity) hT (by positivity)
    hβ0 hu'.le ((mem_smoothScaleIndices.mp hj).2.trans huR) (by convert he' using 1; ring) hlarge
  have hM := smoothHalfScale_bounds hj0 (Finset.mem_range.mp hej)
  have hm0 : 0 ≤ (smoothHalfScale j e : ℝ) := by positivity
  obtain ⟨k,hk,hk',hkl,hku⟩ := hp (smoothHalfScale j e) (by linarith)
    (hM.2.trans (hB ρ hβ hγ hγ' j hj hlarge))
  have hmβ := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (smoothHalfScale j e:ℝ) by exact_mod_cast smoothHalfScale_pos j e) hβ
  rw [show 8*(24*Real.log T) = 192*Real.log T by ring] at hh'
  obtain ⟨l,hl,hv⟩ := hh σ _ _ ρ.im j e r k hu.le hk hk'
    ((div_le_div_of_nonneg_right hmβ (by positivity)).trans hh')
  have hl' := Finset.mem_range.mp hl
  have hb := bounded_power_piece_scales hm0 hk' hl' hkl hku
  have hK : k ≤ K := hk'
  refine ⟨(j,e,r,k,l), Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨hej,
    Finset.mem_product.mpr ⟨hrj,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hK),
    Finset.mem_range.mpr (hl'.trans_le hK)⟩⟩⟩⟩, ?_,?_,?_,hv⟩
  · simpa using hb.1
  · push_cast
    exact hb.2.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
      (by rw [← Real.rpow_add ht,add_comm]))
  · refine hn _ _ j e r k (by positivity) hK ((bounded_power_support_scale hm0 hK hku).trans ?_)
    apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← Real.rpow_add ht,sub_add_cancel,Real.rpow_two]
end Montgomery.RationalMoment.RightDetector
