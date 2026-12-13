module
public import ExtendedHB.ActualDensity.Log
public import ExtendedHB.Detector.Cover

/-!
# Removing long detectors on the last curve

Open the short mollifier. Its total length costs much less than the
uniform cancellation on each of the two dyadic pieces of a fibre.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
open MathCollab.Density MathCollab.Density.Stronger
open Filter MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Montgomery.RationalMoment.RightDetector
open Finset TaoTrudgianYang2025

private lemma on_fibres (ρ : ℂ) (X N q : ℝ) (hn : 0 < N) :
    smoothMollifierBlock smoothDyadicWeight ρ X N q =
      ∑ d ∈ Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius d:ℂ) *
        ∑ m ∈ Ioc ⌊N/(2*d)⌋₊ ⌊2*(N/d)⌋₊, fibre ρ N q (d*m) := by
  let S := Ioc ⌊N/2⌋₊ ⌊2*N⌋₊
  have h (n : ℕ) (hn' : n ∈ S) : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (mem_Ioc.mp hn').1)
  have hc (n : ℕ) (hn' : n ∈ S) :
      (n.divisors.filter fun d => d ≤ ⌊X⌋₊) = (Icc 1 ⌊X⌋₊).filter fun d => d ∣ n := by
    ext d
    rw [mem_filter,mem_filter,mem_Icc]
    exact ⟨fun ⟨hd,hh⟩ => ⟨⟨Nat.pos_of_mem_divisors hd,hh⟩,(Nat.mem_divisors.mp hd).1⟩,
      fun ⟨⟨_,hh⟩,hd⟩ => ⟨Nat.mem_divisors.mpr ⟨hd,h n hn'⟩,hh⟩⟩
  rw [smoothMollifierBlock,tsum_eq_sum (s := S)]
  · trans ∑ n ∈ S, ∑ d ∈ Icc 1 ⌊X⌋₊, if d ∣ n then
        (ArithmeticFunction.moebius d:ℂ)*fibre ρ N q n else 0
    · refine sum_congr rfl fun n hn' => ?_
      rw [LSeries.term_of_ne_zero (h n hn'),mollifierDirichletCoeff,mollifierCoefficient,
        hc n hn',Int.cast_sum,fibre,Complex.cpow_neg,div_eq_mul_inv,
        ← sum_filter,← sum_mul]
      ring
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter,← mul_sum]
    congr 1
    symm
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hd0
    have he m : m ∈ Ioc ⌊N/(2*d)⌋₊ ⌊2*(N/d)⌋₊ ↔ d*m ∈ S := by
      simp only [S,mem_Ioc,Nat.floor_lt (by positivity : 0 ≤ N/2),
        Nat.floor_lt (by positivity : 0 ≤ N/(2*d)), Nat.le_floor_iff (by positivity : 0 ≤ 2*N),
        Nat.le_floor_iff (by positivity : 0 ≤ 2*N/d),Nat.cast_mul,div_lt_iff₀ (by positivity : 0 < 2*(d:ℝ)),
        div_lt_iff₀ (by norm_num : (0:ℝ)<2), ← mul_div_assoc, le_div_iff₀ hdp]
      constructor <;> intro h <;> constructor <;> linarith
    refine sum_bij (fun m _ => d*m) (fun m hm => mem_filter.mpr ⟨(he m).mp hm,dvd_mul_right _ _⟩)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd0 h) ?_ (fun _ _ => rfl)
    intro n hn'
    obtain ⟨hn',m,rfl⟩ := mem_filter.mp hn'
    exact ⟨m,(he m).mpr hn',rfl⟩
  intro n hn'
  have hz : smoothDyadicWeight (n/N : ℝ) = 0 := by
    unfold S at hn'
    rw [mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity)] at hn'
    rcases not_and_or.mp hn' with h|h
    · exact smoothDyadicWeight_zero_of_le ((div_le_iff₀ hn).mpr (by linarith))
    · exact smoothDyadicWeight_zero_of_ge ((le_div_iff₀ hn).mpr (by linarith))
  simp [dampedCutoff,hz]

theorem no_long {σ a η : ℝ} (hs : 17/19 ≤ σ) (hs' : σ < 1) (ha : 0 < a)
    (hid : a*(10*σ-7) = 1) (he : 0 < η) (he' : η ≤ 1/100000)
    (hη : 10000*η ≤ a*(1-σ)) (pair : ExponentPair (1/13) (10/13)) :
    Blocks σ a η (3*a/2) := by
  have hu := mul_le_mul_of_nonneg_left hs ha.le
  filter_upwards [fibre_bound hs hs' ha hid he hη pair,
    log_pow_eventually_le_rpow 2 he,log_pow_eventually_le_rpow 1 he,
    (tendsto_rpow_atTop he).eventually_gt_atTop 48,
    eventually_gt_atTop (1:ℝ)] with T hf hlog2 hlog1 h48 hT
  have ht : 0 < T := by linarith
  have hlog := Real.log_pos hT
  rw [pow_one] at hlog1
  have h2 : 2 ≤ T^η := by linarith
  have hπ : 2*Real.pi ≤ T^η := by linarith [Real.pi_lt_four]
  have hY : 0 < T^(3*a/2) := Real.rpow_pos_of_pos ht _
  intro ρ hβ hγ hγ' j hj hb
  by_contra! hl'
  let N := (2:ℝ)^j
  have hn : 0 < N := by unfold N; positivity
  have hN : 2 ≤ N := h2.trans ((Real.rpow_le_rpow_of_exponent_le hT.le
    (by linarith [mul_le_mul_of_nonneg_left hs'.le ha.le])).trans hl'.le)
  have huN : 2*Real.pi*N ≤ T := by
    calc
      _ ≤ T^η*(T^(3*a/2)*T^η) := mul_le_mul hπ ((mem_smoothScaleIndices.mp hj).2.trans
        (mul_le_mul_of_nonneg_left hlog2 hY.le)) hn.le (by positivity)
      _ ≤ T := by
        rw [← Real.rpow_add ht,← Real.rpow_add ht]
        exact Real.rpow_le_self_of_one_le hT.le (by linarith)
  rw [smoothDetectorBlock_eq_smoothMollifierBlock _ hY (by linarith) hN,
    on_fibres ρ _ N _ hn] at hb
  let q := N/T^(3*a/2)
  have hq : 0 ≤ q := by unfold q; positivity
  have hbound (d : ℕ) (hd : d ∈ Icc 1 ⌊T^η⌋₊) :
      ‖(ArithmeticFunction.moebius d:ℂ) * ∑ m ∈ Ioc ⌊N/(2*d)⌋₊ ⌊2*(N/d)⌋₊,
        fibre ρ N q (d*m)‖ ≤ 2*T^(-10*η:ℝ) := by
    obtain ⟨hd1,hd'⟩ := mem_Icc.mp hd
    have hd0 : 0 < d := hd1
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hd0
    have hdT : (d:ℝ) ≤ T^η := (Nat.le_floor_iff (by positivity : 0 ≤ T^η)).mp hd'
    have hml : T^(3*a/4-10*η) ≤ N/(2*d) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ T^(3*a/4-10*η)*(T^η*T^η) := by gcongr
        _ ≤ N := by
          rw [← Real.rpow_add ht,← Real.rpow_add ht]
          exact (Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)).trans hl'.le
    have hm : N/(2*d) ≤ N/d := div_le_div_of_nonneg_left hn.le hdp (by linarith)
    have hu' : 2*Real.pi*(N/d) ≤ T := le_trans (mul_le_mul_of_nonneg_left
      (div_le_self hn.le (by exact_mod_cast hd1)) (by positivity)) huN
    have hlb := hf ρ d N q _ hβ hγ hγ' hd0 hn hq hml
      ((mul_le_mul_of_nonneg_left hm (by positivity)).trans hu')
    have hub := hf ρ d N q _ hβ hγ hγ' hd0 hn hq (hml.trans hm) hu'
    rw [show 2*(N/(2*d)) = N/d by field_simp] at hlb
    have hμ : ‖(ArithmeticFunction.moebius d:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul,← sum_Ioc_consecutive _ (Nat.floor_mono hm)
      (Nat.floor_mono (by linarith [div_pos hn hdp]))]
    refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
    rw [two_mul (T^(-10*η:ℝ))]
    exact (norm_add_le _ _).trans (add_le_add hlb hub)
  have hh := hb.trans ((norm_sum_le _ _).trans (sum_le_sum hbound))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hX : (⌊T^η⌋₊:ℝ) ≤ T^η := Nat.floor_le (by positivity)
  have hlt : (⌊T^η⌋₊:ℝ)*(2*T^(-10*η:ℝ)) < 1/(24*Real.log T) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    calc
      _ = 48*⌊T^η⌋₊*Real.log T*T^(-10*η:ℝ) := by ring
      _ < T^η*T^η*T^η*T^(-10*η:ℝ) := by
        by_cases h0 : 0 < (⌊T^η⌋₊:ℝ)
        · exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h48 h0) hlog) (by gcongr)) (by positivity)
        · simp [le_antisymm (not_lt.mp h0) (by positivity)]; positivity
      _ ≤ 1 := by
        rw [← Real.rpow_add ht,← Real.rpow_add ht,← Real.rpow_add ht]
        exact Real.rpow_le_one_of_one_le_of_nonpos hT.le (by linarith)
  exact hlt.not_ge hh

end Montgomery.RationalMoment.RightDetector
