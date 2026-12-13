module
public import MathCollab.Density.Stronger.SmoothDetector
public import MathCollab.Density.DetectorBlockExpansion
public import GuthMaynard.WeylZeta
public import Expdb.ExponentialSums.LogPhase
public import TaoTrudgianYang2025.ExponentPair

/-!
# Cancellation on a long smooth block

In the actual detector the coefficients are a short Möbius convolution.
On each fibre the phase is exactly logarithmic. The dyadic partition is
a *difference of monotone cutoffs*, so the ordinary prefix version of the
exponent-pair estimate suffices, uniformly even in the damping parameter.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
open MathCollab.Density MathCollab.Density.Stronger
open Filter MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Montgomery.RationalMoment.RightDetector
open Finset Expdb TaoTrudgianYang2025

def fibre (ρ : ℂ) (N q : ℝ) (n : ℕ) : ℂ :=
  (n:ℂ)^(-ρ) * (dampedCutoff smoothDyadicWeight q (n/N : ℝ) : ℂ)

private lemma char_eq {t M d : ℝ} (hM : 0 < M) (hd : 0 < d) (n : ℕ) (hn : 0 < (n:ℝ)) :
    dirichletPhase (d*n) (-t) = dirichletPhase (d*M) (-t)*
      conj (oscillatory Real.log (t/(2*Real.pi)) M n) := by
  have h : conj (oscillatory Real.log (t/(2*Real.pi)) M n) =
      dirichletPhase (n/M : ℝ) (-t) := by
    rw [dirichletPhase,oscillatory,Real.fourierChar_apply,← Complex.exp_conj,
      ← mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)*Real.pi ≠ 0)]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,Complex.ofReal_neg]
    ring
  rw [h,← dirichletPhase_mul (by positivity) (by positivity),mul_assoc,
    mul_div_cancel₀ _ hM.ne']

private lemma log_phase {δ : ℝ} (hd : 0 < δ) (P : ℕ) :
    IsApproximateModelPhaseFunction Real.log 1 P δ := by
  refine ⟨isModelPhaseFunction_log.1 0,fun p _ u => ?_⟩
  simpa only [modelPhaseErrorAt,iteratedDerivWithin_log_eq_rpow_neg_one,sub_self,norm_zero]
    using hd.le

private def step (ρ : ℂ) (N q c : ℝ) (n : ℕ) :=
  (n:ℂ)^(-ρ)*((dyadicStep (c*(n/N : ℝ))*Real.exp (-q*(n/N : ℝ)):ℝ):ℂ)

private lemma step_bound {ρ : ℂ} {d : ℕ} {σ M N q c B : ℝ}
    (hd : 0 < d) (hm : 1 ≤ M) (hn : 0 < N) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hs : 0 ≤ σ) (hr : σ ≤ ρ.re) (hb : 0 ≤ B)
    (hu : ∀ A b : ℕ, M ≤ A → (b:ℝ) ≤ 2*M →
      ‖exponentialSumAt Real.log (ρ.im/(2*Real.pi)) M A b‖ ≤ B) :
    ‖∑ m ∈ Ioc ⌊M⌋₊ ⌊2*M⌋₊, step ρ N q c (d*m)‖ ≤ M^(-σ)*B := by
  let A := ⌊M⌋₊+1
  let L := ⌊2*M⌋₊+1-A
  let w (i : ℕ) := ((d:ℝ)*(A+i:ℕ))
  let f (i : ℕ) := (w i)^(-ρ.re)*dyadicStep (c*(w i/N))*Real.exp (-q*(w i/N))
  let g (i : ℕ) := dirichletPhase (w i) (-ρ.im)
  have ha : M < (A:ℝ) := by simpa [A] using Nat.lt_floor_add_one M
  have hw (i) : M ≤ w i := by
    dsimp [w]; push_cast
    exact le_trans (by linarith [(Nat.cast_nonneg (α := ℝ) i)] : M ≤ A+(i:ℝ))
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd))
  have hp (i) : 0 < w i := lt_of_lt_of_le (by linarith) (hw i)
  have he (i : ℕ) : step ρ N q c (d*(A+i)) = f i • g i := by
    have hh := cpow_neg_eq_real_phase (hp i) ρ
    rw [show ((w i):ℂ) = ((d*(A+i):ℕ):ℂ) by simp [w]] at hh
    rw [step,hh,Complex.real_smul]
    simp only [g,f,w,Nat.cast_mul,Complex.ofReal_mul]; ring
  rw [← Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sum_range]
  change ‖∑ i ∈ range L, step ρ N q c (d*(A+i))‖ ≤ _
  simp_rw [he]
  rcases eq_or_ne L 0 with h | h
  · rw [h,sum_range_zero,norm_zero]; positivity
  apply (RiemannZeta.GuthMaynard.norm_weighted_sum_le_of_antitone f g L B (Nat.pos_of_ne_zero h)
    ?_ ?_ ?_).trans
  · apply mul_le_mul_of_nonneg_right _ hb
    have hx := Real.rpow_le_rpow_of_nonpos (show 0 < M by linarith) (hw 0) (show -ρ.re ≤ 0 by linarith)
    have hy := Real.rpow_le_rpow_of_exponent_le hm (neg_le_neg hr)
    unfold f
    have hh := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (div_nonneg (hp 0).le hn.le))
    exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (dyadicStep_bounds _).1) hh).trans
      ((mul_le_of_le_one_right (by positivity) (dyadicStep_bounds _).2).trans (hx.trans hy))
  · intro i _
    unfold f
    exact mul_nonneg (mul_nonneg (by positivity) (dyadicStep_bounds _).1) (Real.exp_pos _).le
  · intro i _
    have h : w i ≤ w (i+1) := by unfold w; gcongr; omega
    have h' := div_le_div_of_nonneg_right h hn.le
    exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_nonpos (hp i) h (by linarith : -ρ.re ≤ 0))
      (dyadicStep_antitone (mul_le_mul_of_nonneg_left h' hc)) (dyadicStep_bounds _).1 (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h' (by linarith : -q ≤ 0)))
      (Real.exp_pos _).le (mul_nonneg (by positivity) (dyadicStep_bounds _).1)
  · intro j hj
    rcases eq_or_ne j 0 with rfl|hj'
    · simpa using hb
    have hb' : A+j-1 ≤ ⌊2*M⌋₊ := by unfold L at hj; omega
    have hh := hu A (A+j-1) ha.le (by exact_mod_cast (Nat.le_floor_iff (by linarith : 0 ≤ 2*M)).mp hb')
    have heq : (∑ i ∈ range j, g i) = dirichletPhase (d*M : ℝ) (-ρ.im)*
        conj (exponentialSumAt Real.log (ρ.im/(2*Real.pi)) M A (A+j-1)) := by
      rw [exponentialSumAt,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,
        show A+j-1+1-A=j by omega, map_sum,mul_sum]
      exact sum_congr rfl fun i _ => char_eq (by linarith) (by positivity) (A+i) (by unfold A; positivity)
    rw [heq,norm_mul,norm_dirichletPhase,one_mul,Complex.norm_conj]; exact hh

private lemma piece {ρ : ℂ} {d : ℕ} {σ M N q B : ℝ}
    (hd : 0 < d) (hm : 1 ≤ M) (hn : 0 < N) (hq : 0 ≤ q)
    (hs : 0 ≤ σ) (hr : σ ≤ ρ.re) (hb : 0 ≤ B)
    (hu : ∀ A b : ℕ, M ≤ A → (b:ℝ) ≤ 2*M →
      ‖exponentialSumAt Real.log (ρ.im/(2*Real.pi)) M A b‖ ≤ B) :
    ‖∑ m ∈ Ioc ⌊M⌋₊ ⌊2*M⌋₊, fibre ρ N q (d*m)‖ ≤ 2*(M^(-σ)*B) := by
  have he (n) : fibre ρ N q n = step ρ N q 1 n-step ρ N q 2 n := by
    simp [fibre,dampedCutoff,smoothDyadicWeight,step,sub_mul,mul_sub]
  simp_rw [he,sum_sub_distrib,two_mul (M^(-σ)*B)]
  exact (norm_sub_le _ _).trans (add_le_add
    (step_bound hd hm hn hq zero_le_one hs hr hb hu)
    (step_bound hd hm hn hq (by norm_num) hs hr hb hu))

/-- The logarithmic exponent-pair saving at the first long length is
strict, uniformly all the way from 17/19 to 1. -/
theorem fibre_bound {σ a η : ℝ} (hs : 17/19 ≤ σ) (hs' : σ < 1) (ha : 0 < a)
    (hid : a*(10*σ-7) = 1) (he : 0 < η) (hη : 10000*η ≤ a*(1-σ))
    (pair : ExponentPair (1/13) (10/13)) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (d : ℕ) (N q M : ℝ),
      σ ≤ ρ.re → T ≤ ρ.im → ρ.im ≤ 2*T → 0 < d → 0 < N → 0 ≤ q →
      T^(3*a/4-10*η) ≤ M → 2*Real.pi*M ≤ T →
      ‖∑ m ∈ Ioc ⌊M⌋₊ ⌊2*M⌋₊, fibre ρ N q (d*m)‖ ≤ T^(-10*η:ℝ) := by
  obtain ⟨δ,hδ,P,_,C,hC,h⟩ := isExponentPairEstimate_iff_nonAsymptotic.mp pair.estimate
    η he 1 zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi*C),
    (tendsto_rpow_atTop (by positivity : (0:ℝ)<10*η)).eventually_ge_atTop (2*C)] with T ht ht' hc
  intro ρ d N q M hr hl hu hd hn hq hm hm'
  have ht0 : 0 < T := by linarith
  have hσ := mul_le_mul_of_nonneg_left hs ha.le
  have hm1 : 1 ≤ M := le_trans (Real.one_le_rpow ht
    (by linarith [mul_le_mul_of_nonneg_left hs'.le ha.le] : 0 ≤ 3*a/4-10*η)) hm
  have hm0 : 0 < M := by linarith
  let t := ρ.im/(2*Real.pi)
  have hmt : M ≤ t := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have htC : C ≤ t := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have htt : t ≤ T := (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
  have ht1 : 0 < t := by linarith
  have hC0 : 0 < C := by linarith
  let k : ℝ := 1/13+η
  let l : ℝ := 10/13+η
  apply (piece hd hm1 hn hq (by linarith : 0 ≤ σ) hr (B := C*(t/M)^k*M^l)
    (by positivity) (fun A b hA hb => h t M _ A b
      ⟨htC,hm1,hmt,log_phase hδ P,hA,hb⟩)).trans
  have hpow : k+(3*a/4-10*η)*(l-k-σ) ≤ -20*η := by
    unfold k l
    linarith [mul_le_mul_of_nonneg_left hs'.le he.le]
  calc
    _ = 2*C*t^k*M^(l-k-σ) := by
      rw [Real.div_rpow ht1.le hm0.le,Real.rpow_sub hm0,Real.rpow_sub hm0,
        Real.rpow_neg hm0.le]; ring
    _ ≤ T^(10*η:ℝ)*T^k*(T^(3*a/4-10*η))^(l-k-σ) := by
      exact mul_le_mul (mul_le_mul hc (Real.rpow_le_rpow ht1.le htt (by unfold k; positivity))
        (by positivity) (by positivity))
        (Real.rpow_le_rpow_of_nonpos (by positivity) hm (by unfold k l; linarith))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul ht0.le,← Real.rpow_add ht0,← Real.rpow_add ht0]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

end Montgomery.RationalMoment.RightDetector
