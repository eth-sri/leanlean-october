module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import OAI.NumberTheory.DirichletL.Detector.EulerCoordinates

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

section

section
variable (a : ℂ) (ha : ‖a-1‖ ≤ 1/2)
include ha

lemma factor_ne_zero_of_defect : a ≠ 0 := by
  intro h
  rw [h] at ha
  norm_num at ha

lemma norm_log_le_defect :
    ‖Complex.log a‖ ≤ (3/2:ℝ)*‖a-1‖ := by
  simpa using Complex.norm_log_one_add_half_le_self ha

end

section
variable {ι : Type*}

section
variable (F : ι → ℂ) (b : ι → ℝ) (hb : Summable b) (hF : ∀ i, ‖F i-1‖ ≤ b i)
  (hhalf : ∀ i, b i ≤ 1/2)
include hb hF hhalf

lemma log_summable_of_defect :
    Summable fun i => ‖Complex.log <| F i‖ := by
  apply hb.mul_left (3/2) |>.of_nonneg_of_le fun _ => norm_nonneg _
  intro i
  exact norm_log_le_defect _ (hF i |>.trans <| hhalf i) |>.trans
    <| mul_le_mul_of_nonneg_left (hF i) <| by norm_num

lemma product_eq_exp_log :
    (∏' i, F i) = Complex.exp (∑' i, Complex.log (F i)) := by
  apply HasProd.tprod_eq
  apply (log_summable_of_defect F b hb hF hhalf |>.of_norm.hasSum.cexp).congr
  intro s
  apply Finset.prod_congr rfl
  intro i hi
  exact Complex.exp_log <| factor_ne_zero_of_defect _ <| hF i |>.trans <| hhalf i

lemma norm_log_sum_le :
    ‖∑' i, Complex.log (F i)‖ ≤ (3/2:ℝ) * ∑' i, b i := by
  have hs := log_summable_of_defect F b hb hF hhalf
  exact le_trans
    (norm_tsum_le_tsum_norm hs)
    <| le_of_le_of_eq
      (Summable.tsum_le_tsum
      (fun i => norm_log_le_defect _ (hF i |>.trans <| hhalf i) |>.trans
        <| mul_le_mul_of_nonneg_left (hF i) <| by norm_num) hs <| hb.mul_left _)
      tsum_mul_left

theorem product_defect_le
    (hsmall : (∑' i, b i) ≤ 1/6) : ‖(∏' i, F i)-1‖ ≤ 1/2 := by
  have hlog := norm_log_sum_le F b hb hF hhalf
  rw [product_eq_exp_log F b hb hF hhalf]
  exact Complex.norm_exp_sub_one_le (by linarith) |>.trans <| by linarith

end

theorem normalProduct_analytic (F : ι → ℂ → ℂ) (b : ι → ℝ)
    (U : Set ℂ) (hU : IsOpen U) (hb : Summable b)
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (hbound : ∀ i s, s ∈ U → ‖F i s-1‖ ≤ b i)
    (hhalf : ∀ i, b i ≤ 1/2) :
    AnalyticOnNhd ℂ (∏' i, F i ·) U := by
  have hd := Complex.differentiableOn_tsum_of_summable_norm (hb.mul_left <| 3/2) (by
    intro i
    apply hF i |>.differentiableOn.clog
    intro s hs
    have hsmall : ‖F i s-1‖ < 1 := lt_of_le_of_lt (hbound i s hs |>.trans <| hhalf i) <| by norm_num
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hsmall) hU
    fun i s hs => norm_log_le_defect _ (hbound i s hs |>.trans <| hhalf i) |>.trans
      <| mul_le_mul_of_nonneg_left (hbound i s hs) <| by norm_num
  apply DifferentiableOn.analyticOnNhd _ hU
  apply hd.cexp.congr
  intro s hs
  exact product_eq_exp_log (F · s) b hb (hbound · s hs) hhalf

end

lemma rpow_le_half (Q a : ℝ) (hQ : 4 ≤ Q) (ha : a ≤ -(1/2)) : Q^a ≤ 1/2 := by
  have hQ0 : 0 < Q := by linarith
  have hs := Real.sqrt_pos.mpr hQ0
  have hs2 := Real.sq_sqrt hQ0.le
  calc
    _ ≤ (Real.sqrt Q)⁻¹ := le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le (by linarith) ha) <| by rw [Real.rpow_neg hQ0.le, ← Real.sqrt_eq_rpow]
    _ ≤ _ := by rw [← one_div, div_le_iff₀ hs]; nlinarith [Real.sqrt_nonneg Q]

variable (Q : ℝ)

theorem unramifiedClosed_second_region_bound (A eta v x w z : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (7/8:ℝ) ≤ x.re) (hw : (19/20:ℝ) ≤ w.re) (hz : (33/200:ℝ) ≤ z.re) :
    ‖unramifiedClosed Q A eta v x w z - 1‖ ≤ 240 * Q ^ (-(363/200:ℝ)) := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  let V := coordV Q z
  let R := coordR Q A x z
  let W := coordW Q v w
  let D := coordD Q eta v x
  let K := coordK Q eta x w
  have hV : ‖V‖ ≤ Q ^ (-(99/100:ℝ)) := by
    rw [show V = coordV Q z from rfl, coordV_norm Q hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hR : ‖R‖ ≤ Q ^ (-(56/25:ℝ)) :=
    coordR_norm_le Q hQ0 A x z hA |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hW : ‖W‖ ≤ Q ^ (-(19/20:ℝ)) :=
    coordW_norm_le Q hQ0 v w hv |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hD : ‖D‖ ≤ Q ^ (-(7/8:ℝ)) :=
    coordD_norm_le Q hQ0 eta v x heta hv |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hK : ‖K‖ ≤ Q ^ (-(33/40:ℝ)) :=
    coordK_norm_le Q hQ1 eta x w heta |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hVh := hV.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hRh := hR.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hDh := hD.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hWh := hW.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : -(19/20:ℝ) ≤ 0) |>.trans_eq <| Real.rpow_zero Q
  have hqi : ‖(Q:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, ← one_div]
    exact div_le_one hQ0 |>.mpr hQ1
  let T := Q ^ (-(363/200:ℝ))
  have hT : 0 ≤ T := Real.rpow_nonneg hQ0.le _
  have hRT : ‖R‖ ≤ T := hR.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by norm_num
  have hprod (a b a' b' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (haa : a ≤ Q^a') (hbb : b ≤ Q^b') (he : a'+b' ≤ -(363/200:ℝ)) : a*b ≤ T := le_trans (mul_le_mul haa hbb hb <| Real.rpow_nonneg hQ0.le _) <| le_of_eq_of_le (Real.rpow_add hQ0 _ _).symm <| Real.rpow_le_rpow_of_exponent_le hQ1 he
  have hKV := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hK hV <| by norm_num
  have hDV := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hD hV <| by norm_num
  have hDW := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hD hW <| by norm_num
  have hVW := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hV hW <| by norm_num
  have hDVW :=
    mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) <| norm_nonneg _) hWh |>.trans hDV
  let P := markedFactor R V (Q:ℂ)⁻¹ K (-D+W*R) 1
  have hE : ‖P+D‖ ≤ 28*T := by
    have h := ProbeLocal.unramified_marked_error_bound R V (Q:ℂ)⁻¹ K W D hRh hVh hqi hDh
    have hrw : ‖R‖*(1+‖W‖) ≤ 2*T := by
      calc
        _ ≤ ‖R‖*2 := mul_le_mul_of_nonneg_left (by linarith) <| norm_nonneg _
        _ ≤ _ := by nlinarith
    dsimp only [P]
    nlinarith
  have h := ProbeLocal.continuedCorrection_defect_bound V W D P hVh hDh
  change ‖ProbeLocal.continuedCorrection V W D P-1‖ ≤ 240*T
  have hWE : (1+‖W‖)*‖P+D‖ ≤ 56*T := by
    calc
      _ ≤ 2*(28*T) := mul_le_mul (by linarith) hE (norm_nonneg _) <| by norm_num
      _ = _ := by ring
  nlinarith

section
variable (hQ : 0 < Q)
include hQ

lemma coordR_differentiable (A z : ℂ) :
    Differentiable ℂ (coordR Q A · z) := by
  unfold coordR
  exact (differentiable_const (4:ℂ) |>.sub (differentiable_id.const_mul 6) |>.sub_const <| 6*z).const_cpow
    (Or.inl <| by exact_mod_cast hQ.ne') |>.const_mul A

lemma coordD_differentiable (eta v : ℂ) :
    Differentiable ℂ <| coordD Q eta v := by
  unfold coordD
  exact differentiable_id.neg.const_cpow (Or.inl <| by exact_mod_cast hQ.ne') |>.const_mul <| eta*star v

lemma coordK_differentiable (eta w : ℂ) :
    Differentiable ℂ (coordK Q eta · w) := by
  unfold coordK
  exact differentiable_id.neg.sub_const w |>.const_cpow (Or.inl <| by exact_mod_cast hQ.ne') |>.const_mul <| eta*(Q-1)

lemma unramifiedClosed_differentiableAt (A eta v x w z : ℂ)
    (hR : 1-coordR Q A x z ≠ 0) (_hV : 1-coordV Q z ≠ 0)
    (hD : 1-coordD Q eta v x ≠ 0) :
    DifferentiableAt ℂ (unramifiedClosed Q A eta v · w z) x := by
  have hr := coordR_differentiable Q hQ A z
  have hd := coordD_differentiable Q hQ eta v
  have hk := coordK_differentiable Q hQ eta w
  have hp : DifferentiableAt ℂ (fun s : ℂ =>
      markedFactor (coordR Q A s z) (coordV Q z) (Q:ℂ)⁻¹
        (coordK Q eta s w) (-coordD Q eta v s + coordW Q v w*coordR Q A s z) 1) x := by
    unfold markedFactor
    fun_prop (disch := assumption)
  unfold unramifiedClosed ProbeLocal.continuedCorrection
  dsimp only
  fun_prop

end

theorem unramifiedClosed_open_region_bound (A eta v x w z : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (7/8:ℝ) ≤ x.re) (hw : (9/10:ℝ) ≤ w.re) (hz : (4/25:ℝ) ≤ z.re) :
    ‖unramifiedClosed Q A eta v x w z - 1‖ ≤ 240 * Q ^ (-(17/10:ℝ)) := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  let V := coordV Q z
  let R := coordR Q A x z
  let W := coordW Q v w
  let D := coordD Q eta v x
  let K := coordK Q eta x w
  have hV : ‖V‖ ≤ Q ^ (-(24/25:ℝ)) := by
    rw [show V = coordV Q z from rfl, coordV_norm Q hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hR : ‖R‖ ≤ Q ^ (-(221/100:ℝ)) :=
    coordR_norm_le Q hQ0 A x z hA |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hW : ‖W‖ ≤ Q ^ (-(9/10:ℝ)) :=
    coordW_norm_le Q hQ0 v w hv |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hD : ‖D‖ ≤ Q ^ (-(7/8:ℝ)) :=
    coordD_norm_le Q hQ0 eta v x heta hv |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hK : ‖K‖ ≤ Q ^ (-(31/40:ℝ)) :=
    coordK_norm_le Q hQ1 eta x w heta |>.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by linarith
  have hVh := hV.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hRh := hR.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hDh := hD.trans <| rpow_le_half Q _ hQ <| by norm_num
  have hWh := hW.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : -(9/10:ℝ) ≤ 0) |>.trans_eq <| Real.rpow_zero Q
  have hqi : ‖(Q:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, ← one_div]
    exact div_le_one hQ0 |>.mpr hQ1
  let T := Q ^ (-(17/10:ℝ))
  have hT : 0 ≤ T := Real.rpow_nonneg hQ0.le _
  have hRT : ‖R‖ ≤ T := hR.trans <| Real.rpow_le_rpow_of_exponent_le hQ1 <| by norm_num
  have hprod (a b a' b' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (haa : a ≤ Q^a') (hbb : b ≤ Q^b') (he : a'+b' ≤ -(17/10:ℝ)) : a*b ≤ T := le_trans (mul_le_mul haa hbb hb <| Real.rpow_nonneg hQ0.le _) <| le_of_eq_of_le (Real.rpow_add hQ0 _ _).symm <| Real.rpow_le_rpow_of_exponent_le hQ1 he
  have hKV := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hK hV <| by norm_num
  have hDV := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hD hV <| by norm_num
  have hDW := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hD hW <| by norm_num
  have hVW := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hV hW <| by norm_num
  have hDVW :=
    mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) <| norm_nonneg _) hWh |>.trans hDV
  let P := markedFactor R V (Q:ℂ)⁻¹ K (-D+W*R) 1
  have hE : ‖P+D‖ ≤ 28*T := by
    have h := ProbeLocal.unramified_marked_error_bound R V (Q:ℂ)⁻¹ K W D hRh hVh hqi hDh
    have hrw : ‖R‖*(1+‖W‖) ≤ 2*T := by
      calc
        _ ≤ ‖R‖*2 := mul_le_mul_of_nonneg_left (by linarith) <| norm_nonneg _
        _ ≤ _ := by nlinarith
    dsimp only [P]
    nlinarith
  have h := ProbeLocal.continuedCorrection_defect_bound V W D P hVh hDh
  change ‖ProbeLocal.continuedCorrection V W D P-1‖ ≤ 240*T
  have hWE : (1+‖W‖)*‖P+D‖ ≤ 56*T := by
    calc
      _ ≤ 2*(28*T) := mul_le_mul (by linarith) hE (norm_nonneg _) <| by norm_num
      _ = _ := by ring
  nlinarith

end

section
open scoped Classical
open ActualEisensteinCubic SmoothMobiusCorrection

def smallPrimeSet (N : ℕ) : EisIdeals :=
  Ideal.finite_setOfPred_absNorm_le N |>.toFinset.filter Prime

lemma mem_smallPrimeSet (N : ℕ) (P : PrimeIdeal) :
    P.val ∈ smallPrimeSet N ↔ Ideal.absNorm P.val ≤ N := by
  simp [smallPrimeSet, P.property]

end

variable (Q : ℝ)

section
variable (hQ : 0<Q)
include hQ

lemma coordV_differentiable : Differentiable ℂ <| coordV Q := by
  unfold coordV
  exact differentiable_id.const_mul (-6) |>.const_cpow <| Or.inl <| by exact_mod_cast hQ.ne'

lemma coordW_differentiable (v : ℂ) : Differentiable ℂ <| coordW Q v := by
  unfold coordW
  exact differentiable_id.neg.const_cpow (Or.inl <| by exact_mod_cast hQ.ne') |>.const_mul v

lemma coordR_z_differentiable (A x : ℂ) :
    Differentiable ℂ <| coordR Q A x := by
  unfold coordR
  exact differentiable_id.const_mul 6 |>.const_sub (4-6*x) |>.const_cpow (Or.inl <| by exact_mod_cast hQ.ne') |>.const_mul A

lemma coordK_w_differentiable (eta x : ℂ) :
    Differentiable ℂ <| coordK Q eta x := by
  unfold coordK
  exact differentiable_id.const_sub (-x) |>.const_cpow (Or.inl <| by exact_mod_cast hQ.ne') |>.const_mul <| eta*(Q-1)

variable (A eta v x w z : ℂ)

lemma unramifiedClosed_differentiableAt_w
    (_hR : 1-coordR Q A x z≠0) (_hV : 1-coordV Q z≠0) (_hD : 1-coordD Q eta v x≠0) :
    DifferentiableAt ℂ (unramifiedClosed Q A eta v x · z) w := by
  have hw := coordW_differentiable Q hQ v
  have hk := coordK_w_differentiable Q hQ eta x
  have hp : DifferentiableAt ℂ (fun t=>
      markedFactor (coordR Q A x z) (coordV Q z) (Q:ℂ)⁻¹
        (coordK Q eta x t) (-coordD Q eta v x+coordW Q v t*coordR Q A x z) 1) w := by
    unfold markedFactor
    fun_prop (disch := assumption)
  unfold unramifiedClosed ProbeLocal.continuedCorrection
  dsimp only
  fun_prop

lemma unramifiedClosed_differentiableAt_z
    (hR : 1-coordR Q A x z≠0) (hV : 1-coordV Q z≠0) (_hD : 1-coordD Q eta v x≠0) :
    DifferentiableAt ℂ (unramifiedClosed Q A eta v x w) z := by
  have hv := coordV_differentiable Q hQ
  have hr := coordR_z_differentiable Q hQ A x
  have hp : DifferentiableAt ℂ (fun t=>
      markedFactor (coordR Q A x t) (coordV Q t) (Q:ℂ)⁻¹
        (coordK Q eta x w) (-coordD Q eta v x+coordW Q v w*coordR Q A x t) 1) z := by
    unfold markedFactor
    fun_prop (disch := assumption)
  unfold unramifiedClosed ProbeLocal.continuedCorrection
  dsimp only
  fun_prop

end

lemma open_region_denominators (A eta v x z : ℂ)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : 7/8≤x.re) (hz : 4/25≤z.re) :
    1-coordR Q A x z≠0 ∧ 1-coordV Q z≠0 ∧ 1-coordD Q eta v x≠0 := by
  have hQ0 : 0<Q := by linarith
  have hR : ‖coordR Q A x z‖≤1/2 := by
    apply coordR_norm_le Q hQ0 A x z hA |>.trans
    apply rpow_le_half Q _ hQ
    linarith
  have hV : ‖coordV Q z‖≤1/2 := by
    rw [coordV_norm Q hQ0]
    apply rpow_le_half Q _ hQ
    linarith
  exact ⟨ProbeLocal.one_sub_ne_zero_of_norm_le_half _ hR,
    ProbeLocal.one_sub_ne_zero_of_norm_le_half _ hV,ProbeLocal.one_sub_ne_zero_of_norm_le_half _ <| by
      apply coordD_norm_le Q hQ0 eta v x he hv |>.trans
      apply rpow_le_half Q _ hQ
      linarith⟩

theorem unramifiedClosed_analytic_x (A eta v w z : ℂ)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1) (hz : 4/25≤z.re) :
    AnalyticOnNhd ℂ (unramifiedClosed Q A eta v · w z) {x : ℂ|7/8<x.re} := by
  apply DifferentiableOn.analyticOnNhd _ <| Complex.isOpen_re_gt _
  intro x hx
  have hd := open_region_denominators Q A eta v x z hQ hA he hv hx.le hz
  exact unramifiedClosed_differentiableAt Q (by linarith) A eta v x w z hd.1 hd.2.1 hd.2.2 |>.differentiableWithinAt

theorem unramifiedClosed_analytic_w (A eta v x z : ℂ)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1)
    (hx : 7/8≤x.re) (hz : 4/25≤z.re) :
    AnalyticOnNhd ℂ (unramifiedClosed Q A eta v x · z) {w : ℂ|9/10<w.re} := by
  apply DifferentiableOn.analyticOnNhd _ <| Complex.isOpen_re_gt _
  intro w hw
  have hd := open_region_denominators Q A eta v x z hQ hA he hv hx hz
  exact unramifiedClosed_differentiableAt_w Q (by linarith) A eta v x w z hd.1 hd.2.1 hd.2.2 |>.differentiableWithinAt

theorem unramifiedClosed_analytic_z (A eta v x w : ℂ)
    (hQ : 4≤Q) (hA : ‖A‖≤1) (he : ‖eta‖≤1) (hv : ‖v‖≤1) (hx : 7/8≤x.re) :
    AnalyticOnNhd ℂ (unramifiedClosed Q A eta v x w) {z : ℂ|4/25<z.re} := by
  apply DifferentiableOn.analyticOnNhd _ <| Complex.isOpen_re_gt _
  intro z hz
  have hd := open_region_denominators Q A eta v x z hQ hA he hv hx hz.le
  exact unramifiedClosed_differentiableAt_z Q (by linarith) A eta v x w z hd.1 hd.2.1 hd.2.2 |>.differentiableWithinAt

end OAI.SevenEighths.ProbeEuler
