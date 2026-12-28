module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section

namespace OAI

open Set Filter Metric Complex

open scoped Topology

namespace SevenEighths.LogarithmicControl

theorem differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U)
    {L g } (hL : DifferentiableOn ℂ L U)
    (hg : ContinuousOn g U) (he : EqOn (Complex.exp ∘ g) L U) :
    DifferentiableOn ℂ g U := by
  intro z hz
  have hgc : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hs := Complex.hasStrictDerivAt_exp (g z)
  let inv := hs.localInverse Complex.exp (Complex.exp (g z)) (g z)
    (Complex.exp_ne_zero _)
  exact (((show DifferentiableAt ℂ inv (L z) by
      rw [← he hz]
      exact (hs.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt).comp z ((hL z hz).differentiableAt (hU.mem_nhds hz))).congr_of_eventuallyEq (show (fun w ↦ inv (L w)) =ᶠ[𝓝 z] g by
      have hlocal := hgc.eventually (hs.eventually_left_inverse (Complex.exp_ne_zero _))
      filter_upwards [hlocal, hU.mem_nhds hz] with w hw hwU
      grind).symm).differentiableWithinAt

theorem exists_holomorphic_log_normalized {L } {c m : ℂ} {R } (hR : 0 < R)
    (hL : DifferentiableOn ℂ L (ball c R))
    (h0 : ∀ z ∈ ball c R, L z ≠ 0) (hm : Complex.exp m = L c) :
    ∃ g, DifferentiableOn ℂ g (ball c R) ∧
      EqOn (Complex.exp ∘ g) L (ball c R) ∧ g c = m := by
  obtain ⟨g, hg, he⟩ := show ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧ EqOn (Complex.exp ∘ g) L (ball c R) by
      let : ContractibleSpace (ball c R) := contractibleSpace_ball hR
      obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp (by
          change SimplyConnectedSpace (ball c R)
          infer_instance)
        isOpen_ball hL.continuousOn (by
          grind)
      exact ⟨g, differentiableOn_of_exp_eq isOpen_ball hL hg he, he⟩
  refine ⟨fun z ↦ g z + (m - g c), hg.add_const _, ?_, by simp⟩
  intro z hz
  change Complex.exp (g z + (m - g c)) = L z
  have hez : Complex.exp (g z) = L z := he hz
  have hec : Complex.exp (g c) = L c := he (mem_ball_self hR)
  rw [Complex.exp_add, Complex.exp_sub, hm, hez,
    hec, div_self (h0 c (mem_ball_self hR)), mul_one]

theorem log_eqOn_of_eq_center {g h } {c : ℂ} {r } (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hh : DifferentiableOn ℂ h (ball c r))
    (he : EqOn (Complex.exp ∘ g) (Complex.exp ∘ h) (ball c r)) (hc : g c = h c) :
    EqOn g h (ball c r) := by
  have hcm : c ∈ ball c r := mem_ball_self hr
  have hgc := (hg.continuousOn c hcm).continuousAt (isOpen_ball.mem_nhds hcm)
  have hhc := (hh.continuousOn c hcm).continuousAt (isOpen_ball.mem_nhds hcm)
  have hleft := (Complex.hasStrictDerivAt_exp (g c)).eventually_left_inverse (Complex.exp_ne_zero _)
  exact (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hh.analyticOnNhd isOpen_ball) (convex_ball c r).isPreconnected hcm (by
        filter_upwards [hgc.eventually hleft, (show Tendsto h (𝓝 c) (𝓝 (g c)) by
                rwa [hc]).eventually hleft, isOpen_ball.mem_nhds hcm] with z hz1 hz2 hz
        grind)

theorem borel_caratheodory_closedBall {g : ℂ → ℂ} {c } {r R M A }
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 < M) (hA : 0 ≤ A)
    (hg : DifferentiableOn ℂ g (ball c R))
    (hRe : ∀ z ∈ ball c R, (g z).re ≤ M) (hc : ‖g c‖ ≤ A)
    {z } (hz : z ∈ closedBall c r) :
    ‖g z‖ ≤ 2 * M * r / (R - r) + A * (R + r) / (R - r) := by
  have hzn : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hzR : ‖z - c‖ < R := hzn.trans_lt hrR
  have hRp : 0 < R := hr.trans_lt hrR
  have hb := Complex.borelCaratheodory hM (show DifferentiableOn ℂ (fun w ↦ g (c + w)) (ball 0 R) by
      apply hg.comp ((differentiable_const c).add differentiable_id).differentiableOn
      intro w hw
      simpa [mem_ball, dist_eq_norm] using hw) (fun w hw ↦ hRe _ (by
    simpa [mem_ball, dist_eq_norm] using hw)) (hr.trans_lt hrR)
    (show z - c ∈ ball 0 R by simpa using hzR)
  simp only [add_sub_cancel, add_zero] at hb
  refine hb.trans ?_
  apply add_le_add
  · gcongr
  · gcongr

theorem three_circles_power_bound {g : ℂ → ℂ} {c z : ℂ} {r ρ R S A B T }
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hRS : R < S)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hg : DifferentiableOn ℂ g (ball c S))
    (ha : ∀ w ∈ closedBall c r, ‖g w‖ ≤ A)
    (hb : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B * T)
    (hz : z ∈ closedBall c ρ) :
    ‖g z‖ ≤ A * B * T ^ ((Real.log ρ - Real.log r) /
      (Real.log R - Real.log r)) := by
  let θ := (Real.log ρ - Real.log r) / (Real.log R - Real.log r)
  have hlogR := sub_pos.mpr (Real.log_lt_log hr (hrρ.trans hρR))
  have hzn : ‖z - c‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hAp : 0 ≤ A := zero_le_one.trans hA
  have hBp : 0 ≤ B := zero_le_one.trans hB
  have hTp : 0 ≤ T := zero_le_one.trans hT
  by_cases hzr : ‖z - c‖ ≤ r
  · have hgz := ha z (by simpa [mem_closedBall, dist_eq_norm] using hzr)
    exact hgz.trans (by nlinarith [mul_le_mul hB (Real.one_le_rpow hT (div_nonneg
              (sub_nonneg.mpr (Real.log_le_log hr hrρ.le)) hlogR.le)) zero_le_one hBp])
  · have hzr' : r ≤ ‖z - c‖ := by linarith
    have hzx : 0 < ‖z - c‖ := hr.trans_le hzr'
    let x := (Real.log ‖z - c‖ - Real.log r) / (Real.log R - Real.log r)
    have hx0 : 0 ≤ x := div_nonneg
      (sub_nonneg.mpr (Real.log_le_log hr hzr')) hlogR.le
    have hxθ : x ≤ θ := (div_le_div_iff_of_pos_right hlogR).mpr (by
      gcongr)
    have hx1 : x ≤ 1 := hxθ.trans ((div_le_one hlogR).mpr (by
          linarith [Real.log_le_log (hr.trans hrρ) hρR.le]))
    calc
      _ ≤ _ := by
          have hrR := (hrρ.trans hρR)
          have hzR := (hzn.trans hρR.le)
          let F : ℂ → ℂ := fun w ↦ g (c + Complex.exp w)
          have hmap (w : ℂ) (hw : w.re ≤ Real.log R) : c + Complex.exp w ∈ closedBall c R := by
            simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
            exact (Real.exp_le_exp.mpr hw).trans_eq (Real.exp_log (hr.trans hrR))
          have hd : DiffContOnCl ℂ F
              (HadamardThreeLines.verticalStrip (Real.log r) (Real.log R)) := by
            apply DifferentiableOn.diffContOnCl
            intro w hw
            have hm := hmap w ((show closure (HadamardThreeLines.verticalStrip (Real.log r) (Real.log R)) ⊆ HadamardThreeLines.verticalClosedStrip (Real.log r) (Real.log R) by
                apply closure_minimal
                · intro w hw
                  exact ⟨hw.1.le, hw.2.le⟩
                · exact isClosed_Icc.preimage Complex.continuous_re) hw).2
            have hm' := closedBall_subset_ball hRS hm
            exact ((hg _ hm').differentiableAt (isOpen_ball.mem_nhds hm')).comp w
              ((differentiableAt_const c).add (Complex.differentiable_exp w)) |>.differentiableWithinAt
          have hzn := hr.trans_le hzr'
          have hw : Complex.log (z - c) ∈
              HadamardThreeLines.verticalClosedStrip (Real.log r) (Real.log R) := by
            change Real.log r ≤ (Complex.log (z - c)).re ∧
              (Complex.log (z - c)).re ≤ Real.log R
            simp only [Complex.log_re]
            exact ⟨Real.log_le_log hr hzr', Real.log_le_log hzn hzR⟩
          have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
            (Real.log_lt_log hr hrR) hw hd (by
                refine ⟨B * T, ?_⟩
                rintro _ ⟨w, hw, rfl⟩
                exact hb _ (hmap w hw.2)) (a := A) (b := (B * T)) ?_ ?_
          · simpa [F, Complex.exp_log (norm_pos_iff.mp hzn), Complex.log_re] using h
          · intro w hw
            apply ha
            simp only [mem_preimage, mem_singleton_iff] at hw
            simp [mem_closedBall, dist_eq_norm, hw, Complex.norm_exp, Real.exp_log hr]
          grind
      _ = _ := by rw [Real.mul_rpow hBp hTp]
      _ ≤ _ := mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le hA (show 1 - x ≤ 1 by linarith))
        (mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le hB hx1) (Real.rpow_le_rpow_of_exponent_le hT hxθ) (Real.rpow_nonneg hTp _) hBp)
        (by positivity) hAp
      _ = _ := by ring

def uniformTheta (e)  := 1 - Real.log (1 + e) / Real.log (200 / 49)

theorem exp_sublinear_le {θ K ε : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (K * x ^ θ) ≤ D * Real.exp (ε * x) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((show Tendsto (fun x : ℝ ↦ K * x ^ (-(1 - θ))) atTop (𝓝 0) by simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).const_mul K).eventually (gt_mem_nhds hε))
  let Y := max 1 X
  refine ⟨Real.exp (K * Y ^ θ), Real.exp_pos _, ?_⟩
  intro x hx
  have hxp := zero_lt_one.trans_le hx
  by_cases hxy : x ≤ Y
  · exact (show Real.exp (K * x ^ θ) ≤ Real.exp (K * Y ^ θ) by gcongr).trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp (by positivity)))
  · exact (Real.exp_le_exp.mpr (by
        rw [show K * x ^ θ = K * x ^ (-(1 - θ)) * x by
            have hp := Real.rpow_add hxp (-(1 - θ)) 1
            rw [Real.rpow_one] at hp
            grind]
        exact mul_le_mul_of_nonneg_right (hX x ((le_max_right 1 X).trans (lt_of_not_ge hxy).le)).le hxp.le)).trans (le_mul_of_one_le_left
      (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg hK (Real.rpow_nonneg (show 0 < Y by positivity).le _))))

def outerConstant (e A M : ℝ)  := (4 * M + 4 * A) / e

theorem outerConstant_ge_one {e A M } (he : 0 < e) (he' : e < 1 / 1000)
    (hA : 1 ≤ A) (hM : 1 ≤ M) : 1 ≤ outerConstant e A M := by
  unfold outerConstant
  apply (le_div_iff₀ he).mpr
  nlinarith

theorem outer_log_bound {g : ℂ → ℂ} {c } {a e A M T }
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (he : 0 < e) (he' : e < 1 / 1000)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hT : 1 ≤ T)
    (hg : DifferentiableOn ℂ g (ball c (2 - a - 2 * e)))
    (hRe : ∀ z ∈ ball c (2 - a - 3 * e), (g z).re ≤ M * T)
    (hc : ‖g c‖ ≤ A) {z } (hz : z ∈ closedBall c (2 - a - 4 * e)) :
    ‖g z‖ ≤ outerConstant e A M * T := by
  have hAp : 0 ≤ A := zero_le_one.trans hA
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hb := borel_caratheodory_closedBall (by linarith : 0 ≤ 2 - a - 4 * e)
    (by linarith) (mul_pos hMp hTp) hAp
    (hg.mono (ball_subset_ball (by linarith))) hRe hc hz
  have hgap : 2 - a - 3 * e - (2 - a - 4 * e) = e := by ring
  rw [hgap] at hb
  have hfirst : 2 * (M * T) * (2 - a - 4 * e) ≤ 4 * M * T := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 2 - a - 4 * e ≤ 2 by linarith) (show 0 ≤ 2 * M * T by positivity)]
  have hsecond : A * (2 - a - 3 * e + (2 - a - 4 * e)) ≤ 4 * A * T := by
    nlinarith
  refine hb.trans ?_
  rw [← add_div]
  unfold outerConstant
  rw [div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right he).mpr (by nlinarith)

theorem logarithmic_derivative_eq {L g } {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (he : EqOn (Complex.exp ∘ g) L U)
    {z } (hz : z ∈ U) : deriv L z / L z = deriv g z := by
  rw [((((hg z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt.cexp).congr_of_eventuallyEq (by
          filter_upwards [hU.mem_nhds hz] with w hw
          grind)).deriv, ← show Complex.exp (g z) = L z from he hz]
  field_simp

theorem absorb_polynomial_constant {K p : ℝ} (hp : 0 ≤ p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ C : ℝ, Real.exp 1 ≤ C → K * C ^ p ≤ C ^ M := by
  let J := max 1 K
  have hJ : 1 ≤ J := le_max_left _ _
  have hlogJ : 0 ≤ Real.log J := Real.log_nonneg hJ
  refine ⟨p + Real.log J + 1, by linarith, ?_⟩
  intro C hC
  have hCp : 0 < C := (Real.exp_pos 1).trans_le hC
  have hlogC : 1 ≤ Real.log C := by simpa using Real.log_le_log (Real.exp_pos 1) hC
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hCp.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (show J ≤ C ^ Real.log J by
        rw [Real.rpow_def_of_pos hCp, ← Real.exp_log (zero_lt_one.trans_le hJ)]
        simp only [Real.log_exp]
        apply Real.exp_le_exp.mpr
        nlinarith)
      (Real.rpow_nonneg hCp.le _)
    _ = C ^ (p + Real.log J) := by rw [← Real.rpow_add hCp]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
      ((show 1 ≤ Real.exp 1 by simp).trans hC)
      (by linarith)

theorem disk_re_gt {a e t : ℝ} {z }
    (hz : z ∈ ball (2 + (t : ℂ) * Complex.I) (2 - a - 2 * e)) :
    a + 2 * e < z.re := by
  have hn : ‖z - (2 + t * Complex.I)‖ < 2 - a - 2 * e := by
    simpa [mem_ball, dist_eq_norm] using hz
  have hr := Complex.abs_re_le_norm (z - (2 + t * Complex.I))
  norm_num at hr
  grind
