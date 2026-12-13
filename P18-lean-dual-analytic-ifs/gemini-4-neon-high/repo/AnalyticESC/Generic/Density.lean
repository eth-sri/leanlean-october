module

public import AnalyticESC.Generic.Continuity

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology

private noncomputable def bump0 (w : ℂ) : ℂ := 1 - Complex.exp (-w ^ 2)
private noncomputable def bump1 (w : ℂ) : ℂ := 2 * w * Complex.exp (-w ^ 2)
private noncomputable def bump2 (w : ℂ) : ℂ := (2 - 4 * w ^ 2) * Complex.exp (-w ^ 2)

private theorem hasDerivAt_bump (w : ℂ) :
    HasDerivAt bump0 (bump1 w) w ∧ HasDerivAt bump1 (bump2 w) w := by
  have hexp := (by simpa using hasDerivAt_pow 2 w : HasDerivAt (fun z : ℂ => z ^ 2) (2 * w) w).neg.cexp
  exact ⟨((hasDerivAt_const w (1 : ℂ)).sub hexp).congr_deriv (by dsimp [bump1]; ring),
    (((hasDerivAt_id' w).const_mul 2).mul hexp).congr_deriv (by dsimp [bump2]; ring)⟩

private theorem single_bump (W : Finset ℝ) (y : ℝ) {δ r ε₁ : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hε₁ : 0 < ε₁) :
    ∃ b : ℂ → ℂ, Differentiable ℂ b ∧ (∀ x : ℝ, (b x).im = 0) ∧
      b y = 0 ∧ deriv b y = 0 ∧ deriv (deriv b) y = δ ∧
      (∀ w ∈ W.erase y, b w = 0 ∧ deriv b w = 0 ∧ deriv (deriv b) w = 0) ∧
      ∀ x ∈ I, ‖b x‖ < ε₁ ∧ ‖deriv b x‖ < ε₁ ∧
        ‖deriv (deriv b) x‖ < (if |x - y| < r then 4 * δ else 0) + ε₁ := by
  classical
  let P : ℂ → ℂ := fun z => ∏ w ∈ W.erase y, (z - w) / (y - w)
  let q : ℂ → ℂ := fun z => P z ^ 3
  have hP : Differentiable ℂ P := by dsimp [P]; fun_prop
  have hq : Differentiable ℂ q := hP.pow 3
  have hq1 : Differentiable ℂ (deriv q) := fun _ => (hq.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
  have hq2 : Differentiable ℂ (deriv (deriv q)) := fun _ => (hq1.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
  have hqy : q y = 1 := by
    dsimp [q, P]
    rw [Finset.prod_eq_one fun w hw => div_self (sub_ne_zero.2 fun h => (Finset.mem_erase.1 hw).1 (Complex.ofReal_injective h).symm), one_pow]
  obtain ⟨r₁, hr₁, hqr⟩ := Metric.continuousAt_iff.1 ((hq.continuous.comp Complex.continuous_ofReal).norm.continuousAt (x := y)) 1 one_pos
  set r₀ := min (min r r₁) 1; have hr₀ : 0 < r₀ := lt_min (lt_min hr hr₁) one_pos
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun x : ℝ => ‖q x‖ + ‖deriv q x‖ + ‖deriv (deriv q) x‖)
    (Continuous.continuousOn (by have := hq.continuous; have := hq1.continuous; have := hq2.continuous; fun_prop))
  set Kb := max K₀ 0; have hK0 : 0 ≤ Kb := le_max_right _ _
  have hKx : ∀ x ∈ I, ‖q x‖ + ‖deriv q x‖ + ‖deriv (deriv q) x‖ ≤ Kb := fun x hx => ((le_abs_self _).trans (hK₀ x hx)).trans (le_max_left _ _)
  set m := max 1 (11 * δ * Kb / (r₀ ^ 2 * ε₁) + 1)
  have hm1 : 1 ≤ m := le_max_left _ _; have hm0 : 0 < m := by positivity
  have hm_lt : 11 * δ * Kb / (m * r₀ ^ 2) < ε₁ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < r₀ ^ 2 * ε₁)).1
      (show 11 * δ * Kb / (r₀ ^ 2 * ε₁) < m by linarith [le_max_right (1 : ℝ) (11 * δ * Kb / (r₀ ^ 2 * ε₁) + 1)])
    linarith
  let u : ℂ → ℂ := fun z => ((m : ℂ)⁻¹) ^ 2 * bump0 (m * (z - y))
  let u1 : ℂ → ℂ := fun z => (m : ℂ)⁻¹ * bump1 (m * (z - y))
  let u2 : ℂ → ℂ := fun z => bump2 (m * (z - y))
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0.ne'
  have hud : ∀ z, HasDerivAt u (u1 z) z ∧ HasDerivAt u1 (u2 z) z := fun z => by
    have ha : HasDerivAt (fun w : ℂ => (m : ℂ) * (w - y)) m z := by simpa using ((hasDerivAt_id' z).sub_const (y : ℂ)).const_mul (m : ℂ)
    exact ⟨(((hasDerivAt_bump _).1.comp z ha).const_mul _).congr_deriv (by dsimp [u1]; field_simp),
      (((hasDerivAt_bump _).2.comp z ha).const_mul _).congr_deriv (by dsimp [u2]; field_simp)⟩
  let b : ℂ → ℂ := fun z => ((δ / 2 : ℝ) : ℂ) * (u z * q z)
  have hb1 : ∀ z, HasDerivAt b (((δ / 2 : ℝ) : ℂ) * (u1 z * q z + u z * deriv q z)) z := fun z =>
    ((hud z).1.mul (hq z).hasDerivAt).const_mul _
  have hb1e : deriv b = fun z => ((δ / 2 : ℝ) : ℂ) * (u1 z * q z + u z * deriv q z) := funext fun z => (hb1 z).deriv
  have hb2 : ∀ z, HasDerivAt (deriv b) (((δ / 2 : ℝ) : ℂ) * (u2 z * q z + 2 * u1 z * deriv q z + u z * deriv (deriv q) z)) z := fun z => by
    rw [hb1e]; exact (((hud z).2.mul (hq z).hasDerivAt).add ((hud z).1.mul (hq1 z).hasDerivAt)).const_mul _ |>.congr_deriv (by ring)
  refine ⟨b, fun z => (hb1 z).differentiableAt, fun x => ?_, by simp [b, u, bump0], by simp [hb1e, u, u1, bump0, bump1],
    by rw [(hb2 y).deriv]; simp [u, u1, u2, bump0, bump1, bump2, hqy], fun w hw => ?_, fun x hx => ?_⟩
  · rw [show b x = (((δ / 2) * (m⁻¹ ^ 2 * (1 - Real.exp (-(m * (x - y)) ^ 2)) *
        (∏ w ∈ W.erase y, (x - w) / (y - w)) ^ 3) : ℝ) : ℂ) by simp only [b, u, bump0, q, P]; push_cast [Complex.ofReal_exp]; ring]
    exact Complex.ofReal_im _
  · have hPw : P w = 0 := Finset.prod_eq_zero hw (by simp)
    have hq1e : deriv q = fun z => 3 * P z ^ 2 * deriv P z := funext fun z => ((hP z).hasDerivAt.pow 3).congr_deriv (by ring) |>.deriv
    have h2 : deriv (deriv q) w = 0 := by
      rw [hq1e]
      exact ((((hP w).hasDerivAt.pow 2).const_mul 3).mul ((hP.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem).hasDerivAt).congr_deriv (by simp [hPw]) |>.deriv
    have h0 : q w = 0 := by simp [q, hPw]
    have h1w : deriv q w = 0 := by simp [hq1e, hPw]
    exact ⟨by simp [b, h0], by simp [hb1e, h0, h1w], by rw [(hb2 w).deriv]; simp [h0, h1w, h2]⟩
  · set v := m * (x - y)
    obtain ⟨hb0, hb1', hb2', hb2f⟩ : ‖bump0 v‖ ≤ 1 ∧ ‖bump1 v‖ ≤ 1 ∧ ‖bump2 v‖ ≤ 4 ∧ ‖bump2 v‖ * v ^ 2 ≤ 18 := by
      set s := v ^ 2; have hs : 0 ≤ s := sq_nonneg v; have hepos : 0 < Real.exp (-s) := Real.exp_pos _
      have hE : ∀ t : ℝ, (t + 1) * Real.exp (-t) ≤ 1 := fun t => by
        have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have hE1 := hE s
      have hE2 : s ^ 2 * Real.exp (-s) ≤ 4 := by
        have h' : s / 2 * Real.exp (-(s / 2)) ≤ 1 := by linarith [hE (s / 2), Real.exp_pos (-(s / 2))]
        have := pow_le_pow_left₀ (by positivity) h' 2
        rw [mul_pow, ← Real.exp_nat_mul] at this; ring_nf at this ⊢; linarith
      have hcast : ∀ p : ℝ, ‖(p : ℂ) * Complex.exp (-(v : ℂ) ^ 2)‖ = |p| * Real.exp (-s) := fun p => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -(v : ℂ) ^ 2 = ((-s : ℝ) : ℂ) by push_cast [s]; ring, Complex.norm_exp_ofReal]
      have hn2 : ‖bump2 v‖ = |2 - 4 * s| * Real.exp (-s) := by rw [← hcast]; congr 1; dsimp [bump2]; push_cast [s]; ring
      have habs : |2 - 4 * s| ≤ 2 + 4 * s := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show bump0 v = ((1 - Real.exp (-s) : ℝ) : ℂ) by dsimp [bump0]; push_cast [s, Complex.ofReal_exp]; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hs)])]; linarith
      · rw [show bump1 v = ((2 * v : ℝ) : ℂ) * Complex.exp (-(v : ℂ) ^ 2) by dsimp [bump1]; push_cast; ring, hcast, abs_mul, abs_two]
        have h1 : 2 * |v| ≤ 1 + s := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
        nlinarith [mul_le_mul_of_nonneg_right h1 hepos.le]
      · rw [hn2]; nlinarith [mul_le_mul_of_nonneg_right habs hepos.le]
      · rw [hn2]; have : |2 - 4 * s| * Real.exp (-s) * s ≤ (2 + 4 * s) * Real.exp (-s) * s := by gcongr
        nlinarith
    have harg : (m : ℂ) * ((x : ℂ) - y) = (v : ℂ) := by dsimp [v]; push_cast; ring
    have hmi : ‖(m : ℂ)⁻¹‖ = m⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le]
    set t := 1 / (m * r₀ ^ 2); have ht0 : 0 ≤ t := by positivity
    have h1m : 1 / m ≤ t := one_div_le_one_div_of_le (by positivity)
      (mul_le_of_le_one_right hm0.le (by nlinarith [min_le_right (min r r₁) 1, hr₀]))
    have hnu : ‖u x‖ ≤ t := h1m.trans' <| by
      dsimp only [u]; rw [norm_mul, norm_pow, hmi, harg, one_div]
      nlinarith [inv_le_one_of_one_le₀ hm1, inv_nonneg.2 hm0.le, norm_nonneg (bump0 v)]
    have hnu1 : ‖u1 x‖ ≤ t := h1m.trans' <| by
      dsimp only [u1]; rw [norm_mul, hmi, harg, one_div]; exact mul_le_of_le_one_right (by positivity) hb1'
    have hnu2 : ‖u2 x‖ ≤ 4 := by simpa only [u2, harg] using hb2'
    have hKb := hKx x hx
    have hk0 : ‖q x‖ ≤ Kb := by linarith [norm_nonneg (deriv q x), norm_nonneg (deriv (deriv q) x)]
    have hk1 : ‖deriv q x‖ ≤ Kb := by linarith [norm_nonneg (q x), norm_nonneg (deriv (deriv q) x)]
    have hk2 : ‖deriv (deriv q) x‖ ≤ Kb := by linarith [norm_nonneg (q x), norm_nonneg (deriv q x)]
    have hδ2 : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    set E := δ * Kb * t; have hE0 : 0 ≤ E := by positivity
    have h11 : 11 * E < ε₁ := by dsimp only [E, t]; rwa [mul_one_div, ← mul_div_assoc, ← mul_assoc]
    have hEm : δ / 2 * (t * Kb) = E / 2 := by dsimp [E]; ring
    refine ⟨?_, ?_, ?_⟩
    · have : ‖b x‖ ≤ δ / 2 * (t * Kb) := by simp only [b, norm_mul, hδ2]; gcongr
      linarith
    · have : ‖deriv b x‖ ≤ δ / 2 * (t * Kb + t * Kb) := by
        rw [(hb1 x).deriv, norm_mul, hδ2]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        simp only [norm_mul]; gcongr
      linarith
    · have htri : ‖deriv (deriv b) x‖ ≤ δ / 2 * (‖u2 x‖ * ‖q x‖) + 3 / 2 * E := by
        have h1 : ‖deriv (deriv b) x‖ ≤ δ / 2 * (‖u2 x‖ * ‖q x‖ + 2 * t * Kb + t * Kb) := by
          rw [(hb2 x).deriv, norm_mul, hδ2]
          refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) (by positivity)
          simp only [norm_mul, Complex.norm_two]; gcongr
        linarith
      by_cases hlt : |x - y| < r₀
      · rw [ite_eq_left (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
        have hqn : ‖q x‖ ≤ 2 := by
          have h := hqr (by simpa [Real.dist_eq] using hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          simp only [Function.comp_apply, Real.dist_eq, hqy, norm_one] at h; linarith [(abs_sub_le_iff.1 h.le).1]
        have : δ / 2 * (‖u2 x‖ * ‖q x‖) ≤ δ / 2 * (4 * 2) := by gcongr
        linarith
      · have hfar : ‖u2 x‖ ≤ 18 * t := by
          dsimp only [t]; rw [mul_one_div, le_div_iff₀ (by positivity)]
          have hsr : m * r₀ ^ 2 ≤ v ^ 2 := by
            dsimp only [v]; rw [mul_pow]; nlinarith [sq_le_sq' (by linarith [abs_nonneg (x - y)]) (not_lt.1 hlt), sq_abs (x - y)]
          exact (mul_le_mul_of_nonneg_left hsr (norm_nonneg _)).trans (by simpa only [u2, harg] using hb2f)
        have h1 : δ / 2 * (‖u2 x‖ * ‖q x‖) ≤ 9 * E :=
          (by gcongr : δ / 2 * (‖u2 x‖ * ‖q x‖) ≤ δ / 2 * (18 * t * Kb)).trans_eq (by dsimp [E]; ring)
        have : 0 ≤ if |x - y| < r then 4 * δ else 0 := by split_ifs <;> positivity
        linarith

private theorem proposition_4_2 {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ} (hf : InClass ε f)
    (hI : ∀ x ∈ I, (f x).re ∈ Ioo 0 1) (O Y : Finset ℝ) (hY : Y ⊆ O) (hO : ∀ w ∈ O, w ∈ I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → ℂ, (∃ ε' > 0, InClass ε' g) ∧
      (∀ w ∈ O, g w = f w ∧ deriv g w = deriv f w) ∧
      (∀ y ∈ Y, δ ≤ ‖deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y‖) ∧
      (∀ z ∈ O \ Y, deriv (deriv g) z = deriv (deriv f) z) ∧
      d2Map f g ≤ 7 * δ := by
  classical
  have hmem : MapsTo ((↑) : ℝ → ℂ) I (nbhd (2 * ε)) := fun _ hx => ofReal_mem_nbhd (by positivity) hx
  have hf0 : ContinuousOn (fun x : ℝ => (f x).re) I :=
    Complex.continuous_re.comp_continuousOn (hf.differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn hmem)
  have hf1 : ContinuousOn (fun x : ℝ => ‖deriv f x‖) I :=
    ((hf.differentiableOn.deriv (isOpen_nbhd _)).continuousOn.comp Complex.continuous_ofReal.continuousOn hmem).norm
  let φ : ℝ → ℝ := fun x => min (min (f x).re (1 - (f x).re)) (min ‖deriv f x‖ (1 - ‖deriv f x‖))
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩
    ((hf0.inf (continuousOn_const.sub hf0)).inf (hf1.inf (continuousOn_const.sub hf1)))
  have hm : 0 < φ x₀ := by
    have hcl := subset_closure (ofReal_mem_nbhd hε hx₀); simp only [φ, lt_min_iff]
    exact ⟨⟨(hI x₀ hx₀).1, by linarith [(hI x₀ hx₀).2]⟩, norm_pos_iff.2 (hf.deriv_ne_zero x₀ hcl), by linarith [hf.norm_deriv_lt_one x₀ hcl]⟩
  set m₀ := φ x₀; let ε₀ := min δ m₀; have hε₀ : 0 < ε₀ := lt_min hδ hm
  let ε₁ := ε₀ / (Y.card + 1); have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨rs, hrs, hsepY⟩ : ∃ rs > 0, ∀ y ∈ Y, ∀ y' ∈ Y, y' ≠ y → 2 * rs ≤ |y - y'| := by
    by_cases hS : Y.offDiag.Nonempty
    · obtain ⟨p, hp, hminp⟩ := Y.offDiag.exists_min_image (fun p => |p.1 - p.2|) hS
      exact ⟨|p.1 - p.2| / 2, half_pos (abs_pos.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2)), fun y hy y' hy' hne => by
        linarith [hminp (y, y') (Finset.mem_offDiag.2 ⟨hy, hy', hne.symm⟩)]⟩
    · exact ⟨1, one_pos, fun y hy y' hy' hne => absurd ⟨(y, y'), Finset.mem_offDiag.2 ⟨hy, hy', hne.symm⟩⟩ hS⟩
  choose b hb_d hb_im hb0 hb1 hb2 hb_other hb_bd using fun y => single_bump O y hδ hrs hε₁
  let h : ℂ → ℂ := fun z => ∑ y ∈ Y, b y z
  have hh_d : Differentiable ℂ h := Differentiable.fun_sum fun y _ => hb_d y
  have hh1 : ∀ z, deriv h z = ∑ y ∈ Y, deriv (b y) z := fun z => (HasDerivAt.fun_sum fun y _ => (hb_d y z).hasDerivAt).deriv
  have hh2 : ∀ z, deriv (deriv h) z = ∑ y ∈ Y, deriv (deriv (b y)) z := fun z => by
    rw [show deriv h = fun w => ∑ y ∈ Y, deriv (b y) w from funext hh1]
    exact (HasDerivAt.fun_sum fun y _ => ((hb_d y).differentiableOn.deriv isOpen_univ).differentiableAt univ_mem |>.hasDerivAt).deriv
  have hh_bd : ∀ x ∈ I, ‖h x‖ < ε₀ ∧ ‖deriv h x‖ < ε₀ ∧ ‖deriv (deriv h) x‖ < 4 * δ + ε₀ := fun x hx => by
    have hcard : (Y.card : ℝ) * ε₁ < ε₀ := by dsimp [ε₁]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    have hsum_lt : ∀ (F : ℝ → ℂ), (∀ y ∈ Y, ‖F y‖ < ε₁) → ‖∑ y ∈ Y, F y‖ < ε₀ := fun F hF =>
      (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun y hy => (hF y hy).le).trans_lt (by simpa [nsmul_eq_mul] using hcard))
    refine ⟨hsum_lt _ fun y _ => (hb_bd y x hx).1, by rw [hh1]; exact hsum_lt _ fun y _ => (hb_bd y x hx).2.1, ?_⟩
    rw [hh2]
    have hnear : ∑ y ∈ Y, (if |x - y| < rs then 4 * δ else 0) ≤ 4 * δ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hle : ((Y.filter fun y => |x - y| < rs).card : ℝ) ≤ 1 := Nat.cast_le_one.2 <|
        Finset.card_le_one.2 fun y₁ h₁ y₂ h₂ => by_contra fun hne => by
          simp only [Finset.mem_filter] at h₁ h₂
          linarith [hsepY y₁ h₁.1 y₂ h₂.1 (Ne.symm hne), abs_sub_le y₁ x y₂, abs_sub_comm y₁ x]
      nlinarith
    have h1 := (norm_sum_le Y fun y => deriv (deriv (b y)) x).trans (Finset.sum_le_sum fun y _ => (hb_bd y x hx).2.2.le)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1; linarith
  let g : ℂ → ℂ := fun z => f z + h z
  have hd1 : ∀ z ∈ nbhd (2 * ε), deriv g z = deriv f z + deriv h z := fun z hz =>
    deriv_add (hf.differentiableOn.differentiableAt ((isOpen_nbhd _).mem_nhds hz)) (hh_d z)
  have hd2 : ∀ x ∈ I, deriv (deriv g) x = deriv (deriv f) x + deriv (deriv h) x := fun x hx => by
    have hnh := (isOpen_nbhd _).mem_nhds (hmem hx)
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnh hd1)]
    exact deriv_add ((hf.differentiableOn.deriv (isOpen_nbhd _)).differentiableAt hnh)
      ((hh_d.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem)
  have hgw : ∀ w ∈ O, g w = f w ∧ deriv g w = deriv f w := fun w hw => by
    have h0 : h w = 0 := Finset.sum_eq_zero fun y _ => if hwy : w = y then hwy ▸ hb0 w else (hb_other y w (Finset.mem_erase.2 ⟨hwy, hw⟩)).1
    have h1 : deriv h w = 0 := by rw [hh1]; exact Finset.sum_eq_zero fun y _ => if hwy : w = y then hwy ▸ hb1 w else (hb_other y w (Finset.mem_erase.2 ⟨hwy, hw⟩)).2.1
    exact ⟨by simp [g, h0], by rw [hd1 w (hmem (hO w hw)), h1, add_zero]⟩
  refine ⟨g, ?_, hgw, fun y hy => ?_, fun z hz => ?_, ?_⟩
  · have hφ : ∀ x ∈ I, m₀ ≤ (f x).re ∧ m₀ ≤ 1 - (f x).re ∧ m₀ ≤ ‖deriv f x‖ ∧ m₀ ≤ 1 - ‖deriv f x‖ := fun x hx => by
      have h1 := isMinOn_iff.1 hmin x hx; simp only [le_min_iff] at h1; exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩
    have hgd : DifferentiableOn ℂ g (nbhd (2 * ε)) := hf.differentiableOn.add hh_d.differentiableOn
    set V := nbhd (2 * ε) ∩ deriv g ⁻¹' ({0}ᶜ ∩ ball 0 1)
    have hV : IsOpen V := (hgd.deriv (isOpen_nbhd _)).continuousOn.isOpen_inter_preimage (isOpen_nbhd _) (isOpen_compl_singleton.inter isOpen_ball)
    obtain ⟨δ', hδ', hδ'V⟩ := isCompact_image_I.exists_cthickening_subset_open hV fun _ ⟨x, hx, hx'⟩ => hx' ▸ ⟨hmem hx,
      by rw [hd1 x (hmem hx)]; have := hφ x hx; have := (hh_bd x hx).2.1.trans_le (min_le_right _ _)
         have hsub := norm_add_le (deriv f x + deriv h x) (-deriv h x); simp at hsub
         exact norm_pos_iff.1 (by linarith),
      mem_ball_zero_iff.2 (by rw [hd1 x (hmem hx)]; exact (norm_add_le _ _).trans_lt (by linarith [hφ x hx, (hh_bd x hx).2.1.trans_le (min_le_right _ _)]))⟩
    set ε' := min δ' ε; have hε' : 0 < ε' := lt_min hδ' hε
    have h2 : nbhd (2 * ε') ⊆ nbhd (2 * ε) := nbhd_mono (by linarith [min_le_right δ' ε])
    have hcl : closure (nbhd ε') ⊆ V := (nbhd_eq_thickening ε' ▸ closure_thickening_subset_cthickening ε' _).trans ((cthickening_mono (min_le_left _ _) _).trans hδ'V)
    exact ⟨ε', hε', InClass.of_deriv hε' (hgd.mono h2) (fun x hx => by simp [g, h, hf.im_eq_zero x (h2 hx), Complex.im_sum, hb_im])
      (fun x hx => by
        have habs := abs_lt.1 ((Complex.abs_re_le_norm (h x)).trans_lt ((hh_bd x hx).1.trans_le (min_le_right _ _)))
        have := hφ x hx; simp only [g, Complex.add_re]; exact ⟨by linarith, by linarith⟩)
      (fun _ hz => (hcl hz).2.1) (fun _ hz => mem_ball_zero_iff.1 (hcl hz).2.2)⟩
  · have hyO := hY hy; have hyI := hO y hyO
    have h2 : deriv (deriv h) y = δ := by
      rw [hh2, Finset.sum_eq_single y (fun y' _ hne => (hb_other y' y (Finset.mem_erase.2 ⟨hne.symm, hyO⟩)).2.2) (fun h' => absurd hy h')]
      exact hb2 y
    rw [hd2 y hyI, (hgw y hyO).2, h2, add_div, add_sub_cancel_left,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le,
      le_div_iff₀ (norm_pos_iff.2 (hf.deriv_ne_zero y (subset_closure (ofReal_mem_nbhd hε hyI))))]
    nlinarith [(hf.norm_deriv_lt_one y (subset_closure (ofReal_mem_nbhd hε hyI))).le]
  · obtain ⟨hzO, hzY⟩ := Finset.mem_sdiff.1 hz
    rw [hd2 z (hO z hzO), hh2, Finset.sum_eq_zero fun y hy =>
      (hb_other y z (Finset.mem_erase.2 ⟨fun heq => hzY (heq ▸ hy), hzO⟩)).2.2, add_zero]
  · have hεδ : ε₀ ≤ δ := min_le_left _ _
    refine (add_le_add (add_le_add (ciSup_le fun x => ?_) (ciSup_le fun x => ?_)) (ciSup_le fun x => ?_)).trans_eq (by ring : δ + δ + 5 * δ = 7 * δ)
    · rw [norm_sub_rev]; simpa [g] using (hh_bd x x.2).1.le.trans hεδ
    · rw [norm_sub_rev, hd1 x (hmem x.2), add_sub_cancel_left]; exact (hh_bd x x.2).2.1.le.trans hεδ
    · rw [norm_sub_rev, hd2 x x.2, add_sub_cancel_left]; linarith [(hh_bd x x.2).2.2]

namespace IFS

variable {N : ℕ} {ε ε' : ℝ}

private noncomputable def dualCylPt (Φ : IFS N ε) (w : List (Fin N)) (c x : ℝ) : ℝ :=
  (deriv (Φ.comp w.reverse) x).re * c + (Φ.dualProj (.fin w) x).re

private noncomputable def dualCylAt (Φ : IFS N ε) (k K : ℝ) (w : List (Fin N)) (x : ℝ) : Set ℝ :=
  uIcc (Φ.dualCylPt w k x) (Φ.dualCylPt w K x)

private def DualCylDisjoint (Φ : IFS N ε) (k K : ℝ) (i j : List (Fin N)) : Prop :=
  ∃ x ∈ I, Disjoint (Φ.dualCylAt k K i x) (Φ.dualCylAt k K j x)

private theorem abs_sub_le_cmax_pow_of_mem_dualCylAt (Φ : IFS N ε) {k K : ℝ} (hkK : k ≤ K) (w : List (Fin N))
    {x : ℝ} (hx : x ∈ I) {p q : ℝ} (hp : p ∈ Φ.dualCylAt k K w x) (hq : q ∈ Φ.dualCylAt k K w x) :
    |p - q| ≤ Φ.cmax ^ w.length * (K - k) := by
  refine (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hq hp)).trans ?_
  have hd : |(deriv (Φ.comp w.reverse) x).re| ≤ Φ.cmax ^ w.length :=
    (Complex.abs_re_le_norm _).trans (by simpa using Φ.norm_deriv_comp_le w.reverse (Φ.cl hx))
  rw [dualCylPt, dualCylPt, show ((deriv (Φ.comp w.reverse) x).re * K + (Φ.dualProj (.fin w) x).re) -
      ((deriv (Φ.comp w.reverse) x).re * k + (Φ.dualProj (.fin w) x).re) = (deriv (Φ.comp w.reverse) x).re * (K - k) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.2 hkK)]
  exact mul_le_mul_of_nonneg_right hd (sub_nonneg.2 hkK)

theorem exists_dualSSC_near (hN : 0 < N) (Φ : IFS N ε)
    (hI : ∀ i, ∀ x ∈ I, (Φ.f i x).re ∈ Ioo 0 1) (hnc : Φ.NoCoincidence) {r : ℝ} (hr : 0 < r) :
    ∃ ε' : ℝ, ∃ Ψ : IFS N ε', d2 Φ Ψ < r ∧ Ψ.DualSSC := by
  classical
  have hε := Φ.ε_pos
  obtain ⟨M, hM0, hM, -⟩ := Φ.exists_dualProj_bounds
  obtain ⟨A, η₀, hA0, hη₀, hcont⟩ := Φ.exists_dualProj_sub_le_d2
  set K := M + 1; set η := min η₀ (1 / (A + 1))
  have hη : 0 < η := by positivity
  set δ := min r η / 8; have hδ : 0 < δ := div_pos (lt_min hr hη) (by norm_num); have hkK : -K ≤ K := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Φ.cmax ^ (n + 1) * (K - -K) < δ / 3 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < δ / 3) (by linarith : 0 < K - -K)) Φ.cmax_lt_one
    rw [lt_div_iff₀ (by linarith)] at hn
    exact ⟨n, (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one Φ.cmax_nonneg Φ.cmax_lt_one.le (Nat.le_succ n)) (by linarith)).trans_lt hn⟩
  let Good (p : (Fin (n + 1) → Fin N) × (Fin (n + 1) → Fin N)) (t : ℝ) : Prop :=
    t ∈ I ∧ (Φ.DualCylDisjoint (-K) K (List.ofFn p.1) (List.ofFn p.2) →
      Disjoint (Φ.dualCylAt (-K) K (List.ofFn p.1) t) (Φ.dualCylAt (-K) K (List.ofFn p.2) t))
  have hinf : ∀ p, {t : ℝ | Good p t}.Infinite := fun p => by
    set a := List.ofFn p.1; set b := List.ofFn p.2
    by_cases hd : Φ.DualCylDisjoint (-K) K a b
    · obtain ⟨x, hx, hdx⟩ := hd
      have hc : ∀ (w : List (Fin N)) (c : ℝ), Tendsto (fun t : ℝ => Φ.dualCylPt w c t) (𝓝[I] x) (𝓝 (Φ.dualCylPt w c x)) := fun w c =>
        (((Complex.continuous_re.comp_continuousOn (((Φ.differentiableOn_comp w.reverse).deriv (isOpen_nbhd ε)).continuousOn.comp
            Complex.continuous_ofReal.continuousOn fun _ ht => Φ.mem ht)).mul continuousOn_const).add
          (Complex.continuous_re.comp_continuousOn ((Φ.differentiableOn_dualProj (.fin w)).continuousOn.comp
            Complex.continuous_ofReal.continuousOn fun _ ht => Φ.mem ht))) x hx
      have hev : ∀ᶠ t in 𝓝[I] x, Disjoint (Φ.dualCylAt (-K) K a t) (Φ.dualCylAt (-K) K b t) := by
        simp only [dualCylAt, uIcc, Set.disjoint_iff_inter_eq_empty, Set.Icc_inter_Icc, Set.Icc_eq_empty_iff, not_le] at hdx ⊢
        exact (((hc a (-K)).max (hc a K)).min ((hc b (-K)).max (hc b K))).eventually_lt
          (((hc a (-K)).min (hc a K)).max ((hc b (-K)).min (hc b K))) hdx
      obtain ⟨r₁, hr₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hlt : max (x - r₁ / 2) 0 < min (x + r₁ / 2) 1 := by
        simp only [max_lt_iff, lt_min_iff]; exact ⟨⟨by linarith, by linarith [hx.1]⟩, by linarith [hx.2], zero_lt_one⟩
      refine (Set.Icc_infinite hlt).mono fun t ht => ?_
      have h1 : t ∈ I := ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩
      exact ⟨h1, fun _ => hsub ⟨Metric.mem_ball.2 (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)]), h1⟩⟩
    · exact (Set.Icc_infinite zero_lt_one).mono fun t ht => ⟨ht, fun h' => absurd h' hd⟩
  have hW := List.finite_length_le (Fin N) n
  have hfin_ex : ∀ {F : Set ℝ}, F.Finite → {t : ℝ | t ∈ I ∧
      ((∃ v : List (Fin N), 0 < v.length ∧ v.length ≤ n ∧ (Φ.comp v t).re = t) ∨
        ∃ v : List (Fin N), v.length ≤ n ∧ (Φ.comp v t).re ∈ F)}.Finite := fun {F} hF =>
    ((hW.biUnion fun v _ => Set.finite_iUnion fun hv0 : 0 < v.length => by
        obtain ⟨x, hx, hne⟩ := hnc v [] (List.ne_nil_of_length_pos hv0)
        exact (finite_zeros hε ((Φ.differentiableOn_comp v).sub (Φ.differentiableOn_comp [])) ⟨x, hx, sub_ne_zero.2 hne⟩).subset
          (t := {t : ℝ | t ∈ I ∧ (Φ.comp v t).re = t})
          fun t ⟨ht, heq⟩ => ⟨ht, by show Φ.comp v t - Φ.comp [] t = 0; rw [Φ.comp_ofReal v ht, heq]; simp⟩).union
      (hW.biUnion fun v _ => hF.biUnion fun y _ =>
        Set.Subsingleton.finite (s := {t : ℝ | t ∈ I ∧ (Φ.comp v t).re = y})
          fun _ ha _ hb => Φ.injOn_re_comp v ha.1 hb.1 (ha.2.trans hb.2.symm))).subset <| by
      rintro t ⟨ht, ⟨v, hv0, hvn, heq⟩ | ⟨v, hvn, hvF⟩⟩
      · exact Or.inl (mem_biUnion hvn (mem_iUnion_of_mem hv0 ⟨ht, heq⟩))
      · exact Or.inr (mem_biUnion hvn (mem_biUnion hvF ⟨ht, rfl⟩))
  have hstep : ∀ (S : Finset ((Fin (n + 1) → Fin N) × (Fin (n + 1) → Fin N))),
      ∃ x : (Fin (n + 1) → Fin N) × (Fin (n + 1) → Fin N) → ℝ,
        (∀ p ∈ S, Good p (x p)) ∧
        ∀ p ∈ S, ∀ q ∈ S, ∀ v : List (Fin N), v.length ≤ n → (p ≠ q ∨ 0 < v.length) → (Φ.comp v (x p)).re ≠ x q := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨x, hgood, hsep⟩ := ih
      have hF : (⋃ q ∈ (S : Set _), ⋃ v ∈ {l : List (Fin N) | l.length ≤ n}, {(Φ.comp v (x q)).re}).Finite :=
        S.finite_toSet.biUnion fun _ _ => hW.biUnion fun _ _ => Set.finite_singleton _
      obtain ⟨t, ht_good, hex⟩ := ((hinf a).sdiff (hfin_ex hF)).nonempty
      have hxS : ∀ q ∈ S, Function.update x a t q = x q := fun q hq => Function.update_of_ne (ne_of_mem_of_not_mem hq ha) _ _
      refine ⟨Function.update x a t, fun p hp => ?_, fun p hp q hq v hv hne => ?_⟩
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · simpa using ht_good
        · rw [hxS p hp]; exact hgood p hp
      · rcases Finset.mem_insert.1 hp with rfl | hpS <;> rcases Finset.mem_insert.1 hq with rfl | hqS
        · rw [Function.update_self]; exact fun heq => hex ⟨ht_good.1, Or.inl ⟨v, hne.resolve_left (not_not.2 rfl), hv, heq⟩⟩
        · rw [Function.update_self, hxS q hqS]
          exact fun heq => hex ⟨ht_good.1, Or.inr ⟨v, hv, by rw [heq]; exact mem_biUnion hqS (mem_biUnion (x := []) (Nat.zero_le n) (by simp))⟩⟩
        · rw [hxS p hpS, Function.update_self]
          exact fun heq => hex ⟨ht_good.1, Or.inr ⟨[], Nat.zero_le n, by
            simp only [comp_nil, id, Complex.ofReal_re, ← heq]; exact mem_biUnion hpS (mem_biUnion hv rfl)⟩⟩
        · rw [hxS p hpS, hxS q hqS]; exact hsep p hpS q hqS v hv hne
  obtain ⟨x, hgood, hsep⟩ := hstep Finset.univ
  have hxI : ∀ p, x p ∈ I := fun p => (hgood p (Finset.mem_univ _)).1
  have hxd : ∀ p, Φ.DualCylDisjoint (-K) K (List.ofFn p.1) (List.ofFn p.2) →
      Disjoint (Φ.dualCylAt (-K) K (List.ofFn p.1) (x p)) (Φ.dualCylAt (-K) K (List.ofFn p.2) (x p)) := fun p => (hgood p (Finset.mem_univ _)).2
  have hxs : ∀ p q (v : List (Fin N)), v.length ≤ n → (p ≠ q ∨ 0 < v.length) → (Φ.comp v (x p)).re ≠ x q :=
    fun p q => hsep p (Finset.mem_univ _) q (Finset.mem_univ _)
  let W : Finset (List (Fin N)) := hW.toFinset
  let Bad (p : (Fin (n + 1) → Fin N) × (Fin (n + 1) → Fin N)) : Prop := ¬ Φ.DualCylDisjoint (-K) K (List.ofFn p.1) (List.ofFn p.2)
  let O : Finset ℝ := Finset.univ.biUnion fun p => W.image fun w => (Φ.comp w (x p)).re
  let Y (ℓ : Fin N) : Finset ℝ := (Finset.univ.filter fun p => p.1 0 < p.2 0 ∧ Bad p ∧ p.1 0 = ℓ).image x
  have hmemO : ∀ p {w : List (Fin N)}, w.length ≤ n → (Φ.comp w (x p)).re ∈ O := fun p {w} hw =>
    Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_image.2 ⟨w, (Set.Finite.mem_toFinset _).2 hw, rfl⟩⟩
  have hxpO : ∀ p, x p ∈ O := fun p => by simpa using hmemO p (w := []) (Nat.zero_le n)
  have hOsub : ∀ w ∈ O, w ∈ I := fun w hw => by
    obtain ⟨p, -, hmem⟩ := Finset.mem_biUnion.1 hw; obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hmem; exact Φ.re_comp_mem_I v (hxI p)
  choose g hg using fun i => proposition_4_2 hε (Φ.inClass i) (hI i) O (Y i) (Finset.image_subset_iff.2 fun p _ => hxpO p) hOsub hδ
  choose εi hεi hgεi using fun i => (hg i).1
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min εi
  let Ψ : IFS N (εi j₀) := ⟨g, hεi j₀, fun i =>
    have h2 := nbhd_mono (by linarith [hj₀ i] : 2 * εi j₀ ≤ 2 * εi i)
    have hcl := closure_mono (nbhd_mono (hj₀ i))
    InClass.of_deriv (hεi j₀) ((hgεi i).differentiableOn.mono h2) (fun x hx => (hgεi i).im_eq_zero x (h2 hx))
      (hgεi i).re_mem_I (fun z hz => (hgεi i).deriv_ne_zero z (hcl hz)) (fun z hz => (hgεi i).norm_deriv_lt_one z (hcl hz))⟩
  have hd : d2 Φ Ψ < min r η := by
    have hle : d2 Φ Ψ ≤ 7 * δ := ciSup_le fun i => (hg i).2.2.2.2
    dsimp only [δ] at hle; linarith [lt_min hr hη]
  refine ⟨εi j₀, Ψ, hd.trans_le (min_le_left _ _), ?_⟩
  have hx_inj : Function.Injective x := fun p q h => by_contra fun hne => hxs p q [] (Nat.zero_le _) (Or.inl hne) (by simpa using h)
  have hY_mem : ∀ p ℓ, x p ∈ Y ℓ ↔ p.1 0 < p.2 0 ∧ Bad p ∧ p.1 0 = ℓ := fun p ℓ => by simp [Y, hx_inj.eq_iff]
  have hZ_self : ∀ p {ℓ}, ¬ (p.1 0 < p.2 0 ∧ Bad p ∧ p.1 0 = ℓ) → x p ∈ O \ Y ℓ := fun p {ℓ} h =>
    Finset.mem_sdiff.2 ⟨hxpO p, fun hY => h ((hY_mem p ℓ).1 hY)⟩
  have hZ_tail : ∀ p {w : List (Fin N)}, 0 < w.length → w.length ≤ n → ∀ ℓ, (Φ.comp w (x p)).re ∈ O \ Y ℓ := fun p {w} hw0 hwn ℓ =>
    Finset.mem_sdiff.2 ⟨hmemO p hwn, fun hY => by obtain ⟨q, -, hqx⟩ := Finset.mem_image.1 hY; exact hxs p q w hwn (Or.inr hw0) hqx.symm⟩
  have hcomp_eq : ∀ p (v : List (Fin N)), v.length ≤ n + 1 →
      Ψ.comp v (x p) = Φ.comp v (x p) ∧ deriv (Ψ.comp v) (x p) = deriv (Φ.comp v) (x p) := fun p v => by
    induction v with
    | nil => intro _; simp
    | cons j u ih =>
      intro hv
      obtain ⟨ih0, ih1⟩ := ih (by simp at hv; omega)
      have hj := (hg j).2.1 _ (hmemO p (w := u) (by simp at hv; omega))
      rw [← Φ.comp_ofReal u (hxI p)] at hj
      exact ⟨by change g j (Ψ.comp u (x p)) = Φ.f j (Φ.comp u (x p)); rw [ih0, hj.1],
        by rw [Ψ.deriv_comp_cons j u (Ψ.cl (hxI p)), Φ.deriv_comp_cons j u (Φ.cl (hxI p)), ih0, ih1]; exact congrArg (· * _) hj.2⟩
  have hshift : ∀ p (v : Fin (n + 1) → Fin N),
      Ψ.dualCylAt (-K) K (List.ofFn v) (x p) =
        (· + (Ψ.nonlin (v 0) (x p) - Φ.nonlin (v 0) (x p)).re) '' Φ.dualCylAt (-K) K (List.ofFn v) (x p) := fun p v => by
    set w := List.ofFn v
    have hd1 := (hcomp_eq p w.reverse (by simp [w])).2
    have hd2 : Ψ.dualProj (.fin w) (x p) = Φ.dualProj (.fin w) (x p) + (Ψ.nonlin (v 0) (x p) - Φ.nonlin (v 0) (x p)) := by
      rw [Ψ.dualProj_fin_eq_sum, Φ.dualProj_fin_eq_sum, List.length_ofFn, Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∀ m ∈ Finset.range n, Ψ.dualTerm (.fin w) (m + 1) (x p) = Φ.dualTerm (.fin w) (m + 1) (x p) := fun m hm => by
        have hm' : m + 1 < n + 1 := by rw [Finset.mem_range] at hm; omega
        have hg' : (Word.fin w).get? (m + 1) = some (v ⟨m + 1, hm'⟩) := by simp [Word.get?, w, hm']
        rw [Ψ.dualTerm_of_get?_eq_some hg', Φ.dualTerm_of_get?_eq_some hg']
        set u := ((Word.fin w).take (m + 1)).reverse
        have hul : u.length = m + 1 := by simp [u, Word.take, w]; omega
        obtain ⟨hc0, hc1⟩ := hcomp_eq p u (by omega)
        have hZ1 := ((hg (v ⟨m + 1, hm'⟩)).2.1 _ (hmemO p (w := u) (by omega))).2
        have hZ2 := (hg (v ⟨m + 1, hm'⟩)).2.2.2.1 _ (hZ_tail p (w := u) (by omega) (by omega) _)
        rw [hc0, hc1, Φ.comp_ofReal u (hxI p)]; unfold nonlin; exact congrArg (· * _) (congrArg₂ (· / ·) hZ2 hZ1)
      have h0 : ∀ {η : ℝ} (Θ : IFS N η), Θ.dualTerm (.fin w) 0 (x p) = Θ.nonlin (v 0) (x p) := fun Θ => by
        rw [Θ.dualTerm_of_get?_eq_some (i := v 0) (by simp [Word.get?, w])]; simp [Word.take]
      rw [Finset.sum_congr rfl htail, h0 Ψ, h0 Φ]; ring
    rw [dualCylAt, dualCylAt, image_add_const_uIcc]
    simp only [dualCylPt, hd1, hd2, Complex.add_re, add_assoc]
  have hcyl : ∀ p (v : Fin (n + 1) → Fin N), x p ∈ O \ Y (v 0) →
      Ψ.dualCylAt (-K) K (List.ofFn v) (x p) = Φ.dualCylAt (-K) K (List.ofFn v) (x p) := fun p v hZ0 => by
    have hnl : Ψ.nonlin (v 0) (x p) = Φ.nonlin (v 0) (x p) := by
      unfold nonlin; exact congrArg₂ (· / ·) ((hg (v 0)).2.2.2.1 _ hZ0) ((hg (v 0)).2.1 _ (hxpO p)).2
    simpa [hnl] using hshift p v
  intro i j hij
  wlog hlt : i 0 < j 0 generalizing i j
  · obtain ⟨t, ht, hne⟩ := this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    exact ⟨t, ht, hne.symm⟩
  let p : (Fin (n + 1) → Fin N) × (Fin (n + 1) → Fin N) := (fun m => i m, fun m => j m)
  have ht := hxI p
  have hdisj : Disjoint (Ψ.dualCylAt (-K) K (List.ofFn p.1) (x p)) (Ψ.dualCylAt (-K) K (List.ofFn p.2) (x p)) := by
    by_cases hb : Bad p
    · have hyY : x p ∈ Y (p.1 0) := (hY_mem p _).2 ⟨hlt, hb, rfl⟩
      set d := (Ψ.nonlin (p.1 0) (x p) - Φ.nonlin (p.1 0) (x p)).re
      have hτ : δ ≤ |d| := by
        rw [Complex.abs_re_eq_norm.2 (by rw [Complex.sub_im, Ψ.im_nonlin_ofReal _ (Ψ.mem ht), Φ.im_nonlin_ofReal _ (Φ.mem ht), sub_zero])]
        exact (hg _).2.2.1 _ hyY
      have hbad : (Φ.dualCylAt (-K) K (List.ofFn p.1) (x p) ∩ Φ.dualCylAt (-K) K (List.ofFn p.2) (x p)).Nonempty :=
        not_disjoint_iff_nonempty_inter.1 fun h => hb ⟨x p, ht, h⟩
      rw [hcyl p p.2 (hZ_self p fun h => hlt.ne h.2.2), hshift p p.1, Set.disjoint_left]
      obtain ⟨z₀, hz1, hz2⟩ := hbad
      rintro _ ⟨a, ha, rfl⟩ hb'
      have hA := (Φ.abs_sub_le_cmax_pow_of_mem_dualCylAt hkK _ ht ha hz1).trans_lt (by simpa using hn)
      have hB := (Φ.abs_sub_le_cmax_pow_of_mem_dualCylAt hkK _ ht hb' hz2).trans_lt (by simpa using hn)
      have h3 : |d| ≤ |a + d - z₀| + |a - z₀| := by simpa using abs_sub (a + d - z₀) (a - z₀)
      linarith
    · have hZ0 : ∀ ℓ, x p ∈ O \ Y ℓ := fun ℓ => hZ_self p fun h => hb h.2.1
      rw [hcyl p p.1 (hZ0 _), hcyl p p.2 (hZ0 _)]; exact hxd p (not_not.1 hb)
  have hmem' : ∀ (w : ℕ → Fin N),
      (Ψ.dualProj (.inf w) (x p)).re ∈ Ψ.dualCylAt (-K) K (List.ofFn fun m : Fin (n + 1) => w m) (x p) := fun w => by
    have hpre : Word.inf w = (Word.inf fun m => w (m + (n + 1))).prepend (List.ofFn fun m : Fin (n + 1) => w m) := by
      change Word.inf w = Word.inf fun m => _; congr 1; funext m; simp only [List.length_ofFn]
      split_ifs with hm; · cases m <;> simp
      · congr 1; omega
    rw [hpre, dualCylAt, dualCylPt, dualCylPt, Ψ.dualProj_prepend _ (.inf _) (Ψ.cl ht), Ψ.comp_ofReal _ ht, mem_uIcc]
    simp only [Complex.add_re, Complex.mul_re, Ψ.im_deriv_comp_ofReal _ (Ψ.mem ht), zero_mul, sub_zero]
    have hη' := hd.trans_le (min_le_right _ _)
    have h3 : A * d2 Φ Ψ < 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < A + 1)).1 (hη'.trans_le (min_le_right _ _)); nlinarith [d2_nonneg Φ Ψ]
    set y := (Ψ.comp (List.ofFn fun m : Fin (n + 1) => w m).reverse (x p)).re
    have hy : y ∈ I := Ψ.re_comp_mem_I _ ht
    have h1 := hcont Ψ (hη'.trans_le (min_le_left _ _)) (.inf fun m => w (m + (n + 1))) y hy
    have h2 := hM (.inf fun m => w (m + (n + 1))) y (Φ.cl hy)
    have htr := norm_sub_norm_le (Ψ.dualProj (.inf fun m => w (m + (n + 1))) y) (Φ.dualProj (.inf fun m => w (m + (n + 1))) y)
    rw [norm_sub_rev] at htr
    obtain ⟨hs1, hs2⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans (by linarith))
    rcases le_total 0 (deriv (Ψ.comp (List.ofFn fun m : Fin (n + 1) => w m).reverse) (x p)).re with ha | ha
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  exact ⟨x p, ht, fun heq => Set.disjoint_left.1 hdisj (heq ▸ hmem' i) (hmem' j)⟩

end IFS

end AnalyticESC
