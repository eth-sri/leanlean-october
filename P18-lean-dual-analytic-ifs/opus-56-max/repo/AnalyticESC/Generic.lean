import AnalyticESC.Separation

noncomputable section
namespace Challenge
open Set Metric MeasureTheory Filter Topology

/-- common fixed point -/
def Fix (f : Fin N → ℂ → ℂ) := ∃ x : I, ∀ i, (f i x).re = x

variable {f g : Fin N → ℂ → ℂ} {e c K m : ℝ} (S : Sys f e c K m)
include S

theorem Sys.le_d2 (S' : Sys g e' c' K' m') i (hx : x ∈ I) (j : Fin 3) : ‖deriv^[j] (f i) x - deriv^[j] (g i) x‖ ≤ d2 f g :=
  le_ciSup_of_le (finite_range _).bddAbove i ((le_sup (lt_min S.e0 S'.e0) ((((S.d i).iterated_deriv j).mono (nb_mono (by simp))).sub
    (((S'.d i).iterated_deriv j).mono (nb_mono (by simp)))) hx).trans ((Finset.single_le_sum
      (f := fun j : Fin 3 => ⨆ x : I, ‖deriv^[j] (f i) x - deriv^[j] (g i) x‖) (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
        (Finset.mem_univ j)).trans_eq (Fin.sum_univ_three _)))

theorem Sys.op (h : Sep f) (h' : 2 ≤ N → ¬ Fix f) :
    ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → Sep g ∧ (2 ≤ N → ¬ Fix g) := by
  by_contra! hc
  choose g hg hd hs using fun k : ℕ => hc (1 / (k + 1)) (by positivity)
  choose ε hε hg using hg
  choose c' K' m' S' using fun k => exSys (hε k) (hg k)
  have lims i {x : ℕ → I} {X} (hx : Lim x X) (j : Fin 3) : Lim (fun k => deriv^[j] (g k i) (x k)) (deriv^[j] (f i) X) := by
    simpa using (((S.d i).iterated_deriv j X (S.nb X.2)).continuousAt.tendsto.comp ((Complex.continuous_ofReal.tendsto _).comp
      ((continuous_subtype_val.tendsto X).comp hx))).sub (squeeze_zero_norm (fun k => (S.le_d2 (S' k) i (x k).2 j).trans (hd k).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
  have limQ i {x : ℕ → I} {X} (hx : Lim x X) : Lim (fun k => Q (g k i) _) (Q _ X) := (lims i hx 2).div (lims i hx 1) (S.n1 i (S.nb X.2))
  have c1 := S.c1
  have K0 := S.K0
  obtain ⟨B, hB⟩ : ∃ B, (1 - (1 + c) / 2) * B = (1 - c) * K + 1 := ⟨_, mul_div_cancel₀ _ (by linarith)⟩
  have lim l : ∀ {x : ℕ → I} {X}, Lim x X → Lim (fun k => Q (comp (g k) l) (x k)) (Q (comp f l) X) := by
    induction l using List.reverseRecOn with
    | nil => simp [comp, logDeriv_apply]
    | append_singleton l i ih =>
      intro x X hx
      have h1 := ih (x := fun k => ⟨(g k i _).re, (hg k _).3 _ (x k).2⟩) (X := ⟨(f i X).re, S.re _ _ X.2⟩)
        (tendsto_subtype_rng.2 ((Complex.continuous_re.tendsto _).comp (lims i hx 0)))
      simp_rw [← fun k => (S' k).ofReal i ((S' k).nb (x k).2), ← S.ofReal i (S.nb X.2)] at h1
      simp_rw [fun k => (S' k).Q_app l [i] ((S' k).nb (x k).2), S.Q_app l [i] (S.nb X.2)]
      exact (limQ i hx).add ((lims i hx 1).mul h1)
  rcases (hyperfilter ℕ).em fun k => ¬ Sep (g k) with hA | hA
  · obtain ⟨v, hv⟩ := (hA.mono fun hk => by simpa [Sep] : ∀ᶠ k in hyperfilter ℕ, ∃ v w, v 0 ≠ w 0 ∧ ∀ x ∈ I, H (g k) v x = H (g k) w x).choice
    obtain ⟨w, hw⟩ := hv.choice
    obtain ⟨V, hV⟩ := ulim v
    obtain ⟨W, hW⟩ := ulim w
    obtain ⟨k, h1, h2, h3⟩ := ((hV.eventually (agree 1 V)).and ((hW.eventually (agree 1 W)).and hw)).exists
    obtain ⟨x, hx, hne⟩ := h V W (h1 0 one_pos ▸ h2 0 one_pos ▸ h3.1)
    have h5 V n := lim (pre V n).reverse (X := ⟨x, hx⟩) tendsto_const_nhds
    refine hne (sub_eq_zero.1 (tendsto_nhds_unique ((S.tH V (S.nb hx)).sub (S.tH W (S.nb hx))) (squeeze_zero_norm (fun n =>
      le_of_tendsto ((h5 V n).sub (h5 W n)).norm ?_)
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [S.c0 (V 0)]) (by linarith : (1 + c) / 2 < 1)).mul_const (B + B)).trans_eq (by simp)))))
    filter_upwards [(by
    by_contra h0
    obtain ⟨i, hi⟩ := ((Ultrafilter.eventually_not.2 h0).mono fun k => not_forall.1).choice
    obtain ⟨x, hx⟩ := (hi.mono fun k => not_forall.1).choice
    obtain ⟨j, hj⟩ := ulim i
    obtain ⟨X, hX⟩ := ulim x
    have h2 : ∀ᶠ k in hyperfilter ℕ, i k = j := by simpa [Lim] using hj
    have h3 := S.b j X (S.nb X.2)
    obtain ⟨k, h4, h5, h6, h7⟩ := (hx.and (h2.and (((lims j hX 1).norm.eventually_lt_const (u := (1 + c) / 2) (by simp
                                                                                                                  linarith)).and
      ((limQ j hX).norm.eventually_lt_const (u := (1 - c) * K + 1) (by linarith))))).exists
    bound : ∀ᶠ k in hyperfilter ℕ, ∀ i, ∀ x : I, ‖deriv (g k i) x‖ ≤ (1 + c) / 2 ∧ ‖Q (g k i) x‖ ≤ (1 - (1 + c) / 2) * B), hV.eventually (agree n V), hW.eventually (agree n W), hw] with k h1 h2 h3 h4
    have b i x hx := h1 i ⟨x, hx⟩
    have key w : ‖H (g k) w x - Q (F (g k) w n) x‖ ≤ ((1 + c) / 2) ^ n * B := by
      rw [(S' k).coc w n ((S' k).nb hx)]
      simpa using (S' k).CL b (g' := 0) (fun x hx => by simpa using (S' k).HI b (by nlinarith) _ hx) (pre w n).reverse x hx
    have := norm_sub_le_of_le (key (w k)) (key (v k))
    grind
  · have hB := hA.mono fun k hk => hs k (not_not.1 hk)
    obtain ⟨k, hN, -⟩ := hB.exists
    obtain ⟨x, hx⟩ := (hB.mono fun k hk => hk.2).choice
    obtain ⟨X, hX⟩ := ulim x
    exact h' hN ⟨X, fun i => tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (lims i hX 0))
      (((continuous_subtype_val.tendsto X).comp hX).congr' (hx.mono fun k hk => (hk i).symm))⟩

set_option maxHeartbeats 1000000 in
theorem Sys.de (hr : 0 < r) : ∃ g, (InUnionClass g ∧ Sep g ∧ (2 ≤ N → ¬ Fix g)) ∧ d2 f g < r := by
  obtain ⟨h, h0, h1⟩ := exists_between (lt_min S.e0 one_pos)
  rw [lt_min_iff] at h1
  let p := 1 + h
  have hp : (p : ℂ) ∈ nbhd e := ⟨1, by simpa [p, abs_of_pos h0] using h1.1⟩
  let P z : ℂ := (p - z) / 3
  have hP z (hz : z ∈ nbhd h) : 0 < (P z).re ∧ ‖P z‖ ≤ 1 := by
    obtain ⟨x, hx, hz⟩ := hz
    have h2 := Complex.abs_re_le_norm (z - x)
    have h3 := norm_sub_le (p - x : ℂ) (z - x)
    rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real] at h3
    simp [P] at h2 ⊢
    grind [Real.norm_eq_abs]
  let s z := P z ^ (2⁻¹ : ℂ)
  have hs z (hz : z ∈ nbhd h) : s z ^ 2 = P z ∧ ‖s z‖ ≤ 1 ∧ s z ≠ 0 ∧ HasDerivAt s (-(s z)⁻¹ / 6) z := by
    have h2 : s z ^ 2 = P z := by aesop
    have h3 : P z ≠ 0 := fun h => by simpa [h] using hP z hz
    refine ⟨h2, ?_, by grind, ?_⟩
    grind [ norm_pow, sq_le_one_iff₀]
    · refine ((((hasDerivAt_id z).const_sub _).div_const 3).cpow_const (.inl (hP z hz).1)).congr_deriv ?_
      change 2⁻¹ * P z ^ _ * _ = _
      rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
      grind
  have hσ y (hy : ↑y ∈ nbhd h) : 0 ≤ (p - y) / 3 ∧ P y = ((p - y) / 3 : ) ∧ s y = √((p - y) / 3) := by
    have h2 := (hP y hy).1
    have h3 : P y = ((p - y) / 3 : ) := by aesop
    rw [h3, Complex.ofReal_re] at h2
    refine ⟨h2.le, h3, ?_⟩
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h2.le, ← h3]
    aesop
  let L i := ‖deriv (f i) p‖ / (2 * (i + 1))
  have hL i : 0 < L i ∧ L i ≤ 1 / 2 := by
    have h2 := S.b i _ hp
    have h3 := S.m0.trans_le h2.1
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith [S.c1]
  let T0 (β : ℝ) i z := β * 0 ^ i.1 + L i * (P z * s z)
  let T1 i z := -(L i / 2 * s z)
  let T2 i z := L i / 12 * (s z)⁻¹
  have d1 β i z (hz : z ∈ nbhd h) : HasDerivAt (T0 β i) (T1 i z) z := by
    obtain ⟨h2, -, h3, h4⟩ := hs z hz
    refine (((((hasDerivAt_id z).const_sub _).div_const 3).mul h4).const_mul _).const_add _ |>.congr_deriv ?_
    grind
  have d3 i z hz : HasDerivAt (T1 i) (T2 i z) z :=
    ((hs z hz).2.2.2.const_mul _).neg.congr_deriv (by grind)
  let D β := ⨆ i, (⨆ x : I, ‖f i x - T0 β i x‖) + (⨆ x : I, ‖deriv (f i) x - T1 i x‖) + ⨆ x : I, ‖deriv (deriv (f i)) x - T2 i x‖
  have ev κ {b } hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * κ < b :=
    (((continuous_mul_const κ).tendsto' 0 0 (zero_mul κ)).mono_left nhdsWithin_le_nhds).eventually_lt_const hb
  obtain ⟨t, t1, t2, t3, t0 ⟩ := ((ev (1 + m) S.m0).and ((ev (D 0) hr).and ((ev (D (1 / 2)) hr).and self_mem_nhdsWithin))).exists
  have m0 := S.m0
  have t4 : 0 < 1 - t := by nlinarith
  let G β i z := (1 - t) • f i z + t • T0 β i z
  have g1 β i z hz : HasDerivAt (G β i) _ z :=
    ((S.d i z (nb_mono h1.1.le hz)).differentiableAt.hasDerivAt.const_smul (1 - t)).add ((d1 β i z hz).const_smul t)
  have g2 β i z hz :=
    (((S.d i z (nb_mono h1.1.le hz)).deriv.differentiableAt.hasDerivAt.const_smul (1 - t)).add ((d3 i z hz).const_smul t)).congr_of_eventuallyEq
      (eventually_of_mem (nb_open.mem_nhds hz) fun z hz => (g1 β i z hz).deriv)
  have gd β : d2 f (G β) = t * D β := by
    have h (a b : ℂ) : ‖a - ((1 - t) • a + t • b)‖ = t * ‖a - b‖ := by
      rw [show a - _ = t • (a - b) by module, norm_smul, Real.norm_of_nonneg t0.le]
    simp only [d2, D, Real.mul_iSup_of_nonneg t0.le, mul_add, (g1 β _ _ (mem_nb h0 (Subtype.prop _))).deriv, (g2 β _ _ (mem_nb h0 (Subtype.prop _))).deriv, G, h]
  have gb β i z (hz : z ∈ nbhd h) : deriv (G β i) z ≠ 0 ∧ ‖deriv (G β i) z‖ ≤ (1 - t) * c + t := by
    have h2 := S.b i z (nb_mono h1.1.le hz)
    have h3 : ‖t • T1 i z‖ ≤ t * 1 := by
      rw [norm_smul, Real.norm_of_nonneg t0.le]
      have := (hs z hz).2.1
      have := hL i
      gcongr
      simp [T1, Real.norm_of_nonneg this.1.le ]
      nlinarith
    have h4 : ‖(1 - t) • deriv (f i) z‖ = (1 - t) * ‖deriv (f i) z‖ := by rw [norm_smul, Real.norm_of_nonneg t4.le]
    rw [(g1 β i z hz).deriv]
    refine ⟨fun h => ?_, (norm_add_le_of_le (h4.trans_le (mul_le_mul_of_nonneg_left h2.2.1 t4.le)) h3).trans_eq (by ring)⟩
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h4
    nlinarith
  have rG β i (y : ℝ) (hy : ↑y ∈ nbhd h) : G β i y = ((1 - t) * (f i y).re + t * (β * 0 ^ i.1 + L i * ((p - y) / 3 * √((p - y) / 3))) : ) := by
    change _ • f i y + t • (β * 0 ^ i.1 + _) = _
    rw [(hσ y hy).2.1, (hσ y hy).2.2, S.ofReal i (nb_mono h1.1.le hy)]
    simp
    ring
  have re β (hβ : β ∈ Icc 0 (1 / 2)) i y (hy : y ∈ I) : (G β i y).re ∈ I := by
    rw [rG β i y (mem_nb h0 hy), Complex.ofReal_re]
    have h2 : _ ∈ I := ⟨(hσ y (mem_nb h0 hy)).1, by grind⟩
    have h3 : _ ∈ I := ⟨by positivity, Real.sqrt_le_one.2 h2.2⟩
    have h5 : _ ^ i.1 ∈ I := ⟨by positivity, pow_le_one₀ le_rfl zero_le_one⟩
    refine convex_Icc _ 1 (S.re i y hy) ?_ t4.le t0.le (by ring)
    have h9 := mul_le_mul hβ.2 h5.2 h5.1 (by norm_num)
    have h10 := mul_le_mul (hL i).2 (mul_le_mul h2.2 h3.2 h3.1 zero_le_one) (mul_nonneg h2.1 h3.1) (by norm_num)
    grind [add_nonneg, mul_nonneg]
  have hc : (1 - t) * c + t < 1 := by nlinarith [S.c1]
  have S' β hβ {e' } h2 (h3 : e' < h) :=
    exSys' h2 h3 (fun i => DifferentiableOn.analyticOnNhd (fun z hz => (g1 β i z hz).differentiableAt.differentiableWithinAt) nb_open)
      fun i y hy => by rw [rG β i y hy, Complex.ofReal_im] (re β hβ) fun i z hz =>
        have h4 := gb β i z (cl_sub h2 h3 hz)
        ⟨h4.1, h4.2.trans_lt hc⟩
  have main β (hβ : β ∈ Icc 0 (1 / 2)) : InUnionClass (G β) ∧ Sep (G β) := by
    obtain ⟨c₂, K₂, m₂, S₂⟩ := S' β hβ (half_pos h0) (half_lt_self h0)
    refine ⟨⟨_, half_pos (half_pos h0), fun i => S₂.cls [i] (by simp)⟩, fun v w hv => ?_⟩
    by_contra! hH
    have hev : ∀ᶠ y in 𝓝[<] p, y ∈ Ioo 1 p := Ioo_mem_nhdsLT (by linarith)
    have h1I : 1 ∈ I := by simp
    have h2 y (hy : y ∈ Ioo 1 p) : ‖(y : ℂ) - (1 : ℝ)‖ = y - 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
      grind
    have hI y (hy : y ∈ Ioo 1 p) : ↑y ∈ nbhd h := ⟨1, by grind⟩
    have ls :=
      ((Continuous.tendsto' (by fun_prop) p 0 (by simp)).mono_left nhdsWithin_le_nhds).congr'
        (hev.mono fun y hy => (hσ y (hI y hy)).2.2.symm)
    have cn {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u _) : Tendsto (fun y : ℝ => u y) (𝓝[<] p) _ :=
      ((hu _ hp).continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto _)).mono_left nhdsWithin_le_nhds
    have q i : Tendsto (fun y : ℝ => s y * Q (G β i) y) (𝓝[<] p) (𝓝 (t • (L i / 12 ) / (1 - t) • deriv (f i) p)) := by
      have h3 := (((ls.mul (cn (S.d i).deriv.deriv)).const_smul (1 - t)).add_const (t • (L i / 12 : ℂ))).div
        (((cn (S.d i).deriv).const_smul (1 - t)).add ((ls.const_mul (L i / 2 : ℂ)).neg.const_smul t)) (by simpa using smul_ne_zero t4.ne' (S.n1 i hp))
      simp only [zero_mul, smul_zero, zero_add, mul_zero, neg_zero, add_zero] at h3
      refine h3.congr' (hev.mono fun y hy => ?_)
      have h4 := (hs y (hI y hy)).2.2.1
      change _ / _ = s y * (deriv (deriv (G β i)) y / deriv (G β i) y)
      rw [(g2 β i y (hI y hy)).deriv, (g1 β i y (hI y hy)).deriv, ← mul_div_assoc]
      congr
      simp only [T2, Complex.real_smul]
      field_simp
    have hc' : 0 < (1 - t) * c + t := by nlinarith [S.c0 (v 0)]
    have b v : Tendsto (fun y : ℝ => s y * (deriv (G β (v 0)) y * H (G β) (sh 1 v) (G β (v 0) y))) (𝓝[<] p) (𝓝 0) := by
      obtain ⟨c₃, K₃, m₃, S₃⟩ := S' β hβ (mul_pos hc' h0) (by nlinarith)
      refine squeeze_zero_norm' (hev.mono fun y hy => norm_mul_le_of_le le_rfl (norm_mul_le_of_le ((gb β _ y (hI y hy)).2.trans hc.le)
        (S₃.H_le _ ⟨_, re β hβ (v 0) 1 h1I, ?_⟩))) (by simpa using ls.norm.mul_const _)
      rw [← S₃.ofReal _ (S₃.nb h1I)]
      exact (nb_convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (g1 β _ z hz).differentiableAt) (fun z hz => (gb β _ z hz).2)
        (mem_nb h0 h1I) (by grind)).trans_lt (mul_lt_mul_of_pos_left (by grind) hc')
    have h4 i : ‖t • (L i / 12 ) / (1 - t) • deriv (f i) p‖ = t / (24 * (1 - t) * (i + 1)) := by
      have := norm_pos_iff.2 (S.n1 i hp)
      rw [norm_div, norm_smul, norm_smul, Real.norm_of_nonneg t0.le, Real.norm_of_nonneg t4.le, norm_div, Complex.norm_real, Real.norm_of_nonneg (hL i).1.le]
      simp [L ]
      field_simp
      norm_num
    have h5 := congrArg norm (tendsto_nhds_unique_of_eventuallyEq ((q (v 0)).add (b v)) ((q (w 0)).add (b w)) (by
      filter_upwards [hev] with y hy
      obtain ⟨c₄, K₄, m₄, S₄⟩ := S' β hβ (e' := (y - 1 + h) / 2) (by grind) (by grind)
      have h3 : ↑y ∈ nbhd ((y - 1 + h) / 2) := ⟨1, by grind⟩
      have h4 := S₄.ident ((S₄.anH v).sub (S₄.anH w)) [] (fun x hx => sub_eq_zero.2 (hH x hx)) y h3
      rw [Pi.sub_apply, S₄.coc v 1 h3, S₄.coc w 1 h3] at h4
      rw [← mul_add, ← mul_add]
      exact congrArg _ (sub_eq_zero.1 h4)))
    rw [add_zero, add_zero, h4, h4] at h5
    field_simp at h5
    exact hv (Fin.ext (by simp_all))
  by_contra! hH
  have F β (hβ : β ∈ Icc 0 (1 / 2)) (hd : t * D β < r) : 2 ≤ N ∧ Fix (G β) := by
    by_contra h'
    exact (hH _ (by grind)).not_gt (gd β ▸ hd)
  obtain ⟨hN, x, hx⟩ := F 0 (by norm_num) t2
  obtain ⟨-, y, hy⟩ := F (1 / 2) (by norm_num) t3
  obtain ⟨c₂, K₂, m₂, S₂⟩ := S' 0 (by norm_num) (half_pos h0) (half_lt_self h0)
  let i : Fin N := ⟨1, hN⟩
  let j : Fin N := ⟨0, by grind⟩
  have h3 := hy i
  rw [show G _ i = G 0 i by grind] at h3
  have h6 : G (1 / 2) j y = G 0 j y + (t / 2 : ℝ) := by simp [G, T0, j]
                                                        ring
  have h7 := congrArg Complex.re h6
  rw [hy, ← (by
    have h1 : ‖G 0 i x - G 0 i y‖ ≤ c₂ ^ 1 * ‖(x - y : ℂ)‖ := S₂.lip [i] (S₂.nb x.2) (S₂.nb y.2)
    rw [(S₂.ofReal i (S₂.nb x.2)).trans (congrArg _ (hx i)), (S₂.ofReal i (S₂.nb y.2)).trans (congrArg _ h3), pow_one, ← Complex.ofReal_sub, Complex.norm_real] at h1
    by_contra h9
    have := norm_pos_iff.2 (sub_ne_zero.2 h9)
    nlinarith [S₂.c1] : (x : ℝ) = y), Complex.add_re, hx] at h7
  simp at h7
  linarith
