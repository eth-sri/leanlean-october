module

public import AnalyticESC.Dual.Projection

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology MeasureTheory
open Challenge (IsAnalyticCoord ConjSelfSimilar periodic)

private def singleIFS {ε : ℝ} {f : ℂ → ℂ} (hε : 0 < ε) (hf : InClass ε f) : IFS 1 ε :=
  ⟨fun _ => f, hε, fun _ => hf⟩

private theorem re_deriv_bounds {ε : ℝ} {f : ℂ → ℂ} (hε : 0 < ε) (hf : InClass ε f)
    {x : ℝ} (hx : x ∈ I) : (deriv f x).re ≠ 0 ∧ |(deriv f x).re| < 1 :=
  ⟨fun h => hf.deriv_ne_zero _ (subset_closure (ofReal_mem_nbhd hε hx))
    (Complex.ext h (im_deriv_eq_zero (isOpen_nbhd _) hf.differentiableOn hf.im_eq_zero (ofReal_mem_nbhd (by linarith) hx))),
   (Complex.abs_re_le_norm _).trans_lt (hf.norm_deriv_lt_one _ (subset_closure (ofReal_mem_nbhd hε hx)))⟩

private theorem hasDerivAt_unique_I {u v : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ I)
    (hu : HasDerivAt u a x) (hv : HasDerivAt v b x) (huv : ∀ y ∈ I, u y = v y) : a = b :=
  (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ hu.hasDerivWithinAt (hv.hasDerivWithinAt.congr huv (huv x hx))

private theorem eq_of_deriv_zero_I {u : ℝ → ℝ} (hu : ∀ x ∈ I, HasDerivAt u 0 x)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : u x = u y := by
  have h := constant_of_derivWithin_zero (fun z hz => (hu z hz).differentiableAt.differentiableWithinAt)
    fun z hz => (hu z (Ico_subset_Icc_self hz)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one z (Ico_subset_Icc_self hz))
  rw [h x hx, h y hy]

private theorem existsUnique_fixedPoint {ε : ℝ} {f : ℂ → ℂ} (hε : 0 < ε) (hf : InClass ε f) :
    ∃! p : ℝ, p ∈ I ∧ f p = p := by
  let Φ := singleIFS hε hf
  have hc : ContinuousOn (fun t : ℝ => (f t).re - t) I :=
    (Complex.continuous_re.comp_continuousOn (hf.differentiableOn.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun _ hx => ofReal_mem_nbhd (by linarith) hx)).sub continuousOn_id
  obtain ⟨p, hp, hFp⟩ : (0 : ℝ) ∈ (fun t : ℝ => (f t).re - t) '' I := intermediate_value_Icc' zero_le_one hc
    ⟨by linarith [(hf.re_mem_I 1 (right_mem_Icc.2 zero_le_one)).2], by linarith [(hf.re_mem_I 0 (left_mem_Icc.2 zero_le_one)).1]⟩
  have hfp : f p = p := by rw [show f p = ((f p).re : ℂ) from Φ.comp_ofReal [0] hp, sub_eq_zero.1 hFp]
  refine ⟨p, ⟨hp, hfp⟩, fun q ⟨hq, hfq⟩ => ?_⟩
  have h1 := Φ.abs_re_comp_sub_le [0] hq hp
  change |(f q).re - (f p).re| ≤ Φ.cmax ^ 1 * |q - p| at h1
  rw [pow_one, hfq, hfp, Complex.ofReal_re, Complex.ofReal_re] at h1
  exact sub_eq_zero.1 (abs_eq_zero.1 (by nlinarith [abs_nonneg (q - p), Φ.cmax_lt_one]))

private theorem periodic_const {N : ℕ} (k : Fin N) :
    periodic one_pos (![k] ∘ Fin.rev) = fun _ => k :=
  funext fun _ => by simp [Challenge.periodic, Matrix.cons_val_fin_one]

private theorem getElem?_flatten_replicate_periodic {N m : ℕ} (hm : 0 < m) (v : Fin m → Fin N) :
    ∀ n k, k < n * m → ((List.replicate n (List.ofFn v)).flatten)[k]? = some (periodic hm v k)
  | 0, _, hk => by simp at hk
  | n + 1, k, hk => by
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hkm : k < m
    · rw [List.getElem?_append_left (by simp [hkm]), List.getElem?_ofFn]; simp [hkm, Challenge.periodic, Nat.mod_eq_of_lt hkm]
    · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn,
        getElem?_flatten_replicate_periodic hm v n (k - m) (by rw [Nat.add_mul, one_mul] at hk; omega)]
      simp [Challenge.periodic, Nat.mod_eq_sub_mod (not_lt.1 hkm)]

private theorem tendsto_dualProj_periodic {N : ℕ} {ε : ℝ} (Φ : IFS N ε) {m : ℕ} (hm : 0 < m)
    (w : Fin m → Fin N) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    Tendsto (fun n => deriv (deriv ((Φ.comp (List.ofFn w))^[n])) z / deriv ((Φ.comp (List.ofFn w))^[n]) z)
      atTop (𝓝 (Φ.dualProj (.inf (periodic hm (w ∘ Fin.rev))) z)) := by
  obtain ⟨M, -, -, hM⟩ := Φ.exists_dualProj_bounds
  have hrep : ∀ n, Φ.comp (List.replicate n (List.ofFn w)).flatten = (Φ.comp (List.ofFn w))^[n] := fun n => by
    induction n with | zero => rfl | succ n ih => rw [List.replicate_succ, List.flatten_cons, Φ.comp_append, ih, Function.iterate_succ']
  have hrev : List.ofFn (w ∘ Fin.rev) = (List.ofFn w).reverse :=
    List.ext_getElem (by simp) fun _ _ _ => by simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, List.length_ofFn]; congr 1; ext; simp [Fin.rev]; omega
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).comp
      (tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => le_mul_of_le_of_one_le hn hm⟩)).const_mul (2 * M)))
  rw [← hrep n, ← Φ.dualProj_fin_reverse _ hz]
  refine hM _ _ (n * m) (Word.le_commonPrefixLength_iff.2 fun k hk => ?_) z hz
  rw [Word.get?, List.reverse_flatten, List.map_replicate, List.reverse_replicate, ← hrev,
    getElem?_flatten_replicate_periodic hm (w ∘ Fin.rev) n k hk, Word.get?]
  exact ⟨rfl, rfl⟩

private theorem comp_deriv_ofReal {N : ℕ} {ε : ℝ} (Φ : IFS N ε) (w : List (Fin N)) {x : ℝ} (hx : x ∈ I) :
    deriv (Φ.comp w) x = ((deriv (Φ.comp w) x).re : ℂ) ∧
    deriv (deriv (Φ.comp w)) x = ((deriv (deriv (Φ.comp w)) x).re : ℂ) :=
  ⟨Complex.ext rfl (by simp [Φ.im_deriv_comp_ofReal w (Φ.mem hx)]),
   Complex.ext rfl (by simp [im_deriv_eq_zero (isOpen_nbhd ε) ((Φ.differentiableOn_comp w).deriv (isOpen_nbhd ε))
     (fun _ hs => Φ.im_deriv_comp_ofReal w hs) (Φ.mem hx)])⟩

private theorem koenigs_spec {ε : ℝ} {f : ℂ → ℂ} (hε : 0 < ε) (hf : InClass ε f)
    {p : ℝ} (hp : p ∈ I) (hfp : f p = p) :
    ∃ g : ℝ → ℝ, IsAnalyticCoord g ∧ (∀ x ∈ I, 0 < deriv g x) ∧ g p = 0 ∧
      (∀ x ∈ I, g (f x).re = (deriv f p).re * g x) ∧
      (∀ x ∈ I, deriv (deriv g) x = ((singleIFS hε hf).dualProj (.inf fun _ => 0) x).re * deriv g x) := by
  let Φ := singleIFS hε hf
  let h : ℝ → ℝ := fun t => (Φ.dualProj (.inf fun _ => 0) t).re
  let U : Set ℝ := {t : ℝ | (t : ℂ) ∈ nbhd ε}
  have hUo : IsOpen U := isOpen_setOf_ofReal_mem (isOpen_nbhd ε)
  have hUord : OrdConnected U := ((convex_nbhd ε).linear_preimage Complex.ofRealCLM.toLinearMap).ordConnected
  have hhc : ContinuousOn h U :=
    Complex.continuous_re.comp_continuousOn ((Φ.differentiableOn_dualProj _).continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ ht => ht)
  have hintd : ∀ {F : ℝ → ℝ}, ContinuousOn F U → ∀ x ∈ U, HasDerivAt (fun y => ∫ t in p..y, F t) (F x) x := fun hF x hx =>
    intervalIntegral.integral_hasDerivAt_right ((hF.mono (hUord.uIcc_subset (Φ.mem hp) hx)).intervalIntegrable)
      (hF.stronglyMeasurableAtFilter hUo x hx) (hF.continuousAt (hUo.mem_nhds hx))
  let ψ : ℝ → ℝ := fun x => ∫ t in p..x, h t
  have hψd : ∀ x ∈ U, HasDerivAt ψ (h x) x := hintd hhc
  let g : ℝ → ℝ := fun x => ∫ t in p..x, Real.exp (ψ t)
  have hgd : ∀ x ∈ U, HasDerivAt g (Real.exp (ψ x)) x :=
    hintd (Real.continuous_exp.comp_continuousOn fun x hx => (hψd x hx).continuousAt.continuousWithinAt)
  have hga : AnalyticOnNhd ℝ g I := fun x hx => by
    have hball : ball (x : ℂ) ε ⊆ nbhd ε := ball_subset_nbhd hx
    have hbc : ∀ {s : ℝ}, s ∈ ball x ε → (s : ℂ) ∈ ball (x : ℂ) ε := fun hs => by
      simpa [Metric.mem_ball, Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub] using hs
    have hconst : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E},
        (∀ s ∈ ball x ε, HasDerivAt u 0 s) → ∀ t ∈ ball x ε, u t = u x := fun hu t ht =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x ε).isPreconnected
        (fun s hs => (hu s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hu s hs).deriv) ht (mem_ball_self hε)
    obtain ⟨Ψ, hΨ⟩ := ((Φ.differentiableOn_dualProj (.inf fun _ => 0)).mono hball).isExactOn_ball
    have hΨeq : ∀ t ∈ ball x ε, Ψ t - ψ t = Ψ x - ψ x := hconst (u := fun r : ℝ => Ψ r - ψ r) fun s hs => by
      have hH : Φ.dualProj (.inf fun _ => 0) s = (h s : ℂ) := Complex.ext rfl (by simp [Φ.im_dualProj_ofReal _ (hball (hbc hs))])
      simpa [hH] using (hΨ s (hbc hs)).comp_ofReal.fun_sub (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hψd s (hball (hbc hs))))
    obtain ⟨G, hG⟩ := (DifferentiableOn.cexp fun z hz => (hΨ z hz).differentiableAt.differentiableWithinAt).isExactOn_ball
    let c := Complex.exp (ψ x - Ψ x)
    have hGan : AnalyticAt ℝ (fun t : ℝ => (c * G t).re - ((c * G x).re - g x)) x :=
      ((Complex.reCLM.analyticAt _).comp ((analyticAt_const.mul
        (DifferentiableOn.analyticAt (fun z hz => (hG z hz).differentiableAt.differentiableWithinAt)
          (isOpen_ball.mem_nhds (mem_ball_self hε)))).restrictScalars.comp (Complex.ofRealCLM.analyticAt x))).sub analyticAt_const
    refine hGan.congr (Filter.eventually_of_mem (ball_mem_nhds x hε) fun t ht => ?_)
    have hGeq : (c * G t).re - g t = (c * G x).re - g x := hconst (u := fun r : ℝ => (c * G r).re - g r) (fun s hs => by
      have hd := (hG s (hbc hs)).const_mul c
      have he : c * Complex.exp (Ψ s) = (Real.exp (ψ s) : ℂ) := by
        rw [← Complex.exp_add, show ψ x - Ψ x + Ψ s = (ψ s : ℂ) by linear_combination hΨeq s hs, Complex.ofReal_exp]
      simpa [hd.deriv, he, ← Complex.ofReal_exp] using (hasDerivAt_re_ofReal hd.differentiableAt).fun_sub (hgd s (hball (hbc hs)))) t ht
    linarith
  have hf1 : ∀ y ∈ I, HasDerivAt (fun t : ℝ => (f t).re) (deriv f y).re y := fun y hy =>
    hasDerivAt_re_ofReal (Φ.differentiableAt_f 0 (Φ.cl hy))
  have hQ : ∀ x ∈ I, Real.exp (ψ (f x).re - ψ x) * (deriv f x).re = (deriv f p).re := fun x hx => by
    have h := eq_of_deriv_zero_I (u := fun y => Real.exp (ψ (f y).re - ψ y) * (deriv f y).re) (fun y hy => by
      have hf2 : HasDerivAt (fun t : ℝ => (deriv f t).re) (deriv (deriv f) y).re y :=
        hasDerivAt_re_ofReal ((hf.differentiableOn.deriv (isOpen_nbhd _)).differentiableAt ((isOpen_nbhd _).mem_nhds (Φ.nbhd_subset_two (Φ.mem hy))))
      have hψ1 : HasDerivAt (fun t : ℝ => ψ (f t).re) (h (f y).re * (deriv f y).re) y := HasDerivAt.comp y (hψd _ (Φ.mem (hf.re_mem_I y hy))) (hf1 y hy)
      convert ((hψ1.fun_sub (hψd y (Φ.mem hy))).exp).fun_mul hf2 using 1
      have hcoc : h y = (deriv (deriv f) y).re / (deriv f y).re + (deriv f y).re * h (f y).re := by
        have hpre := Φ.dualProj_prepend [0] (.inf fun _ => 0) (Φ.cl hy)
        rw [show (Word.inf fun _ => (0 : Fin 1)).prepend [0] = Word.inf fun _ => 0 by change Word.inf _ = Word.inf _; congr 1; funext n; simp] at hpre
        obtain ⟨h1, h2⟩ : deriv f y = ((deriv f y).re : ℂ) ∧ deriv (deriv f) y = ((deriv (deriv f) y).re : ℂ) := by
          simpa [Φ, singleIFS] using comp_deriv_ofReal Φ [0] hy
        have h3 : Φ.dualProj (.inf fun _ => 0) (f y) = ((h (f y).re : ℝ) : ℂ) := by
          rw [show f y = ((f y).re : ℂ) from Φ.comp_ofReal [0] hy]
          exact Complex.ext rfl (by simp [Φ.im_dualProj_ofReal _ (Φ.mem (hf.re_mem_I y hy))])
        have := congrArg Complex.re hpre
        rw [show Φ.comp [0].reverse y = f y from rfl, h3, IFS.dualProj_singleton] at this
        simp only [Φ, singleIFS, IFS.nonlin, List.reverse_singleton, IFS.comp_cons, IFS.comp_nil, Function.comp_id] at this
        rw [h1, h2] at this; simpa [h, Φ, singleIFS] using this
      have hne := (re_deriv_bounds hε hf hy).1
      rw [hcoc]; field_simp; ring) hx hp
    simpa [hfp] using h
  have hconj : ∀ x ∈ I, g (f x).re = (deriv f p).re * g x := fun x hx => sub_eq_zero.1 <| by
    have h := eq_of_deriv_zero_I (u := fun y => g (f y).re - (deriv f p).re * g y) (fun y hy => by
      have hg1 : HasDerivAt (fun t : ℝ => g (f t).re) (Real.exp (ψ (f y).re) * (deriv f y).re) y := HasDerivAt.comp y (hgd _ (Φ.mem (hf.re_mem_I y hy))) (hf1 y hy)
      convert hg1.fun_sub ((hgd y (Φ.mem hy)).const_mul (deriv f p).re) using 1
      have hq := hQ y hy; rw [Real.exp_sub, div_mul_eq_mul_div, div_eq_iff (Real.exp_ne_zero _)] at hq
      linear_combination -hq) hx hp
    simpa [g, hfp] using h
  refine ⟨g, ⟨hga, (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hga.continuousOn fun x hx => by
      rw [(hgd x (Φ.mem (interior_subset hx))).deriv]; exact Real.exp_pos _).injOn⟩,
    fun x hx => by rw [(hgd x (Φ.mem hx)).deriv]; exact Real.exp_pos _,
    intervalIntegral.integral_same, hconj, fun x hx => ?_⟩
  have heq : deriv g =ᶠ[𝓝 x] fun t => Real.exp (ψ t) :=
    Filter.eventually_of_mem (hUo.mem_nhds (Φ.mem hx)) fun _ ht => (hgd _ ht).deriv
  rw [heq.deriv_eq, (hψd x (Φ.mem hx)).exp.deriv, (hgd x (Φ.mem hx)).deriv, mul_comm]

private theorem exists_conj_of_ode {ε : ℝ} {f : ℂ → ℂ} (hε : 0 < ε) (hf : InClass ε f)
    {p : ℝ} (hp : p ∈ I) (hfp : f p = p) {φ : ℝ → ℝ} (hφ : AnalyticOnNhd ℝ φ I)
    (hode : ∀ x ∈ I, deriv (deriv φ) x = ((singleIFS hε hf).dualProj (.inf fun _ => 0) x).re * deriv φ x) :
    ∃ lam t : ℝ, lam ≠ 0 ∧ |lam| < 1 ∧ ∀ x ∈ I, φ (f x).re = lam * φ x + t := by
  obtain ⟨g, ⟨hga, -⟩, hgpos, hgp, hgconj, hgode⟩ := koenigs_spec hε hf hp hfp
  set c := deriv φ p / deriv g p
  have h1 : ∀ x ∈ I, deriv φ x = c * deriv g x := fun x hx =>
    (div_eq_iff (hgpos x hx).ne').1 <| eq_of_deriv_zero_I (fun y hy => by
      convert ((hφ y hy).deriv.differentiableAt.hasDerivAt.div
        (hga y hy).deriv.differentiableAt.hasDerivAt (hgpos y hy).ne') using 1
      rw [hode y hy, hgode y hy]; ring) hx hp
  have h2 : ∀ x ∈ I, φ x = φ p + c * g x := fun x hx => by
    have := eq_of_deriv_zero_I (fun y hy => by
      convert (hφ y hy).differentiableAt.hasDerivAt.fun_sub ((hga y hy).differentiableAt.hasDerivAt.const_mul c) using 1
      rw [h1 y hy, sub_self]) hx hp
    rw [hgp, mul_zero, sub_zero] at this; linarith
  obtain ⟨h0, hlt⟩ := re_deriv_bounds hε hf hp
  exact ⟨(deriv f p).re, φ p * (1 - (deriv f p).re), h0, hlt, fun x hx => by rw [h2 _ (hf.re_mem_I x hx), h2 x hx, hgconj x hx]; ring⟩

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

private theorem inClass_comp {w : List (Fin N)} (hw : w ≠ []) : InClass (ε / 4) (Φ.comp w) := by
  have hsub : nbhd (2 * (ε / 4)) ⊆ nbhd ε := nbhd_mono (by linarith [Φ.ε_pos])
  have hcl : closure (nbhd (ε / 4)) ⊆ closure (nbhd ε) := closure_mono (nbhd_mono (by linarith [Φ.ε_pos]))
  exact InClass.of_deriv (by linarith [Φ.ε_pos]) ((Φ.differentiableOn_comp w).mono hsub)
    (fun _ hx => Φ.im_comp_ofReal w (hsub hx)) (fun _ hx => Φ.re_comp_mem_I w hx)
    (fun _ hz => Φ.deriv_comp_ne_zero w (hcl hz))
    (fun _ hz => (Φ.norm_deriv_comp_le w (hcl hz)).trans_lt (pow_lt_one₀ Φ.cmax_nonneg Φ.cmax_lt_one (List.length_pos_iff.2 hw).ne'))

private theorem singleIFS_dualProj_eq_periodic {m : ℕ} (hm : 0 < m) (w : Fin m → Fin N)
    {ε' : ℝ} (hε' : 0 < ε') (hf : InClass ε' (Φ.comp (List.ofFn w))) :
    ∀ x ∈ I, (singleIFS hε' hf).dualProj (.inf fun _ => 0) x =
      Φ.dualProj (.inf (periodic hm (w ∘ Fin.rev))) x := fun x hx => by
  have h1 := tendsto_dualProj_periodic (singleIFS hε' hf) one_pos ![0] (subset_closure (ofReal_mem_nbhd hε' hx))
  rw [periodic_const, show (singleIFS hε' hf).comp (List.ofFn ![0]) = Φ.comp (List.ofFn w) by simp [singleIFS]] at h1
  exact tendsto_nhds_unique h1 (tendsto_dualProj_periodic Φ hm w (Φ.cl hx))

private theorem singleIFS_dualProj_const (k : Fin N) :
    ∀ x ∈ I, (singleIFS Φ.ε_pos (Φ.inClass k)).dualProj (.inf fun _ => 0) x =
      Φ.dualProj (.inf fun _ => k) x := fun x hx => by
  simpa [periodic_const] using Φ.singleIFS_dualProj_eq_periodic one_pos ![k] Φ.ε_pos (by simpa using Φ.inClass k) x hx

theorem theorem_1_12_similarity (i : Fin N) :
    ∃ g, IsAnalyticCoord g ∧ (∀ x ∈ I, deriv g x ≠ 0) ∧
      ∃ lam t : ℝ, lam ≠ 0 ∧ |lam| < 1 ∧ ∀ x ∈ I, g (Φ.f i x).re = lam * g x + t := by
  obtain ⟨p, ⟨hp, hfp⟩, -⟩ := existsUnique_fixedPoint Φ.ε_pos (Φ.inClass i)
  obtain ⟨g, hco, hd, -, hconj, -⟩ := koenigs_spec Φ.ε_pos (Φ.inClass i) hp hfp
  obtain ⟨h0, h1⟩ := re_deriv_bounds Φ.ε_pos (Φ.inClass i) hp
  exact ⟨g, hco, fun x hx => (hd x hx).ne', _, 0, h0, h1, fun x hx => by rw [add_zero]; exact hconj x hx⟩

private theorem dualProj_eq_of_no_common_fixed (hnd : ¬ ∃ p ∈ I, ∀ k, Φ.f k p = p)
    (h : ConjSelfSimilar Φ.realMap) :
    ∀ i j : ℕ → Fin N, ∀ x ∈ I, Φ.dualProj (.inf i) x = Φ.dualProj (.inf j) x := by
  intro i₀ j₀
  have hN : 0 < N := (i₀ 0).pos; have hε := Φ.ε_pos
  obtain ⟨g, ⟨hga, hinj⟩, lam, t, hconj⟩ := h
  have hconj' : ∀ k, ∀ x ∈ I, g (Φ.realMap k x) = lam k * g x + t k := fun k => (hconj k).2.2
  have hg' : ∀ x ∈ I, deriv g x ≠ 0 := fun z hz hgz => by
    set Z := I ∩ deriv g ⁻¹' {0}
    have hinv : ∀ k, MapsTo (Φ.realMap k) Z Z := fun k x ⟨hx, hx0⟩ => by
      have hFx := (Φ.inClass k).re_mem_I x hx
      have hid := hasDerivAt_unique_I hx ((hga _ hFx).differentiableAt.hasDerivAt.comp x
        (hasDerivAt_re_ofReal (Φ.differentiableAt_f k (Φ.cl hx))))
        (((hga x hx).differentiableAt.hasDerivAt.const_mul (lam k)).add_const (t k)) (hconj' k)
      exact ⟨hFx, (mul_eq_zero.1 (by rw [mem_singleton_iff.1 hx0, mul_zero] at hid; exact hid)).resolve_right (re_deriv_bounds hε (Φ.inClass k) hx).1⟩
    let k₀ : Fin N := ⟨0, hN⟩
    obtain ⟨p, ⟨hp, hfp⟩, -⟩ := existsUnique_fixedPoint hε (Φ.inClass k₀)
    obtain ⟨y, hyZ, hyp⟩ : ∃ y ∈ Z, y ≠ p := by
      by_cases hzp : z = p
      · obtain ⟨k, hk⟩ := not_forall.1 fun h => hnd ⟨p, hp, h⟩
        exact ⟨Φ.realMap k p, hinv k ⟨hp, hzp ▸ hgz⟩, fun h => hk (by rw [show Φ.f k p = ((Φ.f k p).re : ℂ) from Φ.comp_ofReal [k] hp]; exact congrArg ((↑) : ℝ → ℂ) h)⟩
      · exact ⟨z, ⟨hz, hgz⟩, hzp⟩
    let a : ℕ → ℝ := fun n => (Φ.realMap k₀)^[n] y
    have ha : ∀ n, a n ∈ Z ∧ a n ≠ p := fun n => by
      induction n with
      | zero => exact ⟨hyZ, hyp⟩
      | succ n ih =>
        refine ⟨by simpa [a, Function.iterate_succ_apply'] using hinv k₀ ih.1, fun h => ih.2
          (Φ.injOn_re_comp [k₀] ih.1.1 hp (by simpa [a, Function.iterate_succ_apply', realMap, hfp] using h))⟩
    have hlt : ∀ n, |a (n + 1) - p| < |a n - p| := fun n => by
      have h := Φ.abs_re_comp_sub_le [k₀] (ha n).1.1 hp
      simp only [comp_cons, comp_nil, Function.comp_id, hfp, Complex.ofReal_re, List.length_singleton, pow_one] at h
      show |(Φ.realMap k₀)^[n + 1] y - p| < _; rw [Function.iterate_succ_apply']
      exact h.trans_lt (by nlinarith [abs_pos.2 (sub_ne_zero.2 (ha n).2), Φ.cmax_lt_one])
    have hZinf : Z.Infinite := Set.infinite_of_injective_forall_mem
      (fun _ _ h => (strictAnti_nat_of_succ_lt (f := fun n => |a n - p|) hlt).injective (congrArg (fun q => |q - p|) h)) (fun n => (ha n).1)
    obtain ⟨x₀, hx₀, hacc⟩ := hZinf.exists_accPt_of_subset_isCompact isCompact_Icc inter_subset_left
    have hzero : EqOn (deriv g) 0 I := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (fun x hx => (hga x hx).deriv) isPreconnected_Icc hx₀ ((accPt_iff_frequently_nhdsNE.1 hacc).mono fun _ hz => hz.2)
    exact one_ne_zero (hinj (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
      (eq_of_deriv_zero_I (fun x hx => by simpa [hzero hx] using (hga x hx).differentiableAt.hasDerivAt)
        (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)))
  have hconj_w : ∀ w : List (Fin N), ∃ a b : ℝ, ∀ x ∈ I, g (Φ.comp w x).re = a * g x + b := fun w => by
    induction w with
    | nil => exact ⟨1, 0, fun _ _ => by simp⟩
    | cons k w ih =>
      obtain ⟨a, b, hab⟩ := ih
      exact ⟨lam k * a, lam k * b + t k, fun x hx => by
        rw [show (Φ.comp (k :: w) x).re = Φ.realMap k (Φ.comp w x).re by show (Φ.f k (Φ.comp w x)).re = (Φ.f k (Φ.comp w x).re).re; rw [← Φ.comp_ofReal w hx],
          hconj' k _ (Φ.re_comp_mem_I w hx), hab x hx]; ring⟩
  have hstep : ∀ (w : List (Fin N)) {x : ℝ}, x ∈ I →
      ((deriv (deriv g) x / deriv g x : ℝ) : ℂ) - Φ.dualProj (.fin w.reverse) x =
        ((deriv (deriv g) (Φ.comp w x).re / deriv g (Φ.comp w x).re : ℝ) : ℂ) * deriv (Φ.comp w) x := fun w {x} hx => by
    obtain ⟨a, b, hab⟩ := hconj_w w
    have hFd : ∀ y ∈ I, HasDerivAt (fun t : ℝ => (Φ.comp w t).re) (deriv (Φ.comp w) y).re y := fun y hy =>
      hasDerivAt_re_ofReal (Φ.differentiableAt_comp w (Φ.cl hy))
    have hF₁d : HasDerivAt (fun t : ℝ => (deriv (Φ.comp w) t).re) (deriv (deriv (Φ.comp w)) x).re x :=
      hasDerivAt_re_ofReal (((Φ.differentiableOn_comp w).deriv (isOpen_nbhd ε)).differentiableAt ((isOpen_nbhd ε).mem_nhds (Φ.mem hx)))
    have hA : ∀ y ∈ I, deriv g (Φ.comp w y).re * (deriv (Φ.comp w) y).re = a * deriv g y := fun y hy =>
      hasDerivAt_unique_I hy ((hga _ (Φ.re_comp_mem_I w hy)).differentiableAt.hasDerivAt.comp y (hFd y hy))
        (((hga y hy).differentiableAt.hasDerivAt.const_mul a).add_const b) hab
    have hB : deriv (deriv g) (Φ.comp w x).re * (deriv (Φ.comp w) x).re * (deriv (Φ.comp w) x).re +
        deriv g (Φ.comp w x).re * (deriv (deriv (Φ.comp w)) x).re = a * deriv (deriv g) x :=
      hasDerivAt_unique_I hx
        (((HasDerivAt.comp x (hga _ (Φ.re_comp_mem_I w hx)).deriv.differentiableAt.hasDerivAt (hFd x hx))).fun_mul hF₁d)
        ((hga x hx).deriv.differentiableAt.hasDerivAt.const_mul a) hA
    obtain ⟨h₁, h₂⟩ := comp_deriv_ofReal Φ w hx
    have hne : (deriv (Φ.comp w) x).re ≠ 0 := fun h0 => Φ.deriv_comp_ne_zero w (Φ.cl hx) (by rw [h₁, h0, Complex.ofReal_zero])
    have hgx := hg' x hx; have hgFx := hg' _ (Φ.re_comp_mem_I w hx)
    rw [Φ.dualProj_fin_reverse w (Φ.cl hx), h₁, h₂]
    exact_mod_cast (by
      field_simp; linear_combination (hA x hx) * deriv (deriv g) x - hB * deriv g x :
      deriv (deriv g) x / deriv g x - (deriv (deriv (Φ.comp w)) x).re / (deriv (Φ.comp w) x).re =
        deriv (deriv g) (Φ.comp w x).re / deriv g (Φ.comp w x).re * (deriv (Φ.comp w) x).re)
  obtain ⟨M, -, -, hM⟩ := Φ.exists_dualProj_bounds
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun y : ℝ => deriv (deriv g) y / deriv g y) fun y hy =>
      ((hga y hy).deriv.deriv.continuousAt.div (hga y hy).deriv.continuousAt (hg' y hy)).continuousWithinAt
  have key : ∀ (j : ℕ → Fin N) {x : ℝ}, x ∈ I →
      ((deriv (deriv g) x / deriv g x : ℝ) : ℂ) = Φ.dualProj (.inf j) x := fun j {x} hx => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).const_mul (B + 2 * M))) fun n => ?_))
    let v := List.ofFn fun m : Fin n => j m
    have h1 := hstep v.reverse hx; rw [List.reverse_reverse] at h1
    have h2 := hM (.fin v) (.inf j) n (Word.le_commonPrefixLength_iff.2 fun l hl => by simp [Word.get?, v, hl]) _ (Φ.cl hx)
    have h3 := hB _ (Φ.re_comp_mem_I v.reverse hx)
    have h4 : ‖deriv (Φ.comp v.reverse) x‖ ≤ Φ.cmax ^ n := by simpa [v] using Φ.norm_deriv_comp_le v.reverse (Φ.cl hx)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Φ.dualProj (.fin v) x) _).trans ?_
    rw [h1, norm_mul, Complex.norm_real]
    linarith [mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3)]
  exact fun x hx => (key i₀ hx).symm.trans (key j₀ hx)

theorem dualProj_eq_of_conjSelfSimilar (hnd : ¬ ∃ x, Φ.attractor = {x})
    (h : ConjSelfSimilar Φ.realMap) :
    ∀ i j : ℕ → Fin N, ∀ x ∈ I, Φ.dualProj (.inf i) x = Φ.dualProj (.inf j) x :=
  fun i j => Φ.dualProj_eq_of_no_common_fixed (fun ⟨p, hp, hfix⟩ => hnd ((Φ.exists_attractor_eq_singleton_iff (i 0).pos).2
    ⟨p, hp, fun k => by rw [realMap, hfix k, Complex.ofReal_re]⟩)) h i j

theorem conjSelfSimilar_of_dualProj_eq
    (h : ∀ i j : ℕ → Fin N, ∀ x ∈ I, Φ.dualProj (.inf i) x = Φ.dualProj (.inf j) x) :
    ConjSelfSimilar Φ.realMap := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨id, ⟨analyticOnNhd_id, injOn_id _⟩, 0, 0, fun j => j.elim0⟩
  let k₀ : Fin N := ⟨0, hN⟩
  choose p hp hfp using fun k => (existsUnique_fixedPoint Φ.ε_pos (Φ.inClass k)).exists
  obtain ⟨g, hco, -, -, -, hode⟩ := koenigs_spec Φ.ε_pos (Φ.inClass k₀) (hp k₀) (hfp k₀)
  choose lam t hlt using fun k => exists_conj_of_ode Φ.ε_pos (Φ.inClass k) (hp k) (hfp k) hco.1 fun x hx => by
    rw [Φ.singleIFS_dualProj_const k x hx, h _ _ x hx, ← Φ.singleIFS_dualProj_const k₀ x hx]; exact hode x hx
  exact ⟨g, hco, lam, t, hlt⟩

theorem subConjSelfSimilar_iff :
    (∃ (m : ℕ) (i j : Fin m → Fin N), i ≠ j ∧
      ConjSelfSimilar ![fun x : ℝ => (Φ.comp (List.ofFn i) x).re, fun x : ℝ => (Φ.comp (List.ofFn j) x).re]) ↔
      ∃ (m : ℕ) (hm : 0 < m) (i j : Fin m → Fin N), i ≠ j ∧
        ∀ x ∈ I, Φ.dualProj (.inf (periodic hm i)) x = Φ.dualProj (.inf (periodic hm j)) x := by
  have hε := Φ.ε_pos; have hε4 : 0 < ε / 4 := by linarith
  have hne : ∀ {m : ℕ} (w : Fin m → Fin N), 0 < m → List.ofFn w ≠ [] := fun _ hm h => hm.ne' (List.ofFn_eq_nil_iff.1 h)
  have hrev : ∀ {m : ℕ} (w : Fin m → Fin N), (w ∘ Fin.rev) ∘ Fin.rev = w := fun _ => funext fun _ => by simp
  have hrev_ne : ∀ {m : ℕ} {u v : Fin m → Fin N}, u ≠ v → u ∘ Fin.rev ≠ v ∘ Fin.rev :=
    fun {m u v} huv h => huv (by rw [← hrev u, h, hrev])
  constructor
  · rintro ⟨m, i, j, hij, g, ⟨hg, hinj⟩, lam, t, hconj⟩
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => hij (funext fun k => Fin.elim0 (h ▸ k))
    have hf₁ := Φ.inClass_comp (hne i hm); have hf₂ := Φ.inClass_comp (hne j hm)
    obtain ⟨p₁, ⟨hp₁, hfp₁⟩, -⟩ := existsUnique_fixedPoint hε4 hf₁
    obtain ⟨p₂, ⟨hp₂, hfp₂⟩, -⟩ := existsUnique_fixedPoint hε4 hf₂
    by_cases hpq : p₁ = p₂
    · subst hpq
      have hm' : 0 < m + m := by omega
      let u := Fin.append i j; let v := Fin.append j i
      have huv_nbhd : EqOn (Φ.comp (List.ofFn u)) (Φ.comp (List.ofFn v)) (nbhd ε) :=
        eqOn_nbhd_of_eqOn_Icc hε (Φ.differentiableOn_comp _) (Φ.differentiableOn_comp _) zero_lt_one subset_rfl fun x hx => by
          have hcomp : ∀ a b : Fin m → Fin N, (Φ.comp (List.ofFn (Fin.append a b)) x).re =
              (Φ.comp (List.ofFn a) (Φ.comp (List.ofFn b) x).re).re := fun a b => by
            simp [List.ofFn_fin_append, Φ.comp_append, ← Φ.comp_ofReal (List.ofFn b) hx]
          rw [Φ.comp_ofReal (List.ofFn u) hx, Φ.comp_ofReal (List.ofFn v) hx, hcomp, hcomp]; congr 1
          have hci : ∀ x ∈ I, g (Φ.comp (List.ofFn i) x).re = lam 0 * g x + t 0 := (hconj 0).2.2
          have hcj : ∀ x ∈ I, g (Φ.comp (List.ofFn j) x).re = lam 1 * g x + t 1 := (hconj 1).2.2
          have hs : g p₁ = lam 0 * g p₁ + t 0 := by simpa [hfp₁] using hci p₁ hp₁
          have ht : g p₁ = lam 1 * g p₁ + t 1 := by simpa [hfp₂] using hcj p₁ hp₁
          refine hinj (hf₁.re_mem_I _ (hf₂.re_mem_I x hx)) (hf₂.re_mem_I _ (hf₁.re_mem_I x hx)) ?_
          rw [hci _ (hf₂.re_mem_I x hx), hcj _ (hf₁.re_mem_I x hx), hcj x hx, hci x hx]
          linear_combination (1 - lam 0) * ht - (1 - lam 1) * hs
      have hiter_eq : ∀ n, EqOn ((Φ.comp (List.ofFn u))^[n]) ((Φ.comp (List.ofFn v))^[n]) (nbhd ε) := fun n => by
        induction n with
        | zero => exact fun _ _ => rfl
        | succ n ih => exact fun z hz => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, huv_nbhd hz]; exact ih (Φ.mapsTo_comp _ hz)
      refine ⟨m + m, hm', u ∘ Fin.rev, v ∘ Fin.rev, hrev_ne fun h => hij (funext fun k => by
        simpa [u, v] using congrFun h (Fin.castAdd m k)), fun x hx => ?_⟩
      refine tendsto_nhds_unique (tendsto_dualProj_periodic Φ hm' u (Φ.cl hx))
        ((tendsto_dualProj_periodic Φ hm' v (Φ.cl hx)).congr fun n => ?_)
      have hd1 := (hiter_eq n).deriv (isOpen_nbhd ε)
      rw [hd1 (Φ.mem hx), (hd1.deriv (isOpen_nbhd ε)) (Φ.mem hx)]
    · let Ψ : IFS 2 (ε / 4) := ⟨![Φ.comp (List.ofFn i), Φ.comp (List.ofFn j)], hε4, Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩⟩
      have hall := Ψ.dualProj_eq_of_no_common_fixed (fun ⟨p, hp, hfix⟩ => hpq
        (((existsUnique_fixedPoint hε4 hf₁).unique ⟨hp₁, hfp₁⟩ ⟨hp, hfix 0⟩).trans
          ((existsUnique_fixedPoint hε4 hf₂).unique ⟨hp, hfix 1⟩ ⟨hp₂, hfp₂⟩))) ⟨g, ⟨hg, hinj⟩, lam, t,
        Fin.forall_fin_two.2 ⟨by simpa [Ψ, realMap] using hconj 0, by simpa [Ψ, realMap] using hconj 1⟩⟩
      refine ⟨m, hm, i ∘ Fin.rev, j ∘ Fin.rev, hrev_ne hij, fun x hx => ?_⟩
      rw [← Φ.singleIFS_dualProj_eq_periodic hm i hε4 hf₁ x hx, ← Φ.singleIFS_dualProj_eq_periodic hm j hε4 hf₂ x hx]
      simpa [Ψ] using (Ψ.singleIFS_dualProj_const 0 x hx).trans ((hall _ _ x hx).trans (Ψ.singleIFS_dualProj_const 1 x hx).symm)
  · rintro ⟨m, hm, i, j, hij, h⟩
    have hf₁ := Φ.inClass_comp (hne (i ∘ Fin.rev) hm); have hf₂ := Φ.inClass_comp (hne (j ∘ Fin.rev) hm)
    obtain ⟨p₁, ⟨hp₁, hfp₁⟩, -⟩ := existsUnique_fixedPoint hε4 hf₁
    obtain ⟨p₂, ⟨hp₂, hfp₂⟩, -⟩ := existsUnique_fixedPoint hε4 hf₂
    obtain ⟨g, hco, -, -, hconj₁, hode⟩ := koenigs_spec hε4 hf₁ hp₁ hfp₁
    obtain ⟨l₁0, l₁lt⟩ := re_deriv_bounds hε4 hf₁ hp₁
    obtain ⟨l₂, t₂, c₂⟩ := exists_conj_of_ode hε4 hf₂ hp₂ hfp₂ hco.1 fun x hx => by
      rw [Φ.singleIFS_dualProj_eq_periodic hm _ hε4 hf₂ x hx, hrev, ← h x hx, ← hrev i,
        ← Φ.singleIFS_dualProj_eq_periodic hm (i ∘ Fin.rev) hε4 hf₁ x hx]; exact hode x hx
    exact ⟨m, i ∘ Fin.rev, j ∘ Fin.rev, hrev_ne hij, g, hco, ![(deriv (Φ.comp (List.ofFn (i ∘ Fin.rev))) p₁).re, l₂], ![0, t₂],
      Fin.forall_fin_two.2 ⟨⟨l₁0, l₁lt, fun x hx => by simpa using hconj₁ x hx⟩, c₂⟩⟩

end IFS

end AnalyticESC
