import AnalyticESC.Generic

noncomputable section
namespace Challenge
open Set Metric MeasureTheory Filter Topology

variable {f : Fin N → ℂ → ℂ} {e c K m : ℝ} (S : Sys f e c K m)
include S

/-- a bounded solution of the cocycle equation is a dual projection -/
theorem Sys.uq {X : ℂ → ℂ} (hB : ∀ x : ℝ, x ∈ I → ‖X x‖ ≤ B) v (hX : ∀ k, ∀ x : ℝ, x ∈ I → X x = C f [v k] X x) :
    ∀ x ∈ I, H f v x = X x :=
  fun x hx =>
  sub_eq_zero.1 (norm_le_zero_iff.1 (geo (κ := {w // ∀ k x , x ∈ I → X x = C f [w k] X x} × I)
    (δ := fun p => ‖H f p.1.1 p.2 - X p.2‖) (S.c0 (v 0)) S.c1 (fun p => norm_sub_le_of_le (S.H_le _ (S.nb p.2.2)) (hB _ p.2.2))
    (fun ⟨⟨w, hw⟩, x, hx⟩ => ⟨(⟨sh 1 w, fun k => hw _⟩, ⟨_, S.re (w 0) x hx⟩), by
      rw [S.coc1 w hx, hw 0 x hx, ← S.ofReal _ (S.nb hx), mul_zero, zero_add]
      exact le_of_eq_of_le (congrArg norm ((add_sub_add_left_eq_sub _ _ _).trans (mul_sub _ _ _).symm)) (norm_mul_le_of_le (S.b _ _ (S.nb hx)).2.1 le_rfl)⟩)
    (⟨v, hX⟩, ⟨x, hx⟩)))

set_option maxHeartbeats 1000000 in
/-- the coordinate `g` with `g'' = H_w g'` -/
theorem Sys.lin w (h : ∀ v, ∀ x ∈ I, H f v x = H f w x) : ∃ g : ℝ → ℝ, IsAnalyticCoord g ∧ (∀ x ∈ I, deriv g x ≠ 0) ∧
    ∃ lam t : Fin N → ℝ, ∀ j, lam j ≠ 0 ∧ |lam j| < 1 ∧ ∀ x ∈ I, g (f j x).re = lam j * g x + t j := by
  have pr {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u _) : ∃ L, AnalyticOnNhd ℂ L (nbhd e) ∧ ∀ z e, HasDerivAt L _ z :=
    let ⟨L, hL⟩ := nb_convex.exists_forall_hasDerivWithinAt hu.differentiableOn
    ⟨L, DifferentiableOn.analyticOnNhd (fun z hz => (hL z hz).differentiableWithinAt) nb_open, fun z hz => (hL z hz).hasDerivAt (nb_open.mem_nhds hz)⟩
  obtain ⟨L, La, hL⟩ := pr (S.anH w)
  let E z := Complex.exp (L z - L 0)
  have Ea : AnalyticOnNhd ℂ E _ := (La.sub analyticOnNhd_const).cexp
  have E0 z : E z ≠ 0 := Complex.exp_ne_zero _
  have lE z (hz : z ∈ nbhd e) : logDeriv E z = H f w z := by
    rw [logDeriv_apply, ((hL z hz).sub_const _).cexp.deriv, mul_div_cancel_left₀ _ (E0 _)]
  obtain ⟨K, Ka, hK⟩ := pr Ea
  have hR x (hx : x ∈ I) : E x = Real.exp (L x - L 0).re := by
    have := (convex_Icc _ 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => (L t).im) (C := 0)
      (fun t ht => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hL t (S.nb ht)).comp_ofReal).hasDerivWithinAt)
      fun t ht => by
        have : (H f w t).im = 0 := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (S.tH w (S.nb ht)))
          (tendsto_const_nhds.congr fun n => by simp [S.rQ _ t (S.nb ht)])
        simp_all I0 hx
    rw [Complex.ofReal_exp]
    exact congrArg Complex.exp (Complex.ext rfl (by simp_all))
  have hg x (hx : x ∈ I) : deriv (fun t : ℝ => (K t).re) x = Real.exp (L x - L 0).re := by
    rw [(hK x (S.nb hx)).real_of_complex.deriv, hR x hx, Complex.ofReal_re]
  have ga : AnalyticOnNhd ℝ _ I := fun x hx => (Ka x (S.nb hx)).re_ofReal
  refine ⟨_, ⟨ga, (strictMonoOn_of_deriv_pos (convex_Icc 0 1) ga.continuousOn
    fun x hx => hg x (interior_subset hx) ▸ Real.exp_pos _).injOn⟩, fun x hx => hg x hx ▸ (Real.exp_pos _).ne', ?_⟩
  have key j : ∃ α t , α ≠ 0 ∧ |α| < 1 ∧ ∀ x ∈ I, (K (f j x).re).re = α * (K x).re + t := by
    have fm z hz : f j z ∈ nbhd e := S.mp hz
    have h1 z hz : H f w z = Q (f j) z + deriv (f j) z * H f w (f j z) :=
      sub_eq_zero.1 (S.ident ((S.anH w).sub (S.anC [j] (S.anH w))) []
        (fun x hx => sub_eq_zero.2 ((h _ x hx).symm.trans (S.coc (cs j w) 1 (S.nb hx)))) z hz)
    obtain ⟨α, α0, hα⟩ := (logDeriv_eqOn_iff (f := (E ∘ f j) * deriv (f j)) ((Ea.comp (S.d j) fm).mul (S.d j).deriv).differentiableOn Ea.differentiableOn nb_open nb_convex.isPreconnected
      (fun z _ => E0 z) fun z hz => mul_ne_zero (E0 _) (S.n1 j hz)).1 fun z hz => by
        rw [logDeriv_mul z (by grind) (S.n1 j hz) (Ea.comp (S.d j) fm z hz).differentiableAt (S.d j z hz).deriv.differentiableAt,
          logDeriv_comp (Ea _ (by grind)).differentiableAt (S.d j z hz).differentiableAt, lE z hz, lE _ (by grind), h1 z hz]
        ring
    obtain ⟨a, ha⟩ := nb_open.exists_is_const_of_deriv_eq_zero (f := fun z => K (f j z) - α * K z) nb_convex.isPreconnected
      ((Ka.comp (S.d j) fm).differentiableOn.sub (Ka.differentiableOn.const_mul α)) fun z hz =>
        ((((hK _ (fm z hz)).comp z (S.d j z hz).differentiableAt.hasDerivAt).sub ((hK z hz).const_mul α)).deriv).trans (sub_eq_zero.2 (hα hz))
    have h3 (x : I) : E (f j x).re * deriv (f j) x = α * E x := by
      rw [← S.ofReal j (S.nb x.2)]
      exact hα (S.nb x.2)
    have h2 : α.im = 0 := by
      have h3 := congrArg Complex.im (h3 ⟨0, I0⟩)
      rw [hR _ (S.re j 0 I0), hR 0 I0, show deriv (f j) _ = _ from (S.rQ [j] 0 (S.nb I0)).1, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.im_mul_ofReal] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_right (Real.exp_pos _).ne'
    refine ⟨α.re, a.re, fun h => α0 (Complex.ext h h2), ?_, fun x hx => ?_⟩
    · by_contra! h4
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun x : ℝ => E x)
        (Ea.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x => S.nb)
      refine (norm_pos_iff.2 (by grind)).not_ge (geo (κ := I) (S.c0 j) S.c1 (fun x => hB x x.2) (fun x => ⟨⟨_, S.re j x x.2⟩, ?_⟩) ⟨0, I0⟩)
      have h4 := congrArg norm (h3 x)
      rw [norm_mul, norm_mul] at h4
      rw [Complex.abs_re_eq_norm.2 h2] at *
      nlinarith [norm_nonneg (E x), norm_nonneg (E (f j x).re), S.b j x (S.nb x.2)]
    · have := congrArg Complex.re (ha x (S.nb hx))
      rw [S.ofReal j (S.nb hx)] at this
      simp [h2] at this
      linarith
  choose α t h using key
  tauto

set_option maxHeartbeats 1000000 in
/-- conversely, a conjugating coordinate forces all dual projections to agree -/
theorem Sys.cnj {g : ℝ → ℝ} (hg : IsAnalyticCoord g) {lam t : Fin N → ℝ}
    (h : ∀ j, lam j ≠ 0 ∧ |lam j| < 1 ∧ ∀ x ∈ I, g (f j x).re = lam j * g x + t j) v w (hx : x ∈ I) : H f v x = H f w x := by
  have I1 : 1 ∈ I := by simp
  have hj j x hx : g (R f [j] x) = lam j * g x + t j := (h j).2.2 x hx
  have ev j x hx : g ∘ R f [j] =ᶠ[𝓝 x] fun y => lam j * g y + t j :=
    (((hg.1 _ (S.rI [j] hx)).comp (S.ra [j] x hx)).frequently_eq_iff_eventually_eq ((analyticAt_const.mul (hg.1 x hx)).add analyticAt_const)).1
      ((accPt_iff_frequently_nhdsNE.1 (isPreconnected_Icc.preperfect_of_nontrivial ⟨0, I0, 1, I1, zero_ne_one⟩ x hx)).mono (hj j))
  by_cases h0 : ∀ x ∈ I, deriv g x ≠ 0
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.1.deriv.deriv.continuousOn.div hg.1.deriv.continuousOn h0)
    have key v := S.uq (X := fun z => (Q g z.re : )) (fun x hx => (Complex.norm_real _).trans_le (hB x hx)) v fun k x hx => by
        have h2 := S.rQ [v k] x (S.nb hx)
        have h1 := Q_comp (hg.1 _ (S.rI [v k] hx)) (S.ra [v k] x hx) (h0 _ (S.rI [v k] hx)) (S.r0 _ hx)
        rw [Q, (logDeriv_congr_nhds (ev _ x hx).deriv).eq_of_nhds,
          show deriv _ = fun y => lam (v k) * deriv g y by simp, logDeriv_const_mul _ _ (h _).1] at h1
        rw [C, h2.1, h2.2]
        aesop x hx
    grind
  · push Not at h0
    obtain ⟨x₀, hx₀, h0⟩ := h0
    let Z := {x ∈ I | deriv g x = 0}
    have fx j : R f [j] x₀ = x₀ := by
      by_contra hne
      obtain ⟨y, ⟨hy, h3⟩, hm⟩ := {x ∈ Z | g x * (1 - lam j) - t j ≠ 0}.exists_min_image (fun x => |g x * (1 - lam j) - t j|)
        ((by
      by_contra h
      obtain ⟨p, hp, h⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc (sep_subset _ _)
      exact (fun h0 => by
    have := (convex_Icc _ 1).norm_image_sub_le_of_norm_deriv_le (C := 0) (fun x hx => (hg.1 x hx).differentiableAt)
      ( by simp_all) I0 I1
    exact one_ne_zero (hg.2 I1 I0 (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith)))) : ¬ ∀ x I, deriv g x = 0) (hg.1.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hp
        ((accPt_iff_frequently_nhdsNE.1 h).mono fun x hx => hx.2)) : Z.Finite).subset (sep_subset _ _)) ⟨x₀, ⟨hx₀, h0⟩, fun h => hne (hg.2 (S.rI [j] hx₀) hx₀ ((hj j x₀ hx₀).trans (by linarith)))⟩
      have h4 : g (R f [j] y) * (1 - lam j) - t j = lam j * (g y * (1 - lam j) - t j) := by grind
      have h2 := (ev j y hy.1).deriv_eq
      rw [deriv_comp y (hg.1 _ (S.rI [j] hy.1)).differentiableAt (S.ra [j] y hy.1).differentiableAt] at h2
      simp [ hy.2, S.r0 [j] hy.1 ] at h2
      have := hm _ ⟨⟨S.rI [j] hy.1, h2⟩, h4 ▸ mul_ne_zero (h j).1 h3⟩
      rw [h4, abs_mul] at this
      nlinarith [abs_pos.2 h3, h j]
    have cm i j : ∀ z e, comp f [i, j] z = comp f [j, i] z := fun z hz => sub_eq_zero.1 (S.ident ((S.an _).sub (S.an _)) [] (fun x hx => sub_eq_zero.2 (by
      refine (S.rl _ x (S.nb hx)).trans ((congrArg _ (hg.2 (S.rI _ hx) (S.rI _ hx) ?_)).trans (S.rl [j, i] x (S.nb hx)).symm)
      refine (hj i _ (S.rI [j] hx)).trans (Eq.trans ?_ (hj j _ (S.rI [i] hx)).symm)
      grind)) z hz)
    let u : ℕ → Fin N := fun _ => v 0
    have key j : ∀ x ∈ I, H f u x = H f (cs j u) x := S.uq (fun x hx => S.H_le _ (S.nb hx)) _ fun _ x hx => by
      have hz := S.nb hx
      have e1 : comp f [v 0, j] =ᶠ[𝓝 ↑x] comp f [j, v 0] := eventually_of_mem (nb_open.mem_nhds hz) (by grind)
      refine (S.coc _ 2 hz).trans (Eq.trans ?_ ((S.coc _ 2 hz).symm.trans (S.coc (cs _ _) 1 hz)))
      change C f [v 0, j] (H f u) x = C f [j, v 0] _ x
      rw [C, Q, (logDeriv_congr_nhds e1.deriv).eq_of_nhds, e1.deriv_eq, e1.eq_of_nhds]
    have key u' := S.uq (fun x hx => S.H_le _ (S.nb hx)) u' (fun k x hx => (key _ x hx).trans (S.coc _ 1 (S.nb hx))) x hx
    grind

omit S in
theorem rv (v : Fin n → α) : (List.ofFn v).reverse = List.ofFn (v ∘ Fin.rev) := by
  simp [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse]

theorem Sys.per (hn : 0 < n) (u : Fin n → Fin N) (hx : x ∈ I) :
    H f (periodic hn u) x = C f (List.ofFn u).reverse (H f (periodic hn u)) x := by
  have := S.coc (periodic hn u) n (S.nb hx)
  rwa [show sh n (periodic hn u) = periodic hn u by ext
                                                    simp [periodic], show pre _ n = List.ofFn u by simp [ periodic, Nat.mod_eq_of_lt]] at this

theorem Sys.sub (hn : 0 < n) (u w : Fin n → Fin N) :
    ConjSelfSimilar ![fun x : ℝ => (comp f (List.ofFn u).reverse x).re, fun x : ℝ => (comp f (List.ofFn w).reverse x).re] ↔
      ∀ x : I, H f (periodic hn u) x = H f (periodic hn w) x := by
  obtain ⟨c', K', m', S'⟩ := exSys (f := ![comp f (List.ofFn u).reverse, comp f (List.ofFn w).reverse]) (half_pos S.e0)
    (Fin.forall_fin_two.2 ⟨S.cls _ (by aesop), S.cls _ (by aesop)⟩)
  have B u x (hx : x ∈ I) := S.H_le (periodic hn u) (S.nb hx)
  constructor
  · rintro ⟨g, hg, lam, t, h⟩ x
    exact (S'.uq (B u) 0 (fun _ _ => S.per hn u) x x.2).symm.trans ((S'.cnj hg (Fin.forall_fin_two.2 ⟨h 0, h 1⟩) _ _ x.2).trans
      (S'.uq (B w) 1 (fun _ _ => S.per hn w) x x.2))
  · intro h
    have key v := S'.uq (B u) v fun k => by
      generalize v k = j
      revert j
      exact Fin.forall_fin_two.2 ⟨fun x => S.per hn u, fun x hx => (h ⟨x, hx⟩).trans ((S.per hn w hx).trans (congrArg (Q (comp f (List.ofFn w).reverse) x + deriv (comp f (List.ofFn w).reverse) x * ·) (by
        have := S.rl (List.ofFn w).reverse x (S.nb hx)
        exact (congrArg _ this).trans ((h ⟨_, S.rI _ hx⟩).symm.trans (congrArg _ this.symm)))))⟩
    obtain ⟨g, hg, -, lam, t, h⟩ := S'.lin (fun _ => 0) fun v x hx => (key v x hx).trans (key _ x hx).symm
    exact ⟨g, hg, lam, t, Fin.forall_fin_two.2 ⟨h 0, h 1⟩⟩
