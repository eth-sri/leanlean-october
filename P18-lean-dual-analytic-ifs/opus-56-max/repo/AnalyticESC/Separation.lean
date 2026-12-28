import AnalyticESC.Basic

noncomputable section
namespace Challenge
open Set Metric MeasureTheory Filter Topology

/-- dual projections of words with different first letters differ on `I` -/
def Sep (f : Fin N → ℂ → ℂ) := ∀ v w, v 0 ≠ w 0 → ∃ x ∈ I, H f v x ≠ H f w x

/-- limits along a fixed ultrafilter -/
abbrev Lim [TopologicalSpace X] (a : ℕ → X) b := Tendsto a (hyperfilter ℕ) (𝓝 b)

theorem ulim [TopologicalSpace X] [CompactSpace X] (v : ℕ → X) : ∃ V, Lim v V :=
  ⟨_, ((hyperfilter ℕ).map v).le_nhds_lim⟩

theorem spl : ∀ {a b : List α}, a.length = b.length → a ≠ b →
    ∃ A B s p q, p ≠ q ∧ A.length = B.length ∧ a = A ++ [p] ++ s ∧ b = B ++ [q] ++ s
  | [], [], _, h => (h rfl).elim
  | i :: a, j :: b, hl, h => by
    by_cases h' : a = b
    exact ⟨[], [], a, i, j, by grind⟩
    · obtain ⟨A, B, s, p, q, h⟩ := spl (by grind) h'
      exact ⟨i :: A, by grind⟩

variable {f : Fin N → ℂ → ℂ} {e c K m : ℝ} (S : Sys f e c K m)
include S

theorem Sys.rQ l (t : ℝ) (ht : ↑t ∈ nbhd e) : deriv (comp f l) t = deriv (R f l) t ∧ Q (comp f l) t = Q (R f l) t := by
  have h := rd (S.an l) (S.rl l)
  simp [logDeriv_apply, h t ht, rd (S.an l).deriv h t ht]

theorem Sys.ra l : AnalyticOnNhd ℝ (R f l) I :=
  fun x hx => by
  induction l with
  | nil => exact analyticAt_id
  | cons i l ih => exact (S.d i _ (S.nb (S.rI l hx))).re_ofReal.comp ih

theorem Sys.rlip l (hx : x ∈ I) (hy : y ∈ I) : |R f l x - R f l y| ≤ c ^ l.length := by
  have := S.lip l (S.nb hx) (S.nb hy)
  rw [S.rl _ _ (S.nb hx), S.rl _ _ (S.nb hy)] at this
  norm_cast at this
  exact this.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (S.dc l S.z0).2) (by grind [Real.norm_eq_abs]))

theorem Sys.r0 l (hx : x ∈ I) : deriv (R f l) x ≠ 0 :=
  fun h => S.ne l (S.nb hx) (by simp [S.rQ l x (S.nb hx), h])

theorem Sys.lm {A : ℕ → List (Fin N)} (hA : ∀ k, k < (A k).length) :
    ∃ V : ℕ → Fin N, (∀ᶠ k in hyperfilter ℕ, (A k).getLast? = V 0) ∧
      TendstoUniformlyOn (fun k => Q (comp f (A k))) (H f V) (hyperfilter ℕ) (nbhd e) := by
  have a := (A 0)[0]'(hA 0)
  obtain ⟨V, hV⟩ := ulim fun k t => (A k).reverse.getD t a
  refine ⟨V, (hV.eventually (agree 1 V)).mono fun k h => ?_, ?_⟩
  grind
  have h k : pre (fun t => (A k).reverse.getD t a) (A k).length = (A k).reverse := List.ext_getElem (by simp) (by grind)
  simpa only [F, h, List.reverse_reverse] using S.cv hV (tendsto_atTop_mono (fun k => (hA k).le) Nat.hyperfilter_le_atTop)

theorem Sys.sesc (h : Sep f) : SESC f := by
  unfold SESC
  by_contra! hc
  have key (k : ℕ) : ∃ A B s , A.getLast? ≠ B.getLast? ∧ k < A.length ∧ A.length = B.length ∧ k ≤ s.length ∧
      ∀ x ∈ I, ‖comp f A (comp f s x) - comp f B (comp f s x)‖ ≤ (1 / (k + 1)) ^ (A.length + s.length) := by
    obtain ⟨n, i, j, hij, hs⟩ := hc ((1 / (k + 1)) ^ (2 * k + 1)) (by positivity)
    obtain ⟨A, B, s, p, q, hpq, hl, hi, hj⟩ := spl (a := List.ofFn i) (b := List.ofFn j) (by simp) (List.ofFn_injective.ne hij)
    refine ⟨List.replicate k p ++ (A ++ [p]), List.replicate k p ++ (B ++ [q]), s ++ List.replicate k p, by grind, by grind, by grind, by simp, fun x hx => ?_⟩
    have h1 := S.rI (List.replicate k p) hx
    have h2 := (le_sup S.e0 ((S.an _).sub (S.an _)) h1).trans hs.le
    have h3 := congrArg List.length hi
    have h4 := S.lip (List.replicate k p) (S.cp (l := List.ofFn i) (S.nb h1)) (S.cp (l := List.ofFn j) (S.nb h1))
    simp only [Pi.sub_apply, hi, hj, comp_append, Function.comp_apply, S.rl (List.replicate k p) x (S.nb hx)] at h2 h4 ⊢
    refine h4.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (S.c0 p) S.c1.le)).trans (h2.trans ?_))
    rw [← pow_mul]
    refine pow_le_pow_of_le_one (by positivity) (by bound) ?_
    simp at h3 ⊢
    nlinarith
  choose A B s hAB hA hl hs hE using key
  let a := (A 0)[0]'(hA 0)
  have m0 := S.m0
  have c1 := S.c1.le
  have c0 := S.c0 a
  have m1 : m ≤ 1 := by linarith [S.b a 0 S.z0]
  let M k := (A k).length + (s k).length
  have hM k : (s k).length < M k := by grind
  have low k l (hl : l.length ≤ M k) z (hz : z ∈ nbhd e) := (pow_le_pow_of_le_one m0.le m1 hl).trans (S.dc l hz).1
  let An (G : ℂ → ℂ) := AnalyticOnNhd ℂ G (nbhd e) ∧ ∀ t : ℝ, ↑t ∈ nbhd e → (G t).im = 0
  have dr {G} (h : An G) : An _ := ⟨h.1.deriv, fun t ht => by
    rw [rd h.1 (fun t ht => Complex.ext rfl (h.2 t ht)) t ht]
    rfl⟩
  let Sm (G : ℕ → ℂ → ℂ) := ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∀ θ > 0, ∀ᶠ k in hyperfilter ℕ, ∃ x ∈ Icc a b, ‖G k (comp f (s k) (x : ℝ))‖ ≤ θ ^ M k
  have gd {G G'} (hG : ∀ k, An (G k)) (h : Sm G) (hh : ∀ k, ∀ z ∈ nbhd e, ‖G' k z‖ * m ^ M k ≤ ‖deriv (G k) z‖) : Sm G' := by
    intro a b ha hab hb θ h0
    obtain ⟨δ, rfl⟩ : ∃ δ, b = a + 6 * δ := ⟨(b - a) / 6, by ring⟩
    have δ0 : 0 < δ := by linarith
    filter_upwards [h a (a + 2 * δ) ha (by linarith) (by linarith) (m * m * θ * δ) (by positivity),
      h (a + 4 * δ) _ (by linarith) (by linarith) hb (m * m * θ * δ) (by positivity)] with k ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    have hI t (ht : t ∈ Icc x y) : ↑t ∈ nbhd e := S.nb (by grind)
    have hu : An (G k ∘ comp f (s k)) := ⟨(hG k).1.comp (S.an _) fun _ => S.cp, fun t ht => by
      rw [Function.comp_apply, S.rl _ t ht]
      exact (hG k).2 _ (S.rl _ t ht ▸ S.cp ht)⟩
    have hd t (ht : t ∈ Icc x y) := (hu.1 t (by grind)).differentiableAt.hasDerivAt.real_of_complex
    obtain ⟨t, ht, h'⟩ := exists_hasDerivAt_eq_slope _ _ (by grind : x < y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => hd t (Ioo_subset_Icc_self ht)
    replace ht := Ioo_subset_Icc_self ht
    refine ⟨t, by grind, ?_⟩
    have h4 := Complex.abs_re_eq_norm.2 ((dr hu).2 t (by grind))
    rw [h', deriv_comp _ ((hG k).1 _ (S.cp (by grind))).differentiableAt (S.an _ _ (by grind)).differentiableAt, norm_mul,
      abs_div, abs_of_pos (by grind : 0 < y - x), div_eq_iff (by grind)] at h4
    have h5 := h4.symm.trans_le ((Complex.abs_re_le_norm _).trans (norm_sub_le_of_le hy' hx'))
    rw [mul_pow, mul_pow, mul_pow] at h5
    have h7 := mul_le_mul (mul_le_mul (hh k _ (S.cp (l := s k) (hI t ht))) (low k _ (hM k).le t (by grind)) (by positivity) (by positivity)) (by grind : 2 * δ ≤ y - x) (by positivity) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left (pow_le_of_le_one δ0.le (by linarith) (hM k).ne_bot) (by positivity : 0 ≤ m ^ M k * m ^ M k * θ ^ M k)
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < m ^ M k * m ^ M k * δ)
  have aA A : An _ := ⟨S.an A, fun t ht => by simp [S.rl _ t ht]⟩
  have aQ A B : An (Q (comp f A) - Q (comp f B)) := ⟨(S.anQ _).sub (S.anQ _), fun t ht => by simp [S.rQ _ t ht]⟩
  obtain ⟨V, hV0, hV⟩ := S.lm hA
  obtain ⟨W, hW0, hW⟩ := S.lm fun k => (hA k).trans_eq (hl k)
  obtain ⟨P, hP⟩ := ulim fun k => (⟨R f (s k) 0, S.rI _ I0⟩ : I)
  obtain ⟨k, h1, h2⟩ := (hV0.and hW0).exists
  obtain ⟨x, hx, hne⟩ := h V W (by grind)
  have lim j : ∃ G, (∀ k, An (G k)) ∧ Sm G ∧ TendstoLocallyUniformlyOn G (deriv^[j] (H f V - H f W)) (hyperfilter ℕ) (nbhd e) := by
    induction j with
    | zero => exact ⟨_, fun k => aQ _ _, by
    refine gd (fun k => ⟨((aA _).1.deriv.div (aA _).1.deriv fun _ => S.ne _).sub analyticOnNhd_const,
      fun t ht => by simp [S.rQ _ t ht]⟩) (by
    refine gd (fun k => ⟨(aA _).1.sub (aA _).1, fun t ht => by simp [(aA _).2 t ht]⟩) (fun a b ha hab hb θ h0 => by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const h0).filter_mono
        Nat.hyperfilter_le_atTop] with k hk
    exact ⟨a, by grind, (hE k a (by grind)).trans (pow_le_pow_left₀ (by positivity) hk _)⟩) fun k z hz => ?_
    have := S.ne (B k) hz
    rw [deriv_sub (S.an _ z hz).differentiableAt (S.an _ z hz).differentiableAt, Pi.sub_apply, Pi.div_apply, Pi.one_apply, div_sub_one this, norm_div]
    exact (mul_le_mul_of_nonneg_left (by grind) (by positivity)).trans_eq (div_mul_cancel₀ _ (norm_ne_zero_iff.2 this)) : Sm fun k => deriv (comp f (A k)) / deriv (comp f (B k)) - 1) fun k z hz => ?_
    have h1 := S.ne (A k) hz
    have h2 := S.ne (B k) hz
    have h3 := logDeriv_div z h1 h2 (S.an _ z hz).deriv.differentiableAt (S.an _ z hz).deriv.differentiableAt
    rw [logDeriv_apply, Pi.div_apply, div_eq_iff (by positivity)] at h3
    refine le_of_le_of_eq ?_ (congrArg norm ((deriv_sub_const _).trans h3).symm)
    rw [norm_mul, norm_div]
    exact mul_le_mul_of_nonneg_left ((low k _ (by grind) z hz).trans (le_div_self (norm_nonneg _) (norm_pos_iff.2 h2)
      ((S.dc _ hz).2.trans (pow_le_one₀ c0 c1)))) (norm_nonneg _), (hV.sub hW).tendstoLocallyUniformlyOn⟩
    | succ j ih =>
      obtain ⟨G, h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨_, fun k => dr (h1 k), gd h1 h2 fun k z hz => mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ m0.le m1),
        h3.deriv (.of_forall fun k => (h1 k).1.differentiableOn) nb_open⟩
  have hD := (S.anH V).sub (S.anH W)
  have hP' := S.nb P.2
  refine hne (sub_eq_zero.1 (hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero nb_convex.isPreconnected hP'
    (analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hD _ hP')).2 fun j _ => ?_)) (S.nb hx)))
  rw [iteratedDeriv_eq_iterate]
  obtain ⟨G, -, h1, h2⟩ := lim j
  obtain ⟨y, hy⟩ := (h1 0 1 le_rfl one_pos le_rfl (1 / 2) (by simp)).choice
  have pw {θ : ℝ} h0 (h1 : θ < 1) := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mono_left Nat.hyperfilter_le_atTop
  refine tendsto_nhds_unique (h2.tendsto_comp (hD.iterated_deriv j _ hP').continuousAt.continuousWithinAt hP'
    (tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).comp (tendsto_of_tendsto_of_dist ((continuous_subtype_val.tendsto P).comp hP)
    (squeeze_zero' (by simp) (hy.mono fun k hk => (S.rlip _ I0 hk.1).trans (pow_le_pow_of_le_one c0 c1 (hs k))) (pw c0 S.c1))), hy.mono fun k hk => S.nb (S.rI _ hk.1)⟩)) (squeeze_zero_norm' (hy.mono fun k hk => ?_) (pw (θ := 1 / 2) (by simp) (by norm_num)))
  rw [Function.comp_apply, ← S.rl _ _ (S.nb hk.1)]
  grind [hk.2.trans, pow_le_pow_of_le_one]

/-- the terms of the finite series telescope -/
theorem Sys.fin (hd : NonzeroDerivatives f) l (x : I) : dualProjFin f hd l x = Q (comp f l.reverse) x := by
  let φ k := Q (comp f (l.take k).reverse) x
  have h k : nonlin (f (l.get k)) _ (hd _ (l.take k).reverse x) *
      deriv (comp f (l.take k).reverse) x = φ (k + 1) - φ k := by
    simp only [φ]
    rw [List.take_succ_eq_append_getElem k.2, List.reverse_append]
    exact (sub_eq_iff_eq_add'.2 ((S.Q_app [l.get k] _ (S.nb x.2)).trans (congrArg ( _ + ·) (mul_comm _ _)))).symm
  rw [dualProjFin, Fintype.sum_congr _ _ h, Fin.sum_univ_eq_sum_range fun k => φ (k + 1) - φ k, Finset.sum_range_sub]
  simp [φ, comp, logDeriv_apply]

theorem Sys.sesc' (h : ∀ v w, v ≠ w → 0 < ⨆ x : I, ‖H f v x - H f w x‖) : SESC f :=
  S.sesc fun v w => by
    by_contra! hc
    simpa [hc] using h v w (by grind)

theorem Sys.coc1 w (hx : x ∈ I) : H f w x = Q (f (w 0)) x + deriv (f (w 0)) x * H f (sh 1 w) (f (w 0) x).re := by
  rw [← S.ofReal _ (S.nb hx)]
  exact S.coc w 1 (S.nb hx)

variable (b : ∀ i, ∀ x ∈ I, ‖deriv (f i) x‖ ≤ c' ∧ ‖Q (f i) x‖ ≤ (1 - c') * B)
include b

theorem Sys.CI {g : ℂ → ℂ} (h : ∀ x : ℝ, x ∈ I → ‖g x‖ ≤ B) l : ∀ x ∈ I, ‖C f l g x‖ ≤ B := by
  induction l using List.reverseRecOn with
  | nil => simpa [C, comp, logDeriv_apply] using h
  | append_singleton l i ih =>
    intro x hx
    rw [S.C_app l [i] g (S.nb hx)]
    refine (norm_add_le_of_le (b i x hx).2 (norm_mul_le_of_le (b i x hx).1 (?_ : _ ≤ B))).trans_eq (by ring)
    have := ih _ (S.re i x hx)
    rwa [← S.ofReal i (S.nb hx)] at this

theorem Sys.CL {g g' : ℂ → ℂ} (h : ∀ x : ℝ, x ∈ I → ‖g x - g' x‖ ≤ B') l : ∀ x ∈ I, ‖C f l g x - C f l g' x‖ ≤ c' ^ l.length * B' := by
  induction l using List.reverseRecOn with
  | nil => simpa [ comp] using h
  | append_singleton l i ih =>
    intro x hx
    have := ih _ (S.re i x hx)
    rw [← S.ofReal i (S.nb hx)] at this
    rw [S.C_app l [i] g (S.nb hx), S.C_app l [i] g' (S.nb hx), add_sub_add_left_eq_sub, ← mul_sub, List.length_append, List.length_singleton, pow_succ', mul_assoc]
    exact norm_mul_le_of_le (b i x hx).1 this

theorem Sys.HI (B0 : 0 ≤ B) w (hx : x ∈ I) : ‖H f w x‖ ≤ B :=
  le_of_tendsto (S.tH w (S.nb hx)).norm (.of_forall fun _ => by simpa [C] using S.CI b (g := 0) fun _ _ => by simpa _ x hx)

theorem Sys.crit (h : ∀ i j, i ≠ j → ∃ x ∈ I, 2 * (c' * B) < ‖Q (f i) x - Q (f j) x‖) {g g' : ℂ → ℂ} (a : AnalyticOnNhd ℂ g (nbhd e))
    (a' : AnalyticOnNhd ℂ g' (nbhd e)) (bg : ∀ x : ℝ, x ∈ I → ‖g x‖ ≤ B) (bg' : ∀ x : ℝ, x ∈ I → ‖g' x‖ ≤ B)
    (hl : l.length = l'.length) (hl' : l ≠ l') : 0 < ⨆ x : I, ‖C f l g x - C f l' g' x‖ := by
  obtain ⟨A, A', s, p, q, hpq, -, rfl, rfl⟩ := spl hl hl'
  by_contra! hc
  obtain ⟨x, hx, hl⟩ := h p q hpq
  have h0 := S.ident ((S.anC _ a).sub (S.anC _ a')) s (fun y hy => by
    have := (le_sup S.e0 ((S.anC _ a).sub (S.anC _ a')) hy).trans hc
    rw [norm_le_zero_iff, Pi.sub_apply, S.C_app _ s _ (S.nb hy), S.C_app _ s _ (S.nb hy), add_sub_add_left_eq_sub, ← mul_sub] at this
    exact (mul_eq_zero_iff_left (S.ne s (S.nb hy))).1 this) x (S.nb hx)
  rw [Pi.sub_apply, S.C_app A [p] _ (S.nb hx), S.C_app A' [q] _ (S.nb hx)] at h0
  have h1 := S.CI b bg A _ (S.re p x hx)
  have h2 := S.CI b bg' A' _ (S.re q x hx)
  rw [← S.ofReal _ (S.nb hx)] at h1 h2
  have h3 := norm_sub_le_of_le (norm_mul_le_of_le (b q x hx).1 h2) (norm_mul_le_of_le (b p x hx).1 h1)
  change Q (f p) x + deriv (f p) x * C f A g (f p x) - (Q (f q) x + deriv (f q) x * C f A' g' (f q x)) = 0 at h0
  grind

theorem Sys.critH (B0 : 0 ≤ B) (h : ∀ i j, i ≠ j → ∃ x ∈ I, 2 * (c' * B) < ‖Q (f i) x - Q (f j) x‖) (hvw : v ≠ w) :
    0 < ⨆ x : I, ‖H f v x - H f w x‖ := by
  obtain ⟨n, hn⟩ := Function.ne_iff.1 hvw
  have := S.crit b h (S.anH (sh (n + 1) v)) (S.anH (sh (n + 1) w)) (fun _ => S.HI b B0 _) (fun _ => S.HI b B0 _)
    (l := (pre v _).reverse) (l' := (pre w _).reverse) (by simp)
    (List.reverse_injective.ne (List.ofFn_injective.ne fun h => hn (congrFun h (Fin.last n))))
  grind [S.coc, S.nb]
