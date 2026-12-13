module

public import AnalyticESC.Dual.Projection

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology

private theorem bddAbove_d2 {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') {F G : ℂ → ℂ}
    (hF : ContinuousOn F (nbhd (2 * ε))) (hG : ContinuousOn G (nbhd (2 * ε'))) :
    BddAbove (range fun x : I => ‖F ((x : ℝ) : ℂ) - G ((x : ℝ) : ℂ)‖) :=
  (isCompact_range (((hF.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val) fun x => ofReal_mem_nbhd (by linarith) x.2).sub
    (hG.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val) fun x => ofReal_mem_nbhd (by linarith) x.2)).norm)).bddAbove

theorem d2_nonneg {N : ℕ} {ε ε' : ℝ} (Φ : IFS N ε) (Ψ : IFS N ε') : 0 ≤ d2 Φ Ψ :=
  Real.iSup_nonneg fun _ => add_nonneg (add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
    (Real.iSup_nonneg fun _ => norm_nonneg _)) (Real.iSup_nonneg fun _ => norm_nonneg _)

theorem norm_sub_le_d2 {N : ℕ} {ε ε' : ℝ} (Φ : IFS N ε) (Ψ : IFS N ε') (i : Fin N) {x : ℝ} (hx : x ∈ I) :
    ‖Φ.f i x - Ψ.f i x‖ ≤ d2 Φ Ψ ∧ ‖deriv (Φ.f i) x - deriv (Ψ.f i) x‖ ≤ d2 Φ Ψ ∧
      ‖deriv (deriv (Φ.f i)) x - deriv (deriv (Ψ.f i)) x‖ ≤ d2 Φ Ψ := by
  have hO := isOpen_nbhd (2 * ε); have hO' := isOpen_nbhd (2 * ε')
  have hf := Φ.differentiableOn_f i; have hg := Ψ.differentiableOn_f i
  have le_sup : ∀ {F G : ℂ → ℂ}, ContinuousOn F (nbhd (2 * ε)) → ContinuousOn G (nbhd (2 * ε')) →
      ‖F x - G x‖ ≤ ⨆ y : I, ‖F ((y : ℝ) : ℂ) - G ((y : ℝ) : ℂ)‖ := fun hF hG =>
    le_ciSup (bddAbove_d2 Φ.ε_pos Ψ.ε_pos hF hG) ⟨x, hx⟩
  have e0 := le_sup hf.continuousOn hg.continuousOn
  have e1 := le_sup (hf.deriv hO).continuousOn (hg.deriv hO').continuousOn
  have e2 := le_sup ((hf.deriv hO).deriv hO).continuousOn ((hg.deriv hO').deriv hO').continuousOn
  have hd : d2Map (Φ.f i) (Ψ.f i) ≤ d2 Φ Ψ := le_ciSup (f := fun i => d2Map (Φ.f i) (Ψ.f i)) (Set.finite_range _).bddAbove i
  unfold d2Map at hd
  exact ⟨by linarith [(norm_nonneg _).trans e1, (norm_nonneg _).trans e2],
    by linarith [(norm_nonneg _).trans e0, (norm_nonneg _).trans e2],
    by linarith [(norm_nonneg _).trans e0, (norm_nonneg _).trans e1]⟩

theorem d2_le_add {N : ℕ} {ε ε' ε'' : ℝ} (Φ : IFS N ε) (Φ' : IFS N ε') (Ψ : IFS N ε'') :
    d2 Φ Ψ ≤ d2 Φ Φ' + d2 Φ' Ψ := by
  have htri : ∀ {F G H : ℂ → ℂ}, ContinuousOn F (nbhd (2 * ε)) → ContinuousOn G (nbhd (2 * ε')) → ContinuousOn H (nbhd (2 * ε'')) →
      (⨆ x : I, ‖F ((x : ℝ) : ℂ) - H ((x : ℝ) : ℂ)‖) ≤
        (⨆ x : I, ‖F ((x : ℝ) : ℂ) - G ((x : ℝ) : ℂ)‖) + ⨆ x : I, ‖G ((x : ℝ) : ℂ) - H ((x : ℝ) : ℂ)‖ :=
    fun hF hG hH => Real.iSup_le (fun x => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (le_ciSup (bddAbove_d2 Φ.ε_pos Φ'.ε_pos hF hG) x)
        (le_ciSup (bddAbove_d2 Φ'.ε_pos Ψ.ε_pos hG hH) x)))
      (add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _))
  refine Real.iSup_le (fun i => ?_) (add_nonneg (d2_nonneg Φ Φ') (d2_nonneg Φ' Ψ))
  have hf := Φ.differentiableOn_f i; have hg := Φ'.differentiableOn_f i; have hh := Ψ.differentiableOn_f i
  have hO := isOpen_nbhd (2 * ε); have hO' := isOpen_nbhd (2 * ε'); have hO'' := isOpen_nbhd (2 * ε'')
  have hm : d2Map (Φ.f i) (Ψ.f i) ≤ d2Map (Φ.f i) (Φ'.f i) + d2Map (Φ'.f i) (Ψ.f i) := by
    unfold d2Map
    linarith [htri hf.continuousOn hg.continuousOn hh.continuousOn,
      htri (hf.deriv hO).continuousOn (hg.deriv hO').continuousOn (hh.deriv hO'').continuousOn,
      htri ((hf.deriv hO).deriv hO).continuousOn ((hg.deriv hO').deriv hO').continuousOn ((hh.deriv hO'').deriv hO'').continuousOn]
  exact hm.trans (add_le_add
    (le_ciSup (f := fun i => d2Map (Φ.f i) (Φ'.f i)) (finite_range _).bddAbove i)
    (le_ciSup (f := fun i => d2Map (Φ'.f i) (Ψ.f i)) (finite_range _).bddAbove i))

namespace IFS

variable {N : ℕ} {ε : ℝ}

theorem exists_dualProj_sub_le_d2 (Φ : IFS N ε) :
    ∃ C' δ₀ : ℝ, 0 ≤ C' ∧ 0 < δ₀ ∧ ∀ {ε' : ℝ} (Ψ : IFS N ε'), d2 Φ Ψ < δ₀ → ∀ (w : Word N), ∀ x ∈ I,
      ‖Φ.dualProj w x - Ψ.dualProj w x‖ ≤ C' * d2 Φ Ψ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, 1, le_rfl, one_pos, fun Ψ _ w x _ => ?_⟩
    have h0 : ∀ {η : ℝ} (Θ : IFS 0 η) (n : ℕ) (z : ℂ), Θ.dualTerm w n z = 0 := fun Θ n z => by
      unfold dualTerm; cases w.get? n with | none => rfl | some i => exact i.elim0
    simp [dualProj, h0]
  have hc0 := Φ.cmax_nonneg; have hc1 := Φ.cmax_lt_one; have hm := Φ.cmin_pos hN
  obtain ⟨M, hM0, hM⟩ := Φ.exists_nonlin_bound
  have hM' : ∀ i, ∀ y ∈ I, ‖Φ.nonlin i (y : ℂ)‖ ≤ M := fun i y hy => hM i _ (Φ.cl hy)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hlip : ∀ {h : Fin N → ℂ → ℂ} (U : Fin N → Set ℂ), (∀ i, IsOpen (U i)) →
      (∀ i, ((↑) : ℝ → ℂ) '' I ⊆ U i) → (∀ i, DifferentiableOn ℂ (h i) (U i)) →
      ∃ L, 0 ≤ L ∧ ∀ i, ∀ a ∈ I, ∀ b ∈ I, ‖h i (a : ℂ) - h i (b : ℂ)‖ ≤ L * ‖(a : ℂ) - b‖ := fun {h} U hU hIU hh => by
    have hconv : Convex ℝ (((↑) : ℝ → ℂ) '' I) := by
      simpa using (convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
    choose L hL using fun i => isCompact_image_I.exists_bound_of_continuousOn (((hh i).deriv (hU i)).continuousOn.mono (hIU i))
    obtain ⟨j, hj⟩ := Finite.exists_max L
    exact ⟨L j, (norm_nonneg _).trans (hL j 0 (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)), fun i a ha b hb =>
      hconv.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hh i).differentiableAt ((hU i).mem_nhds (hIU i hz)))
        (fun z hz => (hL i z hz).trans (hj i)) (mem_image_of_mem _ hb) (mem_image_of_mem _ ha)⟩
  obtain ⟨L₁, hL₁0, hL₁⟩ := hlip (h := fun i => deriv (Φ.f i))
    (fun _ => nbhd (2 * ε)) (fun _ => isOpen_nbhd _) (fun _ _ ⟨_, hy, h⟩ => h ▸ Φ.nbhd_subset_two (Φ.mem hy))
    (fun i => (Φ.differentiableOn_f i).deriv (isOpen_nbhd _))
  choose U hUo hUc _ hUd using Φ.exists_differentiableOn_nonlin
  obtain ⟨L₂, hL₂0, hL₂⟩ := hlip (h := Φ.nonlin) U hUo
    (fun i _ ⟨_, hy, h⟩ => h ▸ hUc i (Φ.cl hy)) hUd
  set c := Φ.cmax; set m := Φ.cmin; set δ₀ := min ((1 - c) / 2) (m / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
  set c' := c + δ₀
  have hc'0 : 0 < c' := by linarith
  have hc'1 : c' < 1 := by linarith [min_le_left ((1 - c) / 2) (m / 2)]
  set K := (L₁ / (1 - c) + 1) / c'; set B := L₂ / (1 - c) + (1 + M) / (m / 2)
  have hK0 : 0 ≤ K := by positivity
  have hsum : Summable fun n : ℕ => (M * K * n + B) * c' ^ n := by
    simpa [add_mul, mul_assoc] using
      ((summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [abs_of_pos hc'0] using hc'1)).mul_left (M * K)).add
        ((summable_geometric_of_lt_one hc'0.le hc'1).mul_left B)
  refine ⟨∑' n : ℕ, (M * K * n + B) * c' ^ n, δ₀, tsum_nonneg fun _ => by positivity, hδ₀, fun {ε'} Ψ hΨ w x hx => ?_⟩
  have hd := d2_nonneg Φ Ψ
  have hP : ∀ i, ∀ y ∈ I, m / 2 ≤ ‖deriv (Ψ.f i) (y : ℂ)‖ ∧ ‖deriv (Ψ.f i) (y : ℂ)‖ ≤ c' := fun i y hy => by
    have h1 := abs_le.1 ((abs_norm_sub_norm_le (deriv (Φ.f i) y) (deriv (Ψ.f i) y)).trans (norm_sub_le_d2 Φ Ψ i hy).2.1)
    exact ⟨by linarith [Φ.cmin_le_norm_deriv i (Φ.cl hy), min_le_right ((1 - c) / 2) (m / 2)],
           by linarith [Φ.norm_deriv_le_cmax i (Φ.cl hy)]⟩
  have hcomp_sub : ∀ v : List (Fin N), ‖((Φ.comp v x).re : ℂ) - (Ψ.comp v x).re‖ ≤ d2 Φ Ψ / (1 - c) := fun v => by
    induction v with
    | nil => simp only [comp_nil, id, sub_self, norm_zero]; positivity
    | cons i u ih =>
      have ha := Φ.re_comp_mem_I u hx; have hb := Ψ.re_comp_mem_I u hx
      rw [← Φ.comp_ofReal (i :: u) hx, ← Ψ.comp_ofReal (i :: u) hx, comp_cons, comp_cons,
        Function.comp_apply, Function.comp_apply, Φ.comp_ofReal u hx, Ψ.comp_ofReal u hx]
      have h1 : ‖Φ.f i (Φ.comp u x).re - Φ.f i (Ψ.comp u x).re‖ ≤ c * ‖((Φ.comp u x).re : ℂ) - (Ψ.comp u x).re‖ := by
        simpa [comp_cons, comp_nil] using Φ.norm_comp_sub_le [i] (Φ.mem ha) (Φ.mem hb)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Φ.f i (Ψ.comp u x).re) _).trans
        ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left ih hc0)) (norm_sub_le_d2 Φ Ψ i hb).1).trans_eq ?_)
      have h1c : 1 - c ≠ 0 := sub_ne_zero.2 hc1.ne'; field_simp; ring
  have hderiv_pow : ∀ v : List (Fin N), ‖deriv (Ψ.comp v) x‖ ≤ c' ^ v.length := fun v => by
    induction v with
    | nil => simp [comp_nil]
    | cons i u ih =>
      rw [Ψ.deriv_comp_cons i u (Ψ.cl hx), Ψ.comp_ofReal u hx, norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul (hP i _ (Ψ.re_comp_mem_I u hx)).2 ih (norm_nonneg _) hc'0.le
  have hmul_sub : ∀ {a b a' b' : ℂ} {A B C D : ℝ}, ‖a‖ ≤ A → ‖a - a'‖ ≤ B → ‖b - b'‖ ≤ C → ‖b'‖ ≤ D →
      0 ≤ A → 0 ≤ B → ‖a * b - a' * b'‖ ≤ A * C + B * D := fun {a b a' b' A B C D} h1 h2 h3 h4 hA hB => by
    rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul h1 h3 (norm_nonneg _) hA) (mul_le_mul h2 h4 (norm_nonneg _) hB)
  have hderiv_sub : ∀ v : List (Fin N), ‖deriv (Φ.comp v) x - deriv (Ψ.comp v) x‖ ≤ v.length * c' ^ v.length * K * d2 Φ Ψ := fun v => by
    induction v with
    | nil => simp [comp_nil]
    | cons i u ih =>
      have ha := Φ.re_comp_mem_I u hx; have hb := Ψ.re_comp_mem_I u hx
      rw [Φ.deriv_comp_cons i u (Φ.cl hx), Ψ.deriv_comp_cons i u (Ψ.cl hx), Φ.comp_ofReal u hx, Ψ.comp_ofReal u hx]
      have hB : ‖deriv (Φ.f i) (Φ.comp u x).re - deriv (Ψ.f i) (Ψ.comp u x).re‖ ≤ K * c' * d2 Φ Ψ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (deriv (Φ.f i) (Ψ.comp u x).re) _).trans <|
          (add_le_add ((hL₁ i _ ha _ hb).trans (mul_le_mul_of_nonneg_left (hcomp_sub u) hL₁0)) (norm_sub_le_d2 Φ Ψ i hb).2.1).trans_eq
            (by dsimp only [K]; have h1c : 1 - c ≠ 0 := sub_ne_zero.2 hc1.ne'; field_simp)
      exact (hmul_sub ((Φ.norm_deriv_le_cmax i (Φ.cl ha)).trans (by linarith)) hB ih (hderiv_pow u) hc'0.le (by positivity)).trans_eq
        (by simp only [List.length_cons]; push_cast; ring)
  have hnonlin_sub : ∀ (i : Fin N) {y : ℝ}, y ∈ I → ‖Φ.nonlin i y - Ψ.nonlin i y‖ ≤ (1 + M) / (m / 2) * d2 Φ Ψ := fun i {y} hy => by
    have hf : deriv (Φ.f i) y ≠ 0 := (Φ.inClass i).deriv_ne_zero _ (Φ.cl hy)
    have hg : deriv (Ψ.f i) y ≠ 0 := (Ψ.inClass i).deriv_ne_zero _ (Ψ.cl hy)
    obtain ⟨-, h1, h2⟩ := norm_sub_le_d2 Φ Ψ i hy
    rw [show Φ.nonlin i y - Ψ.nonlin i y = ((deriv (deriv (Φ.f i)) y - deriv (deriv (Ψ.f i)) y) +
        Φ.nonlin i y * (deriv (Ψ.f i) y - deriv (Φ.f i) y)) / deriv (Ψ.f i) y by simp only [nonlin]; field_simp; ring, norm_div]
    have hnum : ‖(deriv (deriv (Φ.f i)) y - deriv (deriv (Ψ.f i)) y) + Φ.nonlin i y * (deriv (Ψ.f i) y - deriv (Φ.f i) y)‖ ≤ (1 + M) * d2 Φ Ψ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_sub_rev (deriv (Ψ.f i) y)]; linarith [mul_le_mul (hM' i y hy) h1 (norm_nonneg _) hM0])
    exact (div_le_div₀ (by positivity) hnum (by positivity) (hP i y hy).1).trans_eq (by ring)
  have hterm : ∀ n : ℕ, ‖Φ.dualTerm w n x - Ψ.dualTerm w n x‖ ≤ (M * K * n + B) * c' ^ n * d2 Φ Ψ := fun n => by
    unfold dualTerm; cases h : w.get? n with
    | none => simp only [sub_self, norm_zero]; positivity
    | some i =>
      set v := (w.take n).reverse
      have hlen : v.length = n := by rw [List.length_reverse, Word.length_take_of_get?_eq_some h]
      have ha := Φ.re_comp_mem_I v hx; have hb := Ψ.re_comp_mem_I v hx
      rw [Φ.comp_ofReal v hx, Ψ.comp_ofReal v hx]
      have hB : ‖Φ.nonlin i (Φ.comp v x).re - Ψ.nonlin i (Ψ.comp v x).re‖ ≤ B * d2 Φ Ψ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (Φ.nonlin i (Ψ.comp v x).re) _).trans <|
          (add_le_add ((hL₂ i _ ha _ hb).trans (mul_le_mul_of_nonneg_left (hcomp_sub v) hL₂0)) (hnonlin_sub i hb)).trans_eq (by dsimp only [B]; ring)
      exact (hmul_sub (hM' i _ ha) hB (hderiv_sub v) (hderiv_pow v) hM0 (by positivity)).trans_eq (by rw [hlen]; ring)
  rw [dualProj, dualProj, ← (Φ.summable_dualTerm w (Φ.cl hx)).tsum_sub (Ψ.summable_dualTerm w (Ψ.cl hx))]
  exact tsum_of_norm_bounded (hsum.hasSum.mul_right _) hterm

theorem lemma_2_7_union (Φ : IFS N ε) (h : Φ.DualSSC) :
    ∃ δ > 0, ∀ {ε' : ℝ} (Ψ : IFS N ε'), d2 Φ Ψ < δ → Ψ.DualSSC := by
  let S : Set ((ℕ → Fin N) × (ℕ → Fin N)) := {p | p.1 0 ≠ p.2 0}
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, fun _ _ i j hij => absurd (hE ▸ hij : (i, j) ∈ ∅) (notMem_empty _)⟩
  obtain ⟨M, hM0, hM, hMd⟩ := Φ.exists_dualProj_bounds
  let D : (ℕ → Fin N) × (ℕ → Fin N) → ℝ := fun p =>
    ⨆ x : I, ‖Φ.dualProj (.inf p.1) ((x : ℝ) : ℂ) - Φ.dualProj (.inf p.2) ((x : ℝ) : ℂ)‖
  have hbdd : ∀ p : (ℕ → Fin N) × (ℕ → Fin N), BddAbove (range fun x : I =>
      ‖Φ.dualProj (.inf p.1) ((x : ℝ) : ℂ) - Φ.dualProj (.inf p.2) ((x : ℝ) : ℂ)‖) := fun p =>
    ⟨M + M, by rintro _ ⟨x, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hM _ _ (Φ.cl x.2)) (hM _ _ (Φ.cl x.2)))⟩
  have hcont : Continuous D := continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun η hη => by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hη (by linarith : 0 < 4 * M + 1)) Φ.cmax_lt_one
    rw [lt_div_iff₀ (by linarith)] at hm
    have hev : ∀ (w : ℕ → Fin N), ∀ᶠ v in 𝓝 w, ∀ k < m, v k = w k := fun w =>
      (eventually_all.2 fun k : Fin m =>
        tendsto_pure.1 (by simpa [ContinuousAt, nhds_discrete] using (continuous_apply (k : ℕ)).continuousAt (x := w))).mono
        fun v hv k hk => hv ⟨k, hk⟩
    filter_upwards [(continuous_fst.tendsto p).eventually (hev p.1), (continuous_snd.tendsto p).eventually (hev p.2)] with q hq1 hq2
    rw [Real.dist_eq]
    have hdiff : ∀ x : I, |‖Φ.dualProj (.inf q.1) ((x : ℝ) : ℂ) - Φ.dualProj (.inf q.2) ((x : ℝ) : ℂ)‖ -
        ‖Φ.dualProj (.inf p.1) ((x : ℝ) : ℂ) - Φ.dualProj (.inf p.2) ((x : ℝ) : ℂ)‖| ≤ 4 * M * Φ.cmax ^ m := fun x => by
      set a₁ := Φ.dualProj (.inf q.1) ((x : ℝ) : ℂ); set a₂ := Φ.dualProj (.inf q.2) ((x : ℝ) : ℂ)
      set b₁ := Φ.dualProj (.inf p.1) ((x : ℝ) : ℂ); set b₂ := Φ.dualProj (.inf p.2) ((x : ℝ) : ℂ)
      have e1 := hMd (.inf q.1) (.inf p.1) m (Word.le_commonPrefixLength_iff.2 fun k hk => by simp [Word.get?, hq1 k hk]) _ (Φ.cl x.2)
      have e2 := hMd (.inf q.2) (.inf p.2) m (Word.le_commonPrefixLength_iff.2 fun k hk => by simp [Word.get?, hq2 k hk]) _ (Φ.cl x.2)
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show a₁ - a₂ - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) by ring]
      linarith [norm_sub_le (a₁ - b₁) (a₂ - b₂)]
    have hsup : |D q - D p| ≤ 4 * M * Φ.cmax ^ m := abs_sub_le_iff.2
      ⟨sub_le_iff_le_add.2 (ciSup_le fun x => by linarith [(abs_sub_le_iff.1 (hdiff x)).1, le_ciSup (hbdd p) x]),
       sub_le_iff_le_add.2 (ciSup_le fun x => by linarith [(abs_sub_le_iff.1 (hdiff x)).2, le_ciSup (hbdd q) x])⟩
    nlinarith [pow_nonneg Φ.cmax_nonneg m]
  have hS : IsCompact S := (IsClosed.preimage (f := fun p : (ℕ → Fin N) × (ℕ → Fin N) => (p.1 0, p.2 0))
    (by fun_prop) (isClosed_discrete {q : Fin N × Fin N | q.1 ≠ q.2})).isCompact
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hDp₀ : 0 < D p₀ := by
    obtain ⟨x, hxI, hne'⟩ := h p₀.1 p₀.2 hp₀
    exact (norm_pos_iff.2 (sub_ne_zero.2 hne')).trans_le (le_ciSup (hbdd p₀) ⟨x, hxI⟩)
  set δ := D p₀ / 2; have hδ : 0 < δ := half_pos hDp₀
  obtain ⟨C', δ₀, hC'0, hδ₀, hC'⟩ := Φ.exists_dualProj_sub_le_d2
  refine ⟨min δ₀ (δ / (3 * (C' + 1))), lt_min hδ₀ (by positivity), fun {ε'} Ψ hΨ i j hij => ?_⟩
  have hΨδ₀ : d2 Φ Ψ < δ₀ := hΨ.trans_le (min_le_left _ _)
  have hsmall : C' * d2 Φ Ψ < δ / 3 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 3 * (C' + 1))).1 (hΨ.trans_le (min_le_right _ _))
    nlinarith [d2_nonneg Φ Ψ]
  obtain ⟨⟨x, hx⟩, hxδ⟩ := exists_lt_of_lt_ciSup ((half_lt_self hDp₀).trans_le (isMinOn_iff.1 hmin (i, j) hij))
  have hi := hC' Ψ hΨδ₀ (.inf i) x hx; have hj := hC' Ψ hΨδ₀ (.inf j) x hx
  have tri := (norm_sub_le_norm_sub_add_norm_sub (Φ.dualProj (.inf i) x) (Ψ.dualProj (.inf i) x) (Φ.dualProj (.inf j) x)).trans
    (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub (Ψ.dualProj (.inf i) x) (Ψ.dualProj (.inf j) x) (Φ.dualProj (.inf j) x)))
  rw [norm_sub_rev (Ψ.dualProj (.inf j) x) (Φ.dualProj (.inf j) x)] at tri
  exact ⟨x, hx, sub_ne_zero.1 (norm_pos_iff.1 (by dsimp only [δ] at hsmall; simp only at hxδ; linarith))⟩

end IFS

end AnalyticESC
