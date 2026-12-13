module

public import Mathlib
public import AnalyticESC.Main.Example
public import AnalyticESC.Conjugation.PeriodicPoints
public import AnalyticESC.Generic.Density
public import AnalyticESC.Generic.Coincidences
public import AnalyticESC.Dimension.Rapaport

@[expose] public section

namespace Challenge

open Set Metric MeasureTheory Filter Topology AnalyticESC

variable {N : ℕ}

private theorem dualProjFin_eq_lib {ε : ℝ} (Φ : IFS N ε) (hd : NonzeroDerivatives Φ.f)
    (w : List (Fin N)) (x : I) : dualProjFin Φ.f hd w x = Φ.dualProj (.fin w) x := by
  rw [dualProjFin, Φ.dualProj_fin_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [IFS.dualTerm, Word.get?, Word.take, n.isLt, nonlin, IFS.nonlin]

private noncomputable abbrev toIFS {ε : ℝ} (hε : 0 < ε) (f : Fin N → ℂ → ℂ) (hf : ∀ i, InClass ε (f i)) :
    IFS N ε := ⟨f, hε, hf⟩

private theorem scaleZero_map : map (fun r : Scale => (r : ℝ)) scaleZero = 𝓝[>] (0 : ℝ) :=
  map_comap_of_mem <| Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun r hr => ⟨⟨r, hr⟩, rfl⟩

theorem audit_sesc_open_dense (N : ℕ) :
    ∃ U : Set (Fin N → ℂ → ℂ), (∀ f ∈ U, InUnionClass f ∧ SESC f) ∧
      (∀ f ∈ U, ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → g ∈ U) ∧
      (∀ f, InUnionClass f → ∀ r > 0, ∃ g ∈ U, d2 f g < r) := by
  refine ⟨{f | ∃ ε : ℝ, ∃ Φ : IFS N ε, Φ.f = f ∧ Φ.DualSSC}, ?_, ?_, ?_⟩
  · rintro _ ⟨ε, Φ, rfl, hΦ⟩; exact ⟨⟨ε, Φ.ε_pos, Φ.inClass⟩, Φ.theorem_2_2 hΦ⟩
  · rintro _ ⟨ε, Φ, rfl, hΦ⟩
    obtain ⟨δ, hδ, hΨ⟩ := Φ.lemma_2_7_union hΦ
    exact ⟨δ, hδ, fun g ⟨ε', hε', hg⟩ hfg => ⟨ε', ⟨g, hε', hg⟩, rfl, hΨ (⟨g, hε', hg⟩ : IFS N ε') hfg⟩⟩
  · rintro f ⟨ε, hε, hf⟩ r hr
    let Φ : IFS N ε := ⟨f, hε, hf⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨f, ⟨ε, Φ, rfl, fun i => (i 0).elim0⟩, by simpa [d2] using hr⟩
    obtain ⟨Φ₁, hΦ₁, hI, hnc⟩ := Φ.exists_noCoincidence_near (half_pos hr)
    obtain ⟨ε', Ψ, hΨ, hssc⟩ := IFS.exists_dualSSC_near hN Φ₁ hI hnc (half_pos hr)
    exact ⟨Ψ.f, ⟨ε', Ψ, rfl, hssc⟩, by have := d2_le_add Φ Φ₁ Ψ; change d2 Φ.f Ψ.f < r; linarith⟩

theorem audit_sesc_of_dualProj {ε : ℝ} (hε : 0 < ε) (f : Fin N → ℂ → ℂ)
    (hf : ∀ i, InClass ε (f i)) (hd : NonzeroDerivatives f)
    (hfin : ∀ n, ∀ i j : Fin n → Fin N, i ≠ j →
      0 < ⨆ x : I, ‖dualProjFin f hd (List.ofFn i) x - dualProjFin f hd (List.ofFn j) x‖)
    (hinf : ∀ i j : ℕ → Fin N, i ≠ j →
      0 < ⨆ x : I, ‖dualProjInf f hd i x - dualProjInf f hd j x‖) :
    SESC f :=
  let _ := hfin; (toIFS hε f hf).theorem_1_5 hinf

theorem audit_example_criterion {ε : ℝ} (hε : 0 < ε) (f : Fin N → ℂ → ℂ)
    (hf : ∀ i, InClass ε (f i)) (hd : NonzeroDerivatives f) (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α)
    (hc : 1 - cmax ε f ≠ 0)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ x : I, α ≤ ‖nonlin (f i) x (hd i [] x) - nonlin (f j) x (hd j [] x)‖) :
    0 < beta f hd ∧ (divide (2 * beta f hd * cmax ε f) (1 - cmax ε f) hc < α →
      (∀ n, ∀ i j : Fin n → Fin N, i ≠ j →
        0 < ⨆ x : I, ‖dualProjFin f hd (List.ofFn i) x - dualProjFin f hd (List.ofFn j) x‖) ∧
      (∀ i j : ℕ → Fin N, i ≠ j →
        0 < ⨆ x : I, ‖dualProjInf f hd i x - dualProjInf f hd j x‖) ∧
      SESC f) := by
  obtain ⟨hβ, h⟩ := (toIFS hε f hf).proposition_1_8 hN hα fun i j hij =>
    let ⟨x, hx⟩ := hsep i j hij; ⟨x, x.2, hx⟩
  refine ⟨hβ, fun hα' => ?_⟩
  obtain ⟨hne, hS⟩ := h hα'
  refine ⟨fun n i j hij => ?_, fun i j hij => hne (.inf i) (.inf j) (fun h => hij (by cases h; rfl)) rfl, hS⟩
  simpa only [← dualProjFin_eq_lib (toIFS hε f hf) hd] using
    hne (.fin (List.ofFn i)) (.fin (List.ofFn j))
      (fun h => hij (List.ofFn_injective (Word.fin.inj h))) (by simp [Word.length])

theorem audit_example_sesc : ∃ ε > 0, (∀ i, InClass ε (exampleMaps i)) ∧ SESC exampleMaps :=
  ⟨1 / 100, by norm_num, exampleMaps_inClass, exampleIFS_sesc⟩

theorem audit_conj_similarity {ε : ℝ} (hε : 0 < ε) (f : Fin N → ℂ → ℂ)
    (hf : ∀ i, InClass ε (f i)) (i : Fin N) :
    ∃ g, IsAnalyticCoord g ∧ (∀ x ∈ I, deriv g x ≠ 0) ∧
      ∃ lam t : ℝ, lam ≠ 0 ∧ |lam| < 1 ∧ ∀ x ∈ I, g (f i x).re = lam * g x + t :=
  (toIFS hε f hf).theorem_1_12_similarity i

theorem audit_conj_iff {ε : ℝ} (hε : 0 < ε) (f : Fin N → ℂ → ℂ) (hf : ∀ i, InClass ε (f i)) (hd : NonzeroDerivatives f)
    (hnd : ¬ ∃ x, attractor f = {x}) :
    ConjSelfSimilar (fun i (x : ℝ) => (f i x).re) ↔
      ∀ i j : ℕ → Fin N, ∀ x : I, dualProjInf f hd i x = dualProjInf f hd j x :=
  ⟨fun h i j x => (toIFS hε f hf).dualProj_eq_of_conjSelfSimilar hnd h i j x x.2,
   fun h => (toIFS hε f hf).conjSelfSimilar_of_dualProj_eq fun i j x hx => h i j ⟨x, hx⟩⟩

theorem audit_subconj_iff {ε : ℝ} (hε : 0 < ε) (f : Fin N → ℂ → ℂ) (hf : ∀ i, InClass ε (f i)) (hd : NonzeroDerivatives f)
    (hnd : ¬ ∃ x, attractor f = {x}) :
    (∃ (m : ℕ) (i j : Fin m → Fin N), i ≠ j ∧
      ConjSelfSimilar ![fun x : ℝ => (comp f (List.ofFn i) x).re,
        fun x : ℝ => (comp f (List.ofFn j) x).re]) ↔
      ∃ (m : ℕ) (hm : 0 < m) (i j : Fin m → Fin N), i ≠ j ∧
        ∀ x : I, dualProjInf f hd (periodic hm i) x = dualProjInf f hd (periodic hm j) x :=
  let _ := hnd
  ⟨fun h => let ⟨m, hm, i, j, hij, heq⟩ := (toIFS hε f hf).subConjSelfSimilar_iff.mp h
      ⟨m, hm, i, j, hij, fun x => heq x x.2⟩,
   fun ⟨m, hm, i, j, hij, heq⟩ => (toIFS hε f hf).subConjSelfSimilar_iff.mpr
      ⟨m, hm, i, j, hij, fun x hx => heq ⟨x, hx⟩⟩⟩

theorem audit_dim_of_esc (hM : RapaportMeasureStatement) (hS : RapaportSetStatement) {ε : ℝ}
    (hε : 0 < ε) (f : Fin N → ℂ → ℂ) (hf : ∀ i, InClass ε (f i))
    (hN : 0 < N) (hnd : ¬ ∃ x, attractor f = {x}) (hesc : ESC f) : DimEquality f :=
  (toIFS hε f hf).theorem_1_6 hM hS hN hnd hesc

theorem audit_dim_open_dense (hM : RapaportMeasureStatement) (hS : RapaportSetStatement)
    (hN : 2 ≤ N) :
    ∃ U : Set (Fin N → ℂ → ℂ), (∀ f ∈ U, InUnionClass f ∧ DimEquality f) ∧
      (∀ f ∈ U, ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → g ∈ U) ∧
      (∀ f, InUnionClass f → ∀ r > 0, ∃ g ∈ U, d2 f g < r) := by
  have hN0 : 0 < N := by omega
  have hopen : ∀ {f : Fin N → ℂ → ℂ}, InUnionClass f → (¬ ∃ x ∈ I, ∀ i, (f i x).re = x) →
      ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → ¬ ∃ x ∈ I, ∀ i, (g i x).re = x := fun {f} ⟨ε, hε, hfε⟩ hfix => by
    push Not at hfix
    let F : ℝ → ℝ := fun x => ∑ i, |(f i x).re - x|
    have hcont : ContinuousOn F I := continuousOn_finsetSum _ fun i _ =>
      ((Complex.continuous_re.comp_continuousOn ((hfε i).differentiableOn.continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun x hx => ofReal_mem_nbhd (by linarith) hx)).sub continuousOn_id).abs
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont
    obtain ⟨i₀, hi₀⟩ := hfix x₀ hx₀
    have hm : 0 < F x₀ := Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.2 (sub_ne_zero.2 hi₀)⟩
    refine ⟨F x₀ / (N + 1), div_pos hm (by positivity), fun g ⟨ε', hε', hgε⟩ hd ⟨x, hx, hgx⟩ => ?_⟩
    have hsum : F x ≤ N * d2 f g := (Finset.sum_le_sum (g := fun _ => d2 f g) fun i _ => by
      rw [show |(f i x).re - x| = |(f i x - g i x).re| by rw [Complex.sub_re, hgx i]]
      exact (Complex.abs_re_le_norm _).trans (norm_sub_le_d2 (toIFS hε f hfε) (toIFS hε' g hgε) i hx).1).trans_eq (by simp)
    have h2 : (N : ℝ) * (F x₀ / (N + 1)) < F x₀ := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
    linarith [isMinOn_iff.1 hmin x hx, mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg N)]
  obtain ⟨U₁, hU₁, hU₁o, hU₁d⟩ := audit_sesc_open_dense N
  refine ⟨U₁ ∩ {f | InUnionClass f ∧ ¬ ∃ x ∈ I, ∀ i, (f i x).re = x}, ?_, ?_, ?_⟩
  · rintro f ⟨hf₁, -, hfix⟩
    obtain ⟨⟨ε, hε, hf⟩, c, hc, hS'⟩ := hU₁ f hf₁
    let Φ := toIFS hε f hf
    exact ⟨⟨ε, hε, hf⟩, Φ.theorem_1_6 hM hS hN0 (fun h => hfix ((Φ.exists_attractor_eq_singleton_iff hN0).1 h)) ⟨c, hc, Frequently.of_forall hS'⟩⟩
  · rintro f ⟨hf₁, hf, hfix⟩
    obtain ⟨r₁, hr₁, h₁⟩ := hU₁o f hf₁
    obtain ⟨r₂, hr₂, h₂⟩ := hopen hf hfix
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun g hg hfg =>
      ⟨h₁ g hg (hfg.trans_le (min_le_left _ _)), hg, h₂ g hg (hfg.trans_le (min_le_right _ _))⟩⟩
  · intro f hf r hr
    obtain ⟨g, hg, hgfix, hfg⟩ : ∃ g, InUnionClass g ∧ (¬ ∃ x ∈ I, ∀ i, (g i x).re = x) ∧ d2 f g < r / 2 := by
      by_cases hfix : ∃ x ∈ I, ∀ i, (f i x).re = x
      · obtain ⟨p, hp, hfp⟩ := hfix; obtain ⟨ε, hε, hfε⟩ := hf
        let Φ := toIFS hε f hfε
        have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
        let j : Fin N := ⟨0, hN0⟩
        obtain ⟨k, hk⟩ := exists_ne j
        set δ := min ((1 - Φ.cmax) / 2) (r / 4)
        have hδ0 : 0 < δ := lt_min (half_pos (sub_pos.2 Φ.cmax_lt_one)) (by positivity)
        set s : ℝ := if p ≤ 1 / 2 then δ else -δ
        have hs0 : s ≠ 0 := by dsimp only [s]; split_ifs <;> linarith
        have hsδ : |s| = δ := by dsimp only [s]; split_ifs <;> simp [abs_of_pos hδ0]
        let gj : ℂ → ℂ := fun z => f j z + (s : ℂ)
        have hdj : deriv gj = deriv (f j) := funext fun _ => deriv_add_const _
        have hgj : InClass ε gj := InClass.of_deriv hε ((hfε j).differentiableOn.add_const _)
          (fun x hx => by simp [gj, (hfε j).im_eq_zero x hx])
          (fun x hx => by
            have h1 := Φ.abs_re_comp_sub_le [j] hx hp
            simp only [IFS.comp_cons, IFS.comp_nil, Function.comp_apply, id, List.length_singleton, pow_one, Φ, hfp j] at h1
            have hmem := (hfε j).re_mem_I x hx
            have hδc : δ ≤ (1 - Φ.cmax) / 2 := min_le_left _ _
            have hc0 : 0 ≤ Φ.cmax := Φ.cmax_nonneg
            simp only [gj, Complex.add_re, Complex.ofReal_re, s]
            split_ifs with hp2
            · have : |x - p| ≤ 1 - p := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
              exact ⟨by linarith [hmem.1], by nlinarith [(le_abs_self _).trans h1]⟩
            · have : |x - p| ≤ p := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
              exact ⟨by nlinarith [(neg_le_abs _).trans h1], by linarith [hmem.2]⟩)
          (fun z hz => hdj ▸ (hfε j).deriv_ne_zero z hz) (fun z hz => hdj ▸ (hfε j).norm_deriv_lt_one z hz)
        let g := Function.update f j gj
        refine ⟨g, ⟨ε, hε, fun i => by by_cases hi : i = j <;> simp [g, hi, hgj, hfε]⟩, fun ⟨x, hx, hgx⟩ => ?_,
          (Real.iSup_le (fun i => by
            by_cases hi : i = j
            · subst hi; simp only [g, Function.update_self, hdj, sub_self, norm_zero, ciSup_const, add_zero,
                gj, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, hsδ, le_rfl]
            · simp [g, hi]; exact hδ0.le) hδ0.le).trans_lt ((min_le_right _ _).trans_lt (by linarith))⟩
        have hxk : (f k x).re = x := by simpa [g, Function.update_of_ne hk] using hgx k
        have hxp : x = p := by
          have h1 := Φ.abs_re_comp_sub_le [k] hx hp
          simp only [IFS.comp_cons, IFS.comp_nil, Function.comp_apply, id, List.length_singleton, pow_one, Φ, hxk, hfp k] at h1
          exact sub_eq_zero.1 (abs_eq_zero.1 (by nlinarith [abs_nonneg (x - p), Φ.cmax_lt_one]))
        subst hxp; have h := hgx j; simp only [g, Function.update_self, gj, Complex.add_re, Complex.ofReal_re, hfp j] at h
        exact hs0 (by linarith)
      · exact ⟨f, hf, hfix, by simpa [d2] using half_pos hr⟩
    obtain ⟨ρ, hρ, hgρ⟩ := hopen hg hgfix
    obtain ⟨h, hh₁, hgh⟩ := hU₁d g hg (min ρ (r / 2)) (lt_min hρ (half_pos hr))
    obtain ⟨⟨ε, hε, hh⟩, -⟩ := hU₁ h hh₁
    obtain ⟨ε₁, hε₁, hf₁⟩ := hf; obtain ⟨ε₂, hε₂, hg₂⟩ := hg
    refine ⟨h, ⟨hh₁, ⟨ε, hε, hh⟩, hgρ h ⟨ε, hε, hh⟩ (hgh.trans_le (min_le_left _ _))⟩, ?_⟩
    have htri := d2_le_add (toIFS hε₁ f hf₁) (toIFS hε₂ g hg₂) (toIFS hε h hh)
    change d2 f h ≤ d2 f g + d2 g h at htri
    linarith [hgh.trans_le (min_le_right _ _)]

theorem audit_example_dim (hM : RapaportMeasureStatement) (hS : RapaportSetStatement) :
    ∃ s : ℝ,
      (∀ t, Tendsto (pressureRatio exampleMaps t) atTop (𝓝 0) ↔ t = s) ∧
      s < 1 ∧ dimH (attractor exampleMaps) = ENNReal.ofReal s ∧
      ∀ p : Fin 3 → ℝ, IsProbVec p → ∀ μ : Measure ℝ, IsSelfConformal exampleMaps p μ →
        ∀ hχ : lyapunov exampleMaps p μ ≠ 0,
        entropy p < lyapunov exampleMaps p μ ∧
        ∀ᵐ x ∂μ, Tendsto (fun r : Scale => logRatio (μ.real (closedBall x r)) r) scaleZero
          (𝓝 (divide (entropy p) (lyapunov exampleMaps p μ) hχ)) := by
  have hN : (0 : ℕ) < 3 := by norm_num
  have hc0 : 0 < exampleIFS.cmax := (exampleIFS.cmin_pos hN).trans_le (exampleIFS.cmin_le_cmax hN)
  have hc : (3 : ℝ) * exampleIFS.cmax < 1 := by linarith [exampleIFS_cmax_lt]
  have hnd : ¬ ∃ x, exampleIFS.attractor = {x} := fun h => by
    obtain ⟨x, -, hx⟩ := (exampleIFS.exists_attractor_eq_singleton_iff hN).1 h
    have h0 := hx 0; have h2 := hx 2
    simp only [IFS.realMap, exampleIFS, exampleMaps, Matrix.cons_val_zero, Matrix.cons_val_two, sq] at h0 h2
    norm_num at h0 h2; nlinarith
  obtain ⟨⟨s, hs, hdim⟩, hloc⟩ := exampleIFS.theorem_1_6 hM hS hN hnd (let ⟨c, hc, h⟩ := exampleIFS_sesc; ⟨c, hc, Frequently.of_forall h⟩)
  have hs1 : s < 1 := lt_of_not_ge fun h1 => by
    have hb : ∀ n : ℕ, 1 ≤ n → Real.log (exampleIFS.pressureSum s n) / n ≤ Real.log (3 * exampleIFS.cmax) := fun n hn => by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn', mul_comm, ← Real.log_pow]
      refine Real.log_le_log (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (exampleIFS.supDeriv_pos hN _) s) ⟨fun _ => 0, Finset.mem_univ _⟩) <|
        (Finset.sum_le_sum (g := fun _ => exampleIFS.cmax ^ n) fun w _ => by
          have h : exampleIFS.supDeriv (List.ofFn w) ≤ exampleIFS.cmax ^ n := by simpa using exampleIFS.supDeriv_le (List.ofFn w)
          exact (Real.rpow_le_rpow_of_exponent_ge (exampleIFS.supDeriv_pos hN _)
            (h.trans (pow_le_one₀ hc0.le exampleIFS.cmax_lt_one.le)) h1).trans (by rw [Real.rpow_one]; exact h)).trans_eq
          (by simp [mul_pow])
    linarith [le_of_tendsto ((positive_length_tendsto_iff (fun n => Real.log (exampleIFS.pressureSum s n))).1 ((hs s).2 rfl)) (eventually_atTop.2 ⟨1, hb⟩),
      Real.log_neg (by positivity : (0 : ℝ) < 3 * exampleIFS.cmax) hc]
  refine ⟨s, hs, hs1, by change dimH (attractor exampleIFS.f) = _; rw [hdim, min_eq_right hs1.le], fun p hp μ hμ hχ => ?_⟩
  have hE : entropy p < -Real.log exampleIFS.cmax := by
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (f := fun i => p i * (Real.log exampleIFS.cmax - Real.log (p i)))
      (g := fun i => exampleIFS.cmax - p i) fun i _ => by
        have hpi := hp.1 i
        have := mul_le_mul_of_nonneg_left ((Real.log_div hc0.ne' hpi.ne') ▸ Real.log_le_sub_one_of_pos (div_pos hc0 hpi)) hpi.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hpi.ne', mul_one] at this; linarith
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    change -∑ i, p i * Real.log (p i) < _; push_cast at hsum; linarith
  have hly := exampleIFS.neg_log_cmax_le_lyapunov hN hp hμ
  have hH : entropy p < exampleIFS.lyapunov p μ := hE.trans_le hly
  have hχp : 0 < exampleIFS.lyapunov p μ := (neg_pos.2 (Real.log_neg hc0 exampleIFS.cmax_lt_one)).trans_le hly
  refine ⟨hH, (hloc p hp μ hμ hχ).mono fun x hx => ?_⟩
  rwa [show min 1 (divide (entropy p) (lyapunov exampleIFS.f p μ) hχ) = divide (entropy p) (lyapunov exampleMaps p μ) hχ from
    min_eq_right ((div_lt_one hχp).2 hH).le] at hx

theorem audit_example_localDim (hB : BowenGibbsStatement) :
    ∃ s : ℝ,
      (∀ t, Tendsto (pressureRatio exampleMaps t) atTop (𝓝 0) ↔ t = s) ∧
      (∃ ν : Measure (ℕ → Fin 3), IsProbabilityMeasure ν ∧
        IsGibbsMeasure (potential exampleMaps s) ν) ∧
      ∀ ν : Measure (ℕ → Fin 3), IsProbabilityMeasure ν →
        IsGibbsMeasure (potential exampleMaps s) ν →
        Tendsto (fun r : Scale => logRatio ((ν.map (natProj exampleMaps)).real (closedBall 0 r)) r)
          scaleZero (𝓝 (s - 1 / 3)) := by
  set Φ := exampleIFS; have hN : (0 : ℕ) < 3 := by norm_num
  obtain ⟨s, hs0, hs⟩ := Φ.exists_pressure_zero hN
  have hnd_bd : ∀ (i : Fin 3) {x : ℝ}, x ∈ I → 1 / 16 ≤ ‖deriv (Φ.f i) x‖ ∧ ‖deriv (Φ.f i) x‖ ≤ 1 := fun i {x} hx => by
    rw [exampleIFS_norm_deriv i hx]; fin_cases i <;> simp <;> constructor <;> linarith [hx.1, hx.2]
  refine ⟨s, fun t => (positive_length_tendsto_iff _).trans (hs t), ?_, fun ν _ hG => ?_⟩
  · have hl : Real.log (1 / 16 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    set b := s * (5 - Real.log (1 / 16)) + 1
    refine hB hN (potential exampleMaps s) (b := b) (by dsimp only [b]; nlinarith) (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num) fun k x y hxy => ?_
    simp only [potential]; rw [← mul_sub, abs_mul, abs_of_nonneg hs0]
    have hx := Φ.attractor_subset_I ⟨fun i => x (i + 1), rfl⟩; have hy := Φ.attractor_subset_I ⟨fun i => y (i + 1), rfl⟩
    rcases k with _ | k
    · have hbd : ∀ (i : Fin 3) {t : ℝ}, t ∈ I → Real.log (1 / 16) ≤ Real.log ‖deriv (Φ.f i) t‖ ∧ Real.log ‖deriv (Φ.f i) t‖ ≤ 0 := fun i t ht =>
        ⟨Real.log_le_log (by norm_num) (hnd_bd i ht).1, Real.log_nonpos (by linarith [(hnd_bd i ht).1]) (hnd_bd i ht).2⟩
      have hd : |Real.log ‖deriv (Φ.f (x 0)) (Φ.natProj fun i => x (i + 1))‖ - Real.log ‖deriv (Φ.f (y 0)) (Φ.natProj fun i => y (i + 1))‖| ≤ -Real.log (1 / 16) :=
        abs_le.2 ⟨by linarith [(hbd (x 0) hx).1, (hbd (y 0) hy).2], by linarith [(hbd (x 0) hx).2, (hbd (y 0) hy).1]⟩
      rw [pow_zero, mul_one]; exact (mul_le_mul_of_nonneg_left hd hs0).trans (by dsimp only [b]; linarith)
    · have h0 : x 0 = y 0 := hxy 0 (Nat.succ_pos k)
      have hL : ∀ a ∈ I, ∀ b ∈ I, Real.log ‖deriv (Φ.f (x 0)) a‖ - Real.log ‖deriv (Φ.f (x 0)) b‖ ≤ |a - b| := fun a ha b hb => by
        have := Real.log_le_log (by linarith [(hnd_bd (x 0) ha).1]) (exampleIFS_step (x 0) ha hb)
        rw [Real.log_mul (Real.exp_pos _).ne' (by linarith [(hnd_bd (x 0) hb).1]), Real.log_exp] at this; linarith
      have hdist : |Φ.natProj (fun i => x (i + 1)) - Φ.natProj (fun i => y (i + 1))| ≤ (1 / 5 : ℝ) ^ k :=
        (Φ.abs_natProj_sub_le fun i hi => hxy (i + 1) (by omega)).trans (pow_le_pow_left₀ Φ.cmax_nonneg exampleIFS_cmax_lt.le _)
      rw [← h0, pow_succ]
      exact (mul_le_mul_of_nonneg_left ((abs_le.2 ⟨by linarith [hL _ hy _ hx, abs_sub_comm (Φ.natProj fun i => y (i + 1)) (Φ.natProj fun i => x (i + 1))],
          hL _ hx _ hy⟩).trans hdist) hs0).trans (by
        have : (0 : ℝ) ≤ (1 / 5) ^ k := by positivity
        have : 0 ≤ -s * Real.log (1 / 16) := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hs0) hl
        dsimp only [b]; nlinarith)
  · change Tendsto ((fun r : ℝ => Real.log ((ν.map exampleIFS.natProj).real (closedBall 0 r)) / Real.log r) ∘ Subtype.val) scaleZero _
    rw [← tendsto_map'_iff, scaleZero_map]
    obtain ⟨c₁, hc₁, c₂, hc₂, P, hG⟩ := hG
    have hbirk : ∀ m (x : ℕ → Fin 3), ∑ k ∈ Finset.range m, potential exampleMaps s (fun i => x (i + k)) =
        s * Real.log ‖deriv (Φ.comp (List.ofFn fun j : Fin m => x j)) (Φ.natProj fun i => x (i + m))‖ := fun m => by
      induction m with
      | zero => intro; simp
      | succ m ih =>
        intro x; let y : ℕ → Fin 3 := fun i => x (i + 1)
        have hz := Φ.cl (Φ.attractor_subset_I ⟨fun i => y (i + m), rfl⟩)
        rw [Finset.sum_range_succ', List.ofFn_succ]
        change (∑ k ∈ Finset.range m, potential exampleMaps s fun i => y (i + k)) + _ =
          s * Real.log ‖deriv (Φ.comp (x 0 :: List.ofFn fun j : Fin m => y j)) (Φ.natProj fun i => y (i + m))‖
        rw [ih y, Φ.deriv_comp_cons _ _ hz, Φ.comp_ofReal _ (Φ.attractor_subset_I ⟨_, rfl⟩), ← Φ.natProj_eq_comp_prefix y m,
          norm_mul, Real.log_mul
            (norm_ne_zero_iff.2 ((Φ.inClass _).deriv_ne_zero _ (Φ.cl (Φ.attractor_subset_I ⟨y, rfl⟩))))
            (norm_ne_zero_iff.2 (Φ.deriv_comp_ne_zero _ hz))]
        change _ + s * Real.log ‖deriv (Φ.f (x 0)) (Φ.natProj y)‖ = _; ring
    set K₁ := c₁ / Real.exp (5 / 4) ^ s
    have hK₁ : 0 < K₁ := div_pos hc₁ (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    have key : ∀ w : List (Fin 3), K₁ * Real.exp (-P * w.length) * Φ.supDeriv w ^ s ≤ ν.real (wordCylinder w) ∧
        ν.real (wordCylinder w) ≤ c₂ * Real.exp (-P * w.length) * Φ.supDeriv w ^ s := fun w => by
      let x : ℕ → Fin 3 := fun i => w.getD i 0
      obtain ⟨h1, h2⟩ := hG x w.length
      have hcyl : {y : ℕ → Fin 3 | ∀ i < w.length, y i = x i} = wordCylinder w := by
        ext y; simp only [wordCylinder, mem_ofPred_eq, x]
        exact ⟨fun h k => by simpa [k.2] using h k k.2, fun h i hi => by simpa [hi] using h ⟨i, hi⟩⟩
      rw [hcyl, hbirk, show (List.ofFn fun j : Fin w.length => x j) = w from List.ext_getElem (by simp) fun _ _ _ => by simp [x]] at h1 h2
      have hmem := Φ.attractor_subset_I ⟨fun i => x (i + w.length), rfl⟩
      have hD : 0 < ‖deriv (Φ.comp w) (Φ.natProj fun i => x (i + w.length))‖ := norm_pos_iff.2 (Φ.deriv_comp_ne_zero w (Φ.cl hmem))
      rw [Real.exp_add, mul_comm s, ← Real.rpow_def_of_pos hD, ← mul_assoc] at h1 h2
      have hlo : Φ.supDeriv w ^ s ≤ Real.exp (5 / 4) ^ s * ‖deriv (Φ.comp w) (Φ.natProj fun i => x (i + w.length))‖ ^ s :=
        Real.mul_rpow (Real.exp_pos _).le hD.le ▸ Real.rpow_le_rpow (Φ.supDeriv_pos hN w).le (exampleIFS_distortion w hmem) hs0
      refine ⟨(mul_le_mul_of_nonneg_left hlo (by positivity)).trans ((by dsimp only [K₁]; field_simp : _ = _).trans_le h1),
        h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD.le (Φ.norm_deriv_le_supDeriv w hmem) hs0) (by positivity))⟩
    have hlog : ∀ m : ℕ, -Real.log c₂ ≤ Real.log (Φ.pressureSum s m) - P * m ∧ Real.log (Φ.pressureSum s m) - P * m ≤ -Real.log K₁ := fun m => by
      have hps : 0 < Φ.pressureSum s m :=
        Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (Φ.supDeriv_pos hN _) s) ⟨fun _ => 0, Finset.mem_univ _⟩
      have hl : ∀ K : ℝ, 0 < K → Real.log (K * Real.exp (-P * m) * Φ.pressureSum s m) = Real.log K + -P * m + Real.log (Φ.pressureSum s m) := fun K hK => by
        rw [Real.log_mul (mul_pos hK (Real.exp_pos _)).ne' hps.ne', Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp]
      have h1 : K₁ * Real.exp (-P * m) * Φ.pressureSum s m ≤ 1 := le_trans
        (by rw [Φ.pressureSum_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => by simpa using (key (List.ofFn v)).1)
        (IFS.sum_measureReal_wordCylinder_univ ν m).le
      have h2 : 1 ≤ c₂ * Real.exp (-P * m) * Φ.pressureSum s m := (IFS.sum_measureReal_wordCylinder_univ ν m).symm.trans_le
        (by rw [Φ.pressureSum_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => by simpa using (key (List.ofFn v)).2)
      have l1 := Real.log_le_log (by positivity) h1
      have l2 := Real.log_le_log one_pos h2
      rw [hl K₁ hK₁, Real.log_one] at l1; rw [hl c₂ hc₂, Real.log_one] at l2; exact ⟨by linarith, by linarith⟩
    have hP : P = 0 := tendsto_nhds_unique
      (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (-Real.log c₂)) : Tendsto (fun n : ℕ => P + -Real.log c₂ / n) atTop (𝓝 P))
        (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (-Real.log K₁)) : Tendsto (fun n : ℕ => P + -Real.log K₁ / n) atTop (𝓝 P))
        (eventually_atTop.2 ⟨1, fun n hn => by have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn; rw [add_comm, div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']; linarith [(hlog n).1]⟩)
        (eventually_atTop.2 ⟨1, fun n hn => by have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn; rw [add_comm, div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']; linarith [(hlog n).2]⟩))
      ((hs s).2 rfl)
    exact example_localDim hs0 hK₁ hc₂ fun w => by simpa [hP] using key w

theorem audit_example_lq (hB : BowenGibbsStatement) :
    ∃ s : ℝ,
      (∀ t, Tendsto (pressureRatio exampleMaps t) atTop (𝓝 0) ↔ t = s) ∧
      ∀ ν : Measure (ℕ → Fin 3), IsProbabilityMeasure ν →
        IsGibbsMeasure (potential exampleMaps s) ν → ∀ q > 1, ∀ hq : q - 1 ≠ 0,
        lqDim (ν.map (natProj exampleMaps)) q hq ≤ divide q (q - 1) hq * (s - 1 / 3) ∧
        (3 * s < q → lqDim (ν.map (natProj exampleMaps)) q hq < s) := by
  obtain ⟨s, hs, -, hloc⟩ := audit_example_localDim hB
  refine ⟨s, hs, fun ν hν hG q hq hq0 => ?_⟩
  let μ := ν.map exampleIFS.natProj
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply exampleIFS.measurable_natProj .univ, preimage_univ, measure_univ]⟩
  have h0 : μ (Iio 0) = 0 := by
    have hE : exampleIFS.natProj ⁻¹' Iio 0 = ∅ := eq_empty_iff_forall_notMem.2 fun ω hω =>
      not_lt.2 (exampleIFS.attractor_subset_I ⟨ω, rfl⟩).1 hω
    rw [Measure.map_apply exampleIFS.measurable_natProj measurableSet_Iio, hE, measure_empty]
  have hpos : ∀ r > 0, 0 < μ.real (closedBall 0 r) := fun r hr => by
    obtain ⟨c₁, hc₁, _, -, _, hG'⟩ := hG
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr exampleIFS.cmax_lt_one
    have h00 : exampleIFS.natProj (fun _ => 0) = 0 := by
      have h := exampleIFS.natProj_eq_comp_prefix (fun _ => 0) 1
      change _ = ((exampleIFS.natProj fun _ => 0 : ℂ) / 8).re at h; simp at h; linarith
    rw [map_measureReal_apply exampleIFS.measurable_natProj measurableSet_closedBall]
    refine (mul_pos hc₁ (Real.exp_pos _)).trans_le ((hG' (fun _ => 0) m).1.trans (measureReal_mono fun y hy => ?_))
    rw [mem_preimage, mem_closedBall, Real.dist_eq, ← h00]
    exact (exampleIFS.abs_natProj_sub_le hy).trans hm.le
  have hsumb : ∀ {r : ℝ}, 0 < r →
      Summable (fun k : ℤ => μ.real (Ico (k * r) ((k + 1) * r)) ^ q) ∧
        0 ≤ ∑' k : ℤ, μ.real (Ico (k * r) ((k + 1) * r)) ^ q ∧
        (∑' k : ℤ, μ.real (Ico (k * r) ((k + 1) * r)) ^ q) ≤ 1 := fun {r} hr => by
    have h := measure_iUnion (μ := μ) (by simpa [zsmul_eq_mul] using pairwise_disjoint_Ico_zsmul r) fun _ => measurableSet_Ico
    rw [show ⋃ k : ℤ, Ico (k * r) ((k + 1) * r) = univ by simpa [zsmul_eq_mul] using iUnion_Ico_zsmul hr, measure_univ] at h
    have hS := ENNReal.hasSum_toReal (h ▸ ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _, ← h, ENNReal.toReal_one] at hS
    have hle : ∀ k : ℤ, μ.real (Ico (k * r) ((k + 1) * r)) ^ q ≤ μ.real (Ico (k * r) ((k + 1) * r)) :=
      fun _ => Real.rpow_le_self_of_le_one measureReal_nonneg measureReal_le_one hq.le
    have hsum := Summable.of_nonneg_of_le (fun _ => by positivity) hle hS.summable
    exact ⟨hsum, tsum_nonneg fun _ => by positivity, (hsum.tsum_le_tsum hle hS.summable).trans_eq hS.tsum_eq⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  have hg : Tendsto (fun r => q * (Real.log (μ.real (closedBall 0 r)) / Real.log r) - q * Real.log 2 / Real.log r)
      (𝓝[>] 0) (𝓝 (q * (s - 1 / 3))) := by
    have hloc' : Tendsto (fun r => Real.log (μ.real (closedBall 0 r)) / Real.log r) (𝓝[>] 0) (𝓝 (s - 1 / 3)) := by
      have := hloc ν hν hG; rwa [← scaleZero_map, tendsto_map'_iff]
    simpa using (hloc'.const_mul q).sub ((tendsto_const_nhds (x := q * Real.log 2)).div_atBot Real.tendsto_log_nhdsGT_zero)
  have hlim : liminf (fun r : ℝ => Real.log (∑' k : ℤ, μ.real (Ico (k * r) ((k + 1) * r)) ^ q) / Real.log r) (𝓝[>] 0) ≤ q * (s - 1 / 3) := by
    rw [← hg.liminf_eq]
    refine liminf_le_liminf (hev.mono fun r hr => ?_)
      (isBoundedUnder_of_eventually_ge (hev.mono fun r hr =>
        div_nonneg_of_nonpos (Real.log_nonpos (hsumb hr.1).2.1 (hsumb hr.1).2.2) (Real.log_neg hr.1 hr.2).le))
      (isCoboundedUnder_ge_of_eventually_le _ ((hg.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le))
    have hm := hpos r hr.1
    have hsub : closedBall (0 : ℝ) r ⊆ Iio 0 ∪ (Ico 0 r ∪ Ico r (2 * r)) := fun x hx => by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
      by_cases h1 : x < 0; · exact Or.inl h1
      by_cases h2 : x < r; · exact Or.inr (Or.inl ⟨not_lt.1 h1, h2⟩)
      exact Or.inr (Or.inr ⟨not_lt.1 h2, by linarith [hr.1]⟩)
    have hsum2 : μ.real (closedBall 0 r) ≤ μ.real (Ico 0 r) + μ.real (Ico r (2 * r)) :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
        rw [measureReal_def, h0, ENNReal.toReal_zero, zero_add]; exact measureReal_union_le _ _))
    obtain ⟨k₀, hk₀⟩ : ∃ k : ℤ, μ.real (closedBall 0 r) / 2 ≤ μ.real (Ico (k * r) ((k + 1) * r)) :=
      (le_total (μ.real (Ico 0 r)) (μ.real (Ico r (2 * r)))).elim
        (fun h => ⟨1, by norm_num; linarith⟩) (fun h => ⟨0, by norm_num; linarith⟩)
    have hterm : (μ.real (closedBall 0 r) / 2) ^ q ≤ ∑' k : ℤ, μ.real (Ico (k * r) ((k + 1) * r)) ^ q :=
      (Real.rpow_le_rpow (half_pos hm).le hk₀ (by linarith)).trans ((hsumb hr.1).1.le_tsum k₀ fun _ _ => by positivity)
    rw [show q * (Real.log (μ.real (closedBall 0 r)) / Real.log r) - q * Real.log 2 / Real.log r =
        Real.log ((μ.real (closedBall 0 r) / 2) ^ q) / Real.log r by
      rw [Real.log_rpow (half_pos hm), Real.log_div hm.ne' two_ne_zero]; ring]
    exact div_le_div_of_nonpos_of_le (Real.log_neg hr.1 hr.2).le (Real.log_le_log (Real.rpow_pos_of_pos (half_pos hm) q) hterm)
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hdim : lqDim μ q hq0 ≤ q / (q - 1) * (s - 1 / 3) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by convert hlim using 1; rw [← scaleZero_map]; rfl) hq1.le
  exact ⟨hdim, fun h3 => hdim.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hq1]; linarith)⟩

end Challenge
