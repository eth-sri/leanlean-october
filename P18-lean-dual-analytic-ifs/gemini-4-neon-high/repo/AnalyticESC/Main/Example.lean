module

public import AnalyticESC.Main.Dichotomy

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology
open Challenge (exampleMaps)

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

noncomputable def beta : ℝ := ⨆ (x : I) (i : Fin N), ‖Φ.nonlin i ((x : ℝ) : ℂ)‖

private theorem norm_nonlin_le_beta (i : Fin N) {x : ℝ} (hx : x ∈ I) : ‖Φ.nonlin i x‖ ≤ Φ.beta := by
  obtain ⟨M, hM0, hM⟩ := Φ.exists_nonlin_bound
  exact le_ciSup_of_le ⟨M, by rintro _ ⟨y, rfl⟩; exact Real.iSup_le (fun j => hM j _ (Φ.cl y.2)) hM0⟩
    ⟨x, hx⟩ (le_ciSup (f := fun j : Fin N => ‖Φ.nonlin j ((x : ℝ) : ℂ)‖) (finite_range _).bddAbove i)

theorem proposition_1_8 (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ x ∈ I, α ≤ ‖Φ.nonlin i x - Φ.nonlin j x‖) :
    0 < Φ.beta ∧ (2 * Φ.beta * Φ.cmax / (1 - Φ.cmax) < α →
      (∀ i j : Word N, i ≠ j → i.length = j.length →
        0 < ⨆ x : I, ‖Φ.dualProj i ((x : ℝ) : ℂ) - Φ.dualProj j ((x : ℝ) : ℂ)‖) ∧ Φ.SESC) := by
  have hbeta : 0 < Φ.beta := by
    obtain ⟨x, hx, hαx⟩ := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [Φ.norm_nonlin_le_beta ⟨0, by omega⟩ hx, Φ.norm_nonlin_le_beta ⟨1, by omega⟩ hx,
      norm_sub_le (Φ.nonlin ⟨0, by omega⟩ x) (Φ.nonlin ⟨1, by omega⟩ x)]
  refine ⟨hbeta, fun hlt => ?_⟩
  have htail : ∀ {w : Word N} {a : Fin N}, w.get? 0 = some a → ∀ {x : ℝ}, x ∈ I →
      ‖Φ.dualProj w x - Φ.nonlin a x‖ ≤ Φ.beta * Φ.cmax / (1 - Φ.cmax) := fun {w a} h {x} hx => by
    have h0 : Φ.dualTerm w 0 x = Φ.nonlin a x := by rw [Φ.dualTerm_of_get?_eq_some h]; cases w <;> simp [Word.take]
    rw [dualProj, (Φ.summable_dualTerm w (Φ.cl hx)).tsum_eq_zero_add, h0, add_sub_cancel_left, div_eq_mul_inv]
    refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).mul_left (Φ.beta * Φ.cmax)) fun n => ?_
    cases h' : w.get? (n + 1) with
    | none => rw [Φ.dualTerm_of_get?_eq_none h', norm_zero]; exact mul_nonneg (mul_nonneg hbeta.le Φ.cmax_nonneg) (pow_nonneg Φ.cmax_nonneg n)
    | some i =>
      rw [Φ.dualTerm_of_get?_eq_some h', norm_mul]
      have h2 := Φ.norm_deriv_comp_le (w.take (n + 1)).reverse (Φ.cl hx); rw [List.length_reverse, Word.length_take_of_get?_eq_some h'] at h2
      exact (mul_le_mul (by rw [Φ.comp_ofReal _ hx]; exact Φ.norm_nonlin_le_beta i (Φ.re_comp_mem_I _ hx)) h2 (norm_nonneg _) hbeta.le).trans_eq (by ring)
  have hpos : ∀ i j : Word N, i ≠ j → i.length = j.length →
      0 < ⨆ x : I, ‖Φ.dualProj i ((x : ℝ) : ℂ) - Φ.dualProj j ((x : ℝ) : ℂ)‖ := fun i j hij hlen => by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (Word.commonPrefixLength_lt_top hij).ne
    obtain ⟨u, i', j', hu, rfl, rfl⟩ := Word.exists_eq_prepend hm.le
    have hfirst : ¬ ((i'.get? 0).isSome ∧ i'.get? 0 = j'.get? 0) := fun h => by
      have : ((m + 1 : ℕ) : ℕ∞) ≤ (i'.prepend u).commonPrefixLength (j'.prepend u) := Word.le_commonPrefixLength_iff.2 fun k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact Word.le_commonPrefixLength_iff.1 hm.le k hk
        · have e1 := Word.get?_prepend_add u i' 0; have e2 := Word.get?_prepend_add u j' 0
          rw [add_zero, hu] at e1 e2; rw [e1, e2]; exact h
      rw [← hm] at this; norm_cast at this; omega
    have hlen' : i'.length = j'.length := WithTop.add_left_cancel (ENat.natCast_ne_top _) (by rwa [Word.length_prepend, Word.length_prepend] at hlen)
    obtain ⟨c, hc⟩ : ∃ c, i'.get? 0 = some c := Option.isSome_iff_exists.1 (by_contra fun h0 => by
      have hi0 : i'.get? 0 = none := Option.not_isSome_iff_eq_none.1 h0
      have hj0 : j'.get? 0 = none := Option.not_isSome_iff_eq_none.1 (by rwa [Word.isSome_get?_iff, ← hlen', ← Word.isSome_get?_iff])
      cases i' <;> cases j' <;> simp_all [Word.get?])
    obtain ⟨d, hd⟩ : ∃ d, j'.get? 0 = some d := Option.isSome_iff_exists.1 (by rw [Word.isSome_get?_iff, ← hlen', ← Word.isSome_get?_iff, hc]; rfl)
    have hcd : c ≠ d := fun h => hfirst (by simp [hc, hd, h])
    obtain ⟨y, hy, hαy⟩ := hsep c d hcd
    have hne : Φ.dualProj i' y ≠ Φ.dualProj j' y := fun heq => by
      have key : ‖Φ.nonlin c y - Φ.nonlin d y‖ ≤ ‖Φ.dualProj i' y - Φ.nonlin c y‖ + ‖Φ.dualProj j' y - Φ.nonlin d y‖ := by
        rw [show Φ.nonlin c y - Φ.nonlin d y = -(Φ.dualProj i' y - Φ.nonlin c y) + (Φ.dualProj j' y - Φ.nonlin d y) by rw [heq]; ring]
        exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
      have h2β : 2 * Φ.beta * Φ.cmax / (1 - Φ.cmax) = 2 * (Φ.beta * Φ.cmax / (1 - Φ.cmax)) := by ring
      linarith [htail hc hy, htail hd hy]
    obtain ⟨p, q, hp, -, hq, hcmin, himg⟩ := Φ.exists_image_comp_eq_Icc u.reverse
    obtain ⟨x, hx, hxne⟩ : ∃ x ∈ I, Φ.dualProj (i'.prepend u) x ≠ Φ.dualProj (j'.prepend u) x := by_contra fun hall => by
      push Not at hall
      exact hne (eqOn_nbhd_of_eqOn_Icc Φ.ε_pos (Φ.differentiableOn_dualProj i') (Φ.differentiableOn_dualProj j')
        (sub_pos.1 ((pow_pos (Φ.cmin_pos (by omega)) _).trans_le hcmin)) (Icc_subset_Icc hp hq)
        (fun z hz => by
          rw [← himg] at hz; obtain ⟨x, hx, rfl⟩ := hz
          have h := hall x hx; rw [Φ.dualProj_prepend u i' (Φ.cl hx), Φ.dualProj_prepend u j' (Φ.cl hx), add_right_inj] at h
          rw [← Φ.comp_ofReal u.reverse hx]; exact mul_left_cancel₀ (Φ.deriv_comp_ne_zero u.reverse (Φ.cl hx)) h)
        (Φ.mem hy))
    obtain ⟨M, -, hM, -⟩ := Φ.exists_dualProj_bounds
    exact (norm_pos_iff.2 (sub_ne_zero.2 hxne)).trans_le (le_ciSup
      (f := fun x : I => ‖Φ.dualProj (i'.prepend u) ((x : ℝ) : ℂ) - Φ.dualProj (j'.prepend u) ((x : ℝ) : ℂ)‖)
      ⟨M + M, by rintro _ ⟨z, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hM _ _ (Φ.cl z.2)) (hM _ _ (Φ.cl z.2)))⟩ ⟨x, hx⟩)
  exact ⟨hpos, Φ.theorem_1_5 fun i j hij => hpos (.inf i) (.inf j) (fun h => hij (Word.inf.inj h)) rfl⟩

end IFS

private lemma example_data (i : Fin 3) :
    InClass (1 / 100) (exampleMaps i) ∧
    (∀ z ∈ closure (nbhd (1 / 100)), ‖deriv (exampleMaps i) z‖ ≤ 19 / 100) ∧
    (∀ z, deriv (exampleMaps i) z = (![1 / 8, 1 / 8, 1 / 16] i : ℝ) + (![0, 1 / 16, 1 / 16] i : ℝ) * z) ∧
    (∀ z, deriv (deriv (exampleMaps i)) z = (![0, 1 / 16, 1 / 16] i : ℝ)) := by
  set a : ℝ := ![1 / 8, 1 / 8, 1 / 16] i; set b : ℝ := ![0, 1 / 32, 1 / 32] i; set c : ℝ := ![0, 0, 29 / 32] i
  obtain ⟨ha, hb0, hc0, hsum, hnorm⟩ : 2 * b / 100 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧ a + 2 * b * (101 / 100) ≤ 19 / 100 := by
    fin_cases i <;> norm_num [a, b, c]
  have hfe : exampleMaps i = fun z : ℂ => (a : ℂ) * z + b * z ^ 2 + c := funext fun z => by
    fin_cases i <;> (simp [exampleMaps, a, b, c]; ring)
  have hhd : ∀ z : ℂ, HasDerivAt (exampleMaps i) (a + 2 * b * z) z := fun z => by
    rw [hfe]
    convert (((hasDerivAt_id' z).const_mul (a : ℂ)).fun_add ((hasDerivAt_pow 2 z).const_mul (b : ℂ))).add_const (c : ℂ) using 1
    push_cast; ring
  have hd : ∀ z, deriv (exampleMaps i) z = a + 2 * b * z := fun z => (hhd z).deriv
  have hd2 : ∀ z, deriv (deriv (exampleMaps i)) z = 2 * b := fun z => by
    rw [show deriv (exampleMaps i) = fun w => (a : ℂ) + 2 * b * w from funext hd]
    exact (((hasDerivAt_id' z).const_mul ((2 : ℂ) * b)).const_add (a : ℂ)).deriv.trans (by ring)
  have hnear : ∀ {z : ℂ} {x : ℝ}, x ∈ I → ‖z - x‖ ≤ 1 / 100 → ‖z‖ ≤ 101 / 100 ∧ -(1 / 100) ≤ z.re := fun {z x} hx hzx => by
    have h1 := norm_sub_norm_le z x; rw [Complex.norm_real, Real.norm_of_nonneg hx.1] at h1
    have h2 := Complex.abs_re_le_norm (z - x); rw [Complex.sub_re, Complex.ofReal_re] at h2
    exact ⟨by linarith [hx.2], by linarith [neg_abs_le (z.re - x), hx.1]⟩
  have hnd : ∀ z ∈ closure (nbhd (1 / 100)), ‖deriv (exampleMaps i) z‖ ≤ 19 / 100 := fun z hz => by
    obtain ⟨x, hx, hzx⟩ := exists_mem_I_norm_sub_le_of_mem_closure_nbhd (by norm_num) hz
    have hzb := (hnear hx hzx).1
    rw [hd z]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hb0]
    nlinarith
  have hre : ∀ x : ℝ, exampleMaps i x = ((a * x + b * x ^ 2 + c : ℝ) : ℂ) := fun x => by rw [hfe]; push_cast; rfl
  refine ⟨InClass.of_deriv (by norm_num) (fun z _ => (hhd z).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [hre, Complex.ofReal_im])
    (fun x hx => by rw [hre, Complex.ofReal_re]; exact ⟨by nlinarith [hx.1], by have : x ^ 2 ≤ 1 := (by nlinarith [hx.1, hx.2]); nlinarith [hx.1, hx.2]⟩)
    (fun z hz h0 => by
      obtain ⟨x, hx, hzx⟩ := exists_mem_I_norm_sub_le_of_mem_closure_nbhd (by norm_num) hz
      have hzr := (hnear hx hzx).2
      rw [hd z] at h0
      have hre0 := congrArg Complex.re h0
      have : ((a : ℂ) + 2 * (b : ℂ) * z).re = a + 2 * b * z.re := by simp [mul_assoc]
      rw [this, Complex.zero_re] at hre0; nlinarith)
    (fun z hz => (hnd z hz).trans_lt (by norm_num)), hnd,
    fun z => by rw [hd]; fin_cases i <;> (dsimp [a, b]; push_cast; ring),
    fun z => by rw [hd2]; fin_cases i <;> (dsimp [b]; push_cast; ring)⟩

theorem exampleMaps_inClass (i : Fin 3) : InClass (1 / 100) (exampleMaps i) := (example_data i).1

theorem exampleMaps_deriv (i : Fin 3) (z : ℂ) :
    deriv (exampleMaps i) z = (![1 / 8, 1 / 8, 1 / 16] i : ℝ) + (![0, 1 / 16, 1 / 16] i : ℝ) * z :=
  (example_data i).2.2.1 z

noncomputable def exampleIFS : IFS 3 (1 / 100) := ⟨exampleMaps, by norm_num, exampleMaps_inClass⟩

theorem exampleIFS_cmax_lt : exampleIFS.cmax < 1 / 5 := by
  have h : exampleIFS.cmax ≤ 19 / 100 := Real.iSup_le (fun i => Real.iSup_le (fun z => (example_data i).2.1 z z.2) (by norm_num)) (by norm_num)
  linarith

theorem exampleIFS_sesc : exampleIFS.SESC := by
  have hnl : ∀ i (x : ℝ), exampleIFS.nonlin i x =
      ((![0, 1 / 16, 1 / 16] i / (![1 / 8, 1 / 8, 1 / 16] i + ![0, 1 / 16, 1 / 16] i * x) : ℝ) : ℂ) := fun i x => by
    change deriv (deriv (exampleMaps i)) x / deriv (exampleMaps i) x = _
    rw [exampleMaps_deriv, (example_data i).2.2.2]; push_cast; rfl
  have hβ : exampleIFS.beta ≤ 1 := ciSup_le fun x => ciSup_le fun i => by
    have hx := x.2.1; rw [hnl, Complex.norm_real]
    fin_cases i
    · simp
    · dsimp; rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
    · dsimp; rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  have hsep : ∀ i j : Fin 3, i ≠ j → ∃ x ∈ I, (1 / 2 : ℝ) ≤ ‖exampleIFS.nonlin i x - exampleIFS.nonlin j x‖ := fun i j hij =>
    ⟨0, ⟨le_rfl, zero_le_one⟩, by
      rw [hnl, hnl]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp; norm_num)⟩
  obtain ⟨-, h⟩ := exampleIFS.proposition_1_8 (by norm_num) (by norm_num) hsep
  have hc := exampleIFS_cmax_lt; have hc0 := exampleIFS.cmax_nonneg
  exact (h (by rw [div_lt_iff₀ (by linarith)]; nlinarith)).2

end AnalyticESC
