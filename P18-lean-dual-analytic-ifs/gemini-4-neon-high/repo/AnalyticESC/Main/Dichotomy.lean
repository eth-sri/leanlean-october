module

public import AnalyticESC.Dual.Projection

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology

private theorem norm_iteratedDeriv_le_of_norm_le {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ} {M : ℝ}
    (hg : DifferentiableOn ℂ g (nbhd ε)) (hM : ∀ z ∈ nbhd ε, ‖g z‖ ≤ M) (k : ℕ) {x : ℝ}
    (hx : x ∈ I) : ‖iteratedDeriv k g x‖ ≤ k.factorial * M / (ε / 2) ^ k := by
  have hr : 0 < ε / 2 := half_pos hε
  have hsub : closedBall (x : ℂ) (ε / 2) ⊆ nbhd ε :=
    (closedBall_subset_ball (half_lt_self hε)).trans (ball_subset_nbhd hx)
  have hbd : ‖∮ z in C((x : ℂ), ε / 2), (1 / (z - x) ^ (k + 1)) • g z‖ ≤
      2 * Real.pi * (ε / 2) * (M / (ε / 2) ^ (k + 1)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz => by
      have hzx : ‖z - (x : ℂ)‖ = ε / 2 := by simpa [mem_sphere_iff_norm] using hz
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hzx, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hM z (hsub (sphere_subset_closedBall hz))) (by positivity)
  rw [(hg.diffContOnCl_ball hsub).circleIntegral_one_div_sub_center_pow_smul hr k] at hbd
  simp only [smul_eq_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast, pow_succ] at hbd
  rw [le_div_iff₀ (by positivity)]; field_simp at hbd
  nlinarith [Real.pi_pos, show (0 : ℝ) < k.factorial by positivity]

private theorem norm_iteratedDeriv_sub_le_of_real {ε : ℝ} (hε : 0 < ε) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (nbhd ε)) (hh : DifferentiableOn ℂ h (nbhd ε))
    (hgr : ∀ t : ℝ, (t : ℂ) ∈ nbhd ε → (g t).im = 0) (hhr : ∀ t : ℝ, (t : ℂ) ∈ nbhd ε → (h t).im = 0)
    (k : ℕ) {p q η Q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hQ : 0 ≤ Q)
    (hgQ : ∀ j ≤ k + 1, ∀ x ∈ Icc p q, ‖iteratedDeriv j g x‖ ≤ Q)
    (hhQ : ∀ j ≤ k + 1, ∀ x ∈ Icc p q, ‖iteratedDeriv j h x‖ ≤ Q)
    (hJ : 2 * (2 + Q) * η ^ ((2 : ℝ)⁻¹ ^ k) < q - p) (hgh : ∀ x ∈ Icc p q, ‖g x - h x‖ ≤ η) :
    ∀ x ∈ Icc p q, ‖iteratedDeriv k g x - iteratedDeriv k h x‖ ≤ (2 + Q) ^ 2 * η ^ ((2 : ℝ)⁻¹ ^ k) := by
  have hV := isOpen_nbhd ε; set f : ℂ → ℂ := fun z => g z - h z; set φ : ℝ → ℝ := fun t => (f t).re
  have hf : DifferentiableOn ℂ f (nbhd ε) := hg.sub hh
  have hU : IsOpen {t : ℝ | (t : ℂ) ∈ nbhd ε} := isOpen_setOf_ofReal_mem hV
  have hsub : ∀ x ∈ Icc p q, (x : ℂ) ∈ nbhd ε := fun x hx => ofReal_mem_nbhd hε (Icc_subset_Icc hp hq hx)
  have hfd : ∀ j, DifferentiableOn ℂ (iteratedDeriv j f) (nbhd ε) := fun j => by
    rw [iteratedDeriv_eq_iterate]; exact ((hf.analyticOnNhd hV).iterated_deriv j).differentiableOn
  have hfrd : ∀ j, ∀ {x : ℝ}, (x : ℂ) ∈ nbhd ε →
      (iteratedDeriv j f x).im = 0 ∧ iteratedDeriv j φ x = (iteratedDeriv j f x).re := fun j => by
    induction j with
    | zero => exact fun {_} hx => ⟨by simp [f, hgr _ hx, hhr _ hx], by simp [φ]⟩
    | succ j ih =>
      exact fun {_} hx =>
        ⟨by rw [iteratedDeriv_succ]; exact im_deriv_eq_zero hV (hfd j) (fun _ ht => (ih ht).1) hx,
         by rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (hU.mem_nhds hx) fun _ ht => (ih ht).2),
              iteratedDeriv_succ]
            exact (hasDerivAt_re_ofReal ((hfd j).differentiableAt (hV.mem_nhds hx))).deriv⟩
  have hsub_d : ∀ j, ∀ x ∈ Icc p q, iteratedDeriv j f x = iteratedDeriv j g x - iteratedDeriv j h x := fun j x hx =>
    iteratedDeriv_sub ((hg.contDiffOn hV).contDiffAt (hV.mem_nhds (hsub x hx))) ((hh.contDiffOn hV).contDiffAt (hV.mem_nhds (hsub x hx)))
  have hkey : ∀ j ≤ k, ∀ x ∈ Icc p q, |iteratedDeriv j φ x| ≤ (2 + Q) ^ 2 * η ^ ((2 : ℝ)⁻¹ ^ j) := fun j => by
    induction j with
    | zero =>
      intro _ x hx; simp only [iteratedDeriv_zero, pow_zero, Real.rpow_one]
      have h0 : |φ x| ≤ η := (Complex.abs_re_le_norm _).trans (hgh x hx)
      nlinarith [show (1 : ℝ) ≤ (2 + Q) ^ 2 by nlinarith]
    | succ j ih =>
      intro hjk x hx
      set δ := (2 + Q) ^ 2 * η ^ ((2 : ℝ)⁻¹ ^ j)
      have hδ : 0 < δ := mul_pos (by positivity) (Real.rpow_pos_of_pos hη _)
      have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
      have hs2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have hsqrt : Real.sqrt δ = (2 + Q) * η ^ ((2 : ℝ)⁻¹ ^ (j + 1)) := by
        dsimp only [δ]; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), Real.sqrt_eq_rpow, ← Real.rpow_mul hη.le, pow_succ, one_div]
      have hexp : η ^ ((2 : ℝ)⁻¹ ^ (j + 1)) ≤ η ^ ((2 : ℝ)⁻¹ ^ k) :=
        Real.rpow_le_rpow_of_exponent_ge hη hη1 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk)
      have hlt : 2 * Real.sqrt δ < q - p := by rw [hsqrt]; nlinarith
      obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Icc p q, |y - x| = Real.sqrt δ :=
        if h : x + Real.sqrt δ ≤ q then ⟨x + Real.sqrt δ, ⟨by linarith [hx.1], h⟩, by simp [abs_of_pos hs]⟩
        else ⟨x - Real.sqrt δ, ⟨by linarith, by linarith [hx.2]⟩, by rw [show x - Real.sqrt δ - x = -Real.sqrt δ by ring, abs_neg, abs_of_pos hs]⟩
      have hxy : x ≠ y := fun h => hs.ne (by rwa [h, sub_self, abs_zero] at hyx)
      have hsub' : uIcc x y ⊆ Icc p q := uIcc_subset_Icc hx hy
      have hcd : ContDiffOn ℝ 2 (iteratedDeriv j φ) {t : ℝ | (t : ℂ) ∈ nbhd ε} :=
        ContDiffOn.congr (fun t ht => (((hfd j).contDiffOn hV).contDiffAt (hV.mem_nhds ht)).real_of_complex.contDiffWithinAt) fun _ ht => (hfrd j ht).2
      obtain ⟨ξ, hξ, htay⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy ((hcd.mono (hsub'.trans hsub)).of_le (by norm_num))
      have hd : derivWithin (iteratedDeriv j φ) (uIcc x y) x = deriv (iteratedDeriv j φ) x :=
        ((hcd.contDiffAt (hU.mem_nhds (hsub x (hsub' left_mem_uIcc)))).differentiableAt (by norm_num)).derivWithin (uniqueDiffOn_uIcc hxy x left_mem_uIcc)
      simp [hd] at htay; rw [iteratedDeriv_succ, iteratedDeriv_one] at htay
      have hξI := hsub' (Ioo_subset_Icc_self hξ)
      have hφQ : |deriv (deriv (iteratedDeriv j φ)) ξ| ≤ 2 * Q := by
        rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, (hfrd (j + 2) (hsub ξ hξI)).2, hsub_d (j + 2) ξ hξI]
        exact (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hgQ (j + 2) (by omega) ξ hξI, hhQ (j + 2) (by omega) ξ hξI]))
      have hkey' : deriv (iteratedDeriv j φ) x * (y - x) =
          iteratedDeriv j φ y - iteratedDeriv j φ x - deriv (deriv (iteratedDeriv j φ)) ξ * (y - x) ^ 2 / 2 := by linear_combination -htay
      have hmain : |deriv (iteratedDeriv j φ) x| * Real.sqrt δ ≤ (2 + Q) * Real.sqrt δ * Real.sqrt δ := by
        rw [← hyx, ← abs_mul, hkey', show (y - x) ^ 2 = δ by rw [← sq_abs, hyx, hs2], hyx, mul_assoc, ← sq, hs2]
        have e3 : |deriv (deriv (iteratedDeriv j φ)) ξ * δ / 2| ≤ Q * δ := by
          rw [abs_div, abs_mul, abs_of_pos hδ, abs_two]; nlinarith
        linarith [abs_sub (iteratedDeriv j φ y - iteratedDeriv j φ x) (deriv (deriv (iteratedDeriv j φ)) ξ * δ / 2),
          abs_sub (iteratedDeriv j φ y) (iteratedDeriv j φ x), ih (by omega) x hx, ih (by omega) y hy]
      rw [iteratedDeriv_succ]; have := le_of_mul_le_mul_right hmain hs; rw [hsqrt] at this; linarith
  intro x hx
  rw [← hsub_d k x hx, ← Complex.abs_re_eq_norm.2 (hfrd k (hsub x hx)).1, ← (hfrd k (hsub x hx)).2]
  exact hkey k le_rfl x hx

private theorem exists_decomp_of_ne {N : ℕ} {i j : List (Fin N)} (hlen : i.length = j.length) (hne : i ≠ j) :
    ∃ a b u : List (Fin N), i = a ++ u ∧ j = b ++ u ∧ a.length = b.length ∧ 0 < a.length ∧ a.getLast? ≠ b.getLast? := by
  induction i using List.reverseRecOn generalizing j with
  | nil => exact absurd (List.eq_nil_of_length_eq_zero hlen.symm).symm hne
  | append_singleton i x ih =>
    have hj : j ≠ [] := fun h => by subst h; simp at hlen
    obtain ⟨j', y, rfl⟩ : ∃ j' y, j = j' ++ [y] := ⟨j.dropLast, j.getLast hj, (List.dropLast_append_getLast hj).symm⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨a, b, u, rfl, rfl, hab, ha, hlast⟩ := ih hlen fun h => hne (h ▸ rfl)
      exact ⟨a, b, u ++ [x], by simp, by simp, hab, ha, hlast⟩
    · exact ⟨i ++ [x], j' ++ [y], [], by simp, by simp, by simp [hlen], by simp, by simp [hxy]⟩

private def SupExpSmall (n : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ θ > 0, ∀ᶠ k in atTop, η k ≤ θ ^ n k

private theorem SupExpSmall.eventually_le {n : ℕ → ℕ} {η : ℕ → ℝ} (hn : ∀ k, 1 ≤ n k)
    (h : SupExpSmall n η) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, η k ≤ δ :=
  (h (min δ 1) (lt_min hδ one_pos)).mono fun k hk =>
    hk.trans ((pow_le_of_le_one (le_min hδ.le zero_le_one) (min_le_right _ _) (Nat.one_le_iff_ne_zero.1 (hn k))).trans (min_le_left _ _))

private theorem SupExpSmall.mul_pow_rpow {n : ℕ → ℕ} {η : ℕ → ℝ} (hn : ∀ k, 1 ≤ n k)
    (h : SupExpSmall n η) (hη : ∀ k, 0 ≤ η k) (K : ℝ) {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s) :
    SupExpSmall n fun k => K * A ^ n k * η k ^ s := fun θ hθ => by
  set L := max K 1 * (A + 1)
  have hL : 0 < L := by positivity
  have hθL : 0 < θ / L := div_pos hθ hL
  refine (h _ (Real.rpow_pos_of_pos hθL s⁻¹)).mono fun k hk => ?_
  have h1 : η k ^ s ≤ (θ / L) ^ n k := (Real.rpow_le_rpow (hη k) hk hs.le).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθL.le, ← Real.rpow_mul hθL.le,
      show s⁻¹ * (n k : ℝ) * s = n k by field_simp, Real.rpow_natCast])
  refine (mul_le_mul (mul_le_mul ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (Nat.one_le_iff_ne_zero.1 (hn k))))
    (pow_le_pow_left₀ hA (le_add_of_nonneg_right zero_le_one : A ≤ A + 1) _) (by positivity) (by positivity))
    h1 (Real.rpow_nonneg (hη k) _) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ hL.ne']

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

theorem theorem_2_2 (h : Φ.DualSSC) : Φ.SESC := by
  by_contra hS
  have h₂ : ∀ k : ℕ, ∃ a b u : List (Fin N), a.length = b.length ∧ 0 < a.length ∧
      a.getLast? ≠ b.getLast? ∧ ∀ x ∈ I,
        ‖Φ.comp (a ++ u) x - Φ.comp (b ++ u) x‖ ≤ ((k : ℝ) + 2)⁻¹ ^ (a.length + u.length) := fun k => by
    have hlt : ∃ n, ∃ i j : Fin n → Fin N, i ≠ j ∧ Φ.supDist (List.ofFn i) (List.ofFn j) < ((k : ℝ) + 2)⁻¹ ^ n := by
      by_contra hcon; push Not at hcon; exact hS ⟨_, by positivity, hcon⟩
    obtain ⟨n, i, j, hij, hlt⟩ := hlt
    have hbd : BddAbove (range fun x : I => ‖Φ.comp (List.ofFn i) ((x : ℝ) : ℂ) - Φ.comp (List.ofFn j) ((x : ℝ) : ℂ)‖) := ⟨2, by
      rintro _ ⟨x, rfl⟩
      have h1 : ∀ w, ‖Φ.comp w ((x : ℝ) : ℂ)‖ ≤ 1 := fun w => by
        rw [Φ.comp_ofReal w x.2, Complex.norm_real, Real.norm_of_nonneg (Φ.re_comp_mem_I w x.2).1]
        exact (Φ.re_comp_mem_I w x.2).2
      exact (norm_sub_le _ _).trans (by linarith [h1 (List.ofFn i), h1 (List.ofFn j)])⟩
    obtain ⟨a, b, u, hi, hj, hlen, hpos, hlast⟩ :=
      exists_decomp_of_ne (i := List.ofFn i) (j := List.ofFn j) (by simp) fun h => hij (List.ofFn_injective h)
    have hn : a.length + u.length = n := by rw [← List.length_append, ← hi, List.length_ofFn]
    exact ⟨a, b, u, hlen, hpos, hlast, fun x hx => by rw [← hi, ← hj, hn]; exact (le_ciSup hbd ⟨x, hx⟩).trans hlt.le⟩
  choose a₀ b₀ u₀ hlen₀ hpos₀ hlast₀ hclose₀ using h₂
  have hN : 0 < N := ((a₀ 0).head (List.ne_nil_of_length_pos (hpos₀ 0))).pos
  have hcmin := Φ.cmin_pos hN; have hε := Φ.ε_pos
  have hcmin1 : Φ.cmin ≤ 1 := (Φ.cmin_le_cmax hN).trans Φ.cmax_lt_one.le
  choose p₀ q₀ hp0₀ hpq₀ hq1₀ hmin₀ himg₀ using fun k => Φ.exists_image_comp_eq_Icc (u₀ k)
  let w : ℕ → Fin N := fun _ => ⟨0, hN⟩
  let pad (v : List (Fin N)) : ℕ → Fin N := fun n => if h : n < v.reverse.length then v.reverse[n] else w (n - v.reverse.length)
  obtain ⟨⟨⟨p, hpI⟩, i, j⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq
    fun k => ((⟨p₀ k, hp0₀ k, (hpq₀ k).trans (hq1₀ k)⟩ : I), pad (a₀ k), pad (b₀ k))
  let a k := a₀ (φ k); let b k := b₀ (φ k); let u k := u₀ (φ k)
  let pk k := p₀ (φ k); let qk k := q₀ (φ k); let nk k := (a k).length + (u k).length
  let η k := ((φ k : ℝ) + 2)⁻¹ ^ nk k
  have hn : ∀ k, 1 ≤ nk k := fun k => by have := hpos₀ (φ k); dsimp [nk, a]; omega
  have hηpos : ∀ k, 0 < η k := fun k => by positivity
  have htend_p : Tendsto pk atTop (𝓝 p) := (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
  have hcoord : ∀ n, ∀ᶠ k in atTop, pad (a k) n = i n ∧ pad (b k) n = j n := fun n => by
    have h1 := tendsto_pi_nhds.1 (((continuous_fst.comp continuous_snd).tendsto _).comp hlim) n
    have h2 := tendsto_pi_nhds.1 (((continuous_snd.comp continuous_snd).tendsto _).comp hlim) n
    rw [nhds_discrete, tendsto_pure] at h1 h2; exact h1.and h2
  have hij : i 0 ≠ j 0 := fun heq => by
    obtain ⟨k, hk1, hk2⟩ := (hcoord 0).exists
    have ha0 : 0 < (a k).reverse.length := by simpa [a] using hpos₀ (φ k)
    have hb0 : 0 < (b k).reverse.length := by simpa [b, ← hlen₀ (φ k)] using hpos₀ (φ k)
    simp only [pad, ha0, hb0, ↓reduceDIte] at hk1 hk2
    refine hlast₀ (φ k) ?_
    rw [← List.head?_reverse, ← List.head?_reverse, List.head?_eq_getElem?, List.head?_eq_getElem?,
      List.getElem?_eq_getElem ha0, List.getElem?_eq_getElem hb0, hk1, hk2, heq]
  have hpref : ∀ m : ℕ, ∀ᶠ k in atTop, (m : ℕ∞) ≤ (Word.inf (pad (a k))).commonPrefixLength (.inf i) ∧
      (m : ℕ∞) ≤ (Word.inf (pad (b k))).commonPrefixLength (.inf j) := fun m =>
    (eventually_all.2 fun l : Fin m => hcoord l).mono fun k hk =>
      ⟨Word.le_commonPrefixLength_iff.2 fun l hl => by simp [Word.get?, (hk ⟨l, hl⟩).1],
       Word.le_commonPrefixLength_iff.2 fun l hl => by simp [Word.get?, (hk ⟨l, hl⟩).2]⟩
  have hsmall : SupExpSmall nk η := fun θ hθ => by
    obtain ⟨m, hm⟩ := exists_nat_gt θ⁻¹
    refine (hφ.tendsto_atTop.eventually_ge_atTop m).mono fun k hk => pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_le_comm₀ (by positivity) hθ]; have : (m : ℝ) ≤ φ k := Nat.cast_le.2 hk; linarith
  obtain ⟨R₀, hR₀⟩ := (isCompact_closure_nbhd ε).isBounded.exists_norm_le
  set R := max R₀ 0; have hR0 : 0 ≤ R := le_max_right _ _
  set Q₀ := ∑ l ∈ Finset.range 4, (l.factorial : ℝ) * R / (ε / 2) ^ l
  have hQ₀0 : 0 ≤ Q₀ := Finset.sum_nonneg fun _ _ => by positivity
  have hQ₀ : ∀ l ≤ 3, ∀ v : List (Fin N), ∀ x ∈ I, ‖iteratedDeriv l (Φ.comp v) x‖ ≤ Q₀ := fun l hl v x hx =>
    (norm_iteratedDeriv_le_of_norm_le hε (Φ.differentiableOn_comp v)
      (fun _ hz => (hR₀ _ (Φ.mapsTo_comp_closure v (subset_closure hz))).trans (le_max_left _ _)) l hx).trans
      (Finset.single_le_sum (f := fun m => (m.factorial : ℝ) * R / (ε / 2) ^ m) (fun _ _ => by positivity) (Finset.mem_range.2 (by omega)))
  obtain ⟨M, hM0, hM, hMd⟩ := Φ.exists_dualProj_bounds
  set L := M / (ε / 2); have hL0 : 0 ≤ L := by positivity
  set c : ℝ := 1 / (4 * (2 + Q₀)); have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by dsimp only [c]; rw [div_le_one (by positivity)]; linarith
  set K₀ := (2 * M + L + 1) * (2 + Q₀) ^ 2
  set η' : ℕ → ℝ := fun k => K₀ * (Φ.cmin⁻¹ ^ 2) ^ nk k * η k ^ ((1 : ℝ) / 4)
  have hK₀pos : 0 < K₀ := by positivity
  have hη'pos : ∀ k, 0 < η' k := fun k => by have := hηpos k; positivity
  have hη'small : SupExpSmall nk η' := hsmall.mul_pow_rpow hn (fun k => (hηpos k).le) K₀ (by positivity) (by norm_num)
  have hclose : ∀ᶠ k in atTop, ∀ y ∈ Icc (pk k) (qk k),
      ‖Φ.dualProj (.inf (pad (a k))) y - Φ.dualProj (.inf (pad (b k))) y‖ ≤ η' k :=
    (hsmall.eventually_le hn (pow_pos hc0 4)).mono fun k hη0 y hy => by
      rw [← himg₀ (φ k)] at hy; obtain ⟨x, hx, rfl⟩ := hy; rw [← Φ.comp_ofReal _ hx]
      have hη1 : η k ≤ 1 := hη0.trans (pow_le_one₀ hc0.le hc1)
      have h14 : η k ^ ((1 : ℝ) / 4) ≤ c := (Real.rpow_le_rpow (hηpos k).le hη0 (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num)
      have hcQ : 2 * (2 + Q₀) * c = 1 / 2 := by dsimp only [c]; field_simp; ring
      set iv := a k ++ u k; set jv := b k ++ u k; set E := (2 + Q₀) ^ 2 * η k ^ ((1 : ℝ) / 4); set H := Φ.dualProj (.inf w)
      have hE0 : 0 ≤ E := by positivity
      have hd : ∀ l ≤ 2, ‖iteratedDeriv l (Φ.comp iv) x - iteratedDeriv l (Φ.comp jv) x‖ ≤ E := fun l hl => by
        have hpow : η k ^ ((2 : ℝ)⁻¹ ^ l) ≤ η k ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_ge (hηpos k) hη1
          ((by norm_num : (1 : ℝ) / 4 = (2 : ℝ)⁻¹ ^ 2).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl))
        exact (norm_iteratedDeriv_sub_le_of_real hε (Φ.differentiableOn_comp iv) (Φ.differentiableOn_comp jv)
          (fun _ => Φ.im_comp_ofReal iv) (fun _ => Φ.im_comp_ofReal jv) l le_rfl le_rfl (hηpos k) hη1 hQ₀0
          (fun m hm => hQ₀ m (by omega) iv) (fun m hm => hQ₀ m (by omega) jv)
          (by linarith [mul_le_mul_of_nonneg_left (hpow.trans h14) (by positivity : (0 : ℝ) ≤ 2 * (2 + Q₀))]) (hclose₀ (φ k)) x hx).trans
          (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hz := Φ.cl hx
      set A := deriv (Φ.comp iv) x; set B := deriv (Φ.comp jv) x
      set A2 := deriv (deriv (Φ.comp iv)) x; set B2 := deriv (deriv (Φ.comp jv)) x
      have hA : A ≠ 0 := Φ.deriv_comp_ne_zero iv hz; have hB : B ≠ 0 := Φ.deriv_comp_ne_zero jv hz
      have h1le_inv : 1 ≤ Φ.cmin⁻¹ := (one_le_inv₀ hcmin).2 hcmin1
      have hinv : ∀ v : List (Fin N), v.length ≤ iv.length → ‖deriv (Φ.comp v) x‖⁻¹ ≤ Φ.cmin⁻¹ ^ iv.length := fun v hv =>
        (by rw [inv_pow]; exact inv_anti₀ (pow_pos hcmin _) (Φ.cmin_pow_le_norm_deriv_comp v hz) : ‖deriv (Φ.comp v) x‖⁻¹ ≤ Φ.cmin⁻¹ ^ v.length).trans
          (pow_le_pow_right₀ h1le_inv hv)
      have hHi := Φ.dualProj_fin_reverse iv hz; have hHj := Φ.dualProj_fin_reverse jv hz
      have hAB : ‖B - A‖ ≤ E := by rw [norm_sub_rev]; simpa [A, B, iteratedDeriv_one] using hd 1 (by omega)
      have hd2 : ‖A2 - B2‖ ≤ E := by simpa [A2, B2, iteratedDeriv_succ, iteratedDeriv_one] using hd 2 le_rfl
      have hdist : ‖A2 / A - B2 / B‖ ≤ (M + 1) * E * Φ.cmin⁻¹ ^ iv.length := by
        rw [show A2 / A - B2 / B = (A2 / A * (B - A) + (A2 - B2)) / B by field_simp; ring, norm_div, div_eq_mul_inv]
        have hnum : ‖A2 / A * (B - A) + (A2 - B2)‖ ≤ M * E + E :=
          (norm_add_le _ _).trans (add_le_add (by rw [norm_mul]; exact mul_le_mul (hHi ▸ hM _ _ hz) hAB (norm_nonneg _) hM0) hd2)
        exact (mul_le_mul hnum (hinv jv (by simp [iv, jv, a, b, hlen₀ (φ k)])) (by positivity) (by positivity)).trans_eq (by ring)
      have htail : ‖A * H (Φ.comp iv x) - B * H (Φ.comp jv x)‖ ≤ (L + M) * E := by
        have hηE : η k ≤ E := (by simpa using Real.rpow_le_rpow_of_exponent_ge (hηpos k) hη1 (by norm_num : (1 : ℝ) / 4 ≤ 1) : η k ≤ η k ^ ((1 : ℝ) / 4)).trans
          (le_mul_of_one_le_left (by positivity) (by nlinarith))
        have hHlip : ‖H (Φ.comp iv x) - H (Φ.comp jv x)‖ ≤ L * E := by
          have hconv : Convex ℝ (((↑) : ℝ → ℂ) '' I) := by simpa using (convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
          exact (hconv.norm_image_sub_le_of_norm_deriv_le (f := H) (C := L)
            (by rintro _ ⟨t, ht, rfl⟩; exact (Φ.differentiableOn_dualProj _).differentiableAt ((isOpen_nbhd ε).mem_nhds (Φ.mem ht)))
            (by rintro _ ⟨t, ht, rfl⟩; simpa [L, iteratedDeriv_one] using
              norm_iteratedDeriv_le_of_norm_le hε (Φ.differentiableOn_dualProj (.inf w)) (fun z hz => hM _ z (subset_closure hz)) 1 ht)
            ⟨(Φ.comp jv x).re, Φ.re_comp_mem_I jv hx, (Φ.comp_ofReal jv hx).symm⟩
            ⟨(Φ.comp iv x).re, Φ.re_comp_mem_I iv hx, (Φ.comp_ofReal iv hx).symm⟩).trans
            (mul_le_mul_of_nonneg_left ((hclose₀ (φ k) x hx).trans hηE) hL0)
        rw [show A * H (Φ.comp iv x) - B * H (Φ.comp jv x) = A * (H (Φ.comp iv x) - H (Φ.comp jv x)) + (A - B) * H (Φ.comp jv x) by ring]
        have hA1 : ‖A‖ ≤ 1 := (Φ.norm_deriv_comp_le iv hz).trans (pow_le_one₀ Φ.cmax_nonneg Φ.cmax_lt_one.le)
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_sub_rev A B]
        exact (add_le_add (mul_le_mul hA1 hHlip (norm_nonneg _) zero_le_one)
          (mul_le_mul hAB (hM _ _ (Φ.mapsTo_comp_closure jv hz)) (norm_nonneg _) hE0)).trans_eq (by ring)
      have hpre_app : ∀ v : List (Fin N), ((Word.inf w).prepend v.reverse).prepend (u k).reverse = (Word.inf w).prepend (v ++ u k).reverse := fun v => by
        change Word.inf _ = Word.inf _; congr 1; funext n
        simp only [List.reverse_append, List.length_append, List.getElem_append]
        split_ifs <;> first | rfl | omega
      have hdiff : (A2 / A - B2 / B) + (A * H (Φ.comp iv x) - B * H (Φ.comp jv x)) = deriv (Φ.comp (u k)) x *
          (Φ.dualProj (.inf (pad (a k))) (Φ.comp (u k) x) - Φ.dualProj (.inf (pad (b k))) (Φ.comp (u k) x)) := by
        have h1 : ∀ v : List (Fin N), Φ.dualProj (.fin (v ++ u k).reverse) x + deriv (Φ.comp (v ++ u k)) x * H (Φ.comp (v ++ u k) x) =
            Φ.dualProj (.fin (u k).reverse) x + deriv (Φ.comp (u k)) x * Φ.dualProj (.inf (pad v)) (Φ.comp (u k) x) := fun v => by
          have e1 := Φ.dualProj_prepend (v ++ u k).reverse (.inf w) hz
          have e2 := Φ.dualProj_prepend (u k).reverse ((Word.inf w).prepend v.reverse) hz
          rw [List.reverse_reverse] at e1 e2; rw [hpre_app v] at e2; exact e1.symm.trans e2
        rw [← hHi, ← hHj]; linear_combination h1 (a k) - h1 (b k)
      have hu0 : 0 < ‖deriv (Φ.comp (u k)) x‖ := (pow_pos hcmin _).trans_le (Φ.cmin_pow_le_norm_deriv_comp (u k) hz)
      have htot : ‖(A2 / A - B2 / B) + (A * H (Φ.comp iv x) - B * H (Φ.comp jv x))‖ ≤ (2 * M + L + 1) * E * Φ.cmin⁻¹ ^ iv.length :=
        (norm_add_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h1le_inv (n := iv.length)) (mul_nonneg (add_nonneg hL0 hM0) hE0)])
      rw [show ‖Φ.dualProj (.inf (pad (a k))) (Φ.comp (u k) x) - Φ.dualProj (.inf (pad (b k))) (Φ.comp (u k) x)‖ =
          ‖(A2 / A - B2 / B) + (A * H (Φ.comp iv x) - B * H (Φ.comp jv x))‖ * ‖deriv (Φ.comp (u k)) x‖⁻¹ by rw [hdiff, norm_mul]; field_simp]
      exact (mul_le_mul htot (hinv (u k) (by simp [iv])) (by positivity) (by positivity)).trans_eq (by
        dsimp only [η', K₀, E]; rw [show iv.length = nk k by simp [iv, nk], sq Φ.cmin⁻¹, mul_pow]; ring)
  let C (l : ℕ) : ℝ := l.factorial * (M + 1) / (ε / 2) ^ l
  have hCpos : ∀ l, 0 < C l := fun l => by dsimp only [C]; positivity
  have hCb : ∀ l, ∀ x ∈ I, ∀ u : Word N, ‖iteratedDeriv l (Φ.dualProj u) x‖ ≤ C l := fun l x hx u =>
    (norm_iteratedDeriv_le_of_norm_le hε (Φ.differentiableOn_dualProj u) (fun z hz => hM u z (subset_closure hz)) l hx).trans
      (by dsimp only [C]; gcongr; linarith)
  have hCd : ∀ l, ∀ x ∈ I, ∀ (u v : Word N) (m : ℕ), (m : ℕ∞) ≤ u.commonPrefixLength v →
      ‖iteratedDeriv l (Φ.dualProj u) x - iteratedDeriv l (Φ.dualProj v) x‖ ≤ 2 * C l * Φ.cmax ^ m := fun l x hx u v m hm => by
    have hsub := norm_iteratedDeriv_le_of_norm_le hε ((Φ.differentiableOn_dualProj u).sub (Φ.differentiableOn_dualProj v))
      (fun z hz => hMd u v m hm z (subset_closure hz)) l hx
    rw [iteratedDeriv_sub (((Φ.differentiableOn_dualProj u).contDiffOn (isOpen_nbhd ε)).contDiffAt ((isOpen_nbhd ε).mem_nhds (Φ.mem hx)))
      (((Φ.differentiableOn_dualProj v).contDiffOn (isOpen_nbhd ε)).contDiffAt ((isOpen_nbhd ε).mem_nhds (Φ.mem hx)))] at hsub
    refine hsub.trans ?_; rw [show (l.factorial : ℝ) * (2 * M * Φ.cmax ^ m) / (ε / 2) ^ l = 2 * (l.factorial * M / (ε / 2) ^ l) * Φ.cmax ^ m by ring]
    have := Φ.cmax_nonneg; dsimp only [C]; gcongr; linarith
  have hder_eq : ∀ r, iteratedDeriv r (Φ.dualProj (.inf i)) p = iteratedDeriv r (Φ.dualProj (.inf j)) p := fun r => by
    set Q := ∑ l ∈ Finset.range (r + 2), C l
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun l _ => (hCpos l).le
    have hQ : ∀ l ≤ r + 1, ∀ x ∈ I, ∀ u : Word N, ‖iteratedDeriv l (Φ.dualProj u) x‖ ≤ Q := fun l hl x hx u =>
      (hCb l x hx u).trans (Finset.single_le_sum (fun m _ => (hCpos m).le) (Finset.mem_range.2 (by omega)))
    have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
    have hcont : ∀ u : Word N, ContinuousAt (iteratedDeriv r (Φ.dualProj u)) p := fun u => by
      rw [iteratedDeriv_eq_iterate]
      exact (((Φ.differentiableOn_dualProj u).analyticOnNhd (isOpen_nbhd ε)).iterated_deriv r _ (Φ.mem hpI)).continuousAt
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun δ hδ => ?_; rw [zero_add]
    refine le_of_tendsto (((hcont (.inf i)).sub (hcont (.inf j))).tendsto.comp ((Complex.continuous_ofReal.tendsto p).comp htend_p)).norm ?_
    have hδ3 : 0 < δ / 3 := by positivity
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ3 (mul_pos two_pos (hCpos r))) Φ.cmax_lt_one
    rw [lt_div_iff₀' (mul_pos two_pos (hCpos r))] at hm
    have h1 := hη'small.eventually_le hn one_pos
    have h2 := ((hη'small.mul_pow_rpow hn (fun k => (hη'pos k).le) (2 * (2 + Q)) zero_le_one hs) (Φ.cmin / 2) (half_pos hcmin)).mono fun k hk =>
      hk.trans_lt (pow_lt_pow_left₀ (half_lt_self hcmin) (half_pos hcmin).le (Nat.one_le_iff_ne_zero.1 (hn k)))
    have h3 := (hη'small.mul_pow_rpow hn (fun k => (hη'pos k).le) ((2 + Q) ^ 2) zero_le_one hs).eventually_le hn hδ3
    filter_upwards [h1, h2, h3, hclose, hpref m] with k h1 h2 h3 h4 ⟨h5, h6⟩
    simp only [one_pow, mul_one] at h2 h3
    have hpI' : pk k ∈ I := ⟨hp0₀ (φ k), (hpq₀ (φ k)).trans (hq1₀ (φ k))⟩
    have hmink : Φ.cmin ^ nk k ≤ qk k - pk k := (pow_le_pow_of_le_one hcmin.le hcmin1 (Nat.le_add_left _ _)).trans (hmin₀ (φ k))
    have e1 := (hCd r _ hpI' _ _ m h5).trans hm.le
    have e2 := (hCd r _ hpI' _ _ m h6).trans hm.le
    have e3 : ‖iteratedDeriv r (Φ.dualProj (.inf (pad (a k)))) (pk k) - iteratedDeriv r (Φ.dualProj (.inf (pad (b k)))) (pk k)‖ ≤ δ / 3 :=
      (norm_iteratedDeriv_sub_le_of_real hε (Φ.differentiableOn_dualProj _) (Φ.differentiableOn_dualProj _)
        (fun _ => Φ.im_dualProj_ofReal _) (fun _ => Φ.im_dualProj_ofReal _) r (hp0₀ (φ k)) (hq1₀ (φ k)) (hη'pos k) h1 hQ0
        (fun l hl _ hx => hQ l hl _ (Icc_subset_Icc (hp0₀ (φ k)) (hq1₀ (φ k)) hx) _)
        (fun l hl _ hx => hQ l hl _ (Icc_subset_Icc (hp0₀ (φ k)) (hq1₀ (φ k)) hx) _)
        (h2.trans_le hmink) h4 _ (left_mem_Icc.2 (hpq₀ (φ k)))).trans h3
    let F (u : ℕ → Fin N) := iteratedDeriv r (Φ.dualProj (.inf u)) (pk k)
    change ‖F i - F j‖ ≤ δ
    have t1 := norm_sub_le_norm_sub_add_norm_sub (F i) (F (pad (a k))) (F j)
    rw [norm_sub_rev (F i) (F (pad (a k)))] at t1
    linarith [norm_sub_le_norm_sub_add_norm_sub (F (pad (a k))) (F (pad (b k))) (F j)]
  have hEq : EqOn (Φ.dualProj (.inf i)) (Φ.dualProj (.inf j)) (nbhd ε) :=
    ((Φ.differentiableOn_dualProj _).analyticOnNhd (isOpen_nbhd ε)).eqOn_of_preconnected_of_eventuallyEq
      ((Φ.differentiableOn_dualProj _).analyticOnNhd (isOpen_nbhd ε)) (isPreconnected_nbhd ε) (Φ.mem hpI)
      (Eventually.mono (ball_mem_nhds (p : ℂ) hε) fun z hz => by
        rw [← Complex.taylorSeries_eq_on_ball' hz ((Φ.differentiableOn_dualProj _).mono (ball_subset_nbhd hpI)),
          ← Complex.taylorSeries_eq_on_ball' hz ((Φ.differentiableOn_dualProj _).mono (ball_subset_nbhd hpI))]; simp_rw [hder_eq])
  obtain ⟨x, hx, hne⟩ := h i j hij
  exact hne (hEq (Φ.mem hx))

theorem theorem_1_5
    (h : ∀ i j : ℕ → Fin N, i ≠ j →
      0 < ⨆ x : I, ‖Φ.dualProj (.inf i) ((x : ℝ) : ℂ) - Φ.dualProj (.inf j) ((x : ℝ) : ℂ)‖) :
    Φ.SESC :=
  Φ.theorem_2_2 fun i j hij => by_contra fun heq => by
    push Not at heq
    have hpos := h i j fun hw => hij (congrFun hw 0)
    simp only [show ∀ x : I, ‖Φ.dualProj (.inf i) ((x : ℝ) : ℂ) - Φ.dualProj (.inf j) ((x : ℝ) : ℂ)‖ = 0 from
      fun x => by rw [heq x x.2, sub_self, norm_zero], Real.iSup_const_zero, lt_irrefl] at hpos

end IFS

end AnalyticESC
