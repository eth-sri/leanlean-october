import AnalyticESC.Conjugation

noncomputable section
namespace Challenge
open Set Metric MeasureTheory Filter Topology

theorem R_app : R f (u ++ v) = R f u ∘ R f v := by
  induction u with
  | nil => rfl
  | cons i u ih => exact congrArg _ ih

theorem pre_add k : pre w (n + k) = pre w n ++ pre (sh n w) k := by
  rw [pre, List.ofFn_add]
  grind

/-- termwise comparison of logarithms -/
theorem lse {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i)
    (h : ∀ i ∈ s, Real.log (a i) ≤ Real.log (b i) + κ) : Real.log (∑ i ∈ s, a i) ≤ Real.log (∑ i ∈ s, b i) + κ := by
  rw [← Real.log_exp κ, ← Real.log_mul (Finset.sum_pos hb hs).ne' (Real.exp_ne_zero κ), Finset.sum_mul]
  refine Real.log_le_log (Finset.sum_pos ha hs) (Finset.sum_le_sum fun i hi => ?_)
  rw [← Real.exp_log (ha i hi), ← Real.exp_log (hb i hi), ← Real.exp_add]
  simp_all

/-- `‖f_l'‖` -/
abbrev nm (f : Fin N → ℂ → ℂ) l := ⨆ x : I, ‖deriv (comp f l) x‖

/-- cylinder sets -/
abbrev Cy (w : Fin n → Fin N) := (fun y : ℕ → Fin N => y ∘ Fin.val) ⁻¹' {w}

theorem cyl (ν : Measure (ℕ → Fin N)) [IsFiniteMeasure ν] (S : Finset (Fin n → Fin N)) :
    ∑ w ∈ S, ν.real (Cy w) = ν.real {y | y ∘ Fin.val ∈ S} :=
  sum_measureReal_preimage_singleton S fun w _ => measurable_pi_iff.2 (by fun_prop) (measurableSet_singleton w)

variable {f : Fin N → ℂ → ℂ} {e c K m : ℝ} (S : Sys f e c K m)
include S

theorem Sys.tpi w : Tendsto (fun n => R f (pre w n) 0) atTop (𝓝 (natProj f w)) := by
  have h l := S.rl l 0 (S.nb I0)
  refine (by simp_all [natProj] : natProj f w = limUnder atTop fun n => R f (pre w n) 0) ▸ (cauchySeq_of_le_geometric c 1 S.c1 fun n => ?_).tendsto_limUnder
  rw [pre_add, R_app]
  simpa [Real.dist_eq] using S.rlip (pre w n) I0 (S.rI _ I0)

theorem Sys.pi_I w : natProj f w ∈ I :=
  isClosed_Icc.mem_of_tendsto (S.tpi w) (.of_forall fun _ => S.rI _ I0)

theorem Sys.pi_pre w n : natProj f w = R f (pre w n) (natProj f (sh n w)) :=
  tendsto_nhds_unique ((S.tpi w).comp (tendsto_add_atTop_nat n)) (((S.ra _ _ (S.pi_I _)).continuousAt.tendsto.comp (S.tpi _)).congr
    (by simp [add_comm, pre_add, R_app]))

theorem Sys.pi_close (h : ∀ t < n, w t = v t) : |natProj f w - natProj f v| ≤ c ^ n := by
  rw [S.pi_pre, S.pi_pre v n, show pre w n = pre v n by grind]
  simpa using S.rlip (pre v n) (S.pi_I _) (S.pi_I _)

theorem Sys.pi_cont : Continuous (natProj f) := by
  refine continuous_iff_continuousAt.2 fun v => Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (S.c0 (v 0)) S.c1).eventually_lt_const hη).exists
  exact (agree n v).mono fun w hw => (S.pi_close hw).trans_lt hn

/-- a common fixed point makes the attractor a point -/
theorem Sys.att (i : Fin N) (h : Fix f) : ∃ x, attractor f = {x} := by
  obtain ⟨x, h⟩ := h
  have h1 l : R f l x = x := by induction l <;> simp_all [realComp]
  have : Nonempty _ := ⟨i⟩
  exact ⟨x, range_eq_singleton_iff.2 fun w => sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (S.c0 i) S.c1) fun n => by
    simpa [h1, ← S.pi_pre] using S.rlip (pre w n) (S.pi_I (sh n w)) x.2))⟩

theorem Sys.rn l (hx : x ∈ I) : ‖deriv (comp f l) x‖ = |deriv (R f l) x| := by
  rw [(S.rQ l x (S.nb hx)).1, Complex.norm_real]
  rfl

theorem Sys.hyp (hnd : ¬ Fix f) (hesc : ESC f) : RapaportHyp fun i (x : ℝ) => (f i x).re where
  mapsTo i := S.re i
  analytic i := S.ra [i]
  deriv_pos i x hx := S.rn [i] hx ▸ norm_pos_iff.2 (S.ne [i] (S.nb hx))
  deriv_lt_one i x hx := S.rn [i] hx ▸ (S.dc [i] (S.nb hx)).2.trans_lt (by simpa using S.c1)
  no_common_fixed_point := fun ⟨x, hx, h⟩ => hnd ⟨⟨x, hx⟩, h⟩
  exp_separated := by
    obtain ⟨a, ha, h⟩ := hesc
    refine ⟨a, ha, h.mono fun n h u v huv => (h u v huv).trans_eq (iSup_congr fun x => ?_)⟩
    rw [S.rl _ _ (S.nb x.2), S.rl _ _ (S.nb x.2), ← Complex.ofReal_sub, Complex.norm_real]
    rfl

theorem Sys.nm_ge l (hx : x ∈ I) : ‖deriv (comp f l) x‖ ≤ nm f l :=
  le_sup S.e0 (S.an l).deriv hx

theorem Sys.nm_pos l : 0 < nm f l :=
  (norm_pos_iff.2 (S.ne l (S.nb I0))).trans_le (S.nm_ge l I0)

theorem Sys.nm_app u v : nm f (u ++ v) ≤ nm f u * nm f v :=
  ciSup_le fun x => by
  rw [comp_append, deriv_comp _ (S.an u _ (S.cp (S.nb x.2))).differentiableAt (S.an v _ (S.nb x.2)).differentiableAt, S.rl v x (S.nb x.2)]
  grind [ S.rI, nm_ge, norm_mul_le_of_le]

theorem Sys.press (i : Fin N) : ∃ s, (∀ t, Tendsto (pressureRatio f t) atTop (𝓝 0) ↔ t = s) ∧
    0 ≤ Real.log N + s * Real.log c := by
  have b0 := S.b i 0 S.z0
  have hL := Real.log_neg (S.m0.trans_le (b0.1.trans b0.2.1)) S.c1
  have ne n : (Finset.univ : Finset (Fin n → Fin N)).Nonempty := ⟨fun _ => i, Finset.mem_univ _⟩
  have ps t n (w : Fin n → Fin N) := Real.rpow_pos_of_pos (S.nm_pos (List.ofFn w)) t
  have hw n (w : Fin (n + 1) → Fin N) : (n + 1 : ) * Real.log m ≤ Real.log (nm f (List.ofFn w)) ∧ Real.log (nm f (List.ofFn w)) ≤ (n + 1 : ) * Real.log c := by
    rw [← Real.log_pow, ← Real.log_pow]
    have h1 := S.dc (List.ofFn w) (S.nb I0)
    rw [List.length_ofFn] at h1
    exact ⟨Real.log_le_log (pow_pos S.m0 _) (h1.1.trans (S.nm_ge _ I0)), Real.log_le_log (S.nm_pos _) (ciSup_le fun x => by simpa using (S.dc (List.ofFn w) (S.nb x.2)).2)⟩
  have hK {t t' κ } n (h : ∀ L ∈ Icc (Real.log m) (Real.log c), t * L ≤ t' * L + κ) : pressureRatio f t n ≤ pressureRatio f t' n + κ := by
    have h3 : (0 : ℝ) < (n + 1 : ) := by positivity
    have h1 := lse (κ := (n + 1 : ) * κ) (ne (n + 1)) (fun w _ => ps t _ w) (fun w _ => ps t' _ w) fun w _ => by
      have h4 := mul_le_mul_of_nonneg_left (h _ ⟨(le_div_iff₀' h3).2 (hw n w).1, (div_le_iff₀' h3).2 (hw n w).2⟩) h3.le
      rw [Real.log_rpow (S.nm_pos _), Real.log_rpow (S.nm_pos _)]
      field_simp at h4 ⊢
      linarith
    simp only [pressureRatio, divide]
    rw [div_add' _ _ _ h3.ne', div_le_div_iff_of_pos_right h3]
    simp only [pressureSum]
    linarith
  have lip t t' n : pressureRatio f t n ≤ pressureRatio f t' n + |t - t'| * -Real.log m := hK n fun L hL' => by
    nlinarith [neg_abs_le (t - t'), le_abs_self (t - t'), hL'.1, hL'.2]
  have dec {t t'} (h : t ≤ t') n : pressureRatio f t' n ≤ pressureRatio f t n + (t' - t) * Real.log c := hK n fun L hL' => by
    nlinarith [hL'.2]
  have hN := Real.log_natCast_nonneg N
  have hp0 n : pressureRatio f 0 n = Real.log N := by
    simp [pressureRatio, divide, pressureSum, (by positivity : (n + 1 : ℝ) ≠ 0)]
  have hp t n : 0 < pressureSum f t n := Finset.sum_pos (fun w _ => ps t n w) (ne n)
  have hT : 0 ≤ Real.log N / -Real.log c := div_nonneg hN (by linarith)
  have hz n : ∃ s ∈ Icc 0 (Real.log N / -Real.log c), pressureRatio f s n = 0 := by
    refine intermediate_value_Icc' hT ((Continuous.log (continuous_finsetSum _ fun w _ => Real.continuous_const_rpow (S.nm_pos _).ne') fun t => (hp t _).ne').div_const _).continuousOn ⟨(dec hT n).trans_eq ?_, hN.trans_eq (hp0 n).symm⟩
    grind
  choose s hs h0 using hz
  obtain ⟨⟨s₀, hs₀⟩, hl⟩ := ulim fun n => (⟨s n, hs n⟩ : Icc 0 (Real.log N / -Real.log c))
  have h1 : Tendsto (pressureRatio f s₀) atTop (𝓝 0) := by
    have hs : Subadditive fun n => Real.log (pressureSum f s₀ n) := fun a b => by
      rw [← Real.log_mul (hp _ a).ne' (hp _ b).ne']
      refine Real.log_le_log (by grind) ?_
      rw [pressureSum, pressureSum, pressureSum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv a b).sum_comp]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [ funext (Fin.appendEquiv_apply a b p),
        List.ofFn_fin_append, ← Real.mul_rpow (S.nm_pos _).le (S.nm_pos _).le]
      exact Real.rpow_le_rpow (S.nm_pos _).le (S.nm_app _ _) hs₀.1
    have h2 : Tendsto (pressureRatio f s₀) atTop _ := (tendsto_add_atTop_iff_nat 1).2 (hs.tendsto_lim ⟨s₀ * Real.log m, by
      rintro _ ⟨n, rfl⟩
      rcases n with _ | n
      simpa using mul_nonpos_of_nonneg_of_nonpos hs₀.1 ((Real.log_le_log S.m0 (b0.1.trans b0.2.1)).trans hL.le)
      · have := lip 0 s₀ n
        rw [hp0, zero_sub, abs_neg, abs_of_nonneg hs₀.1] at this
        change _ ≤ pressureRatio f s₀ n
        linarith⟩)
    refine tendsto_nhds_unique (h2.mono_left Nat.hyperfilter_le_atTop) (squeeze_zero_norm (a := fun n => |s₀ - s n| * -Real.log m) (fun n => abs_le.2 ?_) ?_) ▸ h2
    · have h3 := lip s₀ (s n) n
      have h4 := lip (s n) s₀ n
      grind
    simpa using (((continuous_subtype_val.tendsto _).comp hl).const_sub s₀).abs.mul_const (-Real.log m)
  have key {a b} (ha : Tendsto (pressureRatio f a) atTop (𝓝 0)) (hb : Tendsto (pressureRatio f b) atTop (𝓝 0)) : a ≤ b := by
    by_contra! h
    have := le_of_tendsto_of_tendsto' ha (hb.add_const _) (dec h.le)
    nlinarith
  exact ⟨s₀, by grind, le_of_tendsto' h1 fun n => by
    grind⟩

theorem Sys.dimEq (hM : RapaportMeasureStatement) (hS : RapaportSetStatement) (i : Fin N)
    (hnd : ¬ Fix f) (hesc : ESC f) : DimEquality f := by
  have h := S.hyp hnd hesc
  obtain ⟨s, hs, -⟩ := S.press i
  refine ⟨⟨s, hs, hS _ h (attractor f) ⟨_, fun _ => i, rfl⟩ (isCompact_range S.pi_cont) (range_subset_iff.2 S.pi_I) ?_ s
    (((hs s).2 rfl).congr fun n => ?_)⟩, fun p hp μ hμ => hM _ h p hp.1 hp.2 μ hμ.1 hμ.2.1 hμ.2.2⟩
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, _, ⟨sh 1 w, rfl⟩, (S.pi_pre w 1).symm⟩
    · rintro ⟨i, _, ⟨w, rfl⟩, rfl⟩
      exact ⟨cs i w, S.pi_pre _ 1⟩
  · simp only [pressureRatio, pressureSum, fun w (x : I) => S.rQ w x (S.nb x.2), Complex.norm_real]
    rfl

/-- bounded distortion -/
theorem Sys.dis l (hx : x ∈ I) (hy : y ∈ I) : |Real.log ‖deriv (comp f l) x‖ - Real.log ‖deriv (comp f l) y‖| ≤ K * |x - y| := by
  have := (convex_Icc _ 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K)
    (fun t ht => ((S.ra l t ht).deriv.differentiableAt.hasDerivAt.log (S.r0 l ht)).hasDerivWithinAt) (fun t ht => by
      have := S.Q_le l (S.nb ht)
      rwa [(S.rQ l t (S.nb ht)).2, Complex.norm_real] at this) hy hx
  simpa [S.rn l hx, S.rn l hy]

theorem Sys.birk s n x : ∑ k ∈ Finset.range n, potential f s (sh k x) = s * Real.log ‖deriv (comp f (pre x n)) (natProj f (sh n x))‖ := by
  induction n with
  | zero => simp [comp]
  | succ n ih =>
    have hz := S.nb (S.pi_I (sh 1 (sh n x)))
    rw [Finset.sum_range_succ, ih, (by grind : sh (n + 1) x = sh 1 (sh n x)), pre_add, comp_append, deriv_comp _ (S.an _ _ (S.cp hz)).differentiableAt (S.an _ _ hz).differentiableAt,
      norm_mul, Real.log_mul (norm_ne_zero_iff.2 (S.ne _ (S.cp hz))) (norm_ne_zero_iff.2 (S.ne _ hz)),
      show pre _ 1 = [sh n x 0] from rfl, ((S.rl _ _ hz).trans (congrArg _ (S.pi_pre _ 1).symm) : comp f [sh n x 0] _ = _), mul_add]
    rfl

theorem Sys.gib_ex (hB : BowenGibbsStatement) (i : Fin N) s : ∃ ν, IsProbabilityMeasure ν ∧ IsGibbsMeasure (potential f s) ν := by
  have m0 := S.m0
  have c1 := S.c1
  have K0 := S.K0
  have c0 := m0.trans_le ((S.b i 0 S.z0).1.trans (S.b i 0 S.z0).2.1)
  have hl j {t : ℝ} ht : Real.log m ≤ Real.log ‖deriv (f j) t‖ ∧ Real.log ‖deriv (f j) t‖ ≤ 0 :=
    have h := S.b j t (S.nb ht)
    ⟨Real.log_le_log m0 h.1, Real.log_nonpos (norm_nonneg _) (h.2.1.trans c1.le)⟩
  have hm := (hl i I0).1.trans (hl i I0).2
  have hK := div_nonneg K0 c0.le
  refine hB i.pos (potential f s) (b := |s| * (K / c - Real.log m) + 1) (by have := sub_nonneg.2 (hm.trans hK)
                                                                            positivity) c0 c1 fun k x y h => ?_
  rw [potential, potential, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (by
    rcases k with _ | k
    grind [ pi_I]
    · rw [← h 0 k.succ_pos]
      refine (S.dis [x 0] (S.pi_I _) (S.pi_I _)).trans ((mul_le_mul_of_nonneg_left (S.pi_close fun i hi => h _ (Nat.succ_lt_succ hi)) K0).trans ?_)
      have := mul_nonneg (neg_nonneg.2 hm) (pow_nonneg c0.le (k + 1))
      have h2 : K / c * c ^ (k + 1) = K * c ^ k := by grind
      linarith : |Real.log ‖ _‖ - Real.log ‖ _‖| ≤ (K / c - Real.log m) * c ^ k) (abs_nonneg s)).trans ?_
  rw [← mul_assoc]
  simp_all

theorem Sys.nm_mem l : ∃ t ∈ I, ‖deriv (comp f l) t‖ = nm f l := by
  obtain ⟨t, h⟩ := (isCompact_range ((S.an l).deriv.continuousOn.comp_continuous (f := fun x : I => (x : ℂ)) (by fun_prop)
    fun x => S.nb x.2).norm).sSup_mem (range_nonempty _)
  aesop

theorem Sys.gib (i : Fin N) (hs : Tendsto (pressureRatio f s) atTop (𝓝 0)) {ν : Measure (ℕ → Fin N)}
    [IsProbabilityMeasure ν] (h : IsGibbsMeasure (potential f s) ν) : ∃ C, ∀ n (w : Fin n → Fin N), ∀ t ∈ I,
      0 < ν.real (Cy w) ∧
      |Real.log (ν.real (Cy w)) - s * Real.log ‖deriv (comp f (List.ofFn w)) t‖| ≤ C := by
  have : Nonempty _ := ⟨i⟩
  obtain ⟨c₁, h1, c₂, h2, P, h⟩ := h
  have key n (w : Fin n → Fin N) t (ht : t ∈ I) : 0 < ν.real (Cy w) ∧
      |Real.log (ν.real (Cy w)) + P * n - s * Real.log ‖deriv (comp f (List.ofFn w)) t‖| ≤
        |Real.log c₁| + |Real.log c₂| + |s| * K := by
    obtain ⟨x, rfl⟩ := Fin.val_injective.surjective_comp_right w
    obtain ⟨h3, h4⟩ := h x n
    rw [S.birk, show {y | ∀ i < n, y i = x i} = Cy (n := n) (x ∘ Fin.val) by ext
                                                                             simp [funext_iff, Fin.forall_iff]] at h3 h4
    have h0 := (mul_pos h1 (Real.exp_pos _)).trans_le h3
    have h5 := Real.log_le_log (by positivity) h3
    have h6 := Real.log_le_log h0 h4
    rw [Real.log_mul h1.ne' (Real.exp_ne_zero _), Real.log_exp] at h5
    rw [Real.log_mul h2.ne' (Real.exp_ne_zero _), Real.log_exp] at h6
    have h7 := S.pi_I (sh n x)
    have h8 := mul_le_mul_of_nonneg_left ((S.dis (pre x n) h7 ht).trans (mul_le_of_le_one_right S.K0 (by grind))) (abs_nonneg s)
    rw [← abs_mul, mul_sub, abs_le] at h8
    change _ ∧ |_ - s * Real.log ‖deriv (comp f (pre x n)) t‖| ≤ _
    grind
  generalize |Real.log c₁| + |Real.log c₂| + |s| * K = C at key
  simp only [(by
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C))) hs
    choose t ht hw using fun w : Fin (n + 1) → Fin N => S.nm_mem (List.ofFn w)
    have hw w := hw w ▸ key _ w _ (ht w)
    have ps (w : Fin (n + 1) → Fin N) (_ : w ∈ Finset.univ) := Real.rpow_pos_of_pos (S.nm_pos (List.ofFn w)) s
    have ne : (Finset.univ : Finset (Fin (n + 1) → Fin N)).Nonempty := Finset.univ_nonempty
    have h1 := lse (κ := C + P * (n + 1 :)) ne ps (fun w _ => (hw w).1) fun _ => by
      rw [Real.log_rpow (S.nm_pos _)]
      grind
    have h2 := lse (κ := C - P * (n + 1 :)) ne (fun w _ => (hw w).1) ps fun _ => by
      rw [Real.log_rpow (S.nm_pos _)]
      grind
    rw [cyl] at h1 h2
    simp only [Finset.mem_univ, ofPred_true, probReal_univ, Real.log_one] at h1 h2
    have h8 : (0 : ℝ) < (n + 1 :) := by positivity
    rw [pressureRatio, divide, Real.norm_eq_abs, div_sub' h8.ne', abs_div, abs_of_pos h8]
    refine (div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩ : _ ≤ C) h8.le).trans_eq (by grind) <;>
      rw [pressureSum] <;> linarith : P = 0), zero_mul, add_zero] at key
  tauto
