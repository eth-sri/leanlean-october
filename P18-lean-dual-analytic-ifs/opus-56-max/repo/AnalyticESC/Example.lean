import AnalyticESC.Dimension

noncomputable section
namespace Challenge
open Set Metric MeasureTheory Filter Topology

theorem ex_d i : deriv (exampleMaps i) = fun z => (![2, 2, 1] i + ![0, 1, 1] i * z) / 16 := by
  ext z
  fin_cases i <;> simp (disch := fun_prop) [exampleMaps, deriv_fun_add] <;> ring

theorem ex_q i z : Q (exampleMaps i) z = ![0, 1, 1] i / (![2, 2, 1] i + ![0, 1, 1] i * z) := by
  rw [Q, logDeriv_apply, ex_d]
  simp
  field_simp

theorem ex_r i (x : ℝ) : (exampleMaps i x).re = ![x / 8, x / 8 + x ^ 2 / 32, x / 16 + x ^ 2 / 32 + 29 / 32] i := by
  fin_cases i <;> simp [exampleMaps, ← Complex.ofReal_pow]

theorem ex_b i (h : r ≤ z.re) (h0 : r ≤ 0) (h1 : 0 < 1 + r) : (1 + r) / 16 ≤ ‖deriv (exampleMaps i) z‖ ∧
    ‖deriv (exampleMaps i) z‖ ≤ (2 + ‖z‖) / 16 ∧ ‖Q (exampleMaps i) z‖ ≤ 1 / (1 + r) := by
  have h2 : 1 + r ≤ ‖![2, 2, 1] i + ![0, 1, 1] i * z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    fin_cases i <;> simp <;> linarith
  have h3 : ‖![2, 2, 1] i + ![0, 1, 1] i * z‖ ≤ 2 + ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    fin_cases i <;> simp
  rw [ex_q, ex_d, norm_div, norm_div, Complex.norm_ofNat]
  refine ⟨by gcongr, by gcongr, div_le_div₀ zero_le_one ?_ h1 h2⟩
  fin_cases i <;> simp

theorem exS : Sys exampleMaps (1 / 2) (1 / 4) (8 / 3) (1 / 32) where
  e0 := by norm_num
  m0 := by norm_num
  c1 := by norm_num
  K0 := by norm_num
  d i := by fin_cases i <;> simp only [exampleMaps] <;> simp <;> fun_prop
  im i x _ := by fin_cases i <;> simp [exampleMaps, ← Complex.ofReal_pow]
  re i x := fun ⟨h0, h1⟩ => by
    rw [ex_r]
    fin_cases i <;> constructor <;> simp <;> nlinarith
  b i z := fun ⟨x, hx, hz⟩ => by
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hz)
    have h2 := norm_le_norm_sub_add z x
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1] at h2
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    have h := ex_b (z := z) (r := -1 / 2) i (by grind) (by norm_num) (by norm_num)
    grind

theorem ex_sesc : SESC exampleMaps :=
  exS.sesc' fun v w => exS.critH (c' := 3 / 16) (B := 16 / 13) fun i x hx => by
    have h := ex_b (z := x) i (by simp_all) le_rfl (by norm_num)
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1] at h
    grind (by norm_num) fun i j hij => ⟨0, by
      rw [ex_q, ex_q]
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num⟩

theorem ex_fix : ¬ Fix exampleMaps :=
  fun ⟨x, h⟩ => by
  have h0 := h 0
  have h2 := h 2
  simp [ex_r] at h0 h2
  grind

theorem audit_example_dim (hM : RapaportMeasureStatement) (hS : RapaportSetStatement) :
    ∃ s : ℝ,
      (∀ t, Tendsto (pressureRatio exampleMaps t) atTop (𝓝 0) ↔
        t = s) ∧
      s < 1 ∧ dimH (attractor exampleMaps) = ENNReal.ofReal s ∧
      ∀ p : Fin 3 → ℝ, IsProbVec p → ∀ μ : Measure ℝ, IsSelfConformal exampleMaps p μ →
        ∀ hχ : lyapunov exampleMaps p μ ≠ 0,
        entropy p < lyapunov exampleMaps p μ ∧
        ∀ᵐ x ∂μ, Tendsto (fun r : Scale => logRatio (μ.real (closedBall x r)) r) scaleZero
          (𝓝 (divide (entropy p) (lyapunov exampleMaps p μ) hχ)) := by
  obtain ⟨c, hc, h⟩ := ex_sesc
  obtain ⟨⟨s, hs, hd⟩, hm⟩ := exS.dimEq hM hS 0 ex_fix ⟨c, hc, .of_forall h⟩
  obtain ⟨s', hs', h1⟩ := exS.press 0
  obtain rfl := (hs s').1 ((hs' s').2 rfl)
  have hl4 : Real.log (1 / 4) < -Real.log 3 := by
    rw [← Real.log_inv]
    bound
  have hl3 : 0 < Real.log 3 := by positivity
  have hs1 : s' < 1 := by nlinarith
  refine ⟨s', hs, hs1, by grind, fun p hp μ hμ hχ => ?_⟩
  have := hμ.1
  have hI i : ∫ x, Real.log |deriv (fun y : ℝ => (exampleMaps i y).re) x| ∂μ ≤ Real.log (1 / 4) := by
    have hb : ∀ᵐ x ∂μ, Real.log (1 / 32) ≤ Real.log |deriv (fun y : ℝ => (exampleMaps i y).re) x| ∧
        Real.log |deriv (fun y : ℝ => (exampleMaps i y).re) x| ≤ Real.log (1 / 4) := by
      filter_upwards [hμ.2.1] with x hx
      have h1 := exS.dc [i] (exS.nb hx)
      rw [exS.rn [i] hx] at h1
      simp only [List.length_singleton, pow_one] at h1
      exact ⟨Real.log_le_log (by norm_num) h1.1, Real.log_le_log (h1.1.trans_lt' (by norm_num)) h1.2⟩
    simpa using integral_mono_ae (Integrable.of_mem_Icc _ _ (measurable_deriv _).abs.log.aemeasurable hb) (integrable_const _) (hb.mono fun x hx => hx.2)
  obtain ⟨hH, h0⟩ : entropy p < lyapunov exampleMaps p μ ∧ 0 < lyapunov exampleMaps p μ := by
    have hsum := hp.2
    have h1 i := mul_le_mul_of_nonneg_left (hI i) (hp.1 i).le
    have h2 i := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (1 / 4) - Real.log (p i))) (hp.1 i).le
    have h3 i : p i * Real.exp (Real.log (1 / 4) - Real.log (p i)) = 1 / 4 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (hp.1 i)]
      field_simp [(hp.1 i).ne']
    simp only [h3] at h2
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b0 := h2 0
    have b1 := h2 1
    have b2 := h2 2
    rw [entropy, lyapunov]
    simp only [Fin.sum_univ_three] at hsum ⊢
    constructor <;> nlinarith
  refine ⟨hH, ?_⟩
  have := hm p hp μ hμ hχ
  rwa [min_eq_right (show divide _ _ hχ ≤ 1 from (div_le_one h0).2 hH.le)] at this

/-- `π` near `0` -/
theorem ex_pi n (x : ℕ → Fin 3) : if ∀ k < n, x k ≠ 2 then natProj exampleMaps x * (1 + natProj exampleMaps x) ≤ 2 * (1 / 8) ^ n else
    29 / 4 * (1 / 8) ^ n ≤ natProj exampleMaps x := by
  induction n generalizing x with
  | zero => have := exS.pi_I x
            norm_num
            nlinarith [this.1, this.2]
  | succ n ih =>
    have h1 : natProj exampleMaps x = (exampleMaps _ (natProj exampleMaps _)).re := exS.pi_pre x 1
    have ⟨h2, h3⟩ := exS.pi_I (sh 1 x)
    have hp : (1 / 8 : ℝ) ^ n ≤ 1 := by bound
    have ih := ih (sh 1 x)
    simp only [h1, pow_succ, Nat.forall_lt_succ_left, ex_r]
    generalize natProj exampleMaps (sh 1 x) = y at *
    generalize (1 / 8 : ℝ) ^ n = p at *
    generalize x 0 = i
    have h6 : y ^ 2 ≤ y := by nlinarith
    have h7 : 0 ≤ y ^ 2 := by positivity
    have h8 : (y / 8 + y ^ 2 / 32) ^ 2 ≤ y ^ 2 * (25 / 1024) := by nlinarith
    fin_cases i <;> simp <;> grind

theorem ex0 (l : List (Fin 3)) (h : ∀ i ∈ l, i ≠ 2) : comp exampleMaps l 0 = 0 ∧ deriv (comp exampleMaps l) 0 = (1 / 8) ^ l.length := by
  induction l with
  | nil => simp [comp]
  | cons i l ih =>
    simp at h
    have h3 : exampleMaps i 0 = 0 ∧ deriv (exampleMaps i) 0 = 1 / 8 := by
      rw [ex_d]
      fin_cases i <;> simp_all [exampleMaps] <;> norm_num
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨(congrArg _ h1).trans h3.1, (deriv_comp _ (exS.d i _ (exS.cp exS.z0)).differentiableAt (exS.an l _ exS.z0).differentiableAt).trans ?_⟩
    grind

theorem ex_Z {ν : Measure (ℕ → Fin 3)} [IsProbabilityMeasure ν] (hs : Tendsto (pressureRatio exampleMaps s) atTop (𝓝 0))
    (h : IsGibbsMeasure (potential exampleMaps s) ν) : ∃ C, ∀ n : ℕ, 0 < ν.real {y | ∀ i < n, y i ≠ 2} ∧
      |Real.log (ν.real {y | ∀ i < n, y i ≠ 2}) - n * ((s - 1 / 3) * Real.log (1 / 8))| ≤ C := by
  obtain ⟨C, h⟩ := exS.gib 0 hs h
  refine ⟨C, fun n => ?_⟩
  let Z : Finset (Fin n → Fin 3) := Fintype.piFinset fun _ => {2}ᶜ
  have hZ : ν.real {y | ∀ i < n, y i ≠ 2} = ∑ w ∈ Z, ν.real (Cy w) := by
    rw [cyl]
    simp [Z, Fin.forall_iff]
  have hw w (hw : w ∈ Z) : 0 < ν.real (Cy w) ∧ |Real.log (ν.real (Cy w)) - Real.log (((1 / 8) ^ n) ^ s)| ≤ C := by
    have h1 := h n w 0 I0
    rw [Complex.ofReal_zero, (ex0 _ (by aesop)).2, List.length_ofFn] at h1
    rw [Real.log_rpow (by positivity)]
    simp_all
  have ne : Z.Nonempty := ⟨0, by aesop⟩
  have h1 := lse ne (b := fun _ => ((1 / 8 ) ^ n) ^ s) (κ := C) (fun w h => (hw w h).1) fun _ _ => by positivity fun h => by grind
  have h2 := lse ne (a := fun _ => ((1 / 8 ) ^ n) ^ s) (κ := C) fun _ _ => by positivity (fun w h => (hw w h).1) fun h => by grind
  have h8 : Real.log (∑ w ∈ Z, ((1 / 8 ) ^ n) ^ s) = n * ((s - 1 / 3) * Real.log (1 / 8)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity), Real.log_pow, (by
    rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num : Real.log (1 / 8) = -(3 * Real.log 2))]
    simp [Z, Finset.card_compl]
    ring
  exact ⟨hZ ▸ Finset.sum_pos (by grind) ne, by grind⟩

/-- mass of balls at `0` -/
theorem ex_ball {ν : Measure (ℕ → Fin 3)} [IsProbabilityMeasure ν] (hs : Tendsto (pressureRatio exampleMaps s) atTop (𝓝 0))
    (h : IsGibbsMeasure (potential exampleMaps s) ν) : ∃ C, ∀ r, 0 < r → r < 1 → ∀ B,
      {y | natProj exampleMaps y < r} ⊆ B → B ⊆ {y | natProj exampleMaps y ≤ r} →
      0 < ν.real B ∧ |Real.log (ν.real B) - (s - 1 / 3) * Real.log r| ≤ C := by
  obtain ⟨C, hC⟩ := ex_Z hs h
  refine ⟨C + 3 * |(s - 1 / 3) * Real.log (1 / 8)|, fun r h0 h1 B hB hB' => ?_⟩
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one h0 h1.le (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  obtain ⟨h2, h3⟩ := hC (n + 2)
  obtain ⟨-, h5⟩ := hC n
  have a1 : ν.real {y | ∀ i < n + 2, y i ≠ 2} ≤ ν.real B := measureReal_mono fun y (hy : ∀ i < n + 2, y i ≠ 2) => hB (by
    have := ex_pi (n + 2) y
    rw [ite_eq_left hy, pow_add] at this
    rw [pow_succ] at hn
    simp
    nlinarith)
  have a3 := h2.trans_le a1
  have b1 := Real.log_le_log h2 a1
  have b2 := Real.log_le_log a3 (measureReal_mono fun y => by
    have := ex_pi n y
    grind : ν.real B ≤ ν.real {y | ∀ i < n, y i ≠ 2})
  have c1 := Real.log_lt_log (by positivity) hn
  have c2 := Real.log_le_log h0 hn'
  have hl : Real.log (1 / 8) < 0 := Real.log_neg (by norm_num) (by norm_num)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, Real.log r = ρ * _ := ⟨_, (div_mul_cancel₀ _ hl.ne).symm⟩
  rw [Real.log_pow, hρ, mul_lt_mul_right_of_neg hl] at c1
  rw [Real.log_pow, hρ, mul_le_mul_right_of_neg hl] at c2
  rw [hρ]
  generalize Real.log _ = t at *
  have d1 : |(s - 1 / 3) * t * (ρ - n)| ≤ |(s - 1 / 3) * t| := by
    grind [abs_le, abs_nonneg, mul_le_of_le_one_right]
  rw [abs_le] at h3 h5 d1
  exact ⟨a3, abs_le.2 ⟨by grind [neg_abs_le], by linarith⟩⟩

theorem ex_lim {u : ℝ → ℝ} {d C : ℝ} (h : ∀ r, 0 < r → r < 1 → |u r - d * Real.log r| ≤ C) :
    Tendsto (fun r : Scale => logRatio (Real.exp (u r)) r) scaleZero (𝓝 d) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun r => ?_) (tendsto_const_nhds.div_atTop (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_comap)) : Tendsto (fun r : Scale => C / |Real.log r|) scaleZero _))
  rw [logRatio, divide, Real.log_exp, Real.norm_eq_abs, div_sub' (Real.log_neg r.2.1 r.2.2).ne, abs_div]
  gcongr
  grind

instance : scaleZero.NeBot := comap_neBot fun _ ht =>
  let ⟨r, h, h'⟩ := Filter.nonempty_of_mem (inter_mem ht (Ioo_mem_nhdsGT one_pos)); ⟨⟨r, h'⟩, h⟩

theorem audit_example_localDim (hB : BowenGibbsStatement) :
    ∃ s : ℝ,
      (∀ t, Tendsto (pressureRatio exampleMaps t) atTop (𝓝 0) ↔
        t = s) ∧
      (∃ ν : Measure (ℕ → Fin 3), IsProbabilityMeasure ν ∧
        IsGibbsMeasure (potential exampleMaps s) ν) ∧
      ∀ ν : Measure (ℕ → Fin 3), IsProbabilityMeasure ν →
        IsGibbsMeasure (potential exampleMaps s) ν →
        Tendsto (fun r : Scale => logRatio ((ν.map (natProj exampleMaps)).real (closedBall 0 r)) r)
          scaleZero (𝓝 (s - 1 / 3)) := by
  obtain ⟨s, hs, -⟩ := exS.press 0
  refine ⟨s, hs, exS.gib_ex hB 0 s, fun ν hν h => ?_⟩
  obtain ⟨C, hC⟩ := ex_ball ((hs s).2 rfl) h
  have hb r h0 h1 := hC r h0 h1 (natProj exampleMaps ⁻¹' closedBall 0 r) fun y hy => by simpa [abs_of_nonneg (exS.pi_I y).1] using hy.le
    fun y => by simpa [abs_of_nonneg (exS.pi_I y).1]
  refine (ex_lim fun r h0 h1 => (hb r h0 h1).2).congr fun r => ?_
  rw [map_measureReal_apply exS.pi_cont.measurable measurableSet_closedBall, Real.exp_log (hb r r.2.1 r.2.2).1]

theorem audit_example_lq (hB : BowenGibbsStatement) :
    ∃ s : ℝ,
      (∀ t, Tendsto (pressureRatio exampleMaps t) atTop (𝓝 0) ↔
        t = s) ∧
      ∀ ν : Measure (ℕ → Fin 3), IsProbabilityMeasure ν →
        IsGibbsMeasure (potential exampleMaps s) ν → ∀ q > 1, ∀ hq : q - 1 ≠ 0,
        lqDim (ν.map (natProj exampleMaps)) q hq ≤ divide q (q - 1) hq * (s - 1 / 3) ∧
        (3 * s < q → lqDim (ν.map (natProj exampleMaps)) q hq < s) := by
  obtain ⟨s, hs, -⟩ := exS.press 0
  refine ⟨s, hs, fun ν hν h q hq1 hq => ?_⟩
  obtain ⟨C, hC⟩ := ex_ball ((hs s).2 rfl) h
  have hb r h0 h1 := hC r h0 h1 {y | natProj exampleMaps y < r} subset_rfl fun _ => le_of_lt (α := ℝ)
  have hq0 : 0 < q := by linarith
  have hl := ex_lim (u := fun r => q * Real.log (ν.real {y | natProj exampleMaps y < r})) (d := q * (s - 1 / 3)) (C := q * C) fun h1 => by
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos hq0]
    simp_all
  have hlog (r : Scale) : q * Real.log (ν.real {y | natProj exampleMaps y < r}) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq0.le (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have hle (r : Scale) : logRatio (∑' k : ℤ, (ν.map (natProj exampleMaps)).real (Ico (k * r) ((k + 1) * r)) ^ q) r ≤
      logRatio (Real.exp (q * Real.log (ν.real {y | natProj exampleMaps y < r}))) r := by
    refine div_le_div_of_nonpos_of_le (Real.log_neg r.2.1 r.2.2).le ?_
    rw [Real.log_exp]
    by_cases hS : Summable fun k : ℤ => (ν.map (natProj exampleMaps)).real (Ico (k * r) ((k + 1) * r)) ^ q
    · have h1 := (hb r r.2.1 r.2.2).1
      rw [← Real.log_rpow h1]
      refine Real.log_le_log (by positivity) (le_trans ?_ (hS.le_tsum 0 fun _ _ => by positivity))
      rw [map_measureReal_apply exS.pi_cont.measurable measurableSet_Ico]
      exact Real.rpow_le_rpow h1.le (measureReal_mono fun y hy => by simpa using ⟨(exS.pi_I y).1, hy⟩) hq0.le
    · rw [tsum_eq_zero_of_not_summable hS, Real.log_zero]
      aesop
  have hL : lqDim (ν.map (natProj exampleMaps)) q hq ≤ divide q _ hq * (s - 1 / 3) := by
    rw [lqDim, divide, divide, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (Real.sSup_le (fun a ha => ge_of_tendsto hl (Eventually.mono ha fun r h => h.trans (hle r))) (ge_of_tendsto' hl fun r =>
    div_nonneg_of_nonpos ((Real.log_exp _).trans_le (hlog r)) (Real.log_neg r.2.1 r.2.2).le)) (by linarith)
  refine ⟨hL, fun h3 => hL.trans_lt ?_⟩
  rw [divide, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  linarith
