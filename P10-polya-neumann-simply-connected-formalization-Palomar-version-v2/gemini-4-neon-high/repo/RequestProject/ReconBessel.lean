module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Second-order linear ODEs: uniqueness and a Rellich-type decay lemma
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace PolyaNeumann

/-- Uniqueness for a second-order linear ODE with bounded coefficients. -/
theorem ode2_unique {a b : ℝ} {p q : ℝ → ℂ} {P Q : ℝ} (hp : ∀ r ∈ Ioo a b, ‖p r‖ ≤ P)
    (hq : ∀ r ∈ Ioo a b, ‖q r‖ ≤ Q) {y y' : ℝ → ℂ}
    (hy : ∀ r ∈ Ioo a b, HasDerivAt y (y' r) r)
    (hy' : ∀ r ∈ Ioo a b, HasDerivAt y' (-(p r * y' r) - q r * y r) r) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (h0 : y r₀ = 0) (h1 : y' r₀ = 0) : ∀ r ∈ Ioo a b, y r = 0 := by
  set V : ℝ → ℂ × ℂ → ℂ × ℂ := fun r z => (z.2, -(p r * z.2) - q r * z.1)
  set K : ℝ≥0 := ⟨1 + |P| + |Q|, by positivity⟩
  have hV : ∀ r ∈ Ioo a b, LipschitzOnWith K (V r) univ := fun r hr =>
    (LipschitzWith.of_dist_le_mul fun z w => by
      have hP : ‖p r‖ ≤ |P| := (hp r hr).trans (le_abs_self _)
      have hQ : ‖q r‖ ≤ |Q| := (hq r hr).trans (le_abs_self _)
      rw [dist_eq_norm, dist_eq_norm, show V r z - V r w = (z.2 - w.2, -(p r * (z.2 - w.2)) - q r * (z.1 - w.1)) by simp only [V, Prod.mk_sub_mk]; congr 1; ring, Prod.norm_def]
      have h1 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := by rw [← Prod.fst_sub]; exact norm_fst_le _
      have h2 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := by rw [← Prod.snd_sub]; exact norm_snd_le _
      rw [show (K : ℝ) = 1 + |P| + |Q| from rfl]
      refine max_le (by nlinarith [abs_nonneg P, abs_nonneg Q, norm_nonneg (z - w)]) ((norm_sub_le _ _).trans ?_)
      rw [norm_neg, norm_mul, norm_mul]
      nlinarith [mul_le_mul hP h2 (norm_nonneg _) (abs_nonneg _), mul_le_mul hQ h1 (norm_nonneg _) (abs_nonneg _), abs_nonneg P, abs_nonneg Q, norm_nonneg (z - w)]).lipschitzOnWith
  have heq := ODE_solution_unique_of_mem_Ioo (f := fun r => (y r, y' r)) (g := fun _ => (0, 0)) (s := fun _ => univ) hV hr₀
    (fun r hr => ⟨(hy r hr).prodMk (hy' r hr), mem_univ _⟩)
    (fun r _ => ⟨by convert hasDerivAt_const (𝕜 := ℝ) r ((0 : ℂ), (0 : ℂ)) using 1; simp [V], mem_univ _⟩) (by simp [h0, h1])
  intro r hr; exact (Prod.mk.injEq .. ▸ heq hr).1

/-- The Rellich lemma for Bessel's equation `m'' + m'/r + (E - c/r²) m = 0`: a solution on
`(R, ∞)` with `∫ r |m|² dr < ∞` vanishes identically. -/
theorem bessel_rellich {E c R : ℝ} (hE : 0 < E) (hR : 0 < R) {m m' : ℝ → ℂ}
    (hm : ∀ r ∈ Ioi R, HasDerivAt m (m' r) r)
    (hm' : ∀ r ∈ Ioi R, HasDerivAt m' (-(m' r / r) - ((E - c / r ^ 2 : ℝ) : ℂ) * m r) r)
    (hint : IntegrableOn (fun r => r * ‖m r‖ ^ 2) (Ioi R)) : ∀ r ∈ Ioi R, m r = 0 := by
  -- Reduce to `w = √r * m` satisfying `w'' + (E - c'/r²) w = 0` with `c' = c - 1/4`
  set c' : ℝ := c - 1 / 4
  set w : ℝ → ℂ := fun r => (Real.sqrt r : ℂ) * m r
  set w' : ℝ → ℂ := fun r => ((1 / (2 * Real.sqrt r) : ℝ) : ℂ) * m r + (Real.sqrt r : ℂ) * m' r
  have hsq_d (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => (Real.sqrt r : ℂ)) ((1 / (2 * Real.sqrt r) : ℝ) : ℂ) r :=
    (Real.hasDerivAt_sqrt hr.ne').ofReal_comp
  have hw (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt w (w' r) r := (hsq_d r (hR.trans hr)).mul (hm r hr)
  have hw' (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt w' (-(((E - c' / r ^ 2 : ℝ) : ℂ) * w r)) r := by
    have hr0 : 0 < r := hR.trans hr; have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hisq : HasDerivAt (fun r => ((1 / (2 * Real.sqrt r) : ℝ) : ℂ)) ((-(1 / (4 * Real.sqrt r ^ 3)) : ℝ) : ℂ) r := by
      convert (((Real.hasDerivAt_sqrt hr0.ne').const_mul 2).inv (by positivity)).ofReal_comp using 1
      · funext _; simp [one_div]
      · congr 1; have := Real.sq_sqrt hr0.le; field_simp; norm_num
    convert (hisq.mul (hm r hr)).add ((hsq_d r hr0).mul (hm' r hr)) using 1
    have hsC : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hssC : (Real.sqrt r : ℂ) ^ 2 = r := by exact_mod_cast Real.sq_sqrt hr0.le
    dsimp only [w, c']; push_cast; field_simp; rw [show (r : ℂ) = (Real.sqrt r : ℂ) ^ 2 from hssC.symm]; ring
  have hintw : IntegrableOn (fun r => ‖w r‖ ^ 2) (Ioi R) :=
    hint.congr_fun (fun r hr => by simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt (hR.trans hr).le]) measurableSet_Ioi
  -- Rellich energy argument on `[r1, ∞)`
  set q : ℝ → ℝ := fun r => E - c' / r ^ 2; set q' : ℝ → ℝ := fun r => 2 * c' / r ^ 3
  set N : ℝ → ℝ := fun r => ‖w r‖ ^ 2; set D : ℝ → ℝ := fun r => ‖w' r‖ ^ 2
  set W : ℝ → ℝ := fun r => D r + q r * N r; set P : ℝ → ℝ := fun r => inner ℝ (w r) (w' r)
  set f : ℝ → ℝ := fun r => q' r * N r; set r1 : ℝ := R + 1 + 4 * |c'| / E
  have hc4 : 0 ≤ 4 * |c'| / E := by positivity
  have hr1R : R < r1 := by linarith
  have hr1 : 1 ≤ r1 := by linarith
  have hr1pos : 0 < r1 := by linarith
  have hcs (r : ℝ) (hr : r1 ≤ r) : 4 * |c'| ≤ E * r ^ 2 := by
    have h1 : 4 * |c'| ≤ r * E := (div_le_iff₀ hE).mp (by linarith)
    have h2 : r ≤ r ^ 2 := by nlinarith
    nlinarith
  have hmem (r : ℝ) (hr : r1 ≤ r) : r ∈ Ioi R := lt_of_lt_of_le hr1R hr
  have hq_d (r : ℝ) (hr : 0 < r) : HasDerivAt q (q' r) r := by
    convert (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul (-c')).const_add E using 1
    · funext _; simp only [q, Pi.inv_apply]; ring
    · dsimp only [q']; field_simp; ring
  have hN_d (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt N (2 * P r) r := (hw r hr).norm_sq
  have hqsm (r : ℝ) : -(((E - c' / r ^ 2 : ℝ) : ℂ) * w r) = -(q r) • w r := by rw [Complex.real_smul]; dsimp only [q]; push_cast; ring
  have hD_d (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt D (-(2 * q r * P r)) r := by
    convert (hw' r hr).norm_sq using 1; rw [hqsm, real_inner_smul_right, real_inner_comm]; ring
  have hW_d (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt W (f r) r := by
    convert (hD_d r hr).add ((hq_d r (hR.trans hr)).mul (hN_d r hr)) using 1; dsimp only [f]; ring
  have hP_d (r : ℝ) (hr : r ∈ Ioi R) : HasDerivAt P (D r - q r * N r) r := by
    convert (hw r hr).inner ℝ (hw' r hr) using 1
    rw [hqsm, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; dsimp only [D, N]; ring
  have hNc : ContinuousOn N (Ioi R) := fun r hr => (hN_d r hr).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Ioi R) := fun r hr => (hD_d r hr).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Ioi R) := fun r hr => (hq_d r (hR.trans hr)).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Ioi R) := (show ContinuousOn q' (Ioi R) from fun r hr => (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 (hR.trans hr).ne')).continuousWithinAt).mul hNc
  have hq_lo (r : ℝ) (hr : r1 ≤ r) : E / 2 ≤ q r := by
    have hr2 : 0 < r ^ 2 := by nlinarith
    have : c' / r ^ 2 ≤ E / 4 := (div_le_iff₀ hr2).mpr (by nlinarith [hcs r hr, le_abs_self c'])
    dsimp only [q]; linarith
  have hq_hi (r : ℝ) (hr : r1 ≤ r) : q r ≤ 2 * E := by
    have hr2 : 0 < r ^ 2 := by nlinarith
    have : -(E / 4) ≤ c' / r ^ 2 := (le_div_iff₀ hr2).mpr (by nlinarith [hcs r hr, neg_abs_le c'])
    dsimp only [q]; linarith
  have hN0 (r : ℝ) : 0 ≤ N r := by positivity
  have hD0 (r : ℝ) : 0 ≤ D r := by positivity
  have hW0 (r : ℝ) (hr : r1 ≤ r) : 0 ≤ W r := by dsimp only [W]; nlinarith [hq_lo r hr, hN0 r, hD0 r]
  have hNW (r : ℝ) (hr : r1 ≤ r) : N r ≤ 2 / E * W r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hE]; dsimp only [W]; nlinarith [hq_lo r hr, hN0 r, hD0 r]
  have hNi : IntegrableOn N (Ioi r1) := hintw.mono_set (Ioi_subset_Ioi hr1R.le)
  have hfi : IntegrableOn f (Ioi r1) := (hNi.const_mul (2 * |c'|)).mono' ((hfc.mono (Ioi_subset_Ioi hr1R.le)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => by
      have hr' : 1 ≤ r := hr1.trans hr.le
      simp only [f, q', Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (hN0 r), abs_of_pos (by positivity : (0 : ℝ) < r ^ 3), abs_two]
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hr')) (hN0 r)))
  have hW_ftc (r : ℝ) (hr : r1 ≤ r) : W r = W r1 + ∫ t in r1..r, f t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W) (f' := f) (a := r1) (b := r)
      (fun x hx => by rw [uIcc_of_le hr] at hx; exact hW_d x (hmem x hx.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (hfi.mono_set Ioc_subset_Ioi_self))
    linarith
  set B : ℝ := W r1 + ∫ t in Ioi r1, ‖f t‖
  have hB0 : 0 ≤ B := by linarith [hW0 r1 le_rfl, show 0 ≤ ∫ t in Ioi r1, ‖f t‖ from integral_nonneg fun _ => norm_nonneg _]
  have hWB (r : ℝ) (hr : r1 ≤ r) : W r ≤ B := by
    rw [hW_ftc r hr]
    have h1 := intervalIntegral.integral_mono_on hr ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (hfi.mono_set Ioc_subset_Ioi_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr ((show IntegrableOn (fun t => ‖f t‖) (Ioi r1) volume from hfi.norm).mono_set Ioc_subset_Ioi_self)) fun _ _ => Real.le_norm_self _
    have h2 : ∫ t in r1..r, ‖f t‖ ≤ ∫ t in Ioi r1, ‖f t‖ := by
      rw [intervalIntegral.integral_of_le hr]; exact setIntegral_mono_set hfi.norm (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall Ioc_subset_Ioi_self)
    linarith
  set PB : ℝ := (2 / E + 1) * B
  have hPB (r : ℝ) (hr : r1 ≤ r) : |P r| ≤ PB := by
    have h1 : |P r| ≤ N r + D r := (abs_real_inner_le_norm _ _).trans (by dsimp only [N, D]; nlinarith [sq_nonneg (‖w r‖ - ‖w' r‖), norm_nonneg (w r), norm_nonneg (w' r)])
    have hDW : D r ≤ W r := by dsimp only [W]; nlinarith [hq_lo r hr, hN0 r]
    have h6 := mul_le_mul_of_nonneg_left (hWB r hr) (div_pos two_pos hE).le
    dsimp only [PB]; nlinarith [hNW r hr, hWB r hr]
  have hDi : IntegrableOn D (Ioi r1) := integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * PB + 2 * E * ∫ t in Ioi r1, N t) r1 (b := fun i : ℕ => r1 + i)
    (fun i => ((hDc.mono fun t ht => hmem t ht.1).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
    (tendsto_atTop_add_const_left _ r1 tendsto_natCast_atTop_atTop) (Eventually.of_forall fun i => by
      set b := r1 + (i : ℝ); have hb : r1 ≤ b := by simp [b]
      have hsub : ∀ t ∈ Icc r1 b, t ∈ Ioi R := fun t ht => hmem t ht.1
      have hiD : IntervalIntegrable D volume r1 b := (hDc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hb
      have hiqN : IntervalIntegrable (fun t => q t * N t) volume r1 b := ((hqc.mul hNc).mono hsub).intervalIntegrable_of_Icc (μ := volume) hb
      have hP_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => D t - q t * N t) (fun x hx => hP_d x (hsub x (by rwa [uIcc_of_le hb] at hx))) (hiD.sub hiqN)
      rw [intervalIntegral.integral_sub hiD hiqN] at hP_ftc
      have h3 : ∫ t in r1..b, q t * N t ≤ 2 * E * ∫ t in Ioi r1, N t :=
        (intervalIntegral.integral_mono_on hb hiqN (((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hNi.mono_set Ioc_subset_Ioi_self)).const_mul _)
          fun t ht => mul_le_mul_of_nonneg_right (hq_hi t ht.1) (hN0 t)).trans
          (by rw [intervalIntegral.integral_const_mul]; gcongr; rw [intervalIntegral.integral_of_le hb]
              exact setIntegral_mono_set hNi (Eventually.of_forall hN0) (Eventually.of_forall Ioc_subset_Ioi_self))
      rw [show (∫ t in r1..b, ‖D t‖) = ∫ t in r1..b, D t by congr 1; funext t; exact Real.norm_of_nonneg (hD0 t)]
      linarith [(abs_le.mp (hPB b hb)).1, (abs_le.mp (hPB b hb)).2, (abs_le.mp (hPB r1 le_rfl)).1, (abs_le.mp (hPB r1 le_rfl)).2])
  have hWi : IntegrableOn W (Ioi r1) := hDi.add ((hNi.const_mul (2 * E)).mono'
    (((hqc.mul hNc).mono (Ioi_subset_Ioi hr1R.le)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hq_lo r hr.le]) (hN0 r))]
      exact mul_le_mul_of_nonneg_right (hq_hi r hr.le) (hN0 r))))
  set L : ℝ := W r1 + ∫ t in Ioi r1, f t
  have hWlim : Tendsto W atTop (𝓝 L) :=
    ((intervalIntegral_tendsto_integral_Ioi r1 hfi tendsto_id).const_add (W r1)).congr'
      (by filter_upwards [eventually_ge_atTop r1] with r hr; rw [hW_ftc r hr]; rfl)
  have hL0 : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne (ge_of_tendsto hWlim (by filter_upwards [eventually_ge_atTop r1] with r hr using hW0 r hr)) (Ne.symm hne)
    obtain ⟨r2, hr2⟩ := eventually_atTop.mp (hWlim.eventually (lt_mem_nhds (half_lt_self hLpos)))
    have hc : IntegrableOn (fun _ : ℝ => L / 2) (Ioi (max r1 r2)) :=
      (hWi.mono_set (Ioi_subset_Ioi (le_max_left _ _))).mono' aestronglyMeasurable_const
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact (hr2 r ((le_max_right _ _).trans hr.le)).le))
    rw [integrableOn_const_iff] at hc; rcases hc with h | h <;> simp at h; linarith
  have htail (s : ℝ) (hs : r1 ≤ s) : W s ≤ ∫ t in Ioi s, ‖f t‖ := by
    have hsp : ∫ t in Ioi r1, f t = (∫ t in r1..s, f t) + ∫ t in Ioi s, f t := by
      rw [intervalIntegral.integral_of_le hs, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hfi.mono_set Ioc_subset_Ioi_self) (hfi.mono_set (Ioi_subset_Ioi hs)), Ioc_union_Ioi_eq_Ioi hs]
    rw [show W s = -∫ t in Ioi s, f t by linarith [hW_ftc s hs, show W r1 + ∫ t in Ioi r1, f t = 0 from hL0]]
    exact (neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
  have hiter (k : ℕ) : ∀ s, r1 ≤ s → W s ≤ B / 2 ^ k := by
    induction k with
    | zero => intro s hs; simpa using hWB s hs
    | succ k ih =>
      intro s hs; have hs0 : 0 < s := lt_of_lt_of_le hr1pos hs
      set K : ℝ := 4 * |c'| * B / (E * 2 ^ k)
      have h5 : ∫ t in Ioi s, ‖f t‖ ≤ ∫ t in Ioi s, K * t ^ (-3 : ℝ) :=
        setIntegral_mono_on (hfi.mono_set (Ioi_subset_Ioi hs)).norm ((integrableOn_Ioi_rpow_of_lt (by norm_num) hs0).const_mul K) measurableSet_Ioi fun t ht => by
          have ht1 : r1 ≤ t := hs.trans ht.le; have ht0 : 0 < t := hs0.trans ht
          rw [show t ^ (-3 : ℝ) = (t ^ 3)⁻¹ by rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
          have hft : ‖f t‖ ≤ 2 * |c'| / t ^ 3 * N t := by
            simp only [f, q', Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (hN0 t), abs_of_pos (pow_pos ht0 3), abs_two]; exact le_rfl
          calc ‖f t‖ ≤ 2 * |c'| / t ^ 3 * (2 / E * (B / 2 ^ k)) :=
                hft.trans (mul_le_mul_of_nonneg_left ((hNW t ht1).trans (mul_le_mul_of_nonneg_left (ih t ht1) (by positivity))) (by positivity))
            _ = K * (t ^ 3)⁻¹ := by dsimp only [K]; field_simp; ring
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs0] at h5
      have hs2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
      have h6 : K * (-s ^ (-3 + 1 : ℝ) / (-3 + 1)) ≤ B / 2 ^ (k + 1) := by
        rw [show -s ^ (-3 + 1 : ℝ) / (-3 + 1) = s ^ (-2 : ℝ) / 2 by norm_num,
          show K * (s ^ (-2 : ℝ) / 2) = 4 * |c'| / (E * s ^ 2) * (B / 2 ^ (k + 1)) by rw [hs2]; dsimp only [K]; field_simp; ring]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (hcs s hs))
      linarith [htail s hs]
  have hW1 : W r1 = 0 := le_antisymm (ge_of_tendsto' (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun k => hiter k r1 le_rfl) (hW0 r1 le_rfl)
  have hq1 := hq_lo r1 le_rfl
  have hD1 : D r1 = 0 := by dsimp only [W] at hW1; nlinarith [hD0 r1, hN0 r1]
  have hN1 : N r1 = 0 := by dsimp only [W] at hW1; nlinarith [hD0 r1, hN0 r1]
  have hw0 : ∀ r ∈ Ioi R, w r = 0 := fun r hr =>
    ode2_unique (a := R) (b := max r r1 + 1) (p := fun _ => 0) (q := fun t => ((E - c' / t ^ 2 : ℝ) : ℂ)) (P := 0) (Q := E + |c'| / R ^ 2)
      (fun _ _ => by simp) (fun t ht => by
        have ht0 : 0 < t := hR.trans ht.1
        rw [Complex.norm_real, Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
        rw [abs_of_pos hE, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
        linarith [div_le_div_of_nonneg_left (abs_nonneg c') (by positivity : (0 : ℝ) < R ^ 2) (pow_le_pow_left₀ hR.le ht.1.le 2)])
      (fun t ht => hw t ht.1) (fun t ht => by convert hw' t ht.1 using 1; ring)
      (r₀ := r1) ⟨hr1R, by linarith [le_max_right r r1]⟩ (by simpa [N] using hN1) (by simpa [D] using hD1) r ⟨hr, by linarith [le_max_left r r1]⟩
  intro r hr
  exact (mul_eq_zero.mp (hw0 r hr)).resolve_left (by exact_mod_cast (Real.sqrt_pos.mpr (hR.trans hr)).ne')

end PolyaNeumann
