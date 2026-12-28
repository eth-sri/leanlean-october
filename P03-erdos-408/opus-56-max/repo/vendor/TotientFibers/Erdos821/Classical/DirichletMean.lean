module

public import OAI.NumberTheory.TwoPoint.ShortIntervals.MRTMeanSquare
public import Erdos821.Blueprint.Classical
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Order.CompletePartialOrder

/-! Dirichlet-polynomial mean squares from §1 of the source paper. -/

@[expose] public section

open MeasureTheory

namespace Erdos821.Classical

noncomputable section

/-- Mellin phase used in the analytic blueprint. -/
def mellin (n : ℕ) (t : ℝ)  := Complex.exp (Complex.I * t * Real.log n)

section
variable (s : Finset ℕ) (c : ℕ → ℂ)

/-- A finite Dirichlet polynomial. -/
def dp (t)  :=
  ∑ n ∈ s, c n * mellin n t

/-- The coefficient square norm on a finite support. -/
def sqNorm  := ∑ n ∈ s, ‖c n‖ ^ 2

end

/-- Copy of the architect's `MeanSquares` contract, bridged below. -/
def MeanSquares  :=
  ∃ K, 0 < K ∧ ∀ Y a lo hi, lo ≤ hi →
    ∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2 ≤
      K * (hi - lo + Y * Real.log (2 * Y)) * sqNorm (Finset.Icc 1 Y) a ∧
    ∀ E, (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) →
      (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) →
      ∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2 ≤
        K * (hi - lo + 1 + Y * Real.log (2 * Y)) * Real.log (2 * Y) ^ 2 *
          sqNorm (Finset.Icc 1 Y) a

lemma ioc_zero_eq_icc_one (Y) : Finset.Ioc 0 Y = Finset.Icc 1 Y := by
  grind

section
variable (n : ℕ) (x : ℝ)

lemma mellin_add (y) :
    mellin n (x + y) = mellin n x * mellin n y := by
  unfold mellin
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma mellin_norm : ‖mellin n x‖ = 1 := by
  rw [show mellin n x = Complex.exp ((x * Real.log n : ℝ) * Complex.I) by
      unfold mellin
      congr 1
      push_cast
      ring]
  exact Complex.norm_exp_ofReal_mul_I _

end

lemma intervalIntegral_symmetric_reflect (T) (f : ℝ → ℝ) :
    ∫ t : ℝ in -T..T, f (-t) = ∫ t : ℝ in -T..T, f t := by
  simp

lemma mrt_negative_phase_eq_dp (n : ℕ) (t) :
    Complex.exp ((-Real.log (n : ℝ) * t : ℝ) * Complex.I) = mellin n (-t) := by
  unfold mellin
  congr 1
  push_cast
  ring

section
variable (Y : ℕ) (a : ℕ → ℂ)

lemma mrtExponentialPolynomial_eq_dp (t) :
    OAI.TwoPointCorrelations.mrtExponentialPolynomial (Finset.Ioc 0 Y) a
        (fun n => -Real.log n) t = dp (Finset.Icc 1 Y) a (-t) := by
  unfold OAI.TwoPointCorrelations.mrtExponentialPolynomial dp
  grind [ioc_zero_eq_icc_one, mrt_negative_phase_eq_dp]

lemma symmetric_mean_square {T } (hT : 0 < T) :
    ∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2 ≤
      8 * Real.exp 1 * (T + Y) * sqNorm (Finset.Icc 1 Y) a := by
  have hm := show ∫ t in -T..T, ‖OAI.TwoPointCorrelations.mrtExponentialPolynomial (Finset.Ioc 0 Y) a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 ≤ 8 * Real.exp 1 * (T + (Y : ℝ)) * ∑ n ∈ Finset.Ioc 0 Y, ‖a n‖ ^ 2 by
      calc
        _ ≤ _ :=
          OAI.TwoPointCorrelations.mrt_unweighted_mean_square_le _ _ _ hT
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (OAI.TwoPointCorrelations.mrt_weighted_mean_square_of_rows _ _ _ hT (by
              intro m hm
              convert show ∑ n ∈ Finset.Ioc 0 Y, 2 * T / (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) ≤ 8 * (T + (Y : ℝ)) by
                  let R := Y / T
                  have hterm (n : ℕ) (hn : n ∈ Finset.Ioc 0 Y) :
                      2 * T / (1 + T ^ 2 * (Real.log m - Real.log n) ^ 2) ≤
                      2 * T * (1 + (Nat.dist n m / R) ^ 2)⁻¹ := by
                    have hgap := show (Nat.dist n m : ℝ) / (Y : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| by
                        have hm' := Finset.mem_Ioc.mp hn
                        have hn' := Finset.mem_Ioc.mp hm
                        have hm0 : (0 : ℝ) < n := by exact_mod_cast hm'.1
                        have hn0 : (0 : ℝ) < m := by exact_mod_cast hn'.1
                        rcases le_total n m with h | h
                        · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
                            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast h)))]
                          exact OAI.TwoPointCorrelations.mrt_log_gap hm0 (by exact_mod_cast h) (by exact_mod_cast hn'.2)
                        · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
                            abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast h)))]
                          exact OAI.TwoPointCorrelations.mrt_log_gap hn0 (by exact_mod_cast h) (by exact_mod_cast hm'.2)
                    rw [abs_sub_comm] at hgap
                    have hsq : (Nat.dist n m / Y) ^ 2 ≤
                        (Real.log m - Real.log n) ^ 2 := by
                      simpa  using pow_le_pow_left₀ (by positivity) hgap 2
                    rw [show (Nat.dist n m / R) ^ 2 = T ^ 2 * (Nat.dist n m / Y) ^ 2 by grind, div_eq_mul_inv]
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    apply inv_anti₀ (by positivity)
                    gcongr
                  calc
                    _ ≤ _ :=
                      Finset.sum_le_sum hterm
                    _ = _ :=
                      (Finset.mul_sum _ _ _).symm
                    _ ≤ 2 * T * (1 + 2 * (2 * R + 1)) := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      have hd := OAI.TwoPointCorrelations.mrt_nat_distance_sum (fun k => (1 + (k / R) ^ 2)⁻¹)
                        (fun _ => by positivity) hm
                      exact (show ∑ n ∈ Finset.Ioc 0 Y, (1 + ((Nat.dist n m : ℝ) / R) ^ 2)⁻¹ ≤ 1 + 2 * ∑ k ∈ Finset.Ioc 0 Y, (1 + (k / R) ^ 2)⁻¹ by grind).trans (add_le_add le_rfl
                        (mul_le_mul_of_nonneg_left (OAI.TwoPointCorrelations.mrt_quadratic_gap_sum (div_pos (by exact_mod_cast (Finset.mem_Ioc.mp hm).1.trans_le (Finset.mem_Ioc.mp hm).2) hT) Y)
                          (by norm_num)))
                    _ ≤ _ := by
                      have hc : T * (Y / T) = Y := mul_div_cancel₀ _ hT.ne'
                      nlinarith using 1
              ring))
            (Real.exp_pos _).le
        _ = _ := by ring
  rw [show ∫ t : ℝ in -T..T, ‖OAI.TwoPointCorrelations.mrtExponentialPolynomial (Finset.Ioc 0 Y) a (fun n => -Real.log n) t‖ ^ 2 = ∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2 by grind [mrtExponentialPolynomial_eq_dp, intervalIntegral_symmetric_reflect]] at hm
  simpa only [sqNorm, ioc_zero_eq_icc_one] using hm

end

lemma dp_hasDerivAt (s) (a) (x) :
    HasDerivAt (fun t => dp s a t)
      (dp s (fun n => a n * (Complex.I * Real.log n)) x) x := by
  change HasDerivAt (fun t => ∑ n ∈ s, a n * mellin n t)
    (∑ n ∈ s, a n * (Complex.I * Real.log n) * mellin n x) x
  simpa only [mul_assoc] using
    HasDerivAt.fun_sum (fun n _ => (show HasDerivAt (fun t => mellin n t) (Complex.I * Real.log n * mellin n x) x by
        convert (((hasDerivAt_id x).ofReal_comp).const_mul
              (Complex.I * Real.log n)).cexp using 1
        · ext t
          simp [mellin]
          ring_nf
        · simp [mellin]
          ring_nf).const_mul (a n))

lemma half_lt_log_two_mul_nat {Y : ℕ} (hY : Y ≠ 0) :
    (1 / 2 : ℝ) < Real.log (2 * Y) := by
  have hYone : 1 ≤ (Y : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hY
  apply (show 1 / 2 < Real.log 2 by linarith [Real.log_two_gt_d9]).trans_le
  apply Real.log_le_log (by norm_num)
  nlinarith

/-- Translation of a symmetric mean-square estimate to an arbitrary
interval; the coefficient phases introduced by translation preserve `sqNorm`. -/
lemma continuous_of_symmetric_mean (Y : ℕ) (a : ℕ → ℂ) (lo hi : ℝ)
    (hlohi : lo ≤ hi)
    (hsym : ∀ (b : ℕ → ℂ) (T : ℝ), 0 < T →
      (∫ t : ℝ in -T..T, ‖dp (Finset.Icc 1 Y) b t‖ ^ 2) ≤
        8 * Real.exp 1 * (T + Y) * sqNorm (Finset.Icc 1 Y) b) :
    (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) *
        sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, dp, sqNorm]
  by_cases hI : lo = hi
  · subst hi
    have hlog : 0 ≤ Real.log (2 * Y) := by
      linarith [half_lt_log_two_mul_nat hY]
    have hS : 0 ≤ sqNorm (Finset.Icc 1 Y) a :=
      Finset.sum_nonneg fun n hn => sq_nonneg _
    simp only [intervalIntegral.integral_same, sub_self, zero_add]
    positivity
  have hlt : lo < hi := by
    grind
  let T : ℝ := (hi - lo) / 2
  let mid : ℝ := (lo + hi) / 2
  let s := Finset.Icc 1 Y
  let b : ℕ → ℂ := fun n => a n * mellin n mid
  have hleft : mid - T = lo := by ring
  have hright : mid + T = hi := by ring
  have hdp : ∀ x, dp s a (x + mid) = dp s b x := by
    intro x
    simpa [b, add_comm] using (by
        unfold dp
        apply Finset.sum_congr rfl
        intro n hn
        rw [mellin_add]
        ring)
  have htranslate :
      (∫ t : ℝ in lo..hi, ‖dp s a t‖ ^ 2) =
        (∫ x : ℝ in -T..T, ‖dp s b x‖ ^ 2) := by
    calc
      _ = ∫ x : ℝ in (-T) + mid..T + mid, ‖dp s a x‖ ^ 2 := by
        grind
      _ = _ :=
        (intervalIntegral.integral_comp_add_right (fun x => ‖dp s a x‖ ^ 2) mid).symm
      _ = _ := by
        grind
  have hS : 0 ≤ sqNorm s a := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hLhalf := half_lt_log_two_mul_nat hY
  have hYbound : (Y : ℝ) ≤ 2 * (Y : ℝ) * Real.log (2 * Y) := by
    nlinarith
  have htime : T + Y ≤ 2 * (hi - lo + Y * Real.log (2 * Y)) := by
    linarith
  have hm := hsym b T (by positivity)
  rw [show sqNorm s b = sqNorm s a by simpa [b] using (by
      unfold sqNorm
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul, mellin_norm, mul_one])] at hm
  have hscale : 8 * Real.exp 1 * (T + Y) * sqNorm s a ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) * sqNorm s a := by
    calc
      _ ≤ 8 * Real.exp 1 * (2 * (hi - lo + Y * Real.log (2 * Y))) *
            sqNorm s a := by
        gcongr
      _ = _ := by ring
  linarith

/-- The one-dimensional Sobolev inequality on a unit interval. -/
lemma local_sampling (F G : ℝ → ℂ) (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (t) :
    ‖F t‖ ^ 2 ≤ ∫ x in t..t + 1, 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (hF x).continuousAt)
  let U : ℝ → ℝ := fun x => ‖F x‖ ^ 2
  let B : ℝ → ℝ := fun x => ‖F x‖ ^ 2 + ‖G x‖ ^ 2
  have huc : Continuous U := hc.norm.pow 2
  have hbc : Continuous B := by fun_prop
  have hb0 : ∀ x, 0 ≤ B x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hud : ∀ x, DifferentiableAt ℝ U x := fun x => (hF x).norm_sq.differentiableAt
  have hp (x : ℝ) (hx : x ∈ Set.Icc t (t + 1)) :
      U t ≤ U x + ∫ z in t..t + 1, B z := by
    have hd := norm_sub_le_integral_of_norm_deriv_le_of_le hx.1 huc.continuousOn
      (fun z hz => (hud z).differentiableWithinAt)
      (Filter.Eventually.of_forall (fun z _ => (show ∀ x, ‖deriv U x‖ ≤ B x by
          intro x
          rw [(hF x).norm_sq.deriv, norm_mul]
          norm_num only [Real.norm_ofNat]
          dsimp only [B]
          nlinarith [sq_nonneg (‖F x‖ - ‖G x‖), norm_inner_le_norm (𝕜 := ℝ) (F x) (G x)]) z)) (hbc.intervalIntegrable t x)
    have hm := intervalIntegral.integral_mono_interval («μ» := volume) (le_refl t) hx.1 hx.2
      (Filter.Eventually.of_forall hb0) (hbc.intervalIntegrable t (t + 1))
    rw [Real.norm_eq_abs] at hd
    grind
  have hh := intervalIntegral.integral_mono_on («μ» := volume) (by linarith : t ≤ t + 1)
    intervalIntegrable_const
    (huc.intervalIntegrable t (t + 1) |>.add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_add (huc.intervalIntegrable t (t + 1))
    intervalIntegrable_const] at hh
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
  have he : ∫ x in t..t + 1, 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 =
      (∫ x in t..t + 1, U x) + ∫ x in t..t + 1, B x := by
    rw [← intervalIntegral.integral_add (huc.intervalIntegrable t (t + 1))
      (hbc.intervalIntegrable t (t + 1))]
    grind
  linarith

/-- The discrete estimate follows from the continuous bound on the interval
extended by one unit, together with the derivative energy bound. -/
lemma discrete_of_interval_mean (C : ℝ) (hC : 0 < C) (Y : ℕ) (a : ℕ → ℂ)
    (hmean : ∀ (b : ℕ → ℂ) (lo hi : ℝ), lo ≤ hi →
      (∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) b t‖ ^ 2) ≤
        C * (hi - lo + Y * Real.log (2 * Y)) * sqNorm (Finset.Icc 1 Y) b)
    (lo hi : ℝ) (hlohi : lo ≤ hi) (E : Finset ℝ)
    (hE : ∀ t ∈ E, lo ≤ t ∧ t ≤ hi)
    (hsep : ∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) :
    (∑ t ∈ E, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2) ≤
      9 * C * (hi - lo + 1 + Y * Real.log (2 * Y)) * Real.log (2 * Y) ^ 2 *
        sqNorm (Finset.Icc 1 Y) a := by
  by_cases hY : Y = 0
  · simp [hY, dp, sqNorm]
  have hYone : 1 ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
  have hLhalf : (1 / 2) < Real.log (2 * (Y : ℝ)) := by
    apply (show (1 / 2) < Real.log 2 by linarith [Real.log_two_gt_d9]).trans_le
    apply Real.log_le_log (by norm_num)
    nlinarith
  let s := Finset.Icc 1 Y
  let b : ℕ → ℂ := fun n => a n * (Complex.I * Real.log n)
  let F : ℝ → ℂ := dp s a
  let G : ℝ → ℂ := dp s b
  let M : ℝ := hi - lo + 1 + Y * Real.log (2 * Y)
  let L : ℝ := Real.log (2 * Y)
  have hM : 0 ≤ M := by
    positivity
  have hFderiv := dp_hasDerivAt s a
  have hGcont := show Continuous (fun t => dp s (fun n => a n * (Complex.I * Real.log n)) t) by
      unfold dp mellin
      fun_prop
  have hsample :
      (∑ t ∈ E, ‖F t‖ ^ 2) ≤
        ∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2 :=
    by
        classical
        let Q : ℝ → ℝ := fun x => 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2
        have hfc : Continuous F := continuous_iff_continuousAt.mpr
          (fun x => (hFderiv x).continuousAt)
        have hqc : Continuous Q := by fun_prop
        have hqd : Set.Pairwise (↑E) (fun t u : ℝ =>
            Disjoint (Set.Ioc t (t + 1)) (Set.Ioc u (u + 1))) := by
          intro t ht u hu htu
          apply Set.disjoint_left.mpr
          intro x hx hy
          have hb := hsep t ht u hu htu
          have hlt : |t - u| < 1 := abs_lt.mpr
            ⟨by grind, by grind⟩
          linarith
        calc
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro t ht
            simpa only [intervalIntegral.integral_of_le (by linarith : t ≤ t + 1)] using
              local_sampling F G hFderiv hGcont t
          _ = ∫ x in ⋃ t ∈ E, Set.Ioc t (t + 1), Q x := by
            exact (integral_biUnion_finset E (fun _ _ => measurableSet_Ioc) hqd
              (fun t _ => hqc.integrableOn_Ioc)).symm
          _ ≤ _ := setIntegral_mono_set hqc.integrableOn_Icc
            (Filter.Eventually.of_forall (fun x => by positivity))
            (show (⋃ t ∈ E, Set.Ioc t (t + 1)) ⊆ Set.Icc lo (hi + 1) by
                intro x hx
                obtain ⟨t, htE, htx⟩ := Set.mem_iUnion₂.mp hx
                grind).eventuallyLE
  have hFc : Continuous (fun x => ‖F x‖ ^ 2) := (continuous_iff_continuousAt.mpr
        (fun x => (hFderiv x).continuousAt)).norm.pow 2
  have hGc : Continuous (fun x => ‖G x‖ ^ 2) := hGcont.norm.pow 2
  have hFset :
      (∫ x in Set.Icc lo (hi + 1), ‖F x‖ ^ 2) =
        (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) := by
    calc
      _ = _ :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = _ :=
        (intervalIntegral.integral_of_le (by linarith)).symm
  have hGset :
      (∫ x in Set.Icc lo (hi + 1), ‖G x‖ ^ 2) =
        (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := by
    calc
      _ = _ :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = _ :=
        (intervalIntegral.integral_of_le (by linarith)).symm
  have henergy :
      (∫ x in Set.Icc lo (hi + 1), 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2) =
        2 * (∫ x : ℝ in lo..hi + 1, ‖F x‖ ^ 2) +
          (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) := by
    calc
      _ = _ := by
        rw [MeasureTheory.integral_add (hFc.integrableOn_Icc.const_mul 2) hGc.integrableOn_Icc, MeasureTheory.integral_const_mul]
      _ = _ := by grind
  have hmeanF := hmean a lo (hi + 1) (by linarith)
  have hmeanG := hmean b lo (hi + 1) (by linarith)
  rw [show (hi + 1 - lo) + Y * Real.log (2 * Y) = M by ring] at hmeanF hmeanG
  have hGbound' :
      (∫ x : ℝ in lo..hi + 1, ‖G x‖ ^ 2) ≤ C * M * L ^ 2 * sqNorm s a := by
    calc
      _ ≤ _ := (by omega)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by simpa [s, b, L] using (show sqNorm (Finset.Icc 1 Y) (fun n => a n * (Complex.I * Real.log n)) ≤ Real.log (2 * Y) ^ 2 * sqNorm (Finset.Icc 1 Y) a by
            by_cases hY : Y = 0
            · simp [hY, sqNorm]
            have hYone : 1 ≤ (Y : ℝ) := by
              exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
            simp only [sqNorm]
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro n hn
            have hn' := Finset.mem_Icc.mp hn
            have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'.1
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow]
            nlinarith [pow_le_pow_left₀ (abs_nonneg _) (show |Real.log n| ≤ Real.log (2 * Y) by
                rw [abs_of_nonneg (Real.log_nonneg hn1)]
                calc
                  Real.log (n : ℝ) ≤ Real.log (Y : ℝ) :=
                    Real.log_le_log (by positivity) (by exact_mod_cast hn'.2)
                  _ ≤ _ :=
                    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hY) (by nlinarith)) 2])) (mul_nonneg hC.le hM)
      _ = _ := by ring
  have hLsq : (1 / 2) ^ 2 ≤ L ^ 2 :=
    by gcongr
  have hscale : C * M * (2 + L ^ 2) * sqNorm s a ≤
      9 * C * M * L ^ 2 * sqNorm s a := by
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (show 2 + L ^ 2 ≤ 9 * L ^ 2 by linarith) (mul_nonneg hC.le hM)) (show 0 ≤ sqNorm s a from Finset.sum_nonneg fun n hn => sq_nonneg _)
      _ = _ := by ring
  grind

lemma continuous_mean_square_bound (Y) (a) (lo hi)
    (hlohi : lo ≤ hi) :
    ∫ t : ℝ in lo..hi, ‖dp (Finset.Icc 1 Y) a t‖ ^ 2 ≤
      16 * Real.exp 1 * (hi - lo + Y * Real.log (2 * Y)) *
        sqNorm (Finset.Icc 1 Y) a :=
  by grind [continuous_of_symmetric_mean, symmetric_mean_square]

theorem blueprint_meanSquares : Erdos821.Blueprint.MeanSquares := show MeanSquares by
    let C : ℝ := 16 * Real.exp 1
    have hC : 0 < C := by positivity
    refine ⟨9 * C, by positivity, ?_⟩
    intro Y a lo hi hlohi
    constructor
    · have hlog : 0 ≤ Real.log (2 * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · linarith [half_lt_log_two_mul_nat hY]
      have hS : 0 ≤ sqNorm (Finset.Icc 1 Y) a :=
        Finset.sum_nonneg fun n hn => sq_nonneg _
      have hFactor : C ≤ 9 * C := by nlinarith
      exact (continuous_mean_square_bound Y a lo hi hlohi).trans (by
          have hCX : C * (hi - lo + Y * Real.log (2 * Y)) ≤
              9 * C * (hi - lo + Y * Real.log (2 * Y)) :=
            by gcongr
          gcongr)
    grind [discrete_of_interval_mean, continuous_mean_square_bound]
