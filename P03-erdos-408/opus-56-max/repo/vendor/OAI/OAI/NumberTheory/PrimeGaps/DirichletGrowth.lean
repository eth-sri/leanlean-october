module

public import OAI.NumberTheory.PrimeGaps.LogParameters
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.NumberTheory.LSeries.SumCoeff

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set MeasureTheory Asymptotics Complex

noncomputable def discrepancyTail (A : ℝ → ℂ) (u) (s : ℂ)  :=
  ∫ t in Ioi u, A t * t ^(-(s+1))

section
variable {A : ℝ → ℂ} {u : ℝ}

section
variable {D : ℝ} (hu : 0 < u)
include hu

lemma discrepancyTail_integrable (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  refine ((integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D).mono (hA.aestronglyMeasurable.restrict.mul ((integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

lemma discrepancyTail_norm_le (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s } (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  calc
    _ ≤ _ := by
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      rw [show -1 + -s.re = -s.re-1 by ring]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) hu]
      ring_nf

end

lemma discrepancyTail_eq_mellin (hu : 0 ≤ u) (s) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi, show Ioi u ∩ Ioi 0 = Ioi u by grind]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  ring

lemma discrepancyTail_differentiableAt {D } (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s } (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hd := mellin_differentiableAt_of_isBigO_rpow (((locallyIntegrable_const D).mono (hA.indicator measurableSet_Ioi).aestronglyMeasurable
        (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _) (show B =O[atTop] fun t => t^(-0) by
      refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
      intro t
      simpa using hb t)
    (by simpa using hs) (by
        refine isBigO_iff.mpr ⟨0,?_⟩
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
        simp [B,not_lt.mpr ht.le]) (by simp : -s.re-1 < (-s).re)
  rw [funext (discrepancyTail_eq_mellin hu.le)]
  fun_prop

end

open Finset

lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ _ := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · rw [←show q+(N-q) = N by omega, sum_range_add, hz, zero_add]
      grind

lemma char_sum_range_zero {q } [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => simp
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    calc
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

section
variable (f : ℕ → ℂ) (c : ℂ)

noncomputable def seriesDiscrepancy (t : ℝ)  :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, f n - c*t

lemma measurable_seriesDiscrepancy :
    Measurable (seriesDiscrepancy f c) := ((measurable_of_countable (fun N => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

noncomputable def regularSeries (s)  :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s

end

section
variable {f : ℕ → ℂ}

section
variable {c : ℂ} {D : ℝ}

lemma regularSeries_differentiableAt (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s } (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))

lemma regularSeries_eq_LSeries_sub
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s } (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  rw [LSeries_eq_mul_integral' f zero_le_one hs (by
      refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
      simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
      calc
        _ ≤ _ := sum_le_sum (fun n _ => hf n)
        _ ≤ _ := by simp)]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t^(-(s+1)) =
      seriesDiscrepancy f c t * t^(-(s+1)) + c*t^(-s) := by
    have ht1 : t*(t:ℂ)^(-(s+1)) = t^(-s) := by
      nth_rw 1 [←Complex.cpow_one t]
      rw [←Complex.cpow_add _ _ (show (t:ℂ) ≠ 0 by exact_mod_cast (zero_lt_one.trans ht).ne')]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    grind
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, show ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) by
        rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
        simp only [ofReal_one, one_cpow]
        grind]
  dsimp [regularSeries,discrepancyTail]
  grind

end

lemma sum_Icc_zero_eq (hf : f 0 = 0) (N) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  grind

end

lemma cpow_sub_eq_mul_intervalIntegral {N } (hN : 1 ≤ N) (s) :
    N ^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · rw [integral_cpow (.inr ⟨by simpa using hs,by
        rw [Set.uIcc_of_le hN]
        simp⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    grind

lemma regularSeries_norm_small_power {ε } (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K, 0 < K ∧ ∀ f c D,
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := ∑' n : ℕ, (n:ℝ)^(-1-ε) +2+1/ε
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ N := Nat.le_ceil B
  calc
    _ ≤ _ := by
        have hN : 1 ≤ N := (by exact_mod_cast hB.trans hBN)
        have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
        have hNP := zero_lt_one.trans_le hNR
        have hs0 : 0 < s.re := by linarith
        have hhalf : 1/2 ≤ s.re := by linarith
        have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
          (fun t ht => hb t (hNR.trans ht.le)) hs0
        have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
          rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
          exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
        have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
        rw [show regularSeries f c s = ∑ n ∈ Finset.Icc 1 N, f n*(n:ℂ)^(-s) - seriesDiscrepancy f c N * (N:ℂ)^(-s) + s*discrepancyTail (seriesDiscrepancy f c) N s - c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) by
            have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
            have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) (fun t ht => hb t ht.le) hs0
            have hp : ∀ t ∈ Set.Icc 1 (N:ℝ),
                (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
              intro t ht
              have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
              nth_rw 1 [←Complex.cpow_one (t:ℂ)]
              rw [←Complex.cpow_add _ _ ht0]
              congr 1
              ring
            have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
              intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
            have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
            have hab := show ∑ n ∈ Finset.Icc 1 N, f n * (n:ℂ)^(-s) = (∑ n ∈ Finset.Icc 1 N, f n)*(N:ℂ)^(-s) + s*∫ t in (1:ℝ)..N, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) by
                have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
                have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
                    HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) (-s *(t:ℂ)^(-(s+1))) t := by
                  rw [show -(s+1) = -s-1 by ring]
                  exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs0))
                have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using ((show ContinuousOn (fun t : ℝ => -s *(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) by
                        intro t ht
                        exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
                          (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt).integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc))
                simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
                rw [show ∫ t in Set.Ioc 1 (N:ℝ), deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, f k = -s *∫ t in (1:ℝ)..N, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) by
                    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
                    apply setIntegral_congr_fun measurableSet_Ioc
                    intro t ht
                    dsimp only
                    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf0]
                    ring] at ha
                simp only [one_cpow,one_mul,sum_Icc_zero_eq hf0,Finset.Icc_self,sum_singleton] at ha
                conv_lhs => rw [←show insert 1 (Finset.Ioc 1 N) = Finset.Icc 1 N by grind,sum_insert (by simp)]
                simp only [Nat.cast_one,one_cpow,mul_one]
                grind
            rw [show ∫ t in 1..N, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) = (∫ t in 1..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) + c*∫ t in 1..N, (t:ℂ)^(-s) by
                rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
                apply intervalIntegral.integral_congr
                intro t ht
                rw [Set.uIcc_of_le hNR] at ht
                dsimp [seriesDiscrepancy]
                grind, ←intervalIntegral.integral_Ioi_sub_Ioi hi hNR] at hab
            have hpow : N*(N:ℂ)^(-s) = N^(1-s) := by
              nth_rw 1 [←Complex.cpow_one N]
              rw [←Complex.cpow_add _ _ (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne')]
              congr 1
            have hc := cpow_sub_eq_mul_intervalIntegral hNR s
            simp only [Complex.ofReal_natCast] at hc
            dsimp [regularSeries,discrepancyTail]
            rw [hab]
            simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
            grind]
        calc
          _ ≤ _ := by
            calc
              _ ≤ _ := norm_sub_le _ _
              _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
              _ ≤ _ := by
                have htri := norm_sub_le (∑ n ∈ Finset.Icc 1 N, f n*n^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
                linarith
          _ ≤ _ := add_le_add (add_le_add (by
              calc
                _ ≤ _ := norm_sum_le _ _
                _ ≤ ∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(-1-ε)*N^(2*ε) := by
                  apply sum_le_sum
                  intro n hn
                  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                  have hnN : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
                  have hn0 := zero_lt_one.trans_le hn1
                  rw [norm_mul]
                  have hn0C : n = ((n:ℝ):ℂ) := by simp
                  rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
                  calc
                    _ ≤ _ := by
                      simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
                    _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
                    _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                      (Real.rpow_nonneg hn0.le _)
                _ = (∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
                _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.summable_nat_rpow.mpr (by linarith)).sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
                  (Real.rpow_nonneg N.cast_nonneg _)) (show ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ + ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε by
              have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
                apply (div_le_iff₀ hs0).mpr
                have hn := Real.rpow_nonneg hNP.le (-s.re)
                nlinarith [mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
              have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
                nth_rw 1 [←Real.rpow_one (N:ℝ)]
                rw [←Real.rpow_add hNP]
                apply Real.rpow_le_rpow_of_exponent_le hNR
                linarith
              calc
                _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
                  nth_rw 2 [norm_mul]
                  exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
                _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
                  nlinarith [mul_nonneg (sub_nonneg.mpr (show D+2*‖s‖*D ≤ 2*(N:ℝ) by nlinarith)) (Real.rpow_nonneg hNP.le (-s.re))]
                _ ≤ _ := by nlinarith)) (show ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε by
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
                simpa using by
                    calc
                      _ ≤ ∫ t in 1.. ↑N, t^(-1+ε) := by
                        apply intervalIntegral.norm_integral_le_of_norm_le hNR
                          (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr (by
                              rw [Set.uIcc_of_le hNR]
                              simp)))
                        rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
                        exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
                      _ = (↑N ^ε-1)/ε := by
                        rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
                        simp
                      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le))
          _ ≤ (∑' n : ℕ, (n:ℝ)^(-1-ε)) *(N:ℝ)^(2*ε) +
            2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
              gcongr
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg (show N ≤ 2*B by
          have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
          linarith) (by positivity)) (show 0 < K₀ by positivity).le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring

section
variable (f : ℕ → ℂ)

def positiveCoefficients (n)  := if n = 0 then 0 else f n

lemma positiveCoefficients_zero : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]

end

lemma positiveCoefficients_norm_le {f } (hf : ∀ n, ‖f n‖ ≤ 1) (n) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]

section
variable (f : ℕ → ℂ)

lemma sum_positiveCoefficients (N) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma LSeries_positiveCoefficients (s) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]

end

lemma discrepancy_character_bound {q } [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using by
      have hr := periodic_sum_norm_le (NeZero.pos q)
        (f := fun n => χ (n : ZMod q)) (by simp)
        (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (⌊t⌋₊ +1)
      rw [show ∑ n ∈ Finset.range (⌊t⌋₊ +1), χ (n : ZMod q) = χ 0 + ∑ n ∈ Finset.Icc 1 (⌊t⌋₊), χ n by
          rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le (⌊t⌋₊))]
          simp] at hr
      calc
        _ = ‖ χ 0 + ∑ n ∈ Finset.Icc 1 (⌊t⌋₊), χ (n : ZMod q) - χ 0‖ := by simp
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := add_le_add hr (χ.norm_le_one _)

lemma discrepancy_constant_bound {t } (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith

lemma regularSeries_character_eq {q } [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ n)
  exact (show AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} by
      apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
      intro s hs
      exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
        (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt).eqOn_of_preconnected_of_eventuallyEq (fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) (by
        filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
        rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
          (by positivity) (fun t _ => discrepancy_character_bound hχ t) hz]
        simp only [zero_div,sub_zero]
        rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]) hs

lemma regularSeries_deriv_norm_small_power {ε } (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K, 0 < K ∧ ∀ f c D,
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ _ := h f c D hf0 hf hc hD hb z (hre z hdist.le)
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 (by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hε2.ne']
      intro z hz
      exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
        have := hre z (Metric.mem_closedBall.mp hz)
        linarith)).differentiableWithinAt) hbnd
  grind
