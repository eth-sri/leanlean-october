module

public import Erdos821.P5.FourierArcTask
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.Star.Real

public section

open MeasureTheory

open scoped Classical

namespace Erdos821.P5FourierArcProof

open Erdos821.P5Core Blueprint.Analytic

lemma integral_e_int (q : ℤ) :
    ∫ θ in (0 : ℝ)..1, e (θ * q) = if q = 0 then 1 else 0 := by
  by_cases hq : q = 0
  · subst q
    simp [Blueprint.Analytic.e]
  · rw [show (fun θ : ℝ => e (θ * (q : ℝ))) =
        fun θ : ℝ => Complex.exp (2 * Real.pi * (q : ℝ) * Complex.I * θ) by
          funext θ
          simp only [Blueprint.Analytic.e]
          congr 1
          push_cast
          ring, integral_exp_mul_complex (by
        exact mul_ne_zero (by exact_mod_cast by positivity) Complex.I_ne_zero)]
    simp [hq, show Complex.exp (2 * Real.pi * q * Complex.I) = 1 by
        rw [show 2 * Real.pi * q * Complex.I = q * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I q]

lemma e_add (x y) : e (x + y) = e x * e y := by
  simp only [Blueprint.Analytic.e]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma star_e (x) : star (e x) = e (-x) := by
  simp only [Blueprint.Analytic.e]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.star_exp]
  simp

@[fun_prop] lemma continuous_e : Continuous e := by
  unfold Blueprint.Analytic.e
  fun_prop

@[fun_prop] lemma continuous_integerAdditivePolynomial (s : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (integerAdditivePolynomial s a) := by
  unfold integerAdditivePolynomial
  fun_prop

lemma e_mul3 (x y z) : e x * e y * e z = e (x + y + z) := by
  grind [e_add]

lemma shift_correlation_proof (s t) (a b) (d : ℤ) :
    (∑ n ∈ s, ∑ m ∈ t, if m = n + d then star (a n) * b m else 0) =
      ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) := by
  symm
  calc
    _ =
      _ := by
        apply intervalIntegral.integral_congr
        intro θ _hθ
        exact show star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) = ∑ n ∈ s, ∑ m ∈ t, star (a n) * b m * e (θ * ((m - n - d : ℤ) : ℝ)) by
            simp only [integerAdditivePolynomial, star_sum, star_mul, star_e]
            rw [Finset.sum_mul_sum]
            simp_rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro n _hn
            apply Finset.sum_congr rfl
            intro m _hm
            calc
              _ = star (a n) * b m * (e (-θ * n) * e (θ * m) * e (-θ * d)) := by ring_nf
              _ = _ := by
                rw [e_mul3]
                congr 1
                push_cast
                ring_nf
    _ = ∑ n ∈ s, ∑ m ∈ t,
          star (a n) * b m *
            ∫ θ in 0..1, e (θ * (m - n - d : ℤ)) := by
        have hout : ∀ n ∈ s, IntervalIntegrable
            (fun θ => ∑ m ∈ t,
              star (a n) * b m * e (θ * (m - n - d : ℤ))) volume 0 1 := by
          intro n _hn
          apply Continuous.intervalIntegrable
          fun_prop
        rw [intervalIntegral.integral_finsetSum hout]
        apply Finset.sum_congr rfl
        intro n _hn
        have hin : ∀ m ∈ t, IntervalIntegrable
            (fun θ => star (a n) * b m * e (θ * (m - n - d : ℤ))) volume 0 1 := by
          intro m _hm
          apply Continuous.intervalIntegrable
          fun_prop
        rw [intervalIntegral.integral_finsetSum hin]
        simp
    _ = ∑ n ∈ s, ∑ m ∈ t,
          if m = n + d then star (a n) * b m else 0 := by
        apply Finset.sum_congr rfl
        intro n _hn
        apply Finset.sum_congr rfl
        intro m _hm
        rw [integral_e_int]
        grind

lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_eq_norm_sq z

lemma sum_re_star_mul_self (s) (a : ℤ → ℂ) :
    (∑ n ∈ s, star (a n) * a n).re = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
      simp only [Finset.sum_insert hn, Complex.add_re, re_star_mul_self]
      grind

lemma integral_mul_le_sqrt_mul_sqrt {α } [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (A B)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hIntA : ∫ x, f x ^ 2 ∂μ ≤ A)
    (hIntB : ∫ x, g x ^ 2 ∂μ ≤ B) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt A * Real.sqrt B := by
  let I : ℝ := ∫ x, f x * g x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg (fun x => mul_nonneg (hf0 x) (hg0 x))
  have hquad : ∀ t : ℝ, 0 ≤ t → 2 * t * I ≤ A + t ^ 2 * B := by
    intro t _ht
    have hnonneg : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ :=
      by positivity
    have hexp : (fun x => (f x - t * g x) ^ 2) =
        fun x => f x ^ 2 - 2 * t * (f x * g x) + t ^ 2 * g x ^ 2 := by
      funext x
      ring
    have hInt1 : Integrable (fun x => 2 * t * (f x * g x)) μ := by fun_prop
    rw [hexp, integral_add (show Integrable (fun x => f x ^ 2 - 2 * t * (f x * g x)) μ from hf2.sub hInt1) (show Integrable (fun x => t ^ 2 * g x ^ 2) μ by fun_prop), integral_sub hf2 hInt1,
      integral_const_mul, integral_const_mul] at hnonneg
    nlinarith
  calc
    I = _ := (Real.sqrt_sq hI0).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by
        by_cases hBpos : B = 0
        · subst hBpos
          have hIzero : I = 0 := by
            by_contra hIne
            have hcancel : 2 * ((A + 1) / I) * I = 2 * A + 2 := by
              grind
            linarith [hquad ((A + 1) / I) (div_nonneg (by linarith) hI0)]
          nlinarith
        · have hleft : B * (2 * (I / B) * I) = 2 * I ^ 2 := by
            grind
          have hright : B * (A + (I / B) ^ 2 * B) = A * B + I ^ 2 := by
            grind
          linarith [mul_le_mul_of_nonneg_left (hquad (I / B) (div_nonneg hI0 hB)) hB])
    _ = _ := Real.sqrt_mul hA B

lemma arc_local_cs (F G : ℝ → ℂ) (c Δ B E)
    (hF : Continuous F) (hG : Continuous G)
    (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hIntB : ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 ≤ B)
    (hIntE : ∫ θ in (c - Δ).. c + Δ, ‖F θ‖ ^ 2 ≤ E) :
    ∫ θ in Set.Ioc 0 1,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ ≤
        Real.sqrt E * Real.sqrt B := by
  let S : Set ℝ := Set.Icc (c - Δ) (c + Δ)
  have hS : MeasurableSet S := measurableSet_Icc
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let f : ℝ → ℝ := S.indicator (fun x => ‖F x‖)
  let g : ℝ → ℝ := fun x => ‖G x‖
  have hF2_cont : Continuous (fun x => ‖F x‖ ^ 2) := by fun_prop
  have hG2_cont : Continuous (fun x => ‖G x‖ ^ 2) := by fun_prop
  have hFG_cont : Continuous (fun x => ‖F x‖ * ‖G x‖) := by fun_prop
  have hF2_ind_int := (integrable_indicator_iff hS).2 (show IntegrableOn (fun x => ‖F x‖ ^ 2) S volume from hF2_cont.integrableOn_Icc)
  have hf2_eq : (fun x => f x ^ 2) = S.indicator (fun x => ‖F x‖ ^ 2) := by
    funext x
    exact show S.indicator (fun x => ‖F x‖) x ^ 2 = S.indicator (fun x => ‖F x‖ ^ 2) x by by_cases hθ : x ∈ S <;> simp [hθ]
  have hfg_eq : (fun x => f x * g x) = S.indicator (fun x => ‖F x‖ * ‖G x‖) := by
    funext x
    exact show S.indicator (fun x => ‖F x‖) x * ‖G x‖ = S.indicator (fun x => ‖F x‖ * ‖G x‖) x by by_cases hθ : x ∈ S <;> simp [hθ]
  have hcs := integral_mul_le_sqrt_mul_sqrt μ f g E B hE hB (Set.indicator_nonneg (fun _ _ => norm_nonneg _)) (by grind) (by
      rw [hf2_eq]
      exact hF2_ind_int.integrableOn) hG2_cont.integrableOn_Ioc (by
      rw [hfg_eq]
      exact hFG_cont.integrableOn_Ioc.indicator hS) (by
      calc
        ∫ x, f x ^ 2 ∂μ = ∫ x in Set.Ioc 0 1, S.indicator (fun y => ‖F y‖ ^ 2) x := by
          grind
        _ ≤ _ := by
          refine setIntegral_le_integral hF2_ind_int ?_
          filter_upwards with x
          exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
        _ = _ := integral_indicator hS
        _ = ∫ x in Set.Ioc (c - Δ) (c + Δ), ‖F x‖ ^ 2 := by
          dsimp [S]
          exact MeasureTheory.integral_Icc_eq_integral_Ioc
        _ = ∫ x in (c - Δ).. c + Δ, ‖F x‖ ^ 2 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
        _ ≤ E := hIntE) (by
      have hle : (0 : ℝ) ≤ 1 := by norm_num
      simpa [μ, g, intervalIntegral.integral_of_le hle] using hIntB)
  grind

end Erdos821.P5FourierArcProof

namespace Erdos821.P5Core

theorem FourierArcTask_proof : FourierArcTask :=
  ⟨Erdos821.P5FourierArcProof.shift_correlation_proof, by
        intro s a
        let P := integerAdditivePolynomial s a
        have hshift := Erdos821.P5FourierArcProof.shift_correlation_proof s s a a 0
        simp only [add_zero] at hshift
        rw [show (∑ n ∈ s, ∑ m ∈ s, if m = n then star (a n) * a m else 0) = ∑ n ∈ s, star (a n) * a n by simp] at hshift
        simp only [Int.cast_zero, mul_zero, show Erdos821.Blueprint.Analytic.e 0 = 1 by simp [Blueprint.Analytic.e], mul_one] at hshift
        have hRe :
            ∫ θ in 0..1, (star (P θ) * P θ).re =
              (∫ θ in 0..1, star (P θ) * P θ).re := by
          rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
          exact integral_re ((show Continuous (fun θ => star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial s a θ) by fun_prop).intervalIntegrable (μ := volume) 0 1).1
        have hsumRe :
            (∑ n ∈ s, star (a n) * a n).re = ∑ n ∈ s, ‖a n‖ ^ 2 := Erdos821.P5FourierArcProof.sum_re_star_mul_self s a
        grind [Erdos821.P5FourierArcProof.re_star_mul_self], by
        intro F G M centers Δ A B E ε hF hG hM hΔ hA hB hE hε hIntA hIntB hM1 hMε hIntE
        let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
        have hle01 : (0 : ℝ) ≤ 1 := by norm_num
        have hFG_cont : Continuous (fun θ => ‖F θ‖ * ‖G θ‖) := by fun_prop
        have hF2_cont : Continuous (fun θ => ‖F θ‖ ^ 2) := by fun_prop
        have hG2_cont : Continuous (fun θ => ‖G θ‖ ^ 2) := by fun_prop
        have hFG_int : Integrable (fun θ => ‖F θ‖ * ‖G θ‖) μ :=
          hFG_cont.integrableOn_Ioc
        have hArc_int : ∀ c ∈ centers,
            Integrable ((Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖)) μ := by
          intro c _hc
          exact hFG_cont.integrableOn_Ioc.indicator measurableSet_Icc
        have hSum_int : Integrable (fun θ => ∑ c ∈ centers,
            (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) μ :=
          integrable_finsetSum centers hArc_int
        have hRhs_int : Integrable (fun θ =>
            ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
              (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) μ :=
          by fun_prop
        have hdom : (fun θ => ‖star (F θ) * G θ * M θ‖) ≤ᵐ[μ]
            fun θ => ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
              (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
          have hθ := (Set.Ioc_subset_Icc_self hθ)
          rw [show ‖star (F θ) * G θ * M θ‖ = ‖F θ‖ * ‖G θ‖ * ‖M θ‖ by simp]
          have hFG0 : 0 ≤ ‖F θ‖ * ‖G θ‖ := by positivity
          have hInd0 : ∀ c : ℝ, 0 ≤ (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
            intro c
            exact Set.indicator_nonneg (fun x _ => mul_nonneg (norm_nonneg (F x)) (norm_nonneg (G x))) θ
          have hsum0 : 0 ≤ ∑ c ∈ centers,
              (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
            apply Finset.sum_nonneg
            grind
          by_cases hminor : ∀ c ∈ centers, Δ < |θ - c|
          · nlinarith [hMε θ hθ hminor]
          · simp only [not_forall, not_lt] at hminor
            rcases hminor with ⟨c₀, hc₀, hdist⟩
            have hMle : ‖M θ‖ ≤ 1 := hM1 θ hθ
            have h1 : ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ‖F θ‖ * ‖G θ‖ := by
              nlinarith
            have hsingle : ‖F θ‖ * ‖G θ‖ ≤ ∑ c ∈ centers,
                (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
              rw [← show (Set.Icc (c₀ - Δ) (c₀ + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ = ‖F θ‖ * ‖G θ‖ from Set.indicator_of_mem (by grind) _]
              exact Finset.single_le_sum (fun c _ => hInd0 c) hc₀
            nlinarith
        have hGlobalCS : ∫ θ, ‖F θ‖ * ‖G θ‖ ∂μ ≤ Real.sqrt A * Real.sqrt B := by
          refine Erdos821.P5FourierArcProof.integral_mul_le_sqrt_mul_sqrt μ (fun θ => ‖F θ‖) (fun θ => ‖G θ‖) A B
            hA hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
            hF2_cont.integrableOn_Ioc hG2_cont.integrableOn_Ioc hFG_int ?_ ?_
          · simpa [μ, intervalIntegral.integral_of_le hle01] using hIntA
          · simpa [μ, intervalIntegral.integral_of_le hle01] using hIntB
        have hSumBound : ∫ θ, ∑ c ∈ centers,
            (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ ∂μ ≤
              (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
          rw [integral_finsetSum centers hArc_int]
          calc
            ∑ c ∈ centers, ∫ θ, (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ ∂μ ≤
              ∑ _c ∈ centers, Real.sqrt E * Real.sqrt B := by
                apply Finset.sum_le_sum
                grind [Erdos821.P5FourierArcProof.arc_local_cs]
            _ = (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
                simp [mul_assoc]
        calc
          ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ =
              ‖∫ θ, star (F θ) * G θ * M θ ∂μ‖ := by
            rw [intervalIntegral.integral_of_le hle01]
          _ ≤ _ := norm_integral_le_integral_norm _
          _ ≤ _ :=
            integral_mono_ae ((show Continuous (fun θ => star (F θ) * G θ * M θ) by fun_prop).norm.integrableOn_Ioc) hRhs_int hdom
          _ = _ := by
            rw [integral_add (hFG_int.const_mul ε) hSum_int, integral_const_mul]
          _ ≤ ε * (Real.sqrt A * Real.sqrt B) +
              (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
            gcongr
          _ = ε * Real.sqrt A * Real.sqrt B +
              (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by ring⟩
