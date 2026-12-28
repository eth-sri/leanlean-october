module

public import Erdos821.Blueprint.Classical
public import OAI.NumberTheory.PrimeGaps.Main

@[expose] public section

open Filter MeasureTheory

namespace Erdos821.P1

private lemma continuousOn_invLogDerivative :
    ContinuousOn (fun x => -1 / (x * Real.log x ^ 2)) {0, 1, -1}ᶜ := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := simp_all)

section
variable (r a : ℕ)

section
variable (x : ℝ)

noncomputable def primeCountAP : ℝ :=
  ((Erdos821.Blueprint.primesUpTo x).filter (fun p => p % r = a % r)).card

noncomputable def primeThetaAP  :=
  OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.theta ⌊x⌋₊ r (a % r)

end

private noncomputable def primeThetaCoefficient (n)  :=
  if n.Prime ∧ n % r = a % r then Real.log n else 0

private theorem primeThetaAP_cumulative (x) :
    ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeThetaCoefficient r a n = primeThetaAP r a x := by
  classical
  have hzero : primeThetaCoefficient r a 0 = 0 := by
    simp [primeThetaCoefficient, Nat.not_prime_zero]
  unfold primeThetaAP OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  rw [show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) by
    simp, Finset.sum_insert (by simp), hzero, zero_add, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · by_cases hres : n % r = a % r <;>
      simp [primeThetaCoefficient, hp, hres, OAI.LargePrimeGaps.theta]
  · simp [primeThetaCoefficient, hp, OAI.LargePrimeGaps.theta]

private theorem primeCountAP_eq_theta_formula
    {x } (hx : 2 ≤ x) :
    primeCountAP r a x = primeThetaAP r a x / Real.log x +
      ∫ t in 2..x, primeThetaAP r a t / (t * Real.log t ^ 2) := by
  classical
  let c : ℕ → ℝ := primeThetaCoefficient r a
  have hint : IntegrableOn
      (deriv (fun u => (Real.log u)⁻¹)) (Set.Icc 2 x) := by
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht0 : t ≠ 0 := by grind
    have hlog : Real.log t ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
    rw [show deriv (fun v : ℝ => (Real.log v)⁻¹) = fun u => -(u * Real.log u ^ 2)⁻¹ by
        funext u
        rw [Real.deriv_inv_log_apply]
        field_simp]
    fun_prop (disch := positivity)
  have habel := sum_mul_eq_sub_integral_mul₁ c (by simp [c, primeThetaCoefficient, Nat.not_prime_zero]) (by simp [c, primeThetaCoefficient, Nat.not_prime_one]) x (by
      intro t ht
      have ht0 : t ≠ 0 := by grind
      have hlog : Real.log t ≠ 0 := by
        apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
      fun_prop) hint
  have htheta (t : ℝ) :
      ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n = primeThetaAP r a t := by
    simpa  using primeThetaAP_cumulative r a t
  have hcount :
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log n)⁻¹ * c n = primeCountAP r a x := by
    have hset :
        (Finset.Icc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ n % r = a % r) =
          (Erdos821.Blueprint.primesUpTo x).filter (fun n => n % r = a % r) := by
      ext n
      simp only [Finset.mem_filter, Erdos821.Blueprint.primesUpTo,
        Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn0, hnx⟩, ⟨hnprime, hres⟩⟩
        exact ⟨⟨⟨(Nat.Prime.one_lt hnprime).le, hnx⟩, hnprime⟩, hres⟩
      grind
    calc
      _ = ∑ n ∈ (Finset.Icc 0 ⌊x⌋₊).filter
          (fun n => n.Prime ∧ n % r = a % r), (1 : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hcond : n.Prime ∧ n % r = a % r
        · have hn0 : n ≠ 0 := by
            intro he
            subst n
            exact hcond.1.ne_zero rfl
          have hlog : Real.log n ≠ 0 := by
            apply Real.log_ne_zero_of_pos_of_ne_one
            · exact_mod_cast hcond.1.pos
            · exact_mod_cast hcond.1.ne_one
          simp [c, primeThetaCoefficient, hcond, hlog]
        · simp [c, primeThetaCoefficient, hcond]
      _ = ((Finset.Icc 0 ⌊x⌋₊).filter
          (fun n => n.Prime ∧ n % r = a % r)).card := by simp
      _ = primeCountAP r a x := by rw [hset, primeCountAP]
  have hinterm (t : ℝ) (ht : t ∈ Set.uIcc 2 x) :
      deriv (fun u : ℝ => (Real.log u)⁻¹) t *
          ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n =
        -(primeThetaAP r a t / (t * Real.log t ^ 2)) := by
    have ht' : t ∈ Set.Icc 2 x := by simpa [Set.uIcc_of_le hx] using ht
    have ht1 : 1 < t := by grind
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    rw [htheta, Real.deriv_inv_log_apply]
    field_simp
  have hint_eq :
      ∫ t in 2..x, deriv (fun u : ℝ => (Real.log u)⁻¹) t *
        ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n =
      -∫ t in 2..x, primeThetaAP r a t / (t * Real.log t ^ 2) := by
    rw [intervalIntegral.integral_congr (fun t ht => hinterm t ht)]
    simp
  rw [← intervalIntegral.integral_of_le hx] at habel
  grind

section
variable {u v : ℝ} (hu : 2 ≤ u)
include hu

private theorem primeThetaAP_integrableOn :
    IntegrableOn (fun t => primeThetaAP r a t / (t * Real.log t ^ 2))
      (Set.Icc u v) := by
  let c : ℕ → ℝ := primeThetaCoefficient r a
  let g : ℝ → ℝ := fun t => (t * Real.log t ^ 2)⁻¹
  have hsumInt := integrableOn_mul_sum_Icc (m := 0) (c := c)
    (by linarith) (show ContinuousOn g (Set.Icc u v) by
        intro t ht
        have ht0 : t ≠ 0 := by grind
        have hlog : Real.log t ≠ 0 := (Real.log_pos (by grind)).ne'
        have hden : t * Real.log t ^ 2 ≠ 0 := by positivity
        fun_prop).integrableOn_Icc
  grind [primeThetaAP_cumulative]

private theorem primeThetaAP_errorKernel_integrable (huv : u ≤ v) :
    IntervalIntegrable
      (fun t => (primeThetaAP r a t - t / r.totient) /
        (t * Real.log t ^ 2)) volume u v := by
  have hmain : IntervalIntegrable
      (fun t => t / r.totient / (t * Real.log t ^ 2)) volume u v :=
    (show ContinuousOn (fun t : ℝ => t / (r.totient : ℝ) / (t * Real.log t ^ 2)) (Set.Icc u v) by
        intro t ht
        have ht1 : 1 < t := by grind
        have ht0 : t ≠ 0 := by linarith
        have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := simp [ht0, hlog])).intervalIntegrable_of_Icc huv
  convert ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (primeThetaAP_integrableOn r a hu)).sub hmain using 1
  ext t
  ring

end

end

private theorem endpointError_le_sum (t) (r Q)
    (hr : 1 ≤ r) (hQ : r ≤ Q) :
    OAI.LargePrimeGaps.endpointError t r ≤
      ∑ q ∈ Finset.Icc 1 Q, (OAI.LargePrimeGaps.endpointError t q : ℝ) := by
  exact Finset.single_le_sum (f := fun q =>
    (OAI.LargePrimeGaps.endpointError t q : ℝ))
    (fun q hq => NNReal.coe_nonneg _) (Finset.mem_Icc.mpr ⟨hr, hQ⟩)

private theorem primeThetaAP_error_of_BV_bound (D b M : ℝ) {t }
    (ht : 2 ≤ t) (r a) (hr : 1 ≤ r) (ha : Nat.Coprime a r)
    (hcut : r ≤ t ^ (1 / 2 : ℝ) * Real.log t ^ (-b))
    (hBV : ∑ q ∈ Finset.Icc 1
        ⌊t ^ (1 / 2 : ℝ) * Real.log t ^ (-b)⌋₊,
        (OAI.LargePrimeGaps.endpointError t q : ℝ) ≤ M * t * Real.log t ^ (-D))
    (htail : 1 + 2 * Real.sqrt t * Real.log t ≤ 3 * t * Real.log t ^ (-D)) :
    |primeThetaAP r a t - t / (r.totient : ℝ)| ≤
      (M + 3) * t * Real.log t ^ (-D) := by
  have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
  have hEP := (endpointError_le_sum t r _ hr (by
      apply (Nat.le_floor_iff (by positivity)).2
      exact_mod_cast hcut)).trans hBV
  have hraw := by
      have hq : 0 < r := by omega
      let c := a % r
      have hclass :
          |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c -
            t / (r.totient : ℝ)| ≤ (OAI.LargePrimeGaps.endpointError t r : ℝ) := by
        have hsup := Finset.le_sup (f := fun d => if Nat.Coprime d r then
            NNReal.mk (|OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r d -
              t / (r.totient : ℝ)|) (abs_nonneg _) else 0)
          (Finset.mem_range.mpr (show c < r from Nat.mod_lt _ hq))
        have hcast := NNReal.coe_le_coe.mpr hsup
        simpa only [ite_eq_left (show Nat.Coprime c r by
            change Nat.gcd (a % r) r = 1
            rw [← Nat.gcd_rec r a, Nat.gcd_comm]
            exact ha), NNReal.coe_mk, OAI.LargePrimeGaps.endpointError] using hcast
      have hU : 1 ≤ ⌊t⌋₊ := by
        have hpos : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr (by linarith)
        omega
      have hremove' :
          |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c -
            primeThetaAP r a t| ≤ 2 * Real.sqrt (⌊t⌋₊ : ℝ) * Real.log (⌊t⌋₊ : ℝ) := by
        simpa [OAI.LargePrimeGaps.residuePrefix, OAI.LargePrimeGaps.residueSlice,
          primeThetaAP, c] using OAI.LargePrimeGaps.residueSlice_primepower_error hU 0 r c
      have hfloorReal : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
      have hlogFloor : 0 ≤ Real.log (⌊t⌋₊ : ℝ) :=
        by positivity
      have hlogT : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hfloorPosNat : 0 < ⌊t⌋₊ := by omega
      have hlogMono : Real.log (⌊t⌋₊) ≤ Real.log t :=
        Real.log_le_log (by exact_mod_cast hfloorPosNat) hfloorReal
      have htail : 2 * Real.sqrt (⌊t⌋₊ : ℝ) * Real.log (⌊t⌋₊ : ℝ) ≤
          2 * Real.sqrt t * Real.log t := by
        gcongr
      rw [abs_sub_comm] at hremove'
      calc
        _ ≤ |primeThetaAP r a t -
              OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c| +
            |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊t⌋₊ r c -
              t / (r.totient : ℝ)| := abs_sub_le _ _ _
        _ ≤ 2 * Real.sqrt t * Real.log t + M * t * Real.log t ^ (-D) := by
          grind
        _ ≤ M * t * Real.log t ^ (-D) + 1 + 2 * Real.sqrt t * Real.log t := by linarith
  grind

private theorem primeCountAP_error_identity (r a) (hr : 1 ≤ r)
    {y } (hy : 2 ≤ y) :
    primeCountAP r a y - Erdos821.Blueprint.li y / r.totient =
      (primeThetaAP r a y - y / r.totient) / Real.log y +
        (∫ t in 2..y,
          (primeThetaAP r a t - t / r.totient) / (t * Real.log t ^ 2)) +
          2 / (r.totient * Real.log 2) := by
  have hφ : 0 < (r.totient : ℝ) := by
    positivity
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := by positivity
  have hthetaInt : IntervalIntegrable
      (fun t : ℝ => primeThetaAP r a t / (t * Real.log t ^ 2)) volume 2 y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr
      (primeThetaAP_integrableOn r a (by norm_num))
  have hmainCont : ContinuousOn
      (fun t : ℝ => t / (r.totient : ℝ) / (t * Real.log t ^ 2)) (Set.Icc 2 y) := by
    intro t ht
    have ht1 : 1 < t := by grind
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hErrIntegral :
      (∫ t in 2..y, primeThetaAP r a t / (t * Real.log t ^ 2)) -
        ∫ t in 2..y, t / (r.totient : ℝ) / (t * Real.log t ^ 2) =
      ∫ t in 2..y,
        (primeThetaAP r a t - t / (r.totient : ℝ)) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_sub hthetaInt (hmainCont.intervalIntegrable_of_Icc hy)]
    grind
  have hmainIntegral :
      ∫ t in 2..y, t / (r.totient : ℝ) / (t * Real.log t ^ 2) =
        (r.totient : ℝ)⁻¹ * ∫ t in 2..y, (Real.log t ^ 2)⁻¹ := by
    calc
      _ = ∫ t in 2..y, (r.totient : ℝ)⁻¹ * (Real.log t ^ 2)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht1 : 1 < t := by
          have ht' : t ∈ Set.Icc (2 : ℝ) y := by simpa [Set.uIcc_of_le hy] using ht
          grind
        grind
      _ = (r.totient : ℝ)⁻¹ * ∫ t in 2..y, (Real.log t ^ 2)⁻¹ := by
        simp
  have hli : Erdos821.Blueprint.li y =
      (Real.log y)⁻¹ * y - (Real.log 2)⁻¹ * 2 +
        ∫ t in 2..y, (Real.log t ^ 2)⁻¹ := by
    simpa only [Erdos821.Blueprint.li] using
      by
          rcases le_iff_lt_or_eq.mp hy with hlt | rfl
          · have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
              (u := fun x => (Real.log x)⁻¹)
              (u' := fun x => -1 / (x * Real.log x ^ 2))
              (v := fun x => x) (v' := fun _ => 1) (a := 2) (b := y)
              (fun x hx => by
                rw [Set.uIcc_eq_union, Set.Icc_eq_empty (not_le_of_gt hlt), Set.union_empty] at hx
                obtain ⟨hx1, _⟩ := hx
                rw [show -1 / (x * Real.log x ^ 2) = -1 / Real.log x ^ 2 * x⁻¹ by
                  ring]
                apply HasDerivAt.comp
                  (h := Real.log) (h₂ := fun z => z⁻¹) (x := x)
                · simpa using! HasDerivAt.inv (c := fun z => z) (c' := 1)
                    (x := Real.log x) (hasDerivAt_id' (Real.log x))
                    (by
                      simp only [ne_eq, Real.log_eq_zero, not_or]
                      grind)
                · apply Real.hasDerivAt_log
                  linarith)
              (fun x _ => hasDerivAt_id' x)
              (by
                rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
                apply ContinuousOn.integrableOn_Icc
                refine continuousOn_invLogDerivative.mono fun x hx => ?_
                grind)
              (by
                simp)
            simp only [mul_one] at hparts
            rw [hparts]
            simp_rw [neg_div, neg_mul]
            rw [sub_eq_add_neg]
            congr 1
            rw [intervalIntegral.integral_of_le hlt.le,
              intervalIntegral.integral_of_le hlt.le,
              ← MeasureTheory.integral_neg]
            simp_rw [neg_neg]
            refine integral_congr_ae ?_
            rw [ae_restrict_eq, eventuallyEq_inf_principal_iff]
            · refine .of_forall fun x hx => ?_
              grind
            · exact measurableSet_Ioc
          simp
  grind [primeCountAP_eq_theta_formula]

theorem prime_progressions_proof : Erdos821.Blueprint.PrimeProgressions := by
  intro A C hA hC
  obtain ⟨b, Kθ, Y₀, hb, hKθ, hY₀, hprofile⟩ :=
    show ∃ b Kθ Y₀ : ℝ, 0 < b ∧ 0 < Kθ ∧ Real.exp 4 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → ∀ r a : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log y ^ C → Nat.Coprime a r → ∀ t ∈ Set.Icc (Real.sqrt y) y, |primeThetaAP r a t - t / (r.totient : ℝ)| ≤ Kθ * t * Real.log t ^ (-(A + 4)) by
        let D := A + 4
        have hD : 0 < D := by dsimp [D]; linarith
        obtain ⟨b, hb, M, hM, x₀, hx₀, hBV⟩ :=
          OAI.LargePrimeGaps.bombieriVinogradov D hD
        have hlogPow := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
          (C + 1 + b) (s := (1 / 2 : ℝ)) (by norm_num)
        have hgood : ∀ᶠ t : ℝ in atTop,
            x₀ ≤ t ∧ 2 ≤ t ∧ 2 ^ C ≤ Real.log t ∧
              Real.log t ^ (C + 1 + b) ≤ Real.sqrt t ∧
              1 + 2 * Real.sqrt t * Real.log t ≤ 3 * t * Real.log t ^ (-D) := by
          filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop (2 : ℝ),
            eventually_ge_atTop (Real.exp (2 ^ C)), hlogPow, show ∀ᶠ t : ℝ in atTop, 1 + 2 * Real.sqrt t * Real.log t ≤ 3 * t * Real.log t ^ (-D) by
                have hlogpow := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (D + 1)
                  (by norm_num : (0 : ℝ) < 1 / 2)
                filter_upwards [hlogpow, eventually_ge_atTop (Real.exp 1)] with t hlogpow ht
                have ht1 : (1 : ℝ) ≤ t := (Real.one_le_exp (by norm_num)).trans ht
                have hlog1 : (1 : ℝ) ≤ Real.log t := by
                  rw [← Real.log_exp (1 : ℝ)]
                  gcongr
                have hlogpos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlog1
                have hpow : Real.log t ^ (D + 1) ≤ Real.sqrt t := by
                  simpa only [Real.sqrt_eq_rpow] using hlogpow
                have hden : 0 < Real.log t ^ D := Real.rpow_pos_of_pos hlogpos _
                have hone : 1 ≤ t / Real.log t ^ D :=
                  (le_div_iff₀ hden).2 (by simpa using (by
                      calc
                        _ ≤ _ :=
                          Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
                        _ ≤ _ := hpow
                        _ ≤ t := Real.sqrt_le_self_iff.mpr (Or.inr ht1)))
                have hpowmul : Real.log t ^ D * Real.log t = Real.log t ^ (D + 1) := by
                  calc
                    _ = Real.log t ^ D * Real.log t ^ (1 : ℝ) := by
                      simp
                    _ = Real.log t ^ (D + 1) := by rw [← Real.rpow_add hlogpos]
                have hcross : Real.sqrt t * Real.log t * Real.log t ^ D ≤ t := by
                  calc
                    _ = Real.sqrt t * (Real.log t ^ D * Real.log t) := by ring
                    _ = Real.sqrt t * Real.log t ^ (D + 1) := by grind
                    _ ≤ _ :=
                      mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
                    _ = t := by grind
                have hroot : Real.sqrt t * Real.log t ≤ t / Real.log t ^ D := by
                  apply (le_div_iff₀ hden).2
                  omega
                calc
                  _ ≤ _ := show 1 + 2 * Real.sqrt t * Real.log t ≤ 3 * (t / Real.log t ^ D) by linarith
                  _ = 3 * t * Real.log t ^ (-D) := by
                    rw [Real.rpow_neg hlogpos.le]
                    ring]
            with t htx₀ ht2 hexp hpow htail
          have h2C : 2 ^ C ≤ Real.log t := by
            rw [← Real.log_exp (2 ^ C)]
            gcongr
          have hpow' : Real.log t ^ (C + 1 + b) ≤ Real.sqrt t := by
            simpa only [Real.sqrt_eq_rpow] using hpow
          grind
        obtain ⟨T, hT⟩ := eventually_atTop.mp hgood
        let T₀ := max T 2
        let Y₀ := max (Real.exp 4) (T₀ ^ 2)
        have hY₀ : Real.exp 4 ≤ Y₀ := by grind
        refine ⟨b, M + 3, Y₀, hb, by positivity, hY₀, ?_⟩
        intro y hy r a hr hmod ha t ht
        have hy' : max (Real.exp 4) (T₀ ^ 2) ≤ y := by omega
        have hT₀sq : T₀ ^ 2 ≤ y := by grind
        have hT₀nonneg : 0 ≤ T₀ := by positivity
        have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) (le_trans (le_max_left _ _) hy')
        have hT₀sqrt : T₀ ≤ Real.sqrt y :=
          (Real.le_sqrt hT₀nonneg hypos.le).2 hT₀sq
        have hTlower : T ≤ Real.sqrt y := by grind
        have hy4 : 4 ≤ y := by
          have h := Real.add_one_le_exp (4 : ℝ)
          linarith
        have hsqrtY2 : (2 : ℝ) ≤ Real.sqrt y := by
          grind
        have hgoodT := hT t (le_trans hTlower ht.1)
        rcases hgoodT with ⟨htx₀, ht2, h2pow, hlogpow, htail⟩
        have hlogY : 4 ≤ Real.log y := by
          rw [← Real.log_exp (4 : ℝ)]
          exact Real.log_le_log (Real.exp_pos 4) (le_trans (le_max_left _ _) hy')
        have hlogT : 0 < Real.log t := Real.log_pos (by linarith)
        have hlogTnonneg : 0 ≤ Real.log t := hlogT.le
        have hlogYnonneg : 0 ≤ Real.log y := by linarith
        have hlogYle : Real.log y ≤ 2 * Real.log t := by
          have hsqrtSq : Real.sqrt y ^ 2 = y := by grind
          have hsq : y ≤ t ^ 2 := by
            calc
              y = Real.sqrt y * Real.sqrt y := by
                grind
              _ ≤ t * t := mul_le_mul ht.1 ht.1 (Real.sqrt_nonneg y) (by positivity)
              _ = t ^ 2 := by ring
          calc
            Real.log y ≤ Real.log (t ^ 2) := Real.log_le_log hypos hsq
            _ = 2 * Real.log t := by simp
        have hmodLog : (r : ℝ) ≤ Real.log t ^ (C + 1) := by
          calc
            (r : ℝ) ≤ Real.log y ^ C := hmod
            _ ≤ (2 * Real.log t) ^ C := Real.rpow_le_rpow hlogYnonneg hlogYle hC.le
            _ = 2 ^ C * Real.log t ^ C := by
              rw [Real.mul_rpow (by norm_num) hlogTnonneg]
            _ ≤ Real.log t * Real.log t ^ C :=
              mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hlogTnonneg _)
            _ = Real.log t ^ (C + 1) := by
              calc
                _ = Real.log t ^ (1 : ℝ) * Real.log t ^ C := by simp
                _ = Real.log t ^ (1 + C) := by rw [← Real.rpow_add hlogT]
                _ = Real.log t ^ (C + 1) := by ring
        have hlogB : 0 < Real.log t ^ b := Real.rpow_pos_of_pos hlogT _
        have hcross : Real.log t ^ (C + 1) * Real.log t ^ b =
            Real.log t ^ (C + 1 + b) := by rw [← Real.rpow_add hlogT]
        have hcut : (r : ℝ) ≤ Real.sqrt t * Real.log t ^ (-b) := by
          calc
            (r : ℝ) ≤ Real.log t ^ (C + 1) := hmodLog
            _ ≤ Real.sqrt t / Real.log t ^ b := (le_div_iff₀ hlogB).2 (by linarith)
            _ = Real.sqrt t * Real.log t ^ (-b) := by
              rw [Real.rpow_neg hlogT.le, div_eq_mul_inv]
        have hcut' : (r : ℝ) ≤ t ^ (1 / 2 : ℝ) * Real.log t ^ (-b) := by
          simpa only [Real.sqrt_eq_rpow] using hcut
        grind [primeThetaAP_error_of_BV_bound]
  let D : ℝ := A + 4
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (show ∀ᶠ y : ℝ in atTop, Real.log y ^ A ≤ Real.sqrt y by
      simpa only [Real.sqrt_eq_rpow] using
        OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (s := (1 / 2))
          (by norm_num))
  let K : ℝ := Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ +
    2 / Real.log 2
  refine ⟨K, show 0 < K by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max Y₀ Y₁)] with y hy
  have hy₀ : Y₀ ≤ y := by grind
  have hy₁ : Y₁ ≤ y := by grind
  have hyExp : Real.exp 4 ≤ y := hY₀.trans hy₀
  have hAbs : Real.log y ^ A ≤ Real.sqrt y := hY₁ y hy₁
  intro r a hr hmod ha
  have hφNat : 1 ≤ r.totient := by
    have hpos : 0 < r.totient := by positivity
    omega
  have hconst : 2 / (r.totient * Real.log 2) ≤ 2 / Real.log 2 := by
    calc
      _ = 2 / Real.log 2 / (r.totient : ℝ) := by field_simp
      _ ≤ _ := div_le_self (by positivity) (show (1 : ℝ) ≤ r.totient by exact_mod_cast hφNat)
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hyExp
  have hlogypos : 0 < Real.log y :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hyExp)
  calc
    _ ≤ _ := show |primeCountAP r a y - Erdos821.Blueprint.li y / (r.totient : ℝ)| ≤ (Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ + 2 / ((r.totient : ℝ) * Real.log 2)) * y * Real.log y ^ (-A) by
        have hD : A ≤ D := (by linarith)
        have hKθ := hKθ.le
        have hθ := (hprofile y hy₀ r a hr hmod ha)
        have hy4 : 4 ≤ y := by
          nlinarith [Real.add_one_le_exp (4 : ℝ)]
        have hlogy : 4 ≤ Real.log y := by
          rw [← Real.log_exp (4 : ℝ)]
          gcongr
        have hlogypos : 0 < Real.log y := by linarith
        have hlogyone : 1 ≤ Real.log y := by linarith
        have hlog2pos : 0 < Real.log 2 := by positivity
        have hsqrtY2 : (2 : ℝ) ≤ Real.sqrt y := by
          apply (Real.le_sqrt (by norm_num) (by positivity)).2
          nlinarith
        have hsqrtYle : Real.sqrt y ≤ y :=
          Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
        let Efun (t : ℝ) :=
          (primeThetaAP r a t - t / r.totient) / (t * Real.log t ^ 2)
        let lowK : ℝ := (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹
        have hlowK : 0 < lowK := by positivity
        have hlowBound : |∫ t in 2..Real.sqrt y, Efun t| ≤ lowK * Real.sqrt y := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := 2) (b := Real.sqrt y) (C := lowK) (f := Efun) (by
              intro t ht
              have htI : t ∈ Set.Icc 2 (Real.sqrt y) := by
                grind
              have htpos : 0 < t := by grind
              have hlog2le : Real.log 2 ≤ Real.log t :=
                Real.log_le_log (by norm_num) htI.1
              have hthetaPos := show 0 ≤ primeThetaAP r a t by
                  unfold primeThetaAP OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
                  exact Finset.sum_nonneg fun n hn => by
                      by_cases hn : Nat.Prime n
                      · simp only [OAI.LargePrimeGaps.theta, ite_eq_left hn]
                        exact (OAI.LargePrimeGaps.log_pos_of_two_le hn.two_le).le
                      · simp [OAI.LargePrimeGaps.theta, hn]
              have hthetaLe := show primeThetaAP r a t ≤ t * Real.log t by
                  have hx := htI.1
                  have hfloorReal : ⌊t⌋₊ ≤ t := Nat.floor_le (by linarith)
                  have hfloorPosNat : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr (by linarith)
                  have hfloorOne : 1 ≤ ⌊t⌋₊ := by omega
                  have hlogFloor : 0 ≤ Real.log (⌊t⌋₊ : ℝ) := by positivity
                  have hres : primeThetaAP r a t ≤ ⌊t⌋₊ * Real.log (⌊t⌋₊) := by
                    change OAI.LargePrimeGaps.residueSlice OAI.LargePrimeGaps.theta 0 ⌊t⌋₊ r (a % r) ≤ _
                    simpa  using
                      OAI.LargePrimeGaps.residueSlice_theta_le
                        (L := 0) (U := ⌊t⌋₊) (bound := ⌊t⌋₊) le_rfl hfloorOne r (a % r)
                  nlinarith [Real.log_le_log (by exact_mod_cast hfloorPosNat) hfloorReal]
              have hmainPos : 0 ≤ t / r.totient := by positivity
              have hmainLe : t / r.totient ≤ t := div_le_self htpos.le (by exact_mod_cast (by
                  have hpos := Nat.totient_pos.mpr (show 0 < r by omega)
                  omega))
              have hden := mul_pos htpos (sq_pos_of_pos (show 0 < Real.log t by linarith))
              have hlogsq : Real.log 2 ^ 2 ≤ Real.log t ^ 2 := by nlinarith
              change |(primeThetaAP r a t - t / (r.totient : ℝ)) /
                (t * Real.log t ^ 2)| ≤ lowK
              rw [abs_div, abs_of_pos hden]
              calc
                _ ≤ _ :=
                  div_le_div_of_nonneg_right (show |primeThetaAP r a t - t / (r.totient : ℝ)| ≤ t * Real.log t + t by grind) hden.le
                _ = _ := by
                  grind
                _ ≤ lowK := add_le_add (show (Real.log t)⁻¹ ≤ (Real.log 2)⁻¹ by gcongr) (show (Real.log t ^ 2)⁻¹ ≤ (Real.log 2 ^ 2)⁻¹ by gcongr))
          rw [intervalIntegral.integral_of_le hsqrtY2, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hsqrtY2)] at h
          have hset := h.trans (mul_le_mul_of_nonneg_left
            (sub_le_self _ (by norm_num)) hlowK.le)
          rwa [intervalIntegral.integral_of_le hsqrtY2]
        have hlogDA : Real.log y ^ (-D) ≤ Real.log y ^ (-A) :=
          by gcongr
        have hhighBound :
            |∫ t in Real.sqrt y..y, Efun t| ≤ Kθ * 2 ^ D * y * Real.log y ^ (-A) := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := Real.sqrt y) (b := y) (C := Kθ * 2 ^ D * Real.log y ^ (-A))
            (f := Efun) (by
              intro t ht
              have htI : t ∈ Set.Icc (Real.sqrt y) y := by
                grind
              have htpos : 0 < t := by grind
              have hlogLower : Real.log y / 2 ≤ Real.log t := by
                have hlogle : Real.log y ≤ 2 * Real.log t := by
                  calc
                    _ ≤ _ := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 4) hyExp) (by
                        calc
                          y = Real.sqrt y * Real.sqrt y := by
                            grind
                          _ ≤ t * t := mul_le_mul htI.1 htI.1 (Real.sqrt_nonneg y) (by linarith)
                          _ = t ^ 2 := by ring)
                    _ = _ := by simp
                linarith
              have hlogT : 1 ≤ Real.log t := by
                linarith
              have hden : 0 < t * Real.log t ^ 2 := by positivity
              have hθerr := hθ t htI
              have hnum : 0 ≤ Kθ * t * Real.log t ^ (-D) :=
                by positivity
              simpa [mul_assoc] using (show |Efun t| ≤ Kθ * Real.log t ^ (-D) by
                  rw [abs_div, abs_of_pos hden]
                  calc
                    _ ≤ _ :=
                      div_le_div_of_nonneg_right hθerr hden.le
                    _ ≤ _ :=
                      div_le_div_of_nonneg_left hnum htpos (show t ≤ t * Real.log t ^ 2 by nlinarith [sq_nonneg (Real.log t - 1)])
                    _ = _ := by grind).trans (mul_le_mul_of_nonneg_left (by
                        calc
                          _ ≤ _ :=
                            Real.rpow_le_rpow_of_nonpos (by positivity) hlogLower (by linarith)
                          _ = _ := show (Real.log y / 2) ^ (-D) = 2 ^ D * Real.log y ^ (-D) by
                              rw [Real.div_rpow hlogypos.le (by norm_num) (-D),
                                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                              field_simp
                          _ ≤ _ :=
                            mul_le_mul_of_nonneg_left hlogDA (Real.rpow_nonneg (by norm_num) _)) hKθ))
          rw [intervalIntegral.integral_of_le hsqrtYle, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hsqrtYle)] at h
          calc
            _ ≤ _ := by
                rwa [intervalIntegral.integral_of_le hsqrtYle]
            _ ≤ Kθ * 2 ^ D * Real.log y ^ (-A) * y :=
              mul_le_mul_of_nonneg_left (by linarith) (show 0 ≤ Kθ * 2 ^ D * Real.log y ^ (-A) by positivity)
            _ = _ := by ring
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (primeThetaAP_errorKernel_integrable r a (by norm_num) hsqrtY2) (primeThetaAP_errorKernel_integrable r a hsqrtY2 hsqrtYle)
        have hErrAbs : |∫ t in 2..y, Efun t| ≤ lowK * Real.sqrt y +
            Kθ * 2 ^ D * y * Real.log y ^ (-A) := by
          grind
        have hendpoint :
            |(primeThetaAP r a y - y / r.totient) / Real.log y| ≤
              Kθ * y * Real.log y ^ (-A) := by
          rw [abs_div, abs_of_pos hlogypos]
          calc
            _ ≤ _ :=
              div_le_div_of_nonneg_right (hθ y ⟨hsqrtYle, le_rfl⟩) hlogypos.le
            _ ≤ _ := div_le_self (by positivity) hlogyone
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left hlogDA (by positivity)
        have hmainIdent : primeCountAP r a y - Erdos821.Blueprint.li y / r.totient =
            (primeThetaAP r a y - y / r.totient) / Real.log y +
              (∫ t in 2..y, Efun t) + 2 / (r.totient * Real.log 2) :=
          primeCountAP_error_identity r a hr (by linarith)
        have hconst : 0 ≤ 2 / (r.totient * Real.log 2) := by positivity
        have hsqrtAbsorb : Real.sqrt y ≤ y * Real.log y ^ (-A) := by
          calc
            _ ≤ _ := (le_div_iff₀ (Real.rpow_pos_of_pos hlogypos _)).2 (by
                calc
                  _ ≤ Real.sqrt y * Real.sqrt y :=
                    mul_le_mul_of_nonneg_left hAbs (Real.sqrt_nonneg y)
                  _ = y := by
                    grind)
            _ = _ := by rw [Real.rpow_neg hlogypos.le]; ring
        have hconstAbsorb : 1 ≤ y * Real.log y ^ (-A) := by
          grind
        have hfinalCoeff :
            Kθ * y * Real.log y ^ (-A) + lowK * Real.sqrt y +
              Kθ * 2 ^ D * y * Real.log y ^ (-A) +
              2 / (r.totient * Real.log 2) ≤
            (Kθ + Kθ * 2 ^ D + lowK + 2 / (r.totient * Real.log 2)) *
              y * Real.log y ^ (-A) := by
          have hlowAbsorb := mul_le_mul_of_nonneg_left hsqrtAbsorb hlowK.le
          have hconstBound := mul_le_mul_of_nonneg_left hconstAbsorb hconst
          grind
        calc
          _ = |(primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y +
              (∫ t in 2..y, Efun t) + 2 / ((r.totient : ℝ) * Real.log 2)| := by grind
          _ ≤ |(primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y| +
              |∫ t in 2..y, Efun t| + 2 / ((r.totient : ℝ) * Real.log 2) := by
            have h1 := norm_add_le ((primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y)
              (∫ t in 2..y, Efun t)
            have h2 := norm_add_le
              ((primeThetaAP r a y - y / (r.totient : ℝ)) / Real.log y + ∫ t in 2..y, Efun t)
              (2 / ((r.totient : ℝ) * Real.log 2))
            simp only [Real.norm_eq_abs, abs_of_nonneg hconst] at h1 h2
            linarith
          _ ≤ _ := by
            grind
    _ = (Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ +
          2 / (r.totient * Real.log 2)) *
          (y * Real.log y ^ (-A)) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (show Kθ + Kθ * 2 ^ D + (Real.log 2)⁻¹ + (Real.log 2 ^ 2)⁻¹ + 2 / (r.totient * Real.log 2) ≤ K by grind) (by positivity)
    _ = K * y * Real.log y ^ (-A) := by ring
