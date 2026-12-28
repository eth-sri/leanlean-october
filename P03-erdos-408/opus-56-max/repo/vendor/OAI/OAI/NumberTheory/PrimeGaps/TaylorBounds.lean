module

public import OAI.NumberTheory.PrimeGaps.DirichletGrowth
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set Complex Finset

lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N }
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : ∑' n : ℕ, a n*z^n ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  rw [sum_sub_distrib,show (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 by simp [show 0 < N by omega],←mul_sum] at hsum
  have ht : -(1/2) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp ((show |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) by
        have hz := (zero_lt_one.trans hz).le
        have hρ := div_nonneg hz hr.le
        have hρ1 := (div_lt_one hr).mpr hzr
        have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
        have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ M*(z/r)^N *(z/r)^n := by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
          calc
            _ ≤ _ := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
            _ = M*(z/r)^(n+N) := by ring
            _ = _ := by ring
        have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
        calc
          _ = _ := (Real.norm_eq_abs _).symm
          _ ≤ _ := norm_tsum_le_tsum_norm hn
          _ ≤ _ := hn.tsum_le_tsum hbound hg
          _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl).trans htail)).1
    linarith
  have hdecomp := (show Summable (fun n => a n*z^n) by
      apply ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hzr)).mul_left M).of_norm_bounded
      intro n
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
        _ = _ := by ring).sum_add_tsum_nat_add N
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show 1/2 ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      linarith)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    grind
  grind

noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n)  :=
  ((-1)^n *(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

lemma signedTaylorCoeff_hasSum {H } {r z }
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H (2-z:ℝ)).re := by
  have hs := (Complex.hasSum_taylorSeries_on_ball hf (show ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r by
      rw [Metric.mem_ball,dist_eq_norm]
      simpa [show ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) by
          push_cast
          ring,Complex.norm_real,Real.norm_eq_abs] using hz)).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1)^n * z^n by ring, show (n.factorial:ℂ)⁻¹*((-1)^n*z^n*iteratedDeriv n H 2) = (-1)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2 *z^n by ring]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma signedTaylorCoeff_pole (R : ℝ) (n) :
    signedTaylorCoeff (fun s => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  rw [show iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial by
      rw [iteratedDeriv_eq_iterate]
      simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
        congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  rw [show (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*(R*((-1:ℂ)^n*n.factorial)) = R by grind,Complex.ofReal_re]

lemma signedTaylorCoeff_sub {F G } (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]

noncomputable def zetaRegular  :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1

section
variable {s : ℂ} (hs : 0 < s.re)
include hs

lemma zetaRegular_differentiableAt :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs

lemma poleRemovedZeta_eq :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  exact hF.eqOn_of_preconnected_of_eventuallyEq (show AnalyticOnNhd ℂ (fun s => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} by
      apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
      intro z hz
      exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) (by
        filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
          (lt_mem_nhds (by norm_num : 1 < (2:ℂ).re))] with z hz
        have hz1 : z ≠ 1 := by intro h; simp [h] at hz
        rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
          DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
          show zetaRegular z = riemannZeta z-1/(z-1) by
              rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
                zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hz,LSeries_positiveCoefficients, show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hz]]
        field_simp
        ring) hs

lemma zetaRegular_eq (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  grind

end

lemma regularSeries_norm_simple {f } {c } {D } (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s } (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring

section
variable {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ))
include hs

lemma closedBall_two_re_norm :
    1/4 ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm (2-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  grind

lemma zetaRegular_norm_le_seventeen :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

end

lemma LFunction_norm_polynomial {q } [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith

noncomputable def regularizedZetaProduct (P) (s)  :=
  zetaRegular s*P s+dslope P 1 s

lemma regularizedZetaProduct_eq {P } {s } (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring

open ArithmeticFunction

open scoped ComplexOrder

section
variable (p : ℕ) (f : ArithmeticFunction ℂ)

def PrimePowerEq (g : ArithmeticFunction ℂ)  :=
  ∀ k, f (p^k) = g (p^k)

lemma PrimePowerEq.refl : PrimePowerEq p f f := fun _ => rfl

end

section
variable {p : ℕ} (hp : p.Prime)
include hp

lemma PrimePowerEq.mul {f f' g g' }
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]

section
variable (k : ℕ)

lemma primePower_zeta :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]

lemma primePower_one :
    (1 : ArithmeticFunction ℂ) (p^k) = 0 ^k := by
  cases k with
  | zero => simp
  | succ k =>
    simp [hp.ne_one]

end

end

lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]

lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

variable {q r : ℕ}

section
variable (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

noncomputable def biquadraticCoefficients : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))

lemma biquadraticCoefficients_multiplicative :
    (biquadraticCoefficients χ ψ).IsMultiplicative := ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))

lemma biquadraticCoefficients_comm :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ArithmeticFunction.pmul_comm]
  ring

end

section
variable {p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
include hp

lemma biquadratic_prime_zero
    (hχ : χ p = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
        (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp (show PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 by
            intro k
            rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
              hχ,←mul_pow,zero_mul,primePower_one hp])

lemma biquadratic_prime_one
    (hχ : χ p = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  simpa only [show (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta* toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul by
      unfold DirichletCharacter.zetaMul
      ring,biquadraticCoefficients] using ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
            (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp (show PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) (toArithmeticFunction (ψ ·)) by
                intro k
                rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,hχ,one_pow,one_mul])

lemma biquadratic_prime_neg_one
    (hχ : χ p = -1) (hψ : ψ p = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  simpa only [show (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)* toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul by
      unfold DirichletCharacter.zetaMul
      ring,biquadraticCoefficients] using ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
            (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp (show PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) by
                intro k
                rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]) |>.mul hp hh

end

lemma biquadraticCoefficients_nonneg {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)
