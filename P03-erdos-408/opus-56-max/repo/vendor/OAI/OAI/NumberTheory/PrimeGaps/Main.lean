module

public import OAI.NumberTheory.PrimeGaps.RieszDecay

public section

namespace OAI.LargePrimeGaps

open Real Set Filter

lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤Real.log x → Real.log x ^(2*A+2)≤x →
        (q:ℝ)≤ Real.log x ^B →
        ‖primeCharacterError x χ‖≤M*x* Real.log x ^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := Real.log x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0<a := by positivity
  have hpK : 0<L^K := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hhx : h≤x := (div_le_self hx0.le (Real.one_le_rpow hL (show 0<K by positivity).le))
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using by exact (Real.rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by linarith)).trans hpower)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h) := Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h) := hL.trans hLy
  have hQ0 : 0≤Q := by positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
    linarith [Real.one_le_rpow hL hB.le]
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*y^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ _ := hb q χ hp _ hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := (show ‖primeCoefficients χ n‖≤Real.log n by
          rw [primeCoefficients,norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
            ArithmeticFunction.vonMangoldt_le_log).trans ((Real.log_le_log (by exact_mod_cast by grind) ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hn).2)).trans (by
          calc
            _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
            _ = _ := by rw [Real.log_pow]; rfl))
  rw [show primeCharacterError x χ= ∑ n∈Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n -characterMain χ*x by
      classical
      simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
      simp]
  have hu := prefix_unsmoothing hx0.le hh0 (by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          grind
        grind
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; grind
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by grind)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = _ := by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by grind)) (by positivity)
  grind

theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (show ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤Real.log x ∧ Real.log x ^(2*A+2)≤x by
      filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
        eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
      refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
      rw [←Real.log_exp (1:ℝ)]
      gcongr)
  refine ⟨M,hM,max x₀ 2,by simp,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  grind

theorem bombieriVinogradov : BombieriVinogradov :=
  by
      intro A hA
      obtain ⟨M,hM,x₀,hx₀,hSW⟩ := siegelWalfisz (2*A+14) (A+11) (by linarith) (by linarith)
      refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
      have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
      have he : ∀ᶠ x : ℝ in atTop,
          ∑ q∈Finset.Icc 1 ⌊x^(1/2:ℝ)* Real.log x ^(-(A+10))⌋₊,(endpointError x q:ℝ) ≤
            (8*M+192028)*(2:ℝ)^A *x* Real.log x ^(-A) := by
        filter_upwards [eventually_ge_atTop (0:ℝ),
          tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
          (Real.tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
          hf.eventually_ge_atTop x₀,
          hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num : (0:ℝ)<1/32))]
          with x hx hX hL hxsw hp
        grind [endpoint_errors_real_log_bound]
      obtain ⟨z,hz⟩ := eventually_atTop.mp he
      refine ⟨max z 2,by simp,?_⟩
      grind
