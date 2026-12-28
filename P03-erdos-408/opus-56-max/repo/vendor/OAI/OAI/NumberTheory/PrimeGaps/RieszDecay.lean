module

public import OAI.NumberTheory.PrimeGaps.MellinSmoothing

@[expose] public section

namespace OAI.LargePrimeGaps

open Complex Real Set MeasureTheory Filter

open scoped FourierTransform

section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

noncomputable def logRieszVertical
    (σ t : ℝ)  := logRiesz (poleRemovedL χ) (σ+2*π*t*I)

section
variable {σ : ℝ} (hσ : 1≤σ)
include hσ

lemma logRieszVertical_contDiff : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  convert show ContDiff ℝ ⊤ (fun t : ℝ => (OAI.LargePrimeGaps.logRiesz (OAI.LargePrimeGaps.poleRemovedL χ)) (↑σ + 2 * ↑π * Complex.I *t)) by
      rw [contDiff_iff_contDiffAt]
      intro t
      exact (((show ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+ 2*π*I *(t:ℂ)) by
            intro t
            apply logRiesz_poleRemoved_analyticAt
            simpa using hσ) t).contDiffAt.restrict_scalars ℝ).comp t
        (contDiffAt_const.add (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)) using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring

lemma logRieszVertical_iteratedDeriv (n) (t) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      (2 *π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  simpa only [show logRieszVertical χ σ= fun t : ℝ => logRiesz (poleRemovedL χ) (σ+ 2*π*I *t) by
      ext t
      dsimp [logRieszVertical]
      congr 1
      ring,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv (show ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) (σ+ 2*π*I *t) by
      intro t
      apply logRiesz_poleRemoved_analyticAt
      simpa using hσ) n) t

end

end

lemma logRieszVertical_bound (n) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          D*(q +2)^(1/2:ℝ) *decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,show σ+2*π*t*I=σ+I*(2*π*t:ℝ) by
      push_cast
      ring]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ _ hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring

section
variable {q : ℕ}

lemma logRieszVertical_integrable [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ } (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)

section
variable (χ : DirichletCharacter ℂ q)

noncomputable def primeCoefficients (n : ℕ)  :=
  χ n * ArithmeticFunction.vonMangoldt n

noncomputable def characterMain : ℂ := by
  classical
  exact if χ=1 then 1 else 0

lemma characterMain_norm_le : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num

end

lemma primeRiesz_identity [NeZero q] (χ : DirichletCharacter ℂ q) {s } (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := show primeLogDerivativeRegular χ s = LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s - if χ = 1 then 1 / (s - 1) else 0 by
      have hs1 : s ≠ 1 := by intro h; simp [h] at hs
      have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
      change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
          LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
      rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
        ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
      by_cases hχ : χ = 1
      · subst χ
        have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
          (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
        simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
        rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
          DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
        grind
      · simp [primeLogDerivativeRegular, poleRemovedL, hχ]
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [show logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) from rfl,he,characterMain]
  grind

end

lemma primeRiesz_error_bound (n) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ* x /2‖ ≤
          D*(q +2)^(1/2:ℝ)*x^σ/ Real.log x ^n+1 := by
  obtain ⟨D,hD,hb⟩ := show ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x → ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤ D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/ Real.log x ^n by
      obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
      let J : ℝ := ∫ t, decayMajorant t
      refine ⟨D*(|J|+1),by positivity,?_⟩
      intro q _ χ hp σ x hσ hσ2 hx
      have hx0 : 0<x := by linarith
      have hlog : 0<Real.log x := Real.log_pos hx
      have hg := logRieszVertical_contDiff χ hσ
      rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0), show - Real.log (1/x) =Real.log x by simp]
      change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (Real.log x)‖ ≤ _
      rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
      have hJ : J ≤ |J|+1 := by grind
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (fourierInv_decay hg (logRieszVertical_integrable χ hp hσ hσ2) n (integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)) (u:=Real.log x) (by positivity)) (by positivity)
        _ ≤ x^σ*(D*(q+2)^(1/2:ℝ)*(|J|+1)/ Real.log x ^n) := by
          rw [abs_of_pos hlog]
          gcongr
        _ = _ := by ring
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := show mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)= rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) by
      have hx : 0<x := (by linarith)
      have he : rieszSum (primeCoefficients χ) x=
          mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
        rw [← show mellinInv σ (fun s => LSeries (OAI.LargePrimeGaps.primeCoefficients χ) s/(s*(s+1))) (1/x)=rieszSum (OAI.LargePrimeGaps.primeCoefficients χ) x by rw [mellinInv_LSeries_riesz hσ.le (one_div_pos.mpr hx) (OAI.LargePrimeGaps.primeCoefficients χ) (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hσ)),rieszKernel_tsum_eq hx]]
        calc
          _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
              characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
            unfold mellinInv
            congr 1
            apply integral_congr_ae
            filter_upwards [] with t
            rw [primeRiesz_identity χ (by simpa using hσ)]
          _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
              mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
            mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
              (by
                  have hi := (logRieszVertical_integrable χ hp hσ.le hσ2 0).comp_mul_left' (inv_ne_zero (show 2*π ≠0 by positivity))
                  simp only [iteratedDeriv_zero] at hi
                  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
                      fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I) := by
                    ext t
                    dsimp [logRieszVertical]
                    congr 1
                    push_cast
                    field_simp
                  rwa [he] at hi) ((poleRiesz_verticalIntegrable hσ).const_mul _)
          _ = _ := by rw [mellinInv_const_mul, show mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) (1 / x)=poleRieszKernel (1 / x) by
              have hy := (one_div_pos.mpr hx)
              have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
                (hasMellin_poleRieszKernel (by simpa using hσ)).2
              rw [←mellinInv_mellin_eq σ poleRieszKernel hy
                (hasMellin_poleRieszKernel (by simpa using hσ)).1 (by
                    unfold VerticalIntegrable
                    simp_rw [hm]
                    exact poleRiesz_verticalIntegrable hσ) (by
                        apply continuousAt_const.mul
                        apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
                        apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
                        simp only [Complex.cpow_neg_one]
                        exact Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne'))]
              simp only [mellinInv,hm]]
      linear_combination -he
  rw [show poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) by
      have hx0 : 0<x := by linarith
      have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx.le
      rw [poleRieszKernel,rieszKernel_eq_max (one_div_pos.mpr hx0),max_eq_left (by linarith)]
      simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
        Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
      have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      field_simp
      ring] at he
  rw [show rieszSum (primeCoefficients χ) x-characterMain χ*x/2= mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*(-1+1/(2*x):ℝ) by
      push_cast at he ⊢
      linear_combination -he]
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (characterMain_norm_le χ) (by
      rw [abs_le]
      have ht0 : 0≤1/(2*x) := by positivity
      have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
      grind) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

noncomputable def weightedPrefix (a : ℕ → ℂ) (x)  :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, (x- n :ℝ) *a n

lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a) (δ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖ ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n -δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ* (x+h:ℝ) ^2/2‖+
        ‖weightedPrefix a x-δ* x ^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, (x+h-n:ℝ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*y^2/2
  have hn : h*‖ ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n -δ*x‖ ≤
      ‖E (x+h)‖+‖E x‖ + (h+1)*(h*L) +‖δ‖*h^2/2 := by
    calc
      _ = ‖h*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n -δ*x)‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = _ := congrArg norm (show (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n -δ*(x:ℂ))= E (x+h)-E x -T+δ*(h:ℂ)^2/2 by
          have hd := show weightedPrefix a (x+h)-weightedPrefix a x= (h:ℂ)* ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n + ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n by
              classical
              have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
              unfold weightedPrefix
              rw [show Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ by grind,Finset.sum_union (by simp)]
              have hs : ∑ n∈Finset.Ioc 0 ⌊x⌋₊, (x+h-n:ℝ)*a n =
                  h* ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n +
                  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, (x-n:ℝ)*a n := by
                rw [Finset.mul_sum,←Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro n _
                push_cast
                ring
              grind
          dsimp [E]
          push_cast
          linear_combination -hd)
      _ ≤ _ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by
        rw [show ‖δ*h^2/2‖=‖δ‖*h^2/2 by simp]
        exact add_le_add (add_le_add (norm_sub_le _ _) (by
            have hh := hh.le
            have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
            have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
                0≤x+h-(n:ℝ) ∧ x+h-n≤h := by
              obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
              have hlo : x<n := by
                have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
                linarith [Nat.lt_floor_add_one x]
              have hup : n≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
              grind
            calc
              _ ≤ _ := norm_sum_le _ _
              _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
                apply Finset.sum_le_sum
                intro n hn'
                rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
                exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
              _ = _ := by simp
              _ ≤ _ := mul_le_mul_of_nonneg_right (show (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card ≤ h+1 by
                  rw [Nat.card_Ioc,Nat.cast_sub hfloor]
                  have hlo := Nat.lt_floor_add_one x
                  grind) (mul_nonneg hh hL))) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      ‖E (x+h)‖+‖E x‖ + (h+1)*(h*L) +‖δ‖*h^2/2 := by field_simp
  nlinarith

lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤Real.log x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2* Real.log x ^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound _
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog := Real.log_pos hx
  rw [show weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2= (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*x/2) by
      rw [show weightedPrefix (OAI.LargePrimeGaps.primeCoefficients χ) x=(x:ℂ)*rieszSum (OAI.LargePrimeGaps.primeCoefficients χ) x by
          unfold weightedPrefix rieszSum
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx0.ne'
          push_cast
          field_simp]
      ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x (show 1<1+1/Real.log x by linarith [one_div_pos.mpr hlog]) (by
          have : 1/Real.log x≤1 := (div_le_one hlog).mpr hL
          linarith) hx) hx0.le
    _ = D*Real.exp 1*(q+2)^(1/2:ℝ)*x^2* Real.log x ^(-(⌈a⌉₊:ℝ))+x := by
      rw [show x^(1+1/Real.log x)=Real.exp 1*x by
          have hx0 : 0<x := by linarith
          have hlog : Real.log x≠0 := (Real.log_pos hx).ne'
          rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
          grind,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : a≤ ⌈a⌉₊ := Nat.le_ceil a
      gcongr
