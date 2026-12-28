module

public import OAI.NumberTheory.PrimeGaps.TaylorBounds

@[expose] public section

namespace OAI.LargePrimeGaps

section

open Complex Filter Topology Set MeasureTheory Finset

lemma quadratic_character_im {q } {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]

lemma regularSeries_im_zero {f } {c } {D }
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  simp [regularSeries,Complex.mul_im,hc,show (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 by
      unfold discrepancyTail
      change RCLike.im (∫ t in Ioi 1, seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
      rw [←integral_im hi]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
      rw [Complex.mul_im,show ((t:ℂ)^(-((x:ℂ)+1))).im=0 by
          rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
            ←Complex.ofReal_cpow (by grind)]
          rfl,mul_zero,zero_add]
      have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,Complex.mul_im,hc,hf]
      grind]

section
variable {q : ℕ} [NeZero q]

lemma quadratic_LFunction_im {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]

section
variable (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re)
include hs

lemma LSeries_character_summable :
    LSeriesSummable (toArithmeticFunction (fun n => χ n)) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs

lemma LSeries_character_eq :
    LSeries (toArithmeticFunction (fun n => χ n)) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

end

end

lemma LSeries_zeta_complex_eq {s } (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  simp

variable {q : ℕ} [NeZero q]

lemma LSeries_zetaMul_eq (χ : DirichletCharacter ℂ q)
    {s } (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' (by
      apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
      intro n hn
      simp [hn])
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]

variable {χ : DirichletCharacter ℂ q}

open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

lemma quadratic_LFunction_re_pos_of_no_root (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 (Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
        Complex.continuous_ofReal)).continuousOn
    (⟨hn,(show 0<(χ.LFunction 1).re by
        refine lt_of_le_of_ne (by
            apply ge_of_tendsto ((Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
                  Complex.continuous_ofReal)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
              Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le) ?_
        intro he
        apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
        apply Complex.ext
        · simpa using he.symm
        · simpa using quadratic_LFunction_im hχ hχ2  zero_lt_one).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)

end

section

open ArithmeticFunction

noncomputable def productCharacter {q r } (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)

lemma changeLevel_natCast {q m } (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rwa [ZMod.cast_natCast hqm] at h

variable {q r : ℕ}

lemma productCharacter_apply {n : ℕ} (χ)
    (ψ) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

lemma productCharacter_toArithmeticFunction (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,productCharacter_apply]

end

section

open Complex Filter Topology

open scoped ComplexOrder in
lemma zeta_product_residue_lower {P } {a } {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall 2 (7/4), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    (1-β)/(2*(2-β)) *Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := show DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧ ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B by
      have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4)) : 0 < s.re := by
        have := (closedBall_two_re_norm hs).1
        linarith
      have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2)) : ‖deriv P s‖ ≤ 4*B := by
        have hsub : Metric.closedBall s (1/4) ⊆ Metric.closedBall 2 (7/4) := by
          intro z hz
          apply Metric.mem_closedBall.mpr
          linarith [dist_triangle z s (2:ℂ), Metric.mem_closedBall.mp hz, Metric.mem_closedBall.mp hs]
        have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
          (by
              apply DifferentiableOn.diffContOnCl
              rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
              exact hP.mono (fun z hz => hsRe z (hsub hz))) (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
        linarith
      have hone : 1 ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
        norm_num [Metric.mem_closedBall,dist_eq_norm]
      have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
        by_cases hs1 : s = 1
        · subst s
          simpa only [dslope_same] using hder 1 hone
        · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
          exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr ((convex_closedBall 2 (3/2)).norm_image_sub_le_of_norm_deriv_le
                (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
                  ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
                    (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs)
      constructor
      · apply DifferentiableOn.diffContOnCl
        rw [closure_ball _ (by norm_num)]
        exact (show DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} by
            have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 1 :=
              (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
            have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
              fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
            exact (hz.mul hP).add ((Complex.differentiableOn_dslope hs).mpr hP)).mono
          (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
      · intro s hs
        have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
        calc
          _ ≤ _ := norm_add_le _ _
          _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; grind
          _ = _ := by ring
  obtain ⟨ha0,han⟩ := show 1- (P 1).re ≤ (H 2).re ∧ ∀ n, - (P 1).re ≤ signedTaylorCoeff H n by
      have hc : LSeries.abscissaOfAbsConv a < (2:ℝ) := (haC.trans_lt (by exact_mod_cast by norm_num))
      have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re :ℂ)/(s-1) := (show H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) by
            filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
              (lt_mem_nhds (by norm_num : 1<(2:ℂ).re))] with s hs
            rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) (show s≠1 by
                intro h
                simp [h] at hs),
              ←haP s hs,hR]
            simp)
      constructor
      · rw [he.self_of_nhds]
        have h := show 1 ≤ (LSeries a 2).re by
            have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
            have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
            have hterm : LSeries.term a 2 1 = a 1 := by simp
            rw [hterm] at hl
            exact (Complex.le_def.mp (ha1.trans hl)).1
        simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
        linarith
      · intro n
        unfold signedTaylorCoeff
        rw [he.iteratedDeriv_eq]
        change - (P 1).re ≤ signedTaylorCoeff (fun s => LSeries a s-((P 1).re :ℂ)/(s-1)) n
        rw [signedTaylorCoeff_sub (LSeries_analyticOnNhd a 2 (by simpa using hc)) (show AnalyticAt ℂ (fun s => ((P 1).re :ℂ)/(s-1)) 2 from analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)),signedTaylorCoeff_pole]
        linarith [show 0 ≤ signedTaylorCoeff (LSeries a) n by
            unfold signedTaylorCoeff
            rw [show (-1)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 = (n.factorial:ℂ)⁻¹*((-1)^n*iteratedDeriv n (LSeries a) 2) by ring]
            simpa using mul_nonneg (by positivity) ((Complex.nonneg_iff.mp (LSeries.iteratedDeriv_alternating ha hc n)).1)]
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : ∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n ≤(P 1).re/(2-β -1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by grind)).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/(2-β -1) := by
      grind
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    grind
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤ A*Q^4 /(3/2)^n := by
    apply show |signedTaylorCoeff (OAI.LargePrimeGaps.regularizedZetaProduct P) n| ≤ A * Q ^ 4 /(3 / 2)^n by
        have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num : (0:ℝ)<3/2) hf (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ)
        calc
          _ ≤ _ := Complex.abs_re_le_norm _
          _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n (OAI.LargePrimeGaps.regularizedZetaProduct P) 2‖ := by simp
          _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*(A * Q ^ 4)/(3 / 2)^n) := by gcongr
          _ = _ := by field_simp
  have hr := show (2 - β -1)/(2*(2 - β)) *Q^(-ε) ≤ (P 1).re by
      have hQ0 : 0 < Q := by linarith
      have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
      have hz0 : 0 < 2 - β := by linarith
      have hlogz : 0 < Real.log (2 - β) := Real.log_pos hz
      let N : ℕ := ⌈60*Real.log Q⌉₊
      have hNlo : 60*Real.log Q ≤ N := Nat.le_ceil _
      have hNhi : N < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
      have hρ1 : (2 - β)/(3/2) ≤ 5/6 := by linarith
      have hlogρ : Real.log (5/6) ≤ -(1/6) := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
        linarith
      have hres := residue_lower_bound_of_taylor (by positivity)
        (by norm_num) hz (by linarith) hn (by simpa [signedTaylorCoeff] using ha0) han (by
            have : 0 < N := by positivity
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne')) hv (by
            have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
              calc
                _ = Q^(-6) := by
                  rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
                  norm_num
                _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                _ = Q⁻¹ := Real.rpow_neg_one Q
            have hp : A*Q^4 *((2 - β)/(3/2))^N ≤ A/Q := by
              calc
                _ ≤ _ := mul_le_mul_of_nonneg_left (by
                    calc
                      _ ≤ _ := pow_le_pow_left₀ (show 0 ≤ (2 - β)/(3/2) by positivity) hρ1 N
                      _ = Real.exp (Real.log (5/6)*N) := by
                        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
                      _ ≤ Real.exp (Real.log Q* -10) := by
                        apply Real.exp_le_exp.mpr
                        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
                        nlinarith
                      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm) (by positivity)
                _ ≤ A*Q⁻¹ := by rw [mul_assoc]; gcongr
                _ = _ := by ring
            have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
            apply (div_le_iff₀ (by linarith)).mpr
            nlinarith)
      have hres' : (2 - β -1)/2 ≤ (P 1).re *((2 - β)*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left (by
          calc
            _ = _ := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
            _ ≤ Real.exp (Real.log (2 - β)+ Real.log Q *ε) := by
              apply Real.exp_le_exp.mpr
              have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
              have h2 := mul_le_mul_of_nonneg_left (show 60*Real.log (2 - β) ≤ ε by
                  have := Real.log_le_sub_one_of_pos hz0
                  linarith) hlogQ.le
              nlinarith
            _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]) (by
          by_contra! h
          have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
          linarith))
      rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
  grind

end

open Complex Filter Set Finset ArithmeticFunction

lemma LSeries_zeta_complex_summable {s } (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]

lemma quadratic_residue_lower_of_no_root {q } [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    (1-β)/(2*(2-β)) *((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [Complex.mul_re,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (show (riemannZeta β).re<0 by
        have hb := (Complex.re_le_norm (zetaRegular β)).trans (zetaRegular_norm_le_seventeen (by
            rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
              Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
            linarith))
        rw [zetaRegular_eq (show 0<β by linarith) (by
            intro h
            have := congrArg Complex.re h
            simp at this
            linarith),Complex.sub_re,←Complex.ofReal_one,
          ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
        have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith)).mpr (by linarith)
        linarith).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by linarith) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2  zero_lt_one)

lemma biquadratic_residue_lower_of_root {q r } [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : 12*(21*16^3*((r:ℝ)+1)^2) ≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    (1-β)/(2*(2-β)) *((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    by fun_prop
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
     
    hd.differentiableOn (by positivity) (fun s hs => show ‖ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s‖≤ 16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 by
        have hp' := LFunction_norm_polynomial hp hs
        simp only [Nat.cast_mul] at hp'
        calc
          _ ≤ 16*((r:ℝ)+1) *(16*((q:ℝ)+1))*(16*((r:ℝ)*q+1)) := by
            simp only [norm_mul]
            gcongr
            · exact LFunction_norm_polynomial hψ hs
            · exact LFunction_norm_polynomial hχ hs
          _ ≤ _ := by nlinarith [mul_nonneg (show (0:ℝ)≤r from Nat.cast_nonneg r) (Nat.cast_nonneg q)]) (by positivity) hq1 hq
    (by nlinarith)
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => by
          rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
          exact ArithmeticFunction.LSeriesSummable_mul
            (ArithmeticFunction.LSeriesSummable_mul
              (ArithmeticFunction.LSeriesSummable_mul (LSeries_zeta_complex_summable hs) (LSeries_character_summable ψ hs))
              (LSeries_character_summable χ hs)) (LSeries_character_summable _ hs)))
    (fun s hs => by
        have hz := LSeries_zeta_complex_summable hs
        have hχ := LSeries_character_summable ψ hs
        have hψ := LSeries_character_summable χ hs
        rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
          ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) (LSeries_character_summable (productCharacter ψ χ) hs),
          ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
          ArithmeticFunction.LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
          LSeries_character_eq ψ hs,LSeries_character_eq χ hs,
          LSeries_character_eq _ hs]
        ring) (by simp [P,hz]) (by simp [P,Complex.mul_im,show (ψ.LFunction 1).im=0 by simpa using quadratic_LFunction_im hψ hψ2  zero_lt_one,show (χ.LFunction 1).im=0 by simpa using quadratic_LFunction_im hχ hχ2  zero_lt_one,show ((productCharacter ψ χ).LFunction 1).im=0 by simpa using quadratic_LFunction_im hp (by simp [productCharacter,mul_pow,←map_pow,hψ2,hχ2])  zero_lt_one])
  have := hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this

lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by grind
  have hβ₀1 : β₀<1 := by grind
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by grind
    obtain ⟨K,hK,hgrowth⟩ := show ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ, 1- ε / 4 ≤ s.re → ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*(ε / 4)) by
        obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power (by linarith : 0<ε/4) (by linarith : ε/4≤1/2)
        refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
        have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
          (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
        grind [regularSeries_character_eq]
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by grind
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      grind
    have hp : productCharacter ψ χ≠1 :=
      by
          intro h
          have hc := congrArg DirichletCharacter.conductor (by
              calc
                _ = ψ.changeLevel (dvd_mul_right (r + 1) q)*χ.changeLevel (dvd_mul_left q (r + 1)) *
                    χ.changeLevel (dvd_mul_left q (r + 1)) := by rw [mul_assoc,←pow_two,show χ.changeLevel (dvd_mul_left q (r + 1)) ^2=1 by rw [←map_pow,hχ2,map_one],mul_one]
                _ = _ := by rw [show ψ.changeLevel (dvd_mul_right (r + 1) q)*χ.changeLevel (dvd_mul_left q (r + 1))=1 from h,one_mul])
          rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
            hψprim,hχprim] at hc
          exact hqr hc
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by grind
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          grind
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←Real.rpow_add hQ0]; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            (1-β)/(2*(2-β)) *((q:ℝ)+1)^(-(ε/2)) := by
          grind
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by grind
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by grind) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => grind
    | succ q => grind

lemma finite_positive_lower {ι } (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    grind

lemma LFunction_one_finite_lower (N) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    grind
