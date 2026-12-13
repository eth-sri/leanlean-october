module

public import OAI.NumberTheory.DirichletL.Moments.SecondRetainedRatioScalar
public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalLedger
public import OAI.NumberTheory.DirichletL.Moments.FirstSourceConductorCaps

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondCapacitySourceShift
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondNonexceptionalScalar CenteredMomentSecondPhysicalLedger
open CenteredMomentSectorLocalization CenteredMomentSourceBlockWindows
open CenteredMomentSecondRadicalBudget CenteredMomentSecondWholeKernel CenteredMomentSourceRow

theorem effective_upper (η:Character)(t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(U:Finset <| CommonIndex C D)
    (R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0):
    dyadicScale (n 0)≤4*secondEffectiveScale C D
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K:=by
  obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hz with hpart
  · obtain ⟨I,hI,hIs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨J,hJ,hterm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hIs
    have hw: (_:ℝ)≠0:=Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hterm).2).2
    have hh:=dyadicWeight_support (n 0) (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).1).1 |>.1
    linarith
  · exact False.elim <| hz rfl

lemma adjusted_row_lower (k h x y:ℝ)(hk:0<k)(hh:0<h)(hx:0<x)(hy:0<y):
    x*y/k≤h*max 1 (1/(k*h/(x*y))):=le_of_eq_of_le (by field_simp) <| mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le

lemma scalar_capacity_shift (Z F q U V H K a c d k h x y:ℝ)
    (hZ:1<Z)(hF:0<F)(hq:0<q)(hU:1≤U)(hV:0<V)(hH:0<H)(hK:0<K)(ha:0<a)
    (hc:0<c)(hd:0<d)(hk:0<k)(hh:0<h)(hx:0<x)(hy:0<y)
    (g:ℝ)(hg:0<g)(hgc:g≤c)
    (hscale:k≤4*(K*g*V/(c*d)))(hleft:a*H/c≤x)(hright:a*H/d≤y):
    Real.logb Z (H/c)-Real.logb Z (F*q*U*V*h*max 1 (1/(k*h/(x*y))))≤
      Real.logb Z K-Real.logb Z q-Real.logb Z H+Real.logb Z (4/(F*a^2)):=by
  have hl:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos ha hH) hc) hleft
  have hr:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos ha hH) hd) hright
  have hs:=Real.logb_le_logb_of_le hZ hk hscale
  have hg':=Real.logb_le_logb_of_le hZ hg hgc
  have hu' :=Real.logb_nonneg hZ hU
  have hrow:=Real.logb_le_logb_of_le hZ (div_pos (mul_pos hx hy) hk)
    <| adjusted_row_lower k h x y hk hh hx hy
  simp (disch := positivity) only [Real.logb_mul,Real.logb_div,Real.logb_pow] at hl hr hs hrow ⊢
  linarith

def adjustedEnvelopeRef (qref:ℝ)(C D:HeckeIdeal)(U:Finset <| CommonIndex C D)(n:Fin 4→ℤ):ℝ:=
  (fixedFactor:ℝ)*qref*(∏P∈U,P.val).absNorm*
    ⟮nonunitFrequencyGenerator C D U⟯.absNorm*dyadicScale (n 1)*
    max 1 (1/(dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))))

variable (η:Character) (t:ℝ) (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (C D:HeckeIdeal) (hC:Supported C)
  (hD:Supported D) (hCD:primeSupport C=primeSupport D) (U:Finset <| CommonIndex C D) (R:ℝ)
  (rows:Finset HeckeO) (W:𝒮ℂ) (K H a Z qref:ℝ) (n:Fin 4→ℤ) (hq:0<qref) (hK:0<K) (hH:0<H) (ha:0<a)
  (hZ:1<Z) (hlower:∀I:HeckeIdeal,β I≠0→a*H≤𝒩 I)
  (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)
include hCD hq hK hH ha hZ hlower hne

theorem actual_capacity_shift_reference :
    Real.logb Z (H/𝒩 C)-Real.logb Z (adjustedEnvelopeRef qref C D U n)≤
      Real.logb Z K-Real.logb Z qref-Real.logb Z H+
        Real.logb Z (4/((fixedFactor:ℝ)*a^2)):=by
  have hc:=CenteredMomentFirstScale.norm_pos C hC.1
  have hd:=CenteredMomentFirstScale.norm_pos D hD.1
  have hg:=CenteredMomentFirstScale.norm_pos ⟮commonFrequencyGenerator C D⟯
    <| Ideal.span_singleton_eq_bot.not.mpr <| commonFrequencyGenerator_ne_zero C D hC
  have hv:=CenteredMomentFirstScale.norm_pos ⟮nonunitFrequencyGenerator C D U⟯
    <| Ideal.span_singleton_eq_bot.not.mpr <| nonunitFrequencyGenerator_ne_zero C D hC U
  have hu1:1≤𝒩 (∏P∈U,P.val):=by exact_mod_cast (show 1≤(∏P∈U,P.val).absNorm from by exact_mod_cast (common_product_pos C D hC U))
  have hf:0<(fixedFactor:ℝ):=by exact_mod_cast fixedFactor_pos
  have hdiv:⟮commonFrequencyGenerator C D⟯∣C:=by
    simpa only [primary_span_supported C hC] using (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (commonFrequencyGenerator_dvd C D hC hD hCD).1)
  have hgc:=CenteredMomentFirstSourceConductorCaps.divisor_norm_le _ C hC.1 hdiv
  have hh:=physicalBlock_scale_lower η t S β C D hC hD U R rows W K n a H ha hlower hne
  have hl:a*H/𝒩 C≤dyadicScale (n 2):=by
    convert (le_div_iff₀ ha |>.mp hh.1) using 1 ; ring
  have hr:a*H/𝒩 D≤dyadicScale (n 3):=by
    convert (le_div_iff₀ ha |>.mp hh.2) using 1 ; ring
  have hs:=effective_upper η t S β C D hC hD U R rows W K n hne
  have he:secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K=
      K*𝒩 ⟮commonFrequencyGenerator C D⟯*
        Ideal.absNorm ⟮nonunitFrequencyGenerator C D U⟯/(𝒩 C*D.absNorm):=by
    simp only [secondEffectiveScale,map_mul,norm_mul,mul_pow,
      ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
    ring
  rw [he] at hs
  exact scalar_capacity_shift Z (fixedFactor:ℝ) qref
    𝒩 (∏P∈U,P.val) 𝒩 ⟮nonunitFrequencyGenerator C D U⟯
    H K a 𝒩 C 𝒩 D (dyadicScale <| n 0) (dyadicScale <| n 1)
    (dyadicScale <| n 2) (dyadicScale <| n 3) hZ hf hq hu1 hv hH hK ha hc hd
    (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _)
    𝒩 ⟮commonFrequencyGenerator C D⟯ hg hgc hs hl hr

theorem actual_capacity_shift_reference_right :
    Real.logb Z (H/𝒩 D)-Real.logb Z (adjustedEnvelopeRef qref C D U n)≤
      Real.logb Z K-Real.logb Z qref-Real.logb Z H+
        Real.logb Z (4/((fixedFactor:ℝ)*a^2)):=by
  have hc:=CenteredMomentFirstScale.norm_pos C hC.1
  have hd:=CenteredMomentFirstScale.norm_pos D hD.1
  have hg:=CenteredMomentFirstScale.norm_pos ⟮commonFrequencyGenerator C D⟯
    <| Ideal.span_singleton_eq_bot.not.mpr <| commonFrequencyGenerator_ne_zero C D hC
  have hv:=CenteredMomentFirstScale.norm_pos ⟮nonunitFrequencyGenerator C D U⟯
    <| Ideal.span_singleton_eq_bot.not.mpr <| nonunitFrequencyGenerator_ne_zero C D hC U
  have hu1:1≤𝒩 (∏P∈U,P.val):=by exact_mod_cast (show 1≤(∏P∈U,P.val).absNorm from by exact_mod_cast (common_product_pos C D hC U))
  have hf:0<(fixedFactor:ℝ):=by exact_mod_cast fixedFactor_pos
  have hdiv:⟮commonFrequencyGenerator C D⟯∣D:=by
    simpa only [primary_span_supported D hD] using (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr (commonFrequencyGenerator_dvd C D hC hD hCD).2)
  have hgc:=CenteredMomentFirstSourceConductorCaps.divisor_norm_le _ D hD.1 hdiv
  have hh:=physicalBlock_scale_lower η t S β C D hC hD U R rows W K n a H ha hlower hne
  have hl:a*H/𝒩 C≤dyadicScale (n 2):=by
    convert (le_div_iff₀ ha |>.mp hh.1) using 1 ; ring
  have hr:a*H/𝒩 D≤dyadicScale (n 3):=by
    convert (le_div_iff₀ ha |>.mp hh.2) using 1 ; ring
  have hs:=effective_upper η t S β C D hC hD U R rows W K n hne
  have he:secondEffectiveScale C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K=
      K*𝒩 ⟮commonFrequencyGenerator C D⟯*
        Ideal.absNorm ⟮nonunitFrequencyGenerator C D U⟯/(𝒩 C*D.absNorm):=by
    simp only [secondEffectiveScale,map_mul,norm_mul,mul_pow,
      ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
    ring
  rw [he] at hs
  have hh':=scalar_capacity_shift Z (fixedFactor:ℝ) qref
    𝒩 (∏P∈U,P.val) 𝒩 ⟮nonunitFrequencyGenerator C D U⟯
    H K a 𝒩 D 𝒩 C (dyadicScale <| n 0) (dyadicScale <| n 1)
    (dyadicScale <| n 3) (dyadicScale <| n 2) hZ hf hq hu1 hv hH hK ha hd hc
    (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _)
    𝒩 ⟮commonFrequencyGenerator C D⟯ hg hgc (by
      simpa only [mul_comm 𝒩 C 𝒩 D] using hs) hr hl
  simpa only [adjustedEnvelopeRef,mul_comm (dyadicScale <| n 3) <| dyadicScale <| n 2] using hh'

end OAI.SevenEighths.CenteredMomentSecondCapacitySourceShift
