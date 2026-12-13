module

public import OAI.NumberTheory.DirichletL.Reflection.OriginalDictionary

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CompletedGauss CanonicalRowCompletion

section
variable (R Q Q₀ : EisIdeal)

lemma poolPrimeFamily_pairwise :
    Pairwise <| Function.onFun IsCoprime (poolPrimeFamily R Q Q₀).ideal := fun P T hPT => Ideal.isCoprime_of_isMaximal <| Subtype.val_injective.ne hPT

variable (P : FreeReflection.pool R Q Q₀)

lemma poolPrimeFamily_period :
    IsCoprime Q₀ <| poolPrimeFamily R Q Q₀ |>.ideal P := by
  apply maximal_coprime_of_not_dvd _ _ ?_ |>.symm
  intro h
  exact FreeReflection.pool_free R Q Q₀ P <| Ideal.dvd_iff_le.mp h

lemma poolPrimeFamily_odd :
    ringChar (Eis⧸(poolPrimeFamily R Q Q₀).ideal P)≠2 := FreeReflection.pool_odd R Q Q₀ P

end

section
variable (R I Q Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hQ : Q≠0)
  (hpow : rowPowerfulPart R=rowPowerfulPart I) (hmask : rowMaskPart R Q=rowMaskPart I Q)
  (P : FreeReflection.pool R Q Q₀)
include hR hI hQ hpow hmask

lemma poolPrimeFamily_fiber_row_coprime :
    IsCoprime (poolPrimeFamily R Q Q₀ |>.ideal P) <| rowResidualPart I Q := by
  apply maximal_coprime_of_not_dvd
  exact FreeReflection.pool_nonresidual I Q Q₀
    <| nonresidualPoolEquiv R I Q Q₀ hR hI hQ hpow hmask P

lemma poolPrimeFamily_fiber_divides :
    (poolPrimeFamily R Q Q₀).ideal P∣I*Q :=
  FreeReflection.pool_divides I Q Q₀ hI hQ <| nonresidualPoolEquiv R I Q Q₀ hR hI hQ hpow hmask P

end

lemma poolPrimeFamily_fiber_exponent (R I F Q Q₀ : EisIdeal)
    (hR : R≠0) (hI : I≠0) (hQ : Q≠0)
    (hpow : rowPowerfulPart R=rowPowerfulPart I) (hmask : rowMaskPart R Q=rowMaskPart I Q)
    (P : FreeReflection.pool R Q Q₀) :
    completedLocalExponent I F (poolPrimeFamily R Q Q₀ |>.ideal P)=completedLocalExponent R F P.val :=
  nonresidualPoolEquiv_exponent R I F Q Q₀ hR hI hQ hpow hmask P

open InverseTerminalWidths InverseMoment

section
variable {ι : Type*} [Fintype ι] (I Q : EisIdeal) (hI : I≠0) (hQ : Q≠0) (P : ι→EisIdeal)
  [∀ i,P i |>.IsMaximal] (hcop : Pairwise fun i j => IsCoprime (P i) <| P j)
  (hpool : ∀ i,P i∣I*Q) (hres : ∀ i,¬P i∣rowResidualPart I Q)
include hI hcop hpool hres

lemma nonresidual_prime_product_square_dvd :
    (∏ i,P i)^2∣rowPowerfulPart I*Q^2 := by
  rw [←Finset.prod_pow]
  apply Fintype.prod_dvd_of_coprime fun i j hij => hcop hij |>.pow
  intro i
  have hp := Ideal.prime_of_isPrime (NeZero.ne <| P i) (inferInstance : (P i).IsPrime)
  by_cases hi : P i∣I
  · exact nonresidual_prime_square_dvd I Q (P i) hI hp hi (hres i) |>.trans
      <| mul_dvd_mul_left _ <| pow_dvd_pow_of_dvd (rowMaskPart_dvd I Q) 2
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_mul.mp (hpool i) |>.resolve_left hi) 2) _

include hQ in
lemma nonresidual_prime_product_width (Z : ℝ) (hZ : 1<Z) :
    2*normWidth Z (∏ i,P i)≤normWidth Z (rowPowerfulPart I)+2*normWidth Z Q := by
  have hn := QuadraticMainBoundary.norm_le_of_dvd (mul_ne_zero (rowPowerfulPart_ne_zero I) <| pow_ne_zero 2 hQ) <| nonresidual_prime_product_square_dvd I Q hI P hcop hpool hres
  have hp : 0<𝒩 (∏ i,P i) := actual_ideal_norm_pos _
    <| Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| P i
  have hpn := actual_ideal_norm_pos _ <| rowPowerfulPart_ne_zero I
  have hqn := actual_ideal_norm_pos Q hQ
  simp only [map_pow,map_mul,Nat.cast_pow,Nat.cast_mul] at hn
  have hh := Real.logb_le_logb_of_le hZ (sq_pos_of_pos hp) hn
  rw [Real.logb_pow,Real.logb_mul hpn.ne' <| pow_ne_zero 2 hqn.ne',Real.logb_pow] at hh
  assumption

end

lemma original_optional_powerful_width (J I Q Q₀ : EisIdeal) (hJ : J≠0) (hI : I≠0) (hQ : Q≠0)
    (hpower : rowPowerfulPart J=rowPowerfulPart I) (hmask : rowMaskPart J Q=rowMaskPart I Q)
    (A : Finset <| FreeReflection.pool J Q Q₀) (Z : ℝ) (hZ : 1<Z) :
    2*normWidth Z (∏ b : A,(poolPrimeFamily J Q Q₀ |>.restrict A).ideal b)≤
      normWidth Z (rowPowerfulPart I)+2*normWidth Z Q := nonresidual_prime_product_width I Q hI hQ (poolPrimeFamily J Q Q₀ |>.restrict A).ideal
    (poolPrimeFamily J Q Q₀ |>.restrict_pairwise (poolPrimeFamily_pairwise J Q Q₀) A)
    (poolPrimeFamily_fiber_divides J I Q Q₀ hJ hI hQ hpower hmask ·.val)
    (fun b => FreeReflection.pool_nonresidual I Q Q₀
      <| CanonicalRowCompletion.nonresidualPoolEquiv J I Q Q₀ hJ hI hQ hpower hmask b.val) Z hZ

lemma frozenExtracted_width_le {ι : Type*} [Fintype ι] (G : PrimeFamily ι)
    (j : ι→ℕ) (e : ι→Fin 3) (v : Fin 3) (Z : ℝ) (hZ : 1<Z) :
    normWidth Z (frozenExtracted G j e v)≤normWidth Z (∏ i,G.ideal i) := by
  have hd : reflectionExtractedDivisor G.ideal j e v∣∏ i,G.ideal i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    unfold reflectionExtractedPrime
    split_ifs
    · rfl
    · exact one_dvd _
  rw [←frozenExtracted_eq_ideal] at hd
  exact Real.logb_le_logb_of_le hZ (actual_ideal_norm_pos _ <| frozenExtracted_ne_zero G j e v) <| QuadraticMainBoundary.norm_le_of_dvd
    (Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| G.ideal i) hd

end
open scoped Classical
open ActualEisensteinCubic CompletedGauss InverseTerminalWidths InverseMoment

theorem original_optional_terminal_saving
    (J I F B R Q₀ : EisIdeal) (hJ : J≠0) (hI : I ≠ 0) (hF : F ≠ 0) (hB : B ≠ 0) (hR : R ≠ 0)
    (hpower : rowPowerfulPart J=rowPowerfulPart I)
    (hmask : rowMaskPart J (B*F*R)=rowMaskPart I (B*F*R))
    (A : Finset <| FreeReflection.pool J (B*F*R) Q₀)
    (e : A→Fin 3)
    (Z F₀ N V M z₀ c cstar O₀ H za Nstar hhat v ell el d η τ π Ck CO CH Cf : ℝ)
    (hZ : 1 < Z) (hCk : 0 < Ck) (hCO : 0 < CO) (hCH : 0 < CH) (hCf : 0 < Cf)
    (hk : 𝒩 I ≤ Ck * Z ^ M)
    (hpow : Z ^ O₀ / CO ≤ 𝒩 (rowPowerfulPart I))
    (hrow : Z ^ H / CH ≤ 𝒩 (rowResidualPart I <| B * F * R))
    (hf : 𝒩 F ≤ Cf * Z ^ V)
    (hlogH : Real.log (CH * Ck * CO) / Real.log Z ≤ η)
    (hlogT : Real.log (widthConstant B Ck CO CH Cf) / Real.log Z ≤ η)
    (hinv : CanonicalMargins F₀ M (normWidth Z R) z₀ c) (hF₀ : F₀ = N + V)
    (hscale : Nstar = N - 3 * hhat) (hV : V ≤ d) (hh : hhat ≤ d + η)
    (hM : 0 ≤ M) (hO : 0 ≤ O₀) (hz : 0 ≤ za) (hzcap : za ≤ z₀)
    (hv : 0 ≤ v) (hl : 0 ≤ ell) (he : -η ≤ el)
    (hret : v + 3 * ell + el ≤
      terminalDualWidth Z H za Nstar (poolPrimeFamily J (B*F*R) Q₀ |>.restrict A).ideal (completedLocalExponent J F ·.val.val) e + τ)
    (hc : 0 < cstar) (hmargin : cstar / 2 ≤ c) (hd : d ≤ cstar / 200)
    (hη : η ≤ cstar / 1000) (hτ : τ ≤ cstar / 1000) (hπ : π ≤ cstar / 1000) :
    InverseTerminalWidths.reflectedExponent 0 H
      (normWidth Z (frozenExtracted (poolPrimeFamily J (B*F*R) Q₀ |>.restrict A) (completedLocalExponent J F ·.val.val) e 0))
      (normWidth Z (frozenExtracted (poolPrimeFamily J (B*F*R) Q₀ |>.restrict A) (completedLocalExponent J F ·.val.val) e 2))
      za v ell el (terminalDualWidth Z H za Nstar (poolPrimeFamily J (B*F*R) Q₀ |>.restrict A).ideal (completedLocalExponent J F ·.val.val) e) + O₀/2 + π ≤
        F₀ - cstar / 4 := by
  let G := poolPrimeFamily J (B*F*R) Q₀ |>.restrict A
  let j := fun a : A => completedLocalExponent J F a.val.val
  have hQ := mul_ne_zero (mul_ne_zero hB hF) hR
  have hj : (fun i => completedLocalExponent I F <| G.ideal i)=j := by
    funext i
    exact poolPrimeFamily_fiber_exponent J I F (B*F*R) Q₀ hJ hI hQ hpower hmask i.val
  have hh := actual_terminal_saving I F B R hI hF hB hR G.ideal
    (poolPrimeFamily J (B*F*R) Q₀ |>.restrict_pairwise (poolPrimeFamily_pairwise J (B*F*R) Q₀) A)
    (poolPrimeFamily_fiber_divides J I (B*F*R) Q₀ hJ hI hQ hpower hmask ·.val)
    (fun a => FreeReflection.pool_nonresidual I (B*F*R) Q₀
      <| CanonicalRowCompletion.nonresidualPoolEquiv J I (B*F*R) Q₀ hJ hI hQ hpower hmask a.val) e
    Z F₀ N V M z₀ c cstar O₀ H za Nstar hhat v ell el d η τ π Ck CO CH Cf
    hZ hCk hCO hCH hCf hk hpow hrow hf hlogH hlogT hinv hF₀ hscale hV hh
    hM hO hz hzcap hv hl he (by
      rw [hj]
      exact hret) hc hmargin hd hη hτ hπ
  rw [hj,← frozenExtracted_eq_ideal G j e 0,← frozenExtracted_eq_ideal G j e 2] at hh
  convert hh using 1
  unfold InverseTerminalWidths.reflectedExponent
  ring

end OAI.SevenEighths.InverseReflectedPhase
