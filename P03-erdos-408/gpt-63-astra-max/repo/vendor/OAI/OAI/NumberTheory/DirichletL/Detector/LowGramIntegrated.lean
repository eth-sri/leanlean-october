module

public import OAI.NumberTheory.DirichletL.Detector.GramInfiniteEstimate
public import OAI.NumberTheory.DirichletL.Detector.LowSlotWeights

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section

variable (M P Y δ : ℝ)

lemma nonexceptional_scale_identity (hM : 0<M) (hP : 0<P) (hY : 0<Y) :
    P*(Y/(M*P))^(-1+δ)=M^(1-δ)*P^(2-δ)*Y^(-1+δ) := by
  rw [Real.div_rpow hY.le (mul_pos hM hP).le,Real.mul_rpow hM.le hP.le,div_eq_mul_inv,mul_inv_rev,
    ←Real.rpow_neg hM.le,←Real.rpow_neg hP.le]
  have he : P*P^(-(-1+δ))=P^(2-δ) := by
    conv_lhs => lhs;rw [←Real.rpow_one P]
    rw [←Real.rpow_add hP]
    congr 1
    ring
  grind

lemma nonexceptional_scale_loss (hM : 1≤M) (hP : 1≤P) (hY : 0<Y)
    (hδ : 0≤δ) :
    P*(Y/(M*P))^(-1+δ)≤M*(P^2/Y)*Y^δ := by
  have hm := lt_of_lt_of_le zero_lt_one hM
  rw [nonexceptional_scale_identity M P Y δ hm (lt_of_lt_of_le zero_lt_one hP) hY]
  have hmp : M^(1-δ)≤M := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM <| show 1-δ≤1 by linarith
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (mul_le_mul hmp (by
        simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hP <| show 2-δ≤2 by linarith) (by positivity) hm.le) <| by positivity) <| by rw [Real.rpow_add hY,Real.rpow_neg_one];ring

end
open scoped Classical ContDiff
open ProbePhysical CanonicalQuadraticSieve CompletedGauss RayFourExpansion
open CenteredMomentGaussEnergy EisensteinSchwartzPoisson

theorem actual_additive_gram_bound (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (a b M₀ : ℝ) (ha : 0<a) (hab : a<b) (hM₀ : 0≤M₀)
    (W : ℝ→ℂ) (hcompact : HasCompactSupport W) (hs : Function.support W⊆Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (hWM : ∀x,‖W x‖≤M₀) :
    ∃J : ℕ,∀(S : EisIdeals)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→∀U : 𝒮ℂ,
    ∃K : ℝ,0<K ∧ ∀(σ : RayRing)(v Y Q : ℝ)(hY : 1≤Y),0<Q→1≤Y^2/Q→
      ‖gaussEnergy (lowGaussColumns W hcompact Y <| lt_of_lt_of_le zero_lt_one hY)
        (fun I=>primaryGenerator I.val) (supported_span_primaryGenerator_iff _ |>.mpr ·.property)
        (lowGaussColumn (calibrationForSet S hS) W Y σ v) U Q‖≤
      K*(1+|v|)^J*(Q/Y)*(1+(Y^2/Q) ^ᵣ (1/6)+(Y^2/Q)^2/Y)*Y^δ := by
  obtain ⟨J,H₁,H₂,K₁,K₂,hK₁,hK₂,hbound⟩ := original_energy_nonzero_bound δ (1/12) hδ hδ1
    (by norm_num) (by norm_num) a b M₀ ha hab hM₀ W hcompact hs hW hWM
  obtain ⟨K₀,hK₀,hzero⟩ := lowGramZeroMode_source_bound a b M₀ ha hM₀
  refine ⟨J,?_⟩
  intro S hS hbad U
  let M : ℝ := Ideal.absNorm <| jointFixedModulus S hS
  have hM : 1≤M := by dsimp [M];exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| jointFixedModulus_nonzero S hS
  let A₀ := K₀*‖paperRadialFourier U 0‖
  let A₁ := K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*M
  let A₂ := K₂*H₂.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*M ^ᵣ (1/12)
  have hA₀ : 0≤A₀ := by dsimp [A₀];positivity
  have hA₁ : 0≤A₁ := by dsimp [A₁];positivity
  have hA₂ : 0≤A₂ := by dsimp [A₂];positivity
  refine ⟨1+A₀+A₁+A₂,by positivity,?_⟩
  intro σ v Y Q hY hQ hP
  have hy := lt_of_lt_of_le zero_lt_one hY
  let P := Y^2/Q
  have hp := hP
  let Z := lowGramZeroMode (calibrationForSet S hS) W hcompact Y hy σ v U Q
  let E := gaussEnergy (lowGaussColumns W hcompact Y hy) (fun I=>primaryGenerator I.val)
    (supported_span_primaryGenerator_iff _ |>.mpr ·.property)
    (lowGaussColumn (calibrationForSet S hS) W Y σ v) U Q
  have hn := hbound S hS hbad σ U v Y Q hy hQ
  have hz : ‖Z‖≤A₀*(Q/Y) := by
    convert (hzero S hS W hcompact hs hWM Y hY σ v U Q hQ.le) using 1 ; dsimp [Z,A₀] ; ring
  have hgood : K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*(Q/Y)*P*
      (Y/(M*P))^(-1+δ)≤A₁*(1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ := by
    convert (mul_le_mul_of_nonneg_left (nonexceptional_scale_loss M P Y δ hM hp hy hδ.le)
      <| show 0≤K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*(Q/Y) by positivity) using 1 <;> (try dsimp [A₁]) <;> ring
  have henergy : ‖E‖≤A₀*(Q/Y)+A₁*(1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ+A₂*(Q/Y)*P ^ᵣ (1/6) := by
    have hn' : ‖E-Z‖≤A₁*(1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ+A₂*(Q/Y)*P ^ᵣ (1/6) := by
      apply hn.trans
      exact add_le_add hgood <| by linarith
    calc
      _=‖E-Z+Z‖ := by congr 1;ring
      _≤_ := norm_add_le _ _
    linarith
  let B := (1+|v|)^J*(Q/Y)*(1+P ^ᵣ (1/6)+P^2/Y)*Y^δ
  have hb : 0≤B := by dsimp [B];positivity
  have hh : 1≤(1+|v|)^J := one_le_pow₀ <| by linarith [abs_nonneg v]
  have hyd := Real.one_le_rpow hY hδ.le
  have hshape : 1≤1+P ^ᵣ (1/6)+P^2/Y := by
    have hpow : 0≤P ^ᵣ (1/6) := by positivity
    have hratio : 0≤P^2/Y := by positivity
    linarith
  have hb₀ := calc
      Q/Y=(1:ℝ)*(Q/Y)*1*1 := by ring
      _≤B := by dsimp [B];gcongr
  have hb₁ : (1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ≤B := by
    dsimp [B]
    gcongr
    have hpow : 0≤P ^ᵣ (1/6) := by positivity
    linarith
  have hb₂ : Q/Y*P ^ᵣ (1/6)≤B := by
    calc
      _=(1:ℝ)*(Q/Y)*P ^ᵣ (1/6)*1 := by ring
      _≤B := by
        dsimp [B]
        gcongr
        have hratio : 0≤P^2/Y := by positivity
        linarith
  change ‖E‖≤_
  calc
    _ ≤ A₀*B+A₁*B+A₂*B :=
      le_trans (by convert henergy using 1 ; ring) <| add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb₀ hA₀)
      <| mul_le_mul_of_nonneg_left hb₁ hA₁) <| mul_le_mul_of_nonneg_left hb₂ hA₂
    _≤(1+A₀+A₁+A₂)*B := by nlinarith
    _=_ := by ring

end OAI.SevenEighths.ProbeGramCommon

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical ContDiff
open CanonicalQuadraticSieve CompletedGauss RayFourExpansion CenteredMomentGaussEnergy

theorem lowSeparatedIntegrand_actual_gram (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (a b M : ℝ) (ha : 0<a) (hab : a<b) (hM : 0≤M)
    (W1 : ℝ→ℂ) (hW1c : HasCompactSupport W1) (hW1 : Function.support W1⊆Set.Icc a b)
    (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M)
    (a₀ b₀ : ℝ) (ha₀ : 0<a₀) (hb₀ : 0<b₀) :
    ∃J : ℕ,∀(S : EisIdeals)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→
      ∃K : ℝ,0<K ∧ ∀(W0 : ℝ→ℂ)(X Y : ℝ)(hX : 0<X)(hY : 1≤Y)
        (B : RayRing→Eis→ℂ)(v : ℝ),1≤Y^2/lowPhysicalScale (calibrationForSet S hS) X Y→
      ‖lowSeparatedIntegrand (calibrationForSet S hS) W0 W1 (lowOuterCutoff a₀ b₀) X Y B v‖≤
        ‖mellin W0 <| (v:ℂ)*Complex.I‖*
        Real.sqrt (K*(1+|v|)^J*(lowPhysicalScale (calibrationForSet S hS) X Y/Y)*
          (1+(Y^2/lowPhysicalScale (calibrationForSet S hS) X Y) ^ᵣ (1/6)+
            (Y^2/lowPhysicalScale (calibrationForSet S hS) X Y)^2/Y)*Y^δ)*
        ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a₀ b₀ ha₀ hb₀
          (lowPhysicalScale (calibrationForSet S hS) X Y)
          <| lowPhysicalScale_pos _ X Y hX <| lt_of_lt_of_le zero_lt_one hY,‖B σ m‖^2) := by
  obtain ⟨J,hgram⟩ := ProbeGramCommon.actual_additive_gram_bound δ hδ hδ1 a b M ha hab hM
    W1 hW1c hW1 hW1s hWM
  refine ⟨J,?_⟩
  intro S hS hbad
  obtain ⟨K,hK,hgram⟩ := hgram S hS hbad <| lowGaussMajorant a₀ b₀ ha₀ hb₀
  refine ⟨K,hK,?_⟩
  intro W0 X Y hX hY B v hP
  have hy := lt_of_lt_of_le zero_lt_one hY
  let Q := lowPhysicalScale (calibrationForSet S hS) X Y
  have hQ : 0<Q := lowPhysicalScale_pos _ X Y hX hy
  let A := K*(1+|v|)^J*(Q/Y)*(1+(Y^2/Q) ^ᵣ (1/6)+(Y^2/Q)^2/Y)*Y^δ
  have hbound (σ : RayRing) :=
    Complex.re_le_norm _ |>.trans <| hgram σ v Y Q hY hQ hP
  apply lowSeparatedIntegrand_actual_energies a₀ b₀ ha₀ hb₀ (calibrationForSet S hS)
    W0 W1 hW1c X Y hX hy B v |>.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
  exact le_of_le_of_eq (Finset.sum_le_sum fun σ _=>mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt <| hbound σ) <| Real.sqrt_nonneg _)
    (Finset.mul_sum ..).symm

open MeasureTheory

lemma low_mellin_sqrt_weight_bound (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (hWs : ContDiff ℝ ∞ W) (J : ℕ) :
    ∃C : ℝ,0<C ∧ ∀v : ℝ,
      ‖mellin W <| (v:ℂ)*Complex.I‖*Real.sqrt ((1+|v|)^J)≤C/(1+v^2) := by
  obtain ⟨C,hC,hb⟩ := CubicReflectionKernel.compact_source_mellin_strip_decay W a b ha hW hWs 0 0 <| J+2
  refine ⟨C,hC,?_⟩
  intro v
  apply CubicReflectionKernel.weighted_two_to_cauchy (by positivity) v
  have hp : 1≤(1+|v|)^J := one_le_pow₀ <| by linarith [abs_nonneg v]
  have hs := Real.sqrt_le_self_iff.mpr <| Or.inr hp
  have hb' := hb 0 (by simp) v
  simp only [Complex.ofReal_zero,zero_add] at hb'
  calc
    _≤(1+|v|)^2*(‖mellin W <| (v:ℂ)*Complex.I‖*(1+|v|)^J) := by gcongr
    _ ≤ C := le_of_eq_of_le (by ring) hb'

theorem lowSeparatedIntegral_actual_gram (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (a b M : ℝ) (ha : 0<a) (hab : a<b) (hM : 0≤M)
    (W1 : ℝ→ℂ) (hW1c : HasCompactSupport W1) (hW1 : Function.support W1⊆Set.Icc a b)
    (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M)
    (a₀ b₀ : ℝ) (ha₀ : 0<a₀) (hb₀ : 0<b₀)
    (W0 : ℝ→ℂ) (a0 b0 : ℝ) (ha0 : 0<a0)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0) :
    ∀(S : EisIdeals)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→
      ∃C : ℝ,0<C ∧ ∀(X Y : ℝ)(hX : 0<X)(hY : 1≤Y)(B : RayRing→Eis→ℂ),
        1≤Y^2/lowPhysicalScale (calibrationForSet S hS) X Y→
      ‖∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1
        (lowOuterCutoff a₀ b₀) X Y B v‖≤
        C*Real.sqrt (lowPhysicalScale (calibrationForSet S hS) X Y/Y*
          (1+(Y^2/lowPhysicalScale (calibrationForSet S hS) X Y) ^ᵣ (1/6)+
            (Y^2/lowPhysicalScale (calibrationForSet S hS) X Y)^2/Y)*Y^δ)*
        ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a₀ b₀ ha₀ hb₀
          (lowPhysicalScale (calibrationForSet S hS) X Y)
          <| lowPhysicalScale_pos _ X Y hX <| lt_of_lt_of_le zero_lt_one hY,‖B σ m‖^2) := by
  obtain ⟨J,hgram⟩ := lowSeparatedIntegrand_actual_gram δ hδ hδ1 a b M ha hab hM W1 hW1c hW1 hW1s hWM a₀ b₀ ha₀ hb₀
  obtain ⟨CM,hCM,hm⟩ := low_mellin_sqrt_weight_bound W0 a0 b0 ha0 hW0 hW0s J
  intro S hS hbad
  obtain ⟨K,hK,hgram⟩ := hgram S hS hbad
  refine ⟨CM*Real.sqrt K*Real.pi,by positivity,?_⟩
  intro X Y hX hY B hP
  let Q := lowPhysicalScale (calibrationForSet S hS) X Y
  have hQ : 0<Q := lowPhysicalScale_pos _ X Y hX <| lt_of_lt_of_le zero_lt_one hY
  let A := Q/Y*(1+(Y^2/Q) ^ᵣ (1/6)+(Y^2/Q)^2/Y)*Y^δ
  let E := ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a₀ b₀ ha₀ hb₀ Q hQ,‖B σ m‖^2)
  have hh (v : ℝ) : ‖lowSeparatedIntegrand (calibrationForSet S hS) W0 W1
      (lowOuterCutoff a₀ b₀) X Y B v‖≤CM*Real.sqrt K*Real.sqrt A*E*(1+v^2)⁻¹ := by
    have hg := hgram W0 X Y hX hY B v hP
    have he : K*(1+|v|)^J*(Q/Y)*(1+(Y^2/Q) ^ᵣ (1/6)+(Y^2/Q)^2/Y)*Y^δ=
        (1+|v|)^J*(K*A) := by dsimp [A];ring
    rw [he,Real.sqrt_mul <| by positivity,Real.sqrt_mul hK.le] at hg
    calc
      _ ≤ CM/(1+v^2)*(Real.sqrt K*Real.sqrt A*E) :=
        le_trans (by convert hg using 1 ;ring) <| mul_le_mul_of_nonneg_right (hm v) <| by positivity
      _=_ := by rw [div_eq_mul_inv];ring
  have hi := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul
    <| CM*Real.sqrt K*Real.sqrt A*E) <| Filter.Eventually.of_forall hh
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hi
  convert hi using 1 ;ring

end OAI.SevenEighths.ProbePhysical
