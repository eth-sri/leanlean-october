module

public import OAI.NumberTheory.DirichletL.Detector.LowGramApplied

public section

namespace OAI

open MeasureTheory

open scoped ContDiff

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem lowSeparatedIntegral_actual_gram (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (a b M) (ha : 0<a) (hab : a<b) (hM : 0≤M)
    (W1) (hW1c : HasCompactSupport W1) (hW1 : Function.support W1⊆Set.Icc a b)
    (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M)
    (a₀ b₀) (ha₀ : 0<a₀) (hb₀ : 0<b₀)
    (W0) (a0 b0) (ha0 : 0<a0)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW0s : ContDiff ℝ ∞ W0) :
    ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→
      ∃C : ℝ,0<C ∧ ∀(X Y : ℝ)(hX : 0<X)(hY : 1≤Y)(B : RayRing→O→ℂ),
        1≤Y^2/lowPhysicalScale (calibrationForSet S hS) X Y→
      ‖∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1
        (lowOuterCutoff a₀ b₀) X Y B v‖≤
        C*Real.sqrt (lowPhysicalScale (calibrationForSet S hS) X Y/Y *
          (1+(Y^2/lowPhysicalScale (calibrationForSet S hS) X Y)^(1/6:ℝ)+
            (Y^2/lowPhysicalScale (calibrationForSet S hS) X Y)^2/Y)*Y^δ)*
        ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a₀ b₀ ha₀ hb₀
          (lowPhysicalScale (calibrationForSet S hS) X Y)
          (lowPhysicalScale_pos _ X Y hX (lt_of_lt_of_le zero_lt_one hY)),‖B σ m‖^2) := by
  obtain ⟨J,hgram⟩ := show ∃J : ℕ,∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→ ∃K : ℝ,0<K ∧ ∀(W0 : ℝ→ℂ)(X Y : ℝ)(hX : 0<X)(hY : 1≤Y) (B : RayRing→O→ℂ)(v : ℝ),1≤Y^2/lowPhysicalScale (calibrationForSet S hS) X Y→ ‖lowSeparatedIntegrand (calibrationForSet S hS) W0 W1 (lowOuterCutoff a₀ b₀) X Y B v‖≤ ‖mellin W0 ((v:ℂ)*Complex.I)‖* Real.sqrt (K*(1+|v|)^J*(lowPhysicalScale (calibrationForSet S hS) X Y/Y)* (1+(Y^2/lowPhysicalScale (calibrationForSet S hS) X Y)^(1/6:ℝ)+ (Y^2/lowPhysicalScale (calibrationForSet S hS) X Y)^2/Y)*Y^δ)* ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a₀ b₀ ha₀ hb₀ (lowPhysicalScale (calibrationForSet S hS) X Y) (lowPhysicalScale_pos _ X Y hX (lt_of_lt_of_le zero_lt_one hY)),‖B σ m‖^2) by
      obtain ⟨J,hgram⟩ := show ∃J : ℕ,∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→∀U : SchwartzMap ℝ ℂ, ∃K : ℝ,0<K ∧ ∀(σ : RayRing)(v Y Q : ℝ)(hY : 1≤Y),0<Q→1≤Y^2/Q→ ‖OAI.SevenEighths.CenteredMomentGaussEnergy.gaussEnergy (lowGaussColumns W1 hW1c Y (lt_of_lt_of_le zero_lt_one hY)) (fun I=>OAI.CompletedGauss.primaryGenerator I.val) (fun I=>(supported_span_primaryGenerator_iff _).mpr I.property) (lowGaussColumn (calibrationForSet S hS) W1 Y σ v) U Q‖≤ K*(1+|v|)^J*(Q/Y)*(1+(Y^2/Q)^(1/6:ℝ)+(Y^2/Q)^2/Y)*Y^δ by
          obtain ⟨J,H₁,H₂,K₁,K₂,hK₁,hK₂,hbound⟩ := OAI.SevenEighths.ProbeGramCommon.original_energy_nonzero_bound δ (1/12) hδ hδ1
            (by norm_num) (by norm_num) a b M ha hab hM W1 hW1c hW1 hW1s hWM
          obtain ⟨K₀,hK₀,hzero⟩ := show ∃C : ℝ,0<C ∧ ∀S : Finset Id,∀hS : ∀P∈S,P.IsMaximal, ∀W1 : ℝ→ℂ,∀hW1 : HasCompactSupport W1, Function.support W1⊆Set.Icc a b→(∀x,‖W1 x‖≤M)→ ∀Y : ℝ,∀hY : 1≤Y,∀σ : RayRing,∀v : ℝ,∀U : SchwartzMap ℝ ℂ,∀Q : ℝ,0≤Q→ ‖lowGramZeroMode (calibrationForSet S hS) W1 hW1 Y (lt_of_lt_of_le zero_lt_one hY) σ v U Q‖≤ C*‖OAI.EisensteinSchwartzPoisson.paperRadialFourier U 0‖*Q/Y by
              obtain ⟨C,hC,hb⟩ := show ∃C : ℝ,0<C ∧ ∀S : Finset Id,∀hS : ∀P∈S,P.IsMaximal, ∀W1 : ℝ→ℂ,∀hW1 : HasCompactSupport W1, Function.support W1⊆Set.Icc a b → (∀x,‖W1 x‖≤M) → ∀Y : ℝ,∀hY : 1≤Y,∀σ : RayRing,∀v : ℝ, ∑s∈lowGaussColumns W1 hW1 Y (lt_of_lt_of_le zero_lt_one hY), ‖lowGaussColumn (calibrationForSet S hS) W1 Y σ v s‖^2 ≤C/Y by
                  let C := 128*max 1 b*(M*a^(-(1/2:ℝ)))^2+1
                  refine ⟨C,by positivity,?_⟩
                  intro S hS W1 hW1 hW1s hWB Y hY σ v
                  have hy := lt_of_lt_of_le zero_lt_one hY
                  have hcoef (s : {I : Id // Supported I}) := show ‖lowGaussColumn (calibrationForSet S hS) W1 Y σ v s‖≤ M*a^(-(1/2:ℝ))/Y by
                      by_cases hzero : W1 (Ideal.absNorm s.val /Y)=0
                      · simp only [lowGaussColumn,hzero,mul_zero,zero_mul,ite_self,norm_zero]
                        positivity
                      have hr : (Ideal.absNorm s.val /Y)^(-(1/2:ℝ))≤a^(-(1/2:ℝ)) :=
                        Real.rpow_le_rpow_of_nonpos ha ((hW1s hzero).1) (by norm_num)
                      unfold lowGaussColumn
                      split_ifs
                      · rw [norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,show ‖((Ideal.absNorm s.val /Y:ℝ):ℂ)^(-(1/2)+v*Complex.I)‖= (Ideal.absNorm s.val /Y)^(-(1/2:ℝ)) by
                          rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr s.property.1)) hy)]
                          congr 1
                          simp]
                        calc
                          _ ≤ Y⁻¹*M*1*a^(-(1/2:ℝ)) := by
                            gcongr
                            · exact hWB _
                            · simpa only [calibrationForSet_tau_norm,inv_one] using lowArithmeticCoefficient_norm (calibrationForSet S hS) s
                          _ = _ := by ring
                      · simp only [norm_zero]
                        positivity
                  calc
                    _ ≤ _ := by
                      apply Finset.sum_le_sum
                      intro s hW1
                      exact pow_le_pow_left₀ (norm_nonneg _) (hcoef s) 2
                    _ = (lowGaussColumns W1 hW1 Y hy).card *(M*a^(-(1/2:ℝ))/Y)^2 := by simp
                    _ ≤ _ :=
                      mul_le_mul_of_nonneg_right (lowGaussColumns_card W1 hW1 Y hY a b hW1s) (sq_nonneg _)
                    _ = 128*max 1 b*(M*a^(-(1/2:ℝ)))^2 /Y := by field_simp
                    _ ≤ C/Y := div_le_div_of_nonneg_right (by linarith) hy.le
              refine ⟨C,hC,?_⟩
              intro S hS W1 hW1 hWS hWB Y hY σ v U Q hQ
              apply (lowGramZeroMode_bound _ W1 hW1 Y _ σ v U Q hQ).trans
              calc
                _ ≤ _ := by
                  exact mul_le_mul_of_nonneg_left (hb S hS W1 hW1 hWS hWB Y hY σ v) (by positivity)
                _ = _ := by ring
          refine ⟨J,?_⟩
          intro S hS hbad U
          let M : ℝ := Ideal.absNorm (OAI.SevenEighths.ProbeGramCommon.jointFixedModulus S hS)
          let A₀ := K₀*‖OAI.EisensteinSchwartzPoisson.paperRadialFourier U 0‖
          let A₁ := K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*M
          let A₂ := K₂*H₂.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*M^(1/12:ℝ)
          have hA₀ : 0≤A₀ := by positivity
          have hA₁ : 0≤A₁ := by positivity
          have hA₂ : 0≤A₂ := by positivity
          refine ⟨1+A₀+A₁+A₂,by positivity,?_⟩
          intro σ v Y Q hY hQ hP
          have hy : 0<Y := lt_of_lt_of_le zero_lt_one hY
          let P := Y^2/Q
          have hp : 1≤P := hP
          have hp0 : 0<P := lt_of_lt_of_le zero_lt_one hp
          let Z := lowGramZeroMode (calibrationForSet S hS) W1 hW1c Y hy σ v U Q
          let E := OAI.SevenEighths.CenteredMomentGaussEnergy.gaussEnergy (lowGaussColumns W1 hW1c Y hy) (fun I=>OAI.CompletedGauss.primaryGenerator I.val)
            (fun I=>(supported_span_primaryGenerator_iff _).mpr I.property)
            (lowGaussColumn (calibrationForSet S hS) W1 Y σ v) U Q
          have hz : ‖Z‖≤A₀*(Q/Y) := by
            have hh := hzero S hS W1 hW1c hW1 hWM Y hY σ v U Q hQ.le
            convert hh using 1 ; ring
          have henergy : ‖E‖≤A₀*(Q/Y)+A₁*(1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ+A₂*(Q/Y)*P^(1/6:ℝ) := by
            have hn' : ‖E-Z‖≤A₁*(1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ+A₂*(Q/Y)*P^(1/6:ℝ) := by
              apply (hbound S hS hbad σ U v Y Q hy hQ).trans
              exact add_le_add (by
                  have hh := mul_le_mul_of_nonneg_left (show P*(Y/(M*P))^(-1+δ)≤M*(P^2/Y)*Y^δ by
                      have hM : 1≤M := (by
                            dsimp [M]
                            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (OAI.SevenEighths.ProbeGramCommon.jointFixedModulus_nonzero S hS)))
                      have hm := lt_of_lt_of_le zero_lt_one hM
                      rw [show P*(Y/(M*P))^(-1+δ)=M^(1-δ)*P^(2-δ)*Y^(-1+δ) by
                          have hp := (lt_of_lt_of_le zero_lt_one hp)
                          rw [Real.div_rpow hy.le (mul_pos hm hp).le,Real.mul_rpow hm.le hp.le,div_eq_mul_inv,mul_inv_rev,
                            ←Real.rpow_neg hm.le,←Real.rpow_neg hp.le]
                          have he : P*P^(-(-1+δ))=P^(2-δ) := by
                            conv_lhs => lhs;rw [←Real.rpow_one P]
                            rw [←Real.rpow_add hp]
                            congr 1
                            ring
                          grind]
                      calc
                        _≤_ := mul_le_mul_of_nonneg_right
                          (mul_le_mul (by simpa  using Real.rpow_le_rpow_of_exponent_le hM (show 1-δ≤1 by linarith)) (by simpa  using Real.rpow_le_rpow_of_exponent_le hp (show 2-δ≤2 by linarith)) (by positivity) hm.le) (by positivity)
                        _=_ := by rw [Real.rpow_add hy,Real.rpow_neg_one];ring)
                    (show 0≤K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*(Q/Y) by positivity)
                  convert hh using 1 <;> (ring) <;> ring) (by dsimp [A₂,M,P];ring_nf;exact le_rfl)
            calc
              ‖E‖=‖ E-Z +Z‖ := by simp
              _≤‖E-Z‖+‖Z‖ := norm_add_le _ _
              _≤_ := by linarith
          let B := (1+|v|)^J*(Q/Y)*(1+P^(1/6:ℝ)+P^2/Y)*Y^δ
          have hb : 0≤B := by positivity
          have hh : 1≤(1+|v|)^J := one_le_pow₀ (by simp)
          have hyd : 1≤Y^δ := Real.one_le_rpow hY hδ.le
          have hshape : 1≤1+P^(1/6:ℝ)+P^2/Y := by
            have hpow : 0≤P^(1/6:ℝ) := by positivity
            have hratio : 0≤P^2/Y := by positivity
            linarith
          change ‖E‖≤_
          calc
            _≤A₀*(Q/Y)+A₁*((1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ)+A₂*(Q/Y *P^(1/6:ℝ)) := by convert henergy using 1 ; ring
            _≤_ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by
                calc
                  _=1*(Q/Y)*1*1 := by ring
                  _≤B := by dsimp [B];gcongr) hA₀)
              (mul_le_mul_of_nonneg_left (show (1+|v|)^J*(Q/Y)*(P^2/Y)*Y^δ≤B by
                  dsimp [B]
                  gcongr
                  have hpow : 0≤P^(1/6:ℝ) := by positivity
                  linarith) hA₁)) (mul_le_mul_of_nonneg_left (by
                  calc
                    _=1*(Q/Y)*P^(1/6:ℝ)*1 := by ring
                    _≤B := by
                      dsimp [B]
                      gcongr
                      have hratio : 0≤P^2/Y := by positivity
                      linarith) hA₂)
            _≤(1+A₀+A₁+A₂)*B := by nlinarith
            _=_ := by ring
      refine ⟨J,?_⟩
      intro S hS hbad
      obtain ⟨K,hK,hgram⟩ := hgram S hS hbad _
      refine ⟨K,hK,?_⟩
      intro W0 X Y hX hY B v hP
      have hy := lt_of_lt_of_le zero_lt_one hY
      let Q := lowPhysicalScale (calibrationForSet S hS) X Y
      let A := K*(1+|v|)^J*(Q/Y)*(1+(Y^2/Q)^(1/6:ℝ)+(Y^2/Q)^2/Y)*Y^δ
      have hbound (σ : RayRing) :
          (OAI.SevenEighths.CenteredMomentGaussEnergy.gaussEnergy (lowGaussColumns W1 hW1c Y hy) (fun I=>OAI.CompletedGauss.primaryGenerator I.val)
            (fun I=>(supported_span_primaryGenerator_iff _).mpr I.property)
            (lowGaussColumn (calibrationForSet S hS) W1 Y σ v) (lowGaussMajorant a₀ b₀ ha₀ hb₀) Q).re≤A :=
        (Complex.re_le_norm _).trans (hgram σ v Y Q hY (lowPhysicalScale_pos _ X Y hX hy) hP)
      apply (lowSeparatedIntegrand_actual_energies a₀ b₀ ha₀ hb₀ (calibrationForSet S hS)
        W0 W1 hW1c X Y hX hy B v).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _≤_ :=
          Finset.sum_le_sum (fun σ _=>mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hbound σ)) (Real.sqrt_nonneg _))
        _=_ := (Finset.mul_sum ..).symm
  obtain ⟨CM,hCM,hm⟩ := show ∃C : ℝ,0<C ∧ ∀v : ℝ, ‖mellin W0 ((v:ℂ)*Complex.I)‖*Real.sqrt ((1+|v|)^J)≤C/(1+v^2) by
      obtain ⟨C,hC,hb⟩ := CubicReflectionKernel.compact_source_mellin_strip_decay W0 a0 b0 ha0 hW0 hW0s 0 0 (J+2)
      refine ⟨C,hC,?_⟩
      intro v
      apply CubicReflectionKernel.weighted_two_to_cauchy (by positivity) v
      have hs : Real.sqrt ((1+|v|)^J)≤(1+|v|)^J := Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ (by simp)))
      have hb' := hb 0 (by simp) v
      simp only [Complex.ofReal_zero,zero_add] at hb'
      calc
        _≤(1+|v|)^2*(‖mellin W0 (v*Complex.I)‖*(1+|v|)^J) := by gcongr
        _=(1+|v|)^(J+2)*‖mellin W0 (v*Complex.I)‖ := by ring
        _≤C := hb'
  intro S hS hbad
  obtain ⟨K,hK,hgram⟩ := hgram S hS hbad
  refine ⟨CM*Real.sqrt K*Real.pi,by positivity,?_⟩
  intro X Y hX hY B hP
  let Q := lowPhysicalScale (calibrationForSet S hS) X Y
  have hQ : 0<Q := lowPhysicalScale_pos _ X Y hX (lt_of_lt_of_le zero_lt_one hY)
  let A := Q/Y *(1+(Y^2/Q)^(1/6:ℝ)+(Y^2/Q)^2/Y)*Y^δ
  have hA : 0≤A := by positivity
  let E := ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a₀ b₀ ha₀ hb₀ Q hQ,‖B σ m‖^2)
  have hE : 0≤E := by positivity
  have hh (v : ℝ) : ‖lowSeparatedIntegrand (calibrationForSet S hS) W0 W1
      (lowOuterCutoff a₀ b₀) X Y B v‖≤ CM*Real.sqrt K*Real.sqrt A*E *(1+v^2)⁻¹ := by
    have hg := hgram W0 X Y hX hY B v hP
    have he : K*(1+|v|)^J*(Q/Y)*(1+(Y^2/Q)^(1/6:ℝ)+(Y^2/Q)^2/Y)*Y^δ=
        (1+|v|)^J*(K*A) := by ring
    rw [he,Real.sqrt_mul (by positivity),Real.sqrt_mul hK.le] at hg
    calc
      _≤_ := by convert hg using 1 ;ring
      _≤ CM/(1+v^2) *(Real.sqrt K*Real.sqrt A*E) :=
        mul_le_mul_of_nonneg_right (hm v) (by positivity)
      _=_ := by ring
  have hi := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul
    (CM*Real.sqrt K*Real.sqrt A*E)) (Filter.Eventually.of_forall hh)
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hi
  linarith
