module

public import OAI.NumberTheory.DirichletL.Descent.ShortReflectedEnergy
public import OAI.NumberTheory.DirichletL.Reflection.CubeCompletedEnergyUniformDegree

public section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.InverseMoment

open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve InverseTerminalWidths InverseReflectedPhase CompletedHeight

universe u v

theorem canonical_short_completed_energy_uniform_degree
    (lo hi) (hlo:0<lo) (W)
    (hWs:Function.support W⊆Set.Icc lo hi) (hW:ContDiff ℝ ∞ W)
    (L cstar eta) (hL:0≤L) (hcstar:0<cstar) (heta:0<eta)
    (heta1:eta≤1) (hetac:eta≤cstar/100000) (rmax):
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀{σ:Type v} [Fintype σ] [DecidableEq σ],∀(F:Ideal Eis)(_hF:Squarefree F)
      (m:Eis)(_hm:m≠0)(Z N V M z₀ margin hcut d:ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hcut≤L →
      Ideal.absNorm F ≤Z^V → Ideal.absNorm (Ideal.span {m}) ≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin →
      V≤d → hcut≤d+eta → d≤cstar/200 →
    ∀(parents:Finset (Ideal Eis)),(∀I∈parents,I≠0 ∧ Ideal.absNorm I ≤Z^M) →
      Fintype.card σ≤rmax → ∀(lists:σ→Finset (Ideal Eis))(H:σ→ℝ),
      Pairwise (fun i j=>Disjoint (lists i) (lists j)) →
      (∀i,∀P∈lists i,P.IsMaximal) →
      (∀i,∀P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀i,∀P∈lists i,Prime P) → (∀i,∀P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀i,1≤H i) → (∀i,∀P∈lists i, Ideal.absNorm P ≤H i) → ∏i,H i ≤Z^z₀ →
    ∀(Ψ:Eis→*ℂ),(∀n,‖Ψ n‖≤1) →
      CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀(u:Eisˣ)(θ:ℝ)(w:∀i,lists i→ℂ),(∀i P,‖w i P‖≤1) →
      ∑I∈parents,‖markedShortCompletedSum
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          (u.val*ConcretePrimeRowBridge.idealGenerator I)) (normTwistedSource W θ)
        (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2 ≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/64)*(256*(columnDyadicLength (Z^hcut)+1))^2 := by
  obtain ⟨degree,hu⟩ := show ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (F : Ideal Eis) (_hF : Squarefree F) (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ), Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L → (Ideal.absNorm F:ℝ)≤Z^V → (Ideal.absNorm (Ideal.span {m}):ℝ)≤Z^L → CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin → V≤d → hhat≤d+eta → d≤cstar/200 → ∀ (parents : Finset (Ideal Eis)),(∀ I∈parents,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Z^M) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^z₀ → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ → ∀ (Hcube : Ideal Eis),Hcube≠0 → (Ideal.absNorm Hcube:ℝ)≤Z^hhat → ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ I∈parents, ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣Hcube^3*A then (1:ℂ) else 0)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(N+V-cstar/64) by
      obtain ⟨degree,hu⟩ := show ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (F : Ideal Eis) (_hF : Squarefree F) (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ), Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L → (Ideal.absNorm F:ℝ)≤Z^V → (Ideal.absNorm (Ideal.span {m}):ℝ)≤Z^L → CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin → V≤d → hhat≤d+eta → d≤cstar/200 → ∀ (parents : Finset (Ideal Eis)),(∀ I∈parents,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Z^M) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^z₀ → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ → ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ I∈parents, ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(N+V-cstar/32) by
          obtain ⟨degree,hu⟩ := show ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (F : Ideal Eis) (_hF : Squarefree F) (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ), Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L → (Ideal.absNorm F:ℝ)≤Z^V → (Ideal.absNorm (Ideal.span {m}):ℝ)≤Z^L → CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin → V≤d → hhat≤d+eta → d≤cstar/200 → ∀ (parents : Finset (Ideal Eis)),(∀ I∈parents,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Z^M) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,∀ P∈lists i,P∉reflectionExcludedPrimes q) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^z₀ → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ → ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ I∈parents, ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(N+V-cstar/32) by
              obtain ⟨degree,hu⟩ := show ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J F : Ideal Eis) (_hJ : J≠0) (_hF : Squarefree F) (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hhat d : ℝ), Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hhat≤L → (Ideal.absNorm J:ℝ)≤Z^M → (Ideal.absNorm F:ℝ)≤Z^V → (Ideal.absNorm (Ideal.span {m}):ℝ)≤Z^L → CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin → V≤d → hhat≤d+eta → d≤cstar/200 → ∀ (parents : Finset (Ideal Eis)),(∀ I∈parents,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Z^M) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,∀ P∈lists i,P∉reflectionExcludedPrimes q) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^z₀ → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ → ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ I∈OAI.CompletedGauss.representativeRowFiber parents J (ActualFiber.maskIdeal q m F), ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(N+V-cstar/16)*(Ideal.absNorm (OAI.CompletedGauss.rowPowerfulPart J):ℝ)^(-(1/2:ℝ)) by
                  obtain ⟨degree,hu⟩ := canonical_original_frozen_energy_uniform_degree lo hi hlo W hWs hW
                    L cstar eta hL hcstar heta heta1 hetac rmax
                  refine ⟨degree,?_⟩
                  intro q hq
                  let Q := CanonicalCoefficientClass.fixedBaseConductor q
                  have hQ : Q≠0 := CanonicalCoefficientClass.fixedBaseConductor_ne_zero q hq
                  let c := reflectionConductor q
                  have hc : c≠0 := reflectionConductor_ne_zero q hq
                  let : Finite (Eis⧸Ideal.span {c}) := ConcreteTraceCRT.finite_quotient_span hc
                  let : Fintype (Eis⧸Ideal.span {c}) := Fintype.ofFinite _
                  let : Finite (Eis⧸Ideal.span {((9:Eis)*c)^2}) :=
                    ConcreteTraceCRT.finite_quotient_span (pow_ne_zero 2 (mul_ne_zero (by norm_num) hc))
                  let : Fintype (Eis⧸Ideal.span {((9:Eis)*c)^2}) := Fintype.ofFinite _
                  let b := excludedGenerator (reflectionExcludedPrimes q)
                  let B : Ideal Eis := Ideal.span {b}
                  have hb : b≠0 := reflectionExcludedGenerator_ne_zero q
                  have hB : B≠0 := Ideal.span_singleton_eq_bot.not.mpr hb
                  let E := OAI.CubicEisenstein.fixedFourierGeometry c hc
                  have hEc : ∀ h,(E h).c0≠0 := fun h => (E h).denominator_ne_zero
                  have hEN : ∀ h,(9:Eis)*(E h).c0∣(9:Eis)*c := fun h => mul_dvd_mul_left (9:Eis) (E h).denominator_dvd
                  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu
                    (fun h => (E h).a0) (fun h => (E h).c0) (fun h => (E h).mode)
                    (fun h => (E h).shape) hEc hEN (fun h => (E h).primary) (fun h => (E h).coprime) B hB
                  refine ⟨C,Z₀,hC,hZ₀,?_⟩
                  intro σ _ _ J F hJ hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
                    hJn hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hexcluded
                    hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
                  let mfull := ActualFiber.maskElement q m
                  have hmfull : mfull≠0 := ActualFiber.maskElement_ne_zero q m hm
                  let mask := Ideal.span {mfull}*F
                  let Q₀ := Q*Ideal.span {(72:Eis)}
                  have hmask : mask=B*F*Ideal.span {m} := by
                    dsimp only [mask,mfull,ActualFiber.maskElement,B,b]
                    rw [←Ideal.span_singleton_mul_span_singleton]
                    ring
                  have hmask0 : mask≠0 := mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hmfull) hF.ne_zero
                  have hbad : ∀ P∈OAI.CanonicalQuadraticSieve.fixedBadPrimes,P∣mask := ActualFiber.mask_bad q m F
                  let rows := originalResidualRows parents J mask
                  have hparents0 : ∀ I∈parents,I≠0 := fun I hI => (hparents I hI).1
                  let hrows : ∀ K∈rows,OAI.CanonicalQuadraticSieve.Admissible K := originalResidualAdmissible parents J F mfull hbad
                  have hcop : ∀ K∈rows,IsCoprime Q₀ K := by
                    intro K hK
                    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
                    have hc:=by
                        let Q:=Ideal.span {m*excludedGenerator (reflectionExcludedPrimes q)}*F
                        apply (IdealCoprimeSieveOperator.primeSupport_disjoint_iff
                          (Ideal.span_singleton_eq_bot.not.mpr (reflectionConductor_ne_zero q hq))
                          (OAI.CompletedGauss.squarefreeResidualPart_ne_zero (OAI.CompletedGauss.rowSimplePart I) Q)).mp
                        apply Finset.disjoint_left.mpr
                        intro P hfixed hres
                        have hp := OAI.IdealMobiusDivisorSum.support_prime hfixed
                        exact residual_prime_not_excluded q m F I P hp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hres)) (reflectionConductor_prime_mem q hq P hp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hfixed)))
                    rw [reflectionConductor_ideal] at hc
                    exact hc.of_isCoprime_of_dvd_left (dvd_mul_left _ (Ideal.span {9}))
                  have hcQ : Ideal.span {c}=Ideal.span {(9:Eis)}*Q₀ := reflectionConductor_ideal q
                  have hGN : ∀ f,IsCoprime (Ideal.span {(9:Eis)*c}) ((poolPrimeFamily J mask Q₀).ideal f) :=
                    (poolPrimeFamily J mask Q₀).level_coprime Q₀ c hcQ (poolPrimeFamily_period J mask Q₀)
                  have hrowcop : ∀ K∈rows,(∀ f,IsCoprime ((poolPrimeFamily J mask Q₀).ideal f) K) ∧ IsCoprime (Ideal.span {(9:Eis)*c}) K := by
                    intro K hK
                    refine ⟨?_,residual_level_coprime K Q₀ (hrows K hK) c hcQ (hcop K hK)⟩
                    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
                    obtain ⟨hIp,hpow,hmask'⟩ := Finset.mem_filter.mp hI
                    exact poolPrimeFamily_fiber_row_coprime J I mask Q₀ hJ (hparents0 I hIp) hmask0 hpow.symm hmask'.symm
                  have hLP : ∀ i,∀ P∈lists i,IsCoprime Q₀ P := by
                    intro i P hP
                    let : P.IsMaximal := hmax i P hP
                    have hh := show IsCoprime (Ideal.span {reflectionConductor q}) P by
                        apply Ideal.isCoprime_iff_sup_eq.mpr
                        by_contra ht
                        have he:P=Ideal.span {reflectionConductor q}⊔P:=
                          (show P.IsMaximal from inferInstance).eq_of_le ht le_sup_right
                        exact (hexcluded i P hP) (reflectionConductor_prime_mem q hq P
                          (Ideal.prime_of_isPrime (NeZero.ne P) inferInstance)
                          (Ideal.dvd_iff_le.mpr (le_sup_left.trans he.symm.le)))
                    rw [reflectionConductor_ideal] at hh
                    exact hh.of_isCoprime_of_dvd_left (dvd_mul_left _ (Ideal.span {(9:Eis)}))
                  have hLN : ∀ i,∀ P∈lists i,IsCoprime (Ideal.span {(9:Eis)*c}) P :=
                    fun i P hP => maximal_prime_level_coprime P (hmax i P hP) (hgood i P hP) Q₀ c hcQ (hLP i P hP)
                  have hz : 1<Z := lt_of_lt_of_le hZ₀ hZ
                  have hzp : 0<Z := lt_trans zero_lt_one hz
                  let O := normWidth Z (OAI.CompletedGauss.rowPowerfulPart J)
                  have hO : 0≤O := normWidth_nonneg Z hz _ (OAI.CompletedGauss.rowPowerfulPart_ne_zero J)
                  have hPowPos : 0<(Ideal.absNorm (OAI.CompletedGauss.rowPowerfulPart J):ℝ) := by
                    have := QuadraticMainBoundary.norm_one_le (OAI.CompletedGauss.rowPowerfulPart_ne_zero J)
                    linarith
                  have hOM : O≤M := by
                    have hh := Real.logb_le_logb_of_le hz hPowPos ((original_powerful_norm_le J hJ).trans hJn)
                    rwa [Real.logb_rpow hzp (ne_of_gt hz)] at hh
                  have hOn : Z^O≤(Ideal.absNorm (OAI.CompletedGauss.rowPowerfulPart J):ℝ) := by
                    dsimp [O,normWidth]
                    rw [Real.rpow_logb hzp (ne_of_gt hz) hPowPos]
                  have ha := he (σ:=σ) J F (Ideal.span {m}) Q₀ hJ hF.ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm)
                  rw [←hmask] at ha
                  obtain ⟨D,hD⟩ := ha Z N V M z₀ margin O hhat d hZ hN hM hMc hVc hzc hhc
                    hJn hFn hRn hO hOM hOn hinv hmargin hVd hhd hd parents rows hparents (Finset.Subset.refl _) hbad
                    hcard lists H hdis hmax hgood hprime hrows hH1 hH hprod hGN (poolPrimeFamily_odd J mask Q₀)
                    hrowcop hLN hodd
                  let scalar := fun h (K : rows) => OAI.CubicEisenstein.fixedThetaRowCoeff c hc
                    ((residualOriginalData parents J F hF mfull hmfull hparents0 u K).fixedFactor Ψ Q) h
                  have henergy := hD θ w scalar hw (fun h K =>
                        (residualOriginalData parents J F hF mfull hmfull hparents0 u K).fixedCoefficient_norm Ψ Q hΨnorm c hc h)
                  have hTs := (CompletedHeight.normTwistedSource_support W θ).trans hWs
                  have hid (K : rows) := original_completed_residual_source parents J F hJ hF mfull hmfull hparents0 u hbad
                    Q hQ c hc hcQ E hcop lists hmax hgood hdis hodd hLP D Ψ hΨnorm hΨperiod (((reflectionExcludedGenerator_bad q).1).trans (dvd_mul_left _ m)) (((reflectionExcludedGenerator_bad q).2).trans (dvd_mul_left _ m))
                    (CompletedHeight.normTwistedSource W θ) (HasCompactSupport.intro isCompact_Icc (fun x hx => by
                          by_contra hn
                          exact hx (hTs hn))) lo hi hlo hTs (show ContDiff ℝ ∞ (CompletedHeight.normTwistedSource W θ) from CanonicalRowCompletion.normTwistedSource_contDiff W lo hi hlo hWs hW θ) (Z^(N-3*hhat)) (Real.rpow_pos_of_pos hzp _) w K
                  rw [original_fiber_energy_reindex parents J (ActualFiber.maskIdeal q m F) hparents0
                        (fun I => ∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
                          (rowTwist Ψ mfull (ConcretePrimeRowBridge.idealGenerator F)
                            (u.val*ConcretePrimeRowBridge.idealGenerator I))
                          (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))
                          (fun A => ∏ i,if (p i).val∣A then 1 else 0))]
                  have hbound := (show ∑ K : rows,‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ mfull (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator (OAI.CompletedGauss.reconstructFiberRow J mask K.val))) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2 = ∑ K : rows,‖OAI.CubicEisenstein.thetaDerivativeScalar⁻¹*∑ h,scalar h K* ∑ A : Finset (OAI.CompletedGauss.FreeReflection.pool J mask Q₀),frozenInactiveWeight J F mask Q₀ A* ∑ T : Finset σ,originalInactivePhysical ((poolPrimeFamily J mask Q₀).restrict A) (poolPrimeFamily J mask Q₀).ideal rows hrows lists hmax hgood T (D h A T) (E h).shape (E h).denominator_ne_zero (fun b : A => OAI.CompletedGauss.completedLocalExponent J F b.val.val) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) w K‖^2 by
                      apply Finset.sum_congr rfl
                      intro K hK
                      exact congrArg (fun z : ℂ => ‖z‖^2) (hid K)).trans_le henergy
                  have hp : Z^O=(Ideal.absNorm (OAI.CompletedGauss.rowPowerfulPart J):ℝ) := Real.rpow_logb hzp (ne_of_gt hz) hPowPos
                  exact (Finset.sum_coe_sort rows (fun K =>
                        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
                          (rowTwist Ψ mfull (ConcretePrimeRowBridge.idealGenerator F)
                            (u.val*ConcretePrimeRowBridge.idealGenerator (OAI.CompletedGauss.reconstructFiberRow J mask K)))
                          (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat))
                          (fun A => ∏ i,if (p i).val∣A then 1 else 0)‖^2)).symm.trans_le (hbound.trans_eq (by
                      rw [show N+V-cstar/16-O/2= N+V-cstar/16 +O* -(1/2:ℝ) by ring,
                        Real.rpow_add hzp,Real.rpow_mul hzp.le,hp]
                      ring))
              refine ⟨degree,?_⟩
              intro q hq
              obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
              obtain ⟨D,hD,ha⟩ := completed_representative_aggregation (2*L+1) (cstar/32) (by linarith) (by positivity)
              let B : Ideal Eis := Ideal.span {excludedGenerator (reflectionExcludedPrimes q)}
              let Z₁ := max Z₀ (max 2 (Ideal.absNorm B:ℝ))
              refine ⟨D*C,Z₁,mul_pos hD hC,lt_of_lt_of_le hZ₀ (le_max_left _ _),?_⟩
              intro σ _ _ F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
                hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hexcluded
                hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
              have hZ2 : 2≤Z := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hZ
              have hz1 : 1≤Z := by linarith
              have hBn : Ideal.absNorm B ≤Z := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hZ
              have hh := ha Z hZ2 parents _ (by
                  intro I hI
                  exact ⟨(hparents I hI).1,(hparents I hI).2.trans
                    (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith))⟩)
                (show OAI.CanonicalRowCompletion.ActualFiber.maskIdeal q m F≠0 from mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr (OAI.CanonicalRowCompletion.ActualFiber.maskElement_ne_zero q m hm)) hF.ne_zero) (by
                    rw [show ActualFiber.maskIdeal q m F=B*F*Ideal.span {m} by
                        dsimp only [ActualFiber.maskIdeal,ActualFiber.maskElement,B]
                        rw [←Ideal.span_singleton_mul_span_singleton]
                        ring]
                    exact canonical_mask_norm_cap B F (Ideal.span {m}) Z V L L hz1 hBn hFn hRn hVc le_rfl)
                (C*(1+‖θ‖)^degree*Z^(N+V-cstar/16))
                (fun I => ‖∑ p : ∀ i,lists i,(∏ i,w i _)*markedCompletedT
                  (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
                    (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ)
                  (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then 1 else 0)‖^2)
                (by positivity) (fun J hJ => he  J F (hparents J hJ).1 hF m hm Z N V M z₀ margin hhat d
                  ((le_max_left _ _).trans hZ) hN hM hMc hVc hzc hhc (hparents J hJ).2 hFn hRn hinv hmargin hVd hhd hd
                  parents hparents hcard lists H hdis hmax hgood hprime hodd hexcluded hH1 hH hprod
                  Ψ hΨnorm hΨperiod u θ w hw)
              apply hh.trans_eq
              calc
                _ = D*C *(1+‖θ‖)^degree*(Z^(cstar/32)*Z^(N+V-cstar/16)) := by ring
                _ = _ := by rw [←Real.rpow_add (by linarith)]; ring
          refine ⟨degree,?_⟩
          intro q hq
          obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
          refine ⟨C,Z₀,hC,hZ₀,?_⟩
          intro σ _ _ F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
            hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd
            hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
          let S := reflectionExcludedPrimes q
          let lists' := punctureLists lists S
          have hsub (i : σ) : lists' i⊆lists i := Finset.filter_subset _ _
          let w' : ∀ i,lists' i→ℂ := fun i P => w i ⟨P.val,hsub i P.property⟩
          apply le_trans (le_of_eq ?_) (he (σ:=σ) F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
                hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists' H
                (fun i j hij => (hdis hij).mono (hsub i) (hsub j))
                (fun i P hP => hmax i P (hsub i hP)) (fun i P hP => hgood i P (hsub i hP))
                (fun i P hP => hprime i P (hsub i hP)) (fun i P hP => hodd i P (hsub i hP))
                (fun i P hP => (Finset.mem_filter.mp hP).2) hH1 (fun i P hP => hH i P (hsub i hP)) hprod
                Ψ hΨnorm hΨperiod u θ w' (fun i P => hw i ⟨P.val,hsub i P.property⟩))
          apply Finset.sum_congr rfl
          intro I hI
          exact congrArg (fun z => ‖z‖^2) (show ∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ (m*excludedGenerator S) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0) = ∑ p : ∀ i,punctureLists lists S i,(∏ i,w i (punctureListLift lists S p i))*markedCompletedT (rowTwist Ψ (m*excludedGenerator S) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0) by
              apply sum_puncture_lists lists S
              intro p hp
              obtain ⟨i,hi⟩ := hp
              have hz := markedCompletedT_zero_punctured Ψ (m*excludedGenerator S) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I) (p i).val
                (hprime i _ (p i).property) ((p i).val.mul_mem_left m (excludedGenerator_mem S hi)) (CompletedHeight.normTwistedSource W θ) (Z^(N-3*hhat)) (fun A => ∏ j,if (p j).val∣A then 1 else 0)
                (fun A hA => Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hA))
              grind)
      refine ⟨degree,?_⟩
      intro q hq
      obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
      let ε := cstar/(64*(L+1))
      have hε : 0<ε := by positivity
      obtain ⟨D,hD,hcube⟩ := original_cube_shifted_tuple_energy rmax ε hε
      refine ⟨D*C,Z₀,mul_pos hD hC,hZ₀,?_⟩
      intro σ _ _ F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
        hFn hRn hinv hmargin hVd hhd hd parents hparents hcard lists H hdis hmax hgood hprime hodd
        hH1 hH hprod Ψ hΨnorm hΨperiod Hcube hcube0 hcuben u θ w hw
      have hz1 : 1≤Z := by linarith
      have hz : 0<Z := lt_of_lt_of_le zero_lt_one hz1
      have hremain (T : Finset σ) :
          ∑ I∈parents,‖∑ a : ∀ i : T,cubeAwayList Hcube (lists i.val),
            (∏ i : T,w i.val ⟨(a i).val,(Finset.mem_filter.mp (a i).property).1⟩)*
              markedCompletedT (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
                (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ)
                (Z^(N-3*hhat)) (fun A => ∏ i : T,if (a i).val∣A then (1:ℂ) else 0)‖^2 ≤
          C*(1+‖θ‖)^degree*Z^(N+V-cstar/32) := by
        have hsub (i : T) : cubeAwayList Hcube (lists i.val)⊆lists i.val := Finset.filter_subset _ _
        have hcardT : Fintype.card T≤rmax := by
          rw [Fintype.card_coe]
          exact (Finset.card_le_univ T).trans hcard
        have hprodT : ∏ i : T,H i.val ≤Z^z₀ := by
          apply le_trans ?_ hprod
          rw [Finset.prod_coe_sort]
          exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ T)
            (fun i hi => (hH1 i).trans' (by norm_num)) (fun i hi hnot => hH1 i)
        exact he (σ:=T) F hF m hm Z N V M z₀ margin hhat d hZ hN hM hMc hVc hzc hhc
          hFn hRn hinv hmargin hVd hhd hd parents hparents hcardT
          (fun i : T => cubeAwayList Hcube (lists i.val)) (fun i : T => H i.val)
          (fun i j hij => (hdis (fun he => hij (Subtype.ext he))).mono (hsub i) (hsub j))
          (fun i P hP => hmax i.val P (hsub i hP)) (fun i P hP => hgood i.val P (hsub i hP))
          (fun i P hP => hprime i.val P (hsub i hP)) (fun i P hP => hodd i.val P (hsub i hP))
          (fun i => hH1 i.val) (fun i P hP => hH i.val P (hsub i hP)) hprodT
          Ψ hΨnorm hΨperiod u θ (fun i P => w i.val ⟨P.val,hsub i P.property⟩)
          (fun i P => hw i.val ⟨P.val,hsub i P.property⟩)
      have hh := hcube Hcube hcube0 lists hmax hgood w hw hcard parents
        (fun I => rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ)
        (Z^(N-3*hhat)) (C*(1+‖θ‖)^degree*Z^(N+V-cstar/32)) (by positivity) hremain
      have hεcap : hhat*ε≤cstar/64 := by
        have hhε : ε*(64*(L+1))=cstar := by dsimp [ε];field_simp
        nlinarith
      have hn : (Ideal.absNorm Hcube:ℝ)^ε≤Z^(cstar/64) := by
        apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hcuben hε.le).trans
        rw [←Real.rpow_mul hz.le]
        gcongr
      apply hh.trans
      calc
        _ ≤ D*Z^(cstar/64)*(C*(1+‖θ‖)^degree*Z^(N+V-cstar/32)) := by gcongr
        _ = D*C *(1+‖θ‖)^degree*(Z^(cstar/64)*Z^(N+V-cstar/32)) := by ring
        _ = _ := by rw [←Real.rpow_add hz];ring
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro σ _ _ F hF m hm Z N V M z₀ margin hcut d hZ hN hM hMc hVc hzc hcutc hFn hRn
    hmargin hreserve hVd hcutd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod
    Ψ hΨ hperiod u θ w hw
  have hZ1:1<Z:=lt_of_lt_of_le hZ₀ hZ
  have hz:0<Z:=zero_lt_one.trans hZ1
  have hcompleted (J:Ideal Eis) (hJ:J∈shortCubeRange (Z^hcut)):
      ∑I∈parents,‖markedCompletedT
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          (u.val*ConcretePrimeRowBridge.idealGenerator I)) (normTwistedSource W θ)
        (Z^N/(Ideal.absNorm J:ℝ)^3) (fun A=>tupleDivisibilityMark lists w (J^3*A))‖^2 ≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/64):=by
    obtain ⟨hJ0,hJnorm⟩:=(mem_shortCubeRange _ J).mp hJ
    have hn:0<(Ideal.absNorm J:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (fun hn=>hJ0 (Ideal.absNorm_eq_zero_iff.mp hn))
    have hc:Real.logb Z (Ideal.absNorm J:ℝ)≤hcut:=
      (Real.logb_le_iff_le_rpow hZ1 hn).mpr hJnorm.le
    have hjpow:(Ideal.absNorm J:ℝ)≤Z^ Real.logb Z (Ideal.absNorm J:ℝ) :=by
      rw [Real.rpow_logb hz (ne_of_gt hZ1) hn]
    have h:=he F hF m hm Z N V M z₀ margin (Real.logb Z (Ideal.absNorm J:ℝ)) d
      hZ hN hM hMc hVc hzc (hc.trans hcutc) hFn hRn hmargin hreserve hVd (hc.trans hcutd) hd
      parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod Ψ hΨ hperiod J hJ0 hjpow u θ w hw
    rw [show Z^(N-3*Real.logb Z (Ideal.absNorm J:ℝ))=Z^N/(Ideal.absNorm J:ℝ)^3 by
        have hz := zero_lt_one.trans hZ1
        rw [Real.rpow_sub hz,show 3*Real.logb Z (Ideal.absNorm J)=Real.logb Z (Ideal.absNorm J)*3 by ring,
          show Z^(Real.logb Z (Ideal.absNorm J)*3)=(Z^ Real.logb Z (Ideal.absNorm J))^3 from
            Real.rpow_mul_natCast hz.le _ 3,Real.rpow_logb hz (ne_of_gt hZ1) (by exact_mod_cast Nat.pos_of_ne_zero (fun hn=>hJ0 (Ideal.absNorm_eq_zero_iff.mp hn)))]] at h
    simpa only [completed_tuple_mark lists w _ _ (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((normTwistedSource_support W θ).trans hWs)) _ (div_pos (Real.rpow_pos_of_pos hz _) (pow_pos hn _)) J] using h
  have hh:=marked_short_completed_energy
    (fun I:parents=>rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
      (u.val*ConcretePrimeRowBridge.idealGenerator I.val))
    (fun I n=>rowTwist_norm Ψ hΨ _ _ _ n) (fun _=>tupleDivisibilityMark lists w)
    (normTwistedSource W θ) (Z^N) (Z^hcut) (C*(1+‖θ‖)^degree*Z^(N+V-cstar/64))
    (by positivity) (fun J hJ=>by
      rw [Finset.sum_coe_sort parents (fun I=>‖markedCompletedT
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          (u.val*ConcretePrimeRowBridge.idealGenerator I)) (normTwistedSource W θ)
        (Z^N/ Ideal.absNorm J ^3) (fun A=>tupleDivisibilityMark lists w (J^3*A))‖^2)]
      exact hcompleted J hJ)
  rwa [Finset.sum_coe_sort parents (fun I=>‖markedShortCompletedSum
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          (u.val*ConcretePrimeRowBridge.idealGenerator I)) (normTwistedSource W θ)
        (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2)] at hh
