module

public import OAI.NumberTheory.DirichletL.Reflection.LowCompletedRows
public import OAI.NumberTheory.DirichletL.Reflection.LowPunctureLists
public import OAI.NumberTheory.DirichletL.Reflection.CompletedAggregation
public import OAI.NumberTheory.DirichletL.Reflection.CompletedCanonicalEnergy
public import OAI.NumberTheory.DirichletL.Reflection.PunctureAbsorption
public import OAI.NumberTheory.DirichletL.Reflection.CompletedFiberSource
public import OAI.NumberTheory.DirichletL.Reflection.CanonicalCellArithmetic

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

open scoped Classical ContDiff

noncomputable section

universe v

theorem low_original_completed_energy (Q) (hQ : Q≠0)
    (F : Ideal Eis) (hF : Squarefree F) (m : Eis) (hm : m≠0)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (hperiod : Q*Ideal.span {(72:Eis)}∣Ideal.span {m})
    (hbad : ∀ P∈fixedBadPrimes,P∣Ideal.span {m}*F)
    (lo hi) (hlo : 0<lo)
    (W) (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (Ck η) (hCk : 0<Ck) (hη : 0<η) (hη1 : η≤1) (rmax) :
    ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (Z d ell0 shift : ℝ), Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η →
    ∀ (parents : Finset (Ideal Eis)),(∀ I∈parents,I≠0 ∧ Ideal.absNorm I ≤Ck*Z^(5/6-2*d)) →
      Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) (lists j)) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) →
      (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i, Ideal.absNorm P ≤H i) → ∏ i,H i ≤Z^ell0 →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo Q Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      ∑ I∈parents,
        ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
          (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
            (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ)
          (Z^(1+ell0+shift)) (fun A => ∏ i,if (p i).val∣A then 1 else 0)‖^2 ≤
      C*(1+‖θ‖)^degree*Z^(5/6-2*d +507*η) := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := show ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (Z d ell0 shift : ℝ), Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η → ∀ (parents : Finset (Ideal Eis)),(∀ I∈parents,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Ck*Z^(5/6-2*d)) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,∀ P∈lists i,IsCoprime (Q*Ideal.span {(72:Eis)}) P) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^ell0 → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo Q Ψ → ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ I∈parents, ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(5/6-2*d +507*η) by
      obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := show ∃ (degree : ℕ) (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],∀ (J : Ideal Eis) (_hJ : J≠0) (Z d ell0 shift : ℝ), Z₀≤Z → 0≤d → d≤1/6 → 0≤ell0 → ell0≤1/6-d+η → |shift|≤η → (Ideal.absNorm J:ℝ)≤Ck*Z^(5/6-2*d) → ∀ (parents : Finset (Ideal Eis)),(∀ I∈parents,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Ck*Z^(5/6-2*d)) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,∀ P∈lists i,IsCoprime (Q*Ideal.span {(72:Eis)}) P) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^ell0 → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo Q Ψ → ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ I∈OAI.CompletedGauss.representativeRowFiber parents J (Ideal.span {m}*F), ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) (fun A => ∏ i,if (p i).val∣A then (1:ℂ) else 0)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(5/6-2*d +506*η)*(Ideal.absNorm (OAI.CompletedGauss.rowPowerfulPart J):ℝ)^(-(1/2:ℝ)) by
          let Q₀ := Q*Ideal.span {(72:Eis)}
          let c : Eis := (9:Eis)* ConcretePrimeRowBridge.idealGenerator Q *(72:Eis)
          have hc : c≠0 := mul_ne_zero (mul_ne_zero (by norm_num)
            (ConcretePrimeRowBridge.idealGenerator_ne_zero Q hQ)) (by norm_num)
          have hcQ : Ideal.span {c}=Ideal.span {(9:Eis)}*Q₀ := by
            rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
              ConcretePrimeRowBridge.span_idealGenerator]
            ring
          let : Finite (Eis⧸Ideal.span {c}) := ConcreteTraceCRT.finite_quotient_span hc
          let : Fintype (Eis⧸Ideal.span {c}) := Fintype.ofFinite _
          let : Finite (Eis⧸Ideal.span {((9:Eis)*c)^2}) :=
            ConcreteTraceCRT.finite_quotient_span (pow_ne_zero 2 (mul_ne_zero (by norm_num) hc))
          let : Fintype (Eis⧸Ideal.span {((9:Eis)*c)^2}) := Fintype.ofFinite _
          let mask := Ideal.span {m}*F
          have hmask0 : mask≠0 := mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm) hF.ne_zero
          let E := OAI.CubicEisenstein.fixedFourierGeometry c hc
          obtain ⟨degree,C,Z₀,hC,hZ₀,he⟩ := low_original_frozen_energy
            (fun h => (E h).a0) (fun h => (E h).c0) (fun h => (E h).mode) lo hi hlo W hWs hW
            (fun h => (E h).shape) (fun h => (E h).denominator_ne_zero) (show ∀ h,(9:Eis)*(E h).c0∣(9:Eis)*c from fun h => mul_dvd_mul_left (9:Eis) (E h).denominator_dvd) (fun h => (E h).primary) (fun h => (E h).coprime)
            mask hmask0 Ck η hCk hη hη1 rmax
          refine ⟨degree,C,Z₀,hC,hZ₀,?_⟩
          intro σ _ _ J hJ Z d ell0 shift hZ hd hd1 hell hellcap hshift hJn
            parents hparents hcard lists H hdis hmax hgood hprime hodd hLP hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
          let rows := originalResidualRows parents J mask
          have hparents0 : ∀ I∈parents,I≠0 := fun I hI => (hparents I hI).1
          let hrows : ∀ K∈rows,Admissible K := originalResidualAdmissible parents J F m hbad
          have hcop : ∀ K∈rows,IsCoprime Q₀ K := by
            intro K hK
            obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
            exact (OAI.CompletedGauss.squarefreeResidualPart_coprime (OAI.CompletedGauss.rowSimplePart I) (Ideal.span {m}*F)).symm.of_isCoprime_of_dvd_left
                (dvd_mul_of_dvd_left hperiod F)
          have hz : 1<Z := lt_of_lt_of_le hZ₀ hZ
          have hzp : 0<Z := lt_trans zero_lt_one hz
          let O := OAI.SevenEighths.InverseTerminalWidths.normWidth Z (OAI.CompletedGauss.rowPowerfulPart J)
          obtain ⟨D,hD⟩ := he  J F Q₀ hJ hF.ne_zero Z d ell0 shift O
            hZ hd hd1 hell hellcap hshift rfl hJn parents rows hparents (Finset.Subset.refl _) hbad
            hcard lists H hdis hmax hgood hprime hrows hH1 hH hprod ((poolPrimeFamily J mask Q₀).level_coprime Q₀ c hcQ (poolPrimeFamily_period J mask Q₀)) (poolPrimeFamily_odd J mask Q₀)
            (by
                intro K hK
                refine ⟨?_,residual_level_coprime K Q₀ (hrows K hK) c hcQ (hcop K hK)⟩
                obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
                obtain ⟨hIp,hpow,hmask'⟩ := Finset.mem_filter.mp hI
                exact poolPrimeFamily_fiber_row_coprime J I mask Q₀ hJ (hparents0 I hIp) hmask0 hpow.symm hmask'.symm) (fun i P hP => maximal_prime_level_coprime P (hmax i P hP) (hgood i P hP) Q₀ c hcQ (hLP i P hP)) hodd
          let scalar := fun h K => OAI.CubicEisenstein.fixedThetaRowCoeff c hc
            ((residualOriginalData parents J F hF m hm hparents0 u K).fixedFactor Ψ Q) h
          have hTs := (CompletedHeight.normTwistedSource_support W θ).trans hWs
          have hid (K : rows) := original_completed_residual_source parents J F hJ hF m hm hparents0 u hbad
            Q hQ c hc hcQ E hcop lists hmax hgood hdis hodd hLP D Ψ hΨnorm hΨperiod hmLam hm2
            (CompletedHeight.normTwistedSource W θ) (HasCompactSupport.intro isCompact_Icc (fun x hx => by
                  by_contra hn
                  exact hx (hTs hn))) lo hi hlo hTs (CanonicalRowCompletion.normTwistedSource_contDiff W lo hi hlo hWs hW θ) (Z^(1+ell0+shift)) (Real.rpow_pos_of_pos hzp _) w K
          rw [original_fiber_energy_reindex parents J mask hparents0
                (fun I => ∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
                  (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
                    (u.val*ConcretePrimeRowBridge.idealGenerator I))
                  (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))
                  (fun A => ∏ i,if (p i).val∣A then 1 else 0))]
          exact (Finset.sum_coe_sort rows (fun K =>
                ‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
                  (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F)
                    (u.val*ConcretePrimeRowBridge.idealGenerator (OAI.CompletedGauss.reconstructFiberRow J mask K)))
                  (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift))
                  (fun A => ∏ i,if (p i).val∣A then 1 else 0)‖^2)).symm.trans_le (((show ∑ K : rows,‖∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT (rowTwist Ψ m (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator (OAI.CompletedGauss.reconstructFiberRow J mask K.val))) (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) (fun A => ∏ i,if (p i).val∣A then 1 else 0)‖^2 = ∑ K : rows,‖OAI.CubicEisenstein.thetaDerivativeScalar⁻¹*∑ h,scalar h K* ∑ A : Finset (OAI.CompletedGauss.FreeReflection.pool J mask Q₀),frozenInactiveWeight J F mask Q₀ A* ∑ T : Finset σ,originalInactivePhysical ((poolPrimeFamily J mask Q₀).restrict A) (poolPrimeFamily J mask Q₀).ideal rows hrows lists hmax hgood T (D h A T) (E h).shape (E h).denominator_ne_zero (fun b => OAI.CompletedGauss.completedLocalExponent J F b.val.val) (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) w K‖^2 by
                          apply Finset.sum_congr rfl
                          intro K hK
                          exact congrArg (fun z => ‖z‖^2) (hid K)).trans_le (hD θ w scalar hw (fun h K =>
                                    (residualOriginalData parents J F hF m hm hparents0 u K).fixedCoefficient_norm Ψ Q hΨnorm c hc h))).trans_eq (by
              rw [show 5/6-2*d +506*η-O/2= 5/6-2*d +506*η +O* -(1/2) by ring,
                Real.rpow_add hzp,Real.rpow_mul hzp.le,show Z^O= Ideal.absNorm (OAI.CompletedGauss.rowPowerfulPart J) from Real.rpow_logb hzp (ne_of_gt hz) (by
                        have := QuadraticMainBoundary.norm_one_le (OAI.CompletedGauss.rowPowerfulPart_ne_zero J)
                        linarith)]
              ring))
      obtain ⟨D,hD,ha⟩ := completed_representative_aggregation 2 η (by norm_num) hη
      let mask := Ideal.span {m}*F
      let Z₁ := max Z₀ (max 2 (max Ck (Ideal.absNorm mask:ℝ)))
      refine ⟨degree,D*C,Z₁,mul_pos hD hC,lt_of_lt_of_le hZ₀ (le_max_left _ _),?_⟩
      intro σ _ _ Z d ell0 shift hZ hd hd1 hell hellcap hshift
        parents hparents hcard lists H hdis hmax hgood hprime hodd hLP hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
      have hZZ : Z₀≤Z := (le_max_left _ _).trans hZ
      have hz : 0<Z := by linarith
      have hz1 : 1≤Z := by linarith
      have hCkZ : Ck≤Z := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hZ))
      have hmaskZ : Ideal.absNorm mask ≤Z := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hZ))
      have hh := ha Z ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hZ) parents mask (by
          intro I hI
          refine ⟨(hparents I hI).1,(hparents I hI).2.trans ?_⟩
          calc
            _ ≤ _ := mul_le_mul_of_nonneg_right hCkZ (Real.rpow_nonneg hz.le _)
            _ = Z^(1+(5/6-2*d)) := by rw [Real.rpow_add hz,Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith))
        (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm) hF.ne_zero) (hmaskZ.trans
              (by simpa using Real.rpow_le_rpow_of_exponent_le hz1 (show 1≤2 by norm_num)))
        (C*(1+‖θ‖)^degree*Z^(5/6-2*d +506*η))
        _
        (by positivity) (fun J hJ => he  J (hparents J hJ).1 Z d ell0 shift
          hZZ hd hd1 hell hellcap hshift (hparents J hJ).2
          parents hparents hcard lists H hdis hmax hgood hprime hodd hLP hH1 hH hprod
          Ψ hΨnorm hΨperiod u θ w hw)
      apply hh.trans_eq
      calc
        _ = D*C *(1+‖θ‖)^degree*(Z^η*Z^(5/6-2*d +506*η)) := by ring
        _ = _ := by rw [←Real.rpow_add hz]; ring
  refine ⟨degree,C,Z₀,hC,hZ₀,?_⟩
  intro σ _ _ Z d ell0 shift hZ hd hd1 hell hellcap hshift
    parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod Ψ hΨnorm hΨperiod u θ w hw
  let S := actualPuncturePrimes lists m
  let lists' := punctureLists lists S
  have hsub (i : σ) : lists' i⊆lists i := Finset.filter_subset _ _
  let w' : ∀ i,lists' i→ℂ := fun i P => w i ⟨P.val,hsub i P.property⟩
  have hLP (i : σ) (P : Ideal Eis) (hP : P∈lists' i) : IsCoprime (Q*Ideal.span {(72:Eis)}) P := by
    apply puncture_period_coprime _ m hperiod P (hmax i P (hsub i hP))
    intro hmP
    exact (Finset.mem_filter.mp hP).2 ((show P∈actualPuncturePrimes lists m ↔ m∈P by
        simp only [actualPuncturePrimes,Finset.mem_filter]
        grind).mpr hmP)
  apply le_trans (le_of_eq ?_) (he (σ:=σ) Z d ell0 shift hZ hd hd1 hell hellcap hshift
        parents hparents hcard lists' H
        (fun i j hij => (hdis hij).mono (hsub i) (hsub j))
        (fun i P hP => hmax i P (hsub i hP)) (fun i P hP => hgood i P (hsub i hP))
        (fun i P hP => hprime i P (hsub i hP)) (fun i P hP => hodd i P (hsub i hP))
        hLP hH1 (fun i P hP => hH i P (hsub i hP)) hprod
        Ψ hΨnorm hΨperiod u θ w' (fun i P => hw i ⟨P.val,hsub i P.property⟩))
  apply Finset.sum_congr rfl
  intro I hI
  exact congrArg (fun z => ‖z‖^2) (by
      apply sum_puncture_lists lists (actualPuncturePrimes lists m)
      intro p hp
      obtain ⟨i,hi⟩ := hp
      have hz := markedCompletedT_zero_punctured Ψ m (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I) (p i).val
        (hprime i _ (p i).property) ((Finset.mem_filter.mp hi).2) (CompletedHeight.normTwistedSource W θ) (Z^(1+ell0+shift)) (fun A => ∏ j,if (p j).val∣A then 1 else 0)
        (fun A hA => Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hA))
      grind)
