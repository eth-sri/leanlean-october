module

public import OAI.NumberTheory.DirichletL.Inversion.CanonicalShortAttachment
public import OAI.NumberTheory.DirichletL.Inversion.ReflectedShortNormalizedUniformDegree

public section

namespace OAI

open scoped ContDiff

namespace SevenEighths.InverseCanonicalShortAttachment

open ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve InverseMoment InverseTerminalWidths CompletedHeight

universe u v

theorem actual_complete_short_finite_uniform_degree
    (lo hi) (hlo : 0<lo) (W)
    (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (L cstar eta) (hL : 0≤L) (hcstar : 0<cstar) (heta : 0<eta)
    (heta1 : eta≤1) (hetac : eta≤cstar/100000) (rmax K) :
    ∃ (degree : ℕ), ∀ (q:ℕ)(_hq:q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [DecidableEq σ],
    ∀ (m : Eis),m≠0 → ∀ (Z N V M z₀ margin hcut d : ℝ),
      Z₀≤Z → 0≤N → 0≤V → 0≤M → M≤L → V≤L → z₀≤L → 0≤hcut → hcut≤L →
      Ideal.absNorm (Ideal.span {m}) ≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin →
      V≤d → hcut≤d+eta → d≤cstar/200 →
    ∀ (labels : Finset (Ideal Eis)),
      (∀f∈labels,Supported f ∧ Squarefree f ∧ Ideal.absNorm f ≤Z^V) →
    ∀ (T : Finset Eis),(∀k∈T,k≠0 ∧ Ideal.absNorm (Ideal.span {k}) ≤Z^M) →
    ∀ D : ℕ,hi*Z^N≤D → ∀ slots : Finset σ,slots.card≤rmax →
    ∀ (lists : σ→Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals (reflectionExcludedPrimes q) D)))
      (H : σ→ℝ),
      (slots:Set σ).Pairwise (fun j k=>Disjoint (lists j) (lists k)) →
      (∀j∈slots,1≤H j) → (∀j∈slots,∀i∈lists j, Ideal.absNorm i.val ≤H j) →
      ∏j∈slots,H j ≤Z^z₀ →
    ∀ (Ψ : Eis→*ℂ),(∀n,‖Ψ n‖≤1) →
      CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀ (θ : ℝ)
      (a : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals (reflectionExcludedPrimes q) D)→ℂ),
      (∀j∈slots,∀i∈lists j,‖a j i‖≤1) →
      let S:=reflectionExcludedPrimes q
      let F:=InitialMeanSquare.outsideSquarefreeIdeals S D
      let mark:=indexedIdealMark (fun i:primePool F=>i.val) slots lists a
      Z^(-V)* ∑f∈labels,secondLabelWeight K f*∑k∈T,
        ‖markedShortCompletedSum (rowTwist Ψ (m*excludedGenerator S) (idealGenerator f) k)
          (normTwistedSource W θ) (Z^N) (Z^hcut) mark‖^2 ≤
        C*(1+‖θ‖)^degree*Z^(N+V-cstar/256) := by
  obtain ⟨degree,hu⟩:=show ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ], ∀ (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hcut d : ℝ), Z₀≤Z → 0≤N → 0≤V → 0≤M → M≤L → V≤L → z₀≤L → 0≤hcut → hcut≤L → (Ideal.absNorm (Ideal.span {m}):ℝ)≤Z^L → CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin → V≤d → hcut≤d+eta → d≤cstar/200 → ∀ (labels : Finset (Ideal Eis)), (∀ f∈labels,Squarefree f ∧ (Ideal.absNorm f:ℝ)≤Z^V) → ∀ (T : Finset Eis),(∀ k∈T,k≠0 ∧ (Ideal.absNorm (Ideal.span {k}):ℝ)≤Z^M) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^z₀ → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ → ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ f∈labels,secondLabelWeight K f * ∑ k∈T, ‖((Z^(-(N+V)/2):ℝ):ℂ)*((Real.sqrt (Z^N):ℝ):ℂ)*markedShortCompletedSum (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator f) k) (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(N+V-cstar/256) by
      obtain ⟨degree,hu⟩ := show ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀ {σ : Type v} [Fintype σ] [DecidableEq σ], ∀ (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hcut d : ℝ), Z₀≤Z → 0≤N → 0≤V → 0≤M → M≤L → V≤L → z₀≤L → 0≤hcut → hcut≤L → (Ideal.absNorm (Ideal.span {m}):ℝ)≤Z^L → CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin → V≤d → hcut≤d+eta → d≤cstar/200 → ∀ (labels : Finset (Ideal Eis)), (∀ f∈labels,Squarefree f ∧ (Ideal.absNorm f:ℝ)≤Z^V) → ∀ (labelGenerator : Ideal Eis→Eis),(∀ f∈labels,Ideal.span {labelGenerator f}=f) → ∀ (T : Finset Eis),(∀ k∈T,k≠0 ∧ (Ideal.absNorm (Ideal.span {k}):ℝ)≤Z^M) → Fintype.card σ≤rmax → ∀ (lists : σ→Finset (Ideal Eis)) (H : σ→ℝ), Pairwise (fun i j => Disjoint (lists i) (lists j)) → (∀ i,∀ P∈lists i,P.IsMaximal) → (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) → (∀ i,1≤H i) → (∀ i,∀ P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏ i,H i ≤Z^z₀ → ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ → ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) → ∑ f∈labels,secondLabelWeight K f * ∑ k∈T, ‖((Z^(-(N+V)/2):ℝ):ℂ)*((Real.sqrt (Z^N):ℝ):ℂ)*markedShortCompletedSum (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f) k) (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(N+V-cstar/256) by
          let : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units
          obtain ⟨degree,hu⟩ := show ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧ ∀{σ:Type v} [Fintype σ] [DecidableEq σ],∀(F:Ideal Eis)(_hF:Squarefree F) (m:Eis)(_hm:m≠0)(Z N V M z₀ margin hcut d:ℝ), Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → 0≤hcut → hcut≤L → (Ideal.absNorm F:ℝ)≤Z^V → (Ideal.absNorm (Ideal.span {m}):ℝ)≤Z^L → CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z₀ margin → cstar/2≤margin → V≤d → hcut≤d+eta → d≤cstar/200 → ∀(parents:Finset (Ideal Eis)),(∀I∈parents,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Z^M) → Fintype.card σ≤rmax → ∀(lists:σ→Finset (Ideal Eis))(H:σ→ℝ), Pairwise (fun i j=>Disjoint (lists i) (lists j)) → (∀i,∀P∈lists i,P.IsMaximal) → (∀i,∀P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) → (∀i,∀P∈lists i,Prime P) → (∀i,∀P∈lists i,ringChar (Eis⧸P)≠2) → (∀i,1≤H i) → (∀i,∀P∈lists i,(Ideal.absNorm P:ℝ)≤H i) → ∏i,H i ≤Z^z₀ → ∀(Ψ:Eis→*ℂ),(∀n,‖Ψ n‖≤1) → CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ → ∀(u:Eisˣ)(θ:ℝ)(w:∀i,lists i→ℂ),(∀i P,‖w i P‖≤1) → ∑I∈parents,‖markedShortCompletedSum (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F) (u.val*ConcretePrimeRowBridge.idealGenerator I)) (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2 ≤ C*(1+‖θ‖)^degree*Z^(N+V-cstar/128) by
              obtain ⟨degree,hu⟩ := canonical_short_completed_energy_uniform_degree lo hi hlo W hWs hW L cstar eta hL hcstar heta heta1 hetac rmax
              refine ⟨degree,?_⟩
              intro q hq
              obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
              obtain ⟨B,hB,hbound⟩:=short_harmonic_small_power L (cstar/128) hL (by positivity)
              refine ⟨C*B,Z₀,mul_pos hC hB,hZ₀,?_⟩
              intro σ _ _ F hF m hm Z N V M z₀ margin hcut d hZ hN hM hMc hVc hzc hcut0 hcutc hFn hRn
                hmargin hreserve hVd hcutd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod
                Ψ hΨ hperiod u θ w hw
              have hz:0<Z:=by linarith
              have hh:=he F hF m hm Z N V M z₀ margin hcut d hZ hN hM hMc hVc hzc hcutc hFn hRn
                hmargin hreserve hVd hcutd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod
                Ψ hΨ hperiod u θ w hw
              apply hh.trans
              calc
                _≤C*(1+‖θ‖)^degree*Z^(N+V-cstar/64)*(B*Z^(cstar/128)):=
                  mul_le_mul_of_nonneg_left (hbound Z hcut (lt_of_lt_of_le hZ₀ hZ).le hcut0 hcutc) (by positivity)
                _=_:=by
                  rw [show N+V-cstar/128= N+V-cstar/64 +cstar/128 by ring,Real.rpow_add hz]
                  ring
          refine ⟨degree,?_⟩
          intro q hq
          obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
          obtain ⟨D,hD,hlabels⟩ := OAI.SevenEighths.InverseShortCanonicalNormalization.divisor_weight_sum K L (cstar/256) hL (by positivity)
          refine ⟨D*(6*C),Z₀,by positivity,hZ₀,?_⟩
          intro σ _ _ m hm Z N V M z₀ margin hcut d hZ hN hV hM hMc hVc hzc hcut0 hcutc
            hRn hmargin hreserve hVd hcutd hd labels hlabelsN labelGenerator hlabelGenerator T hT hcard lists H hdis hmax hgood hprime hodd
            hH1 hH hprod Ψ hΨ hperiod θ w hw
          have hz1 : 1≤Z := by linarith
          have hz : 0<Z := zero_lt_one.trans_le hz1
          let rows := T.image (fun k => Ideal.span {k})
          have hrows := show ∀I∈T.image (fun z=>Ideal.span {z}),I≠0 ∧ (Ideal.absNorm I:ℝ)≤ Z^M by
              intro I hI
              obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hI
              exact ⟨Ideal.span_singleton_eq_bot.not.mpr (hT z hz).1,(hT z hz).2⟩
          let E := C*(1+‖θ‖)^degree*Z^(N+V-cstar/128)
          have hf (f : Ideal Eis) (hfl : f∈labels) :
              ∑ k∈T,‖markedShortCompletedSum
                (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f) k)
                (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2 ≤6*E := by
            let uf := CompletedUnitRows.rowUnit (labelGenerator f)
            apply (CompletedUnitRows.sum_nonzero_element_le_units T (fun k hk => (hT k hk).1)
              (fun k => ‖markedShortCompletedSum
                (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f) k)
                (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2)
              (fun k => sq_nonneg _)).trans
            have hb (u : Eisˣ) :
                ∑ I∈rows,‖markedShortCompletedSum
                  (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f)
                    (u.val*ConcretePrimeRowBridge.idealGenerator I))
                  (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2 ≤E := by
              have hh := he f (hlabelsN f hfl).1 m hm Z N V M z₀ margin hcut d
                hZ hN hM hMc hVc hzc hcut0 hcutc (hlabelsN f hfl).2 hRn hmargin hreserve hVd hcutd hd
                rows hrows hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod Ψ hΨ hperiod (uf^4*u) θ w hw
              simpa only [show labelGenerator f=uf.val*ConcretePrimeRowBridge.idealGenerator f from (by
                  have hh := CompletedUnitRows.rowUnit_spec (labelGenerator f) (by
                      intro he
                      apply (hlabelsN f hfl).1.ne_zero
                      rw [← hlabelGenerator f hfl,he,Ideal.span_singleton_zero]
                      rfl)
                  grind),OAI.SevenEighths.InverseShortCanonicalNormalization.rowTwist_label_transfer,Units.val_mul,Units.val_pow_eq_pow_val,E,mul_assoc] using hh
            calc
              _ ≤ _ := Finset.sum_le_sum (fun u _ => hb u)
              _ = _ := by simp only [Finset.sum_const,Finset.card_univ,CompletedUnitRows.unit_card,nsmul_eq_mul,Nat.cast_ofNat]
          simp_rw [OAI.SevenEighths.InverseShortCanonicalNormalization.normalization_norm_sq Z N V hz,←Finset.mul_sum]
          calc
            _ ≤ ∑ f∈labels,secondLabelWeight K f*(Z^(-V)*(6*E)) := by
              apply Finset.sum_le_sum
              intro f hfl
              apply mul_le_mul_of_nonneg_left _ (by unfold secondLabelWeight; positivity)
              exact mul_le_mul_of_nonneg_left (hf f hfl) (Real.rpow_nonneg hz.le _)
            _ = (∑ f∈labels,secondLabelWeight K f)*(Z^(-V)*(6*E)) := by rw [Finset.sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (hlabels Z V hz1 hV hVc labels (fun f hfl => ⟨(hlabelsN f hfl).1.ne_zero,(hlabelsN f hfl).2⟩)) (by positivity)
            _ = D*(6*C) *(1+‖θ‖)^degree*Z^(N+V-cstar/256) := by
              calc
                _ = D*(6*C) *(1+‖θ‖)^degree*(Z^(V+cstar/256)*Z^(-V)*Z^(N+V-cstar/128)) := by ring
                _ = _ := by rw [show Z^(V+cstar/256)*Z^(-V)*Z^(N+V-cstar/128)=Z^(N+V-cstar/256) by
                    rw [←Real.rpow_add hz,←Real.rpow_add hz]
                    congr 1
                    ring]
      refine ⟨degree,?_⟩
      intro q hq
      obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
      refine ⟨C,Z₀,hC,hZ₀,?_⟩
      intro σ _ _ m hm Z N V M z₀ margin hcut d hZ hN hV hM hMc hVc hzc hcut0 hcutc
        hRn hmargin hreserve hVd hcutd hd labels hlabelsN T hT hcard lists H hdis hmax hgood hprime hodd
        hH1 hH hprod Ψ hΨ hperiod θ w hw
      exact he m hm Z N V M z₀ margin hcut d hZ hN hV hM hMc hVc hzc hcut0 hcutc hRn
        hmargin hreserve hVd hcutd hd labels hlabelsN ConcretePrimeRowBridge.idealGenerator
        (fun f _ => ConcretePrimeRowBridge.span_idealGenerator f) T hT hcard lists H hdis hmax hgood hprime hodd
        hH1 hH hprod Ψ hΨ hperiod θ w hw
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩:=hu q hq
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro σ _ m hm Z N V M z₀ margin hcut d hZ hN hV hM hMc hVc hzc hcut0 hcutc
    hRn hmargin hreserve hVd hcutd hd labels hlabels T hT D hD slots hcard lists H hdis hH1 hH hprod
    Ψ hΨ hperiod θ a ha
  dsimp only
  let S:=reflectionExcludedPrimes q
  let F:=InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF : ∀I∈F,Admissible I:=InitialMeanSquare.outsideSquarefree_admissible S D (reflectionExcludedPrimes_bad q)
  let ilists:slots→Finset (Ideal Eis):=fun j=>idealLists F lists j.val
  let iw:∀j,ilists j→ℂ:=fun j=>idealWeights F lists a j.val
  have hp (j:slots) (P:Ideal Eis) (hP:P∈ilists j) := show P.IsMaximal ∧ goodLambda∉P ∧ Prime P ∧ ringChar (Eis⧸P)≠2 by
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hP
      refine ⟨inferInstance,poolGood F hF i,?_,poolOdd F hF i⟩
      exact Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance
  have henergy:=he  m hm Z N V M z₀ margin hcut d hZ hN hV hM hMc hVc hzc hcut0 hcutc
    hRn hmargin hreserve hVd hcutd hd labels (fun f hf=>(hlabels f hf).2) T hT (by simpa using hcard)
    ilists _ (by
        intro j k hjk
        apply Finset.disjoint_left.mpr
        intro P hP hQ
        obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hP
        obtain ⟨i',hi',he'⟩:=Finset.mem_image.mp hQ
        exact Finset.disjoint_left.mp (hdis j.property k.property (by grind)) hi ((show i=i' by grind).symm ▸ hi'))
    (fun j P hP=>(hp j P hP).1) (fun j P hP=>(hp j P hP).2.1)
    (fun j P hP=>(hp j P hP).2.2.1) (fun j P hP=>(hp j P hP).2.2.2)
    (fun j=>hH1 j.val j.property) (by
        intro j P hP
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hP
        exact hH j.val j.property i hi) (by simpa only [Finset.prod_coe_sort] using hprod)
    Ψ hΨ hperiod θ iw (by
        intro j P
        obtain ⟨i,hi,hh⟩:=Finset.mem_image.mp P.property
        change ‖transportCoeff F a j.val P.val‖≤1
        rw [←hh,transportCoeff_val]
        exact ha j.val j.property i hi)
  have hz:0<Z:=by linarith
  rw [funext (indexed_mark_eq_tuple F slots lists a)]
  change Z^(-V)* ∑f∈labels,secondLabelWeight K f*∑k∈T,
    ‖markedShortCompletedSum (rowTwist Ψ (ActualFiber.maskElement q m) (idealGenerator f) k)
      (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark ilists iw)‖^2 ≤_
  simp only [norm_mul,mul_pow] at henergy
  simp only [←mul_assoc,by simpa only [norm_mul,mul_pow] using (show ‖(Z^(-(N+V)/2):ℝ)*(Real.sqrt (Z^N) :ℂ)‖^2=Z^(-V) by
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hz _),Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (Real.rpow_nonneg hz.le _),
        ←Real.rpow_mul_natCast hz.le,←Real.rpow_add hz]
      congr 1
      ring),←Finset.mul_sum] at henergy
  convert henergy using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring
