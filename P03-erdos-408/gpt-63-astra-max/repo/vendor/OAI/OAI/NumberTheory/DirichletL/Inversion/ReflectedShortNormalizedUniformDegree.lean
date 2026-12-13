module

public import OAI.NumberTheory.DirichletL.Reflection.CubeCompletedEnergyUniformDegree
public import OAI.NumberTheory.DirichletL.Inversion.CanonicalShortAttachment

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical ContDiff
open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve InverseTerminalWidths
open InverseReflectedPhase CompletedHeight
universe u v

variable (lo hi:ℝ) (hlo:0<lo) (W:ℝ→ℂ) (hWs:Function.support W⊆Set.Icc lo hi) (hW:ContDiff ℝ ∞ W)
  (L cstar eta:ℝ) (hL:0≤L) (hcstar:0<cstar) (heta:0<eta) (heta1:eta≤1) (hetac:eta≤cstar/100000)
  (rmax:ℕ)
include hlo hWs hW hL hcstar heta heta1 hetac

theorem canonical_short_completed_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀{σ:Type v} [Fintype σ] [DecidableEq σ],∀(F:EisIdeal)(_hF:Squarefree F)
      (m:Eis)(_hm:m≠0)(Z N V M z₀ margin hcut d:ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → hcut≤L →
      𝒩 F≤Z^V → 𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hcut≤d+eta → d≤cstar/200 →
    ∀(parents:EisIdeals),(∀I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      Fintype.card σ≤rmax → ∀(lists:σ→EisIdeals)(H:σ→ℝ),
      Pairwise (fun i j=>Disjoint (lists i) <| lists j) →
      (∀i,∀P∈lists i,P.IsMaximal) →
      (∀i,∀P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀i,∀P∈lists i,Prime P) → (∀i,∀P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀i,1≤H i) → (∀i,∀P∈lists i,𝒩 P≤H i) → (∏i,H i)≤Z^z₀ →
    ∀(Ψ:Eis→*ℂ),(∀n,‖Ψ n‖≤1) →
      CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀(u:Eisˣ)(θ:ℝ)(w:∀i,lists i→ℂ),(∀i P,‖w i P‖≤1) →
      (∑I∈parents,‖markedShortCompletedSum
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          <| u.val*ConcretePrimeRowBridge.idealGenerator I) (normTwistedSource W θ)
        (Z^N) (Z^hcut) <| tupleDivisibilityMark lists w‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/64)*(256*(columnDyadicLength (Z^hcut)+1:ℝ))^2 := by
  obtain ⟨degree,hu⟩ := canonical_cube_shifted_completed_energy_uniform_degree lo hi hlo W hWs hW L cstar eta hL hcstar heta heta1 hetac rmax
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro σ _ _ F hF m hm Z N V M z₀ margin hcut d hZ hN hM hMc hVc hzc hcutc hFn hRn
    hmargin hreserve hVd hcutd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod
    Ψ hΨ hperiod u θ w hw
  have hZ1 :=lt_of_lt_of_le hZ₀ hZ
  have hz :=zero_lt_one.trans hZ1
  have hcompleted (J:EisIdeal) (hJ:J∈shortCubeRange (Z^hcut)):
      (∑I∈parents,‖markedCompletedT
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          <| u.val*ConcretePrimeRowBridge.idealGenerator I) (normTwistedSource W θ)
        (Z^N/𝒩 J^3) fun A=>tupleDivisibilityMark lists w <| J^3*A‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/64):=by
    obtain ⟨hJ0,hJnorm⟩:=mem_shortCubeRange _ J |>.mp hJ
    have hn:0<𝒩 J:=by exact_mod_cast Nat.pos_of_ne_zero fun hn=>hJ0 <| Ideal.absNorm_eq_zero_iff.mp hn
    have hc:Real.logb Z 𝒩 J≤hcut:=
      Real.logb_le_iff_le_rpow hZ1 hn |>.mpr hJnorm.le
    have h:=he F hF m hm Z N V M z₀ margin (Real.logb Z 𝒩 J) d
      hZ hN hM hMc hVc hzc (hc.trans hcutc) hFn hRn hmargin hreserve hVd (hc.trans hcutd) hd
      parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod Ψ hΨ hperiod J hJ0 (by
        rw [Real.rpow_logb hz (ne_of_gt hZ1) hn]) u θ w hw
    rw [short_cube_exact_scale Z N hZ1 J hJ0] at h
    simpa only [completed_tuple_mark lists w _ _ (HasCompactSupport.of_support_subset_isCompact isCompact_Icc <| normTwistedSource_support W θ |>.trans hWs) _ (div_pos (Real.rpow_pos_of_pos hz _) <| pow_pos hn _) J] using h
  have hh:=marked_short_completed_energy
    (fun I:parents=>rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
      <| u.val*ConcretePrimeRowBridge.idealGenerator I.val)
    (fun I n=>rowTwist_norm Ψ hΨ _ _ _ n) (fun _=>tupleDivisibilityMark lists w)
    (normTwistedSource W θ) (Z^N) (Z^hcut) (C*(1+‖θ‖)^degree*Z^(N+V-cstar/64))
    (by positivity) fun J hJ=>by
      rw [Finset.sum_coe_sort parents fun I =>‖markedCompletedT
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          <| u.val*ConcretePrimeRowBridge.idealGenerator I) (normTwistedSource W θ)
        (Z^N/𝒩 J^3) fun A=>tupleDivisibilityMark lists w <| J^3*A‖^2]
      exact hcompleted J hJ
  rw [Finset.sum_coe_sort parents fun I =>‖markedShortCompletedSum
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          <| u.val*ConcretePrimeRowBridge.idealGenerator I) (normTwistedSource W θ)
        (Z^N) (Z^hcut) <| tupleDivisibilityMark lists w‖^2] at hh
  exact hh

theorem canonical_short_completed_power_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀{σ:Type v} [Fintype σ] [DecidableEq σ],∀(F:EisIdeal)(_hF:Squarefree F)
      (m:Eis)(_hm:m≠0)(Z N V M z₀ margin hcut d:ℝ),
      Z₀≤Z → 0≤N → 0≤M → M≤L → V≤L → z₀≤L → 0≤hcut → hcut≤L →
      𝒩 F≤Z^V → 𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hcut≤d+eta → d≤cstar/200 →
    ∀(parents:EisIdeals),(∀I∈parents,I≠0 ∧ 𝒩 I≤Z^M) →
      Fintype.card σ≤rmax → ∀(lists:σ→EisIdeals)(H:σ→ℝ),
      Pairwise (fun i j=>Disjoint (lists i) <| lists j) →
      (∀i,∀P∈lists i,P.IsMaximal) →
      (∀i,∀P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀i,∀P∈lists i,Prime P) → (∀i,∀P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀i,1≤H i) → (∀i,∀P∈lists i,𝒩 P≤H i) → (∏i,H i)≤Z^z₀ →
    ∀(Ψ:Eis→*ℂ),(∀n,‖Ψ n‖≤1) →
      CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀(u:Eisˣ)(θ:ℝ)(w:∀i,lists i→ℂ),(∀i P,‖w i P‖≤1) →
      (∑I∈parents,‖markedShortCompletedSum
        (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator F)
          <| u.val*ConcretePrimeRowBridge.idealGenerator I) (normTwistedSource W θ)
        (Z^N) (Z^hcut) <| tupleDivisibilityMark lists w‖^2)≤
      C*(1+‖θ‖)^degree*Z^(N+V-cstar/128) := by
  obtain ⟨degree,hu⟩ := canonical_short_completed_energy_uniform_degree lo hi hlo W hWs hW L cstar eta hL hcstar heta heta1 hetac rmax
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
  obtain ⟨B,hB,hbound⟩:=short_harmonic_small_power L (cstar/128) hL <| by positivity
  refine ⟨C*B,Z₀,mul_pos hC hB,hZ₀,?_⟩
  intro σ _ _ F hF m hm Z N V M z₀ margin hcut d hZ hN hM hMc hVc hzc hcut0 hcutc hFn hRn
    hmargin hreserve hVd hcutd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod
    Ψ hΨ hperiod u θ w hw
  have hz :=zero_lt_one.trans <| lt_of_lt_of_le hZ₀ hZ
  have hh:=he F hF m hm Z N V M z₀ margin hcut d hZ hN hM hMc hVc hzc hcutc hFn hRn
    hmargin hreserve hVd hcutd hd parents hparents hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod
    Ψ hΨ hperiod u θ w hw
  apply hh.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (hbound Z hcut (lt_of_lt_of_le hZ₀ hZ).le hcut0 hcutc) <| by positivity) <| by
      rw [show N+V-cstar/128=N+V-cstar/64+cstar/128 by ring,Real.rpow_add hz]
      ring

end OAI.SevenEighths.InverseMoment

namespace OAI.SevenEighths.InverseShortCanonicalNormalization
open scoped Classical ContDiff
open CanonicalRowCompletion InverseMoment InverseTerminalWidths CompletedHeight
universe u v

variable (lo hi : ℝ) (hlo : 0<lo) (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi)
  (hW : ContDiff ℝ ∞ W) (L cstar eta : ℝ) (hL : 0≤L) (hcstar : 0<cstar) (heta : 0<eta)
  (heta1 : eta≤1) (hetac : eta≤cstar/100000) (rmax K : ℕ)
include hlo hWs hW hL hcstar heta heta1 hetac

theorem canonical_short_normalized_generator_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],
    ∀ (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hcut d : ℝ),
      Z₀≤Z → 0≤N → 0≤V → 0≤M → M≤L → V≤L → z₀≤L → 0≤hcut → hcut≤L →
      𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hcut≤d+eta → d≤cstar/200 →
    ∀ (labels : EisIdeals),
      (∀ f∈labels,Squarefree f ∧ 𝒩 f≤Z^V) →
    ∀ (labelGenerator : EisIdeal→Eis),(∀ f∈labels,⟮labelGenerator f⟯=f) →
    ∀ (T : Finset Eis),(∀ k∈T,k≠0 ∧ 𝒩 ⟮k⟯≤Z^M) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) →
      CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ f∈labels,secondLabelWeight K f * ∑ k∈T,
        ‖((Z^(-(N+V)/2):ℝ):ℂ)*((Real.sqrt <| Z^N:ℝ):ℂ)*markedShortCompletedSum
          (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f) k)
          (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2)≤
        C*(1+‖θ‖)^degree*Z^(N+V-cstar/256) := by
  let := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units
  obtain ⟨degree,hu⟩ := canonical_short_completed_power_energy_uniform_degree lo hi hlo W hWs hW L cstar eta hL hcstar heta heta1 hetac rmax
  refine ⟨degree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,he⟩ := hu q hq
  obtain ⟨D,hD,hlabels⟩ := divisor_weight_sum K L (cstar/256) hL <| by positivity
  refine ⟨D*(6*C),Z₀,by positivity,hZ₀,?_⟩
  intro σ _ _ m hm Z N V M z₀ margin hcut d hZ hN hV hM hMc hVc hzc hcut0 hcutc
    hRn hmargin hreserve hVd hcutd hd labels hlabelsN labelGenerator hlabelGenerator T hT hcard lists H hdis hmax hgood hprime hodd
    hH1 hH hprod Ψ hΨ hperiod θ w hw
  have hz1 := lt_of_lt_of_le hZ₀ hZ |>.le
  have hz := zero_lt_one.trans_le hz1
  let rows := T.image fun k => ⟮k⟯
  have hrows := CompletedUnitRows.image_span_nonzero_norm T (Z^M) hT
  let E := C*(1+‖θ‖)^degree*Z^(N+V-cstar/128)
  have hf (f : EisIdeal) (hfl : f∈labels) :
      (∑ k∈T,‖markedShortCompletedSum
        (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f) k)
        (normTwistedSource W θ) (Z^N) (Z^hcut) <| tupleDivisibilityMark lists w‖^2)≤6*E := by
    let uf := CompletedUnitRows.rowUnit <| labelGenerator f
    have hgf : labelGenerator f=uf.val*ConcretePrimeRowBridge.idealGenerator f :=
      label_eq_rowUnit_generator f (hlabelsN f hfl).1.ne_zero (labelGenerator f) <| hlabelGenerator f hfl
    apply CompletedUnitRows.sum_nonzero_element_le_units T (fun k hk => hT k hk |>.1)
      (fun k => ‖markedShortCompletedSum
        (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f) k)
        (normTwistedSource W θ) (Z^N) (Z^hcut) <| tupleDivisibilityMark lists w‖^2)
      (fun k => sq_nonneg _) |>.trans
    have hb (u : Eisˣ) :
        (∑ I∈rows,‖markedShortCompletedSum
          (rowTwist Ψ (ActualFiber.maskElement q m) (labelGenerator f)
            <| u.val*ConcretePrimeRowBridge.idealGenerator I)
          (normTwistedSource W θ) (Z^N) (Z^hcut) <| tupleDivisibilityMark lists w‖^2)≤E := by
      have hh := he f (hlabelsN f hfl).1 m hm Z N V M z₀ margin hcut d
        hZ hN hM hMc hVc hzc hcut0 hcutc (hlabelsN f hfl).2 hRn hmargin hreserve hVd hcutd hd
        rows hrows hcard lists H hdis hmax hgood hprime hodd hH1 hH hprod Ψ hΨ hperiod (uf^4*u) θ w hw
      simpa only [hgf,rowTwist_label_transfer,Units.val_mul,Units.val_pow_eq_pow_val,E,mul_assoc] using hh
    calc
      _ ≤ ∑ _u : Eisˣ,E := Finset.sum_le_sum fun u _ => hb u
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,CompletedUnitRows.unit_card,nsmul_eq_mul,Nat.cast_ofNat]
  have hl :=
    hlabels Z V hz1 hV hVc labels fun f hfl => ⟨hlabelsN f hfl |>.1.ne_zero,hlabelsN f hfl |>.2⟩
  simp_rw [normalization_norm_sq Z N V hz,←Finset.mul_sum]
  calc
    _ ≤ ∑ f∈labels,secondLabelWeight K f*(Z^(-V)*(6*E)) := by
      apply Finset.sum_le_sum
      intro f hfl
      apply mul_le_mul_of_nonneg_left _ <| by unfold secondLabelWeight; positivity
      exact mul_le_mul_of_nonneg_left (hf f hfl) <| Real.rpow_nonneg hz.le _
    _ = (∑ f∈labels,secondLabelWeight K f)*(Z^(-V)*(6*E)) := by rw [Finset.sum_mul]
    _ ≤ D*Z^(V+cstar/256)*(Z^(-V)*(6*E)) := mul_le_mul_of_nonneg_right hl <| by dsimp [E]; positivity
    _ = _ := by
      calc
        _ = D*(6*C)*(1+‖θ‖)^degree*(Z^(V+cstar/256)*Z^(-V)*Z^(N+V-cstar/128)) := by ring
        _ = _ := by rw [show Z^(V+cstar/256)*Z^(-V)*Z^(N+V-cstar/128)=Z^(N+V-cstar/256) by
          rw [←Real.rpow_add hz,←Real.rpow_add hz]
          congr 1
          ring]

theorem canonical_short_normalized_energy_uniform_degree :
    ∃ (degree : ℕ), ∀ (q : ℕ) (_hq : q≠0), ∃ (C Z₀ : ℝ),0<C ∧ 1<Z₀ ∧
    ∀ {σ : Type v} [Fintype σ] [DecidableEq σ],
    ∀ (m : Eis) (_hm : m≠0) (Z N V M z₀ margin hcut d : ℝ),
      Z₀≤Z → 0≤N → 0≤V → 0≤M → M≤L → V≤L → z₀≤L → 0≤hcut → hcut≤L →
      𝒩 ⟮m⟯≤Z^L →
      CanonicalMargins (N+V) M (normWidth Z ⟮m⟯) z₀ margin → cstar/2≤margin →
      V≤d → hcut≤d+eta → d≤cstar/200 →
    ∀ (labels : EisIdeals),
      (∀ f∈labels,Squarefree f ∧ 𝒩 f≤Z^V) →
    ∀ (T : Finset Eis),(∀ k∈T,k≠0 ∧ 𝒩 ⟮k⟯≤Z^M) →
      Fintype.card σ≤rmax → ∀ (lists : σ→EisIdeals) (H : σ→ℝ),
      Pairwise (fun i j => Disjoint (lists i) <| lists j) →
      (∀ i,∀ P∈lists i,P.IsMaximal) →
      (∀ i,∀ P∈lists i,ConcretePrimeRowBridge.goodLambda∉P) →
      (∀ i,∀ P∈lists i,Prime P) → (∀ i,∀ P∈lists i,ringChar (Eis⧸P)≠2) →
      (∀ i,1≤H i) → (∀ i,∀ P∈lists i,𝒩 P≤H i) → (∏ i,H i)≤Z^z₀ →
    ∀ (Ψ : Eis→*ℂ),(∀ n,‖Ψ n‖≤1) →
      CanonicalCoefficientClass.FactorsModulo (CanonicalCoefficientClass.fixedBaseConductor q) Ψ →
    ∀ (θ : ℝ) (w : ∀ i,lists i→ℂ),(∀ i P,‖w i P‖≤1) →
      (∑ f∈labels,secondLabelWeight K f * ∑ k∈T,
        ‖((Z^(-(N+V)/2):ℝ):ℂ)*((Real.sqrt <| Z^N:ℝ):ℂ)*markedShortCompletedSum
          (rowTwist Ψ (ActualFiber.maskElement q m) (ConcretePrimeRowBridge.idealGenerator f) k)
          (normTwistedSource W θ) (Z^N) (Z^hcut) (tupleDivisibilityMark lists w)‖^2)≤
        C*(1+‖θ‖)^degree*Z^(N+V-cstar/256) := by
  obtain ⟨degree,hu⟩ := canonical_short_normalized_generator_energy_uniform_degree lo hi hlo W hWs hW L cstar eta hL hcstar heta heta1 hetac rmax K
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

end OAI.SevenEighths.InverseShortCanonicalNormalization
