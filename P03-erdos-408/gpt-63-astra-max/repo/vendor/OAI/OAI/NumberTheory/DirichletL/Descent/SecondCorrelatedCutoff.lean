module

public import OAI.NumberTheory.DirichletL.Inversion.PrincipalEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)

section
variable (a : Eis)

def childFrequencyBall (R : ℝ) : Finset Eis :=
  secondFrequencyCutoff (‖eisEmbedding a‖^2) R |>.filter
    fun k => ‖eisEmbedding <| a*k‖^2 ≤ R

section
variable (ha : a ≠ 0) (R : ℝ) (k : Eis)
include ha

lemma mem_childFrequencyBall :
    k ∈ childFrequencyBall a R ↔ ‖eisEmbedding <| a*k‖^2 ≤ R := by
  have hn := sq_pos_of_pos
    <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero ha
  simp only [childFrequencyBall, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  apply mem_secondFrequencyCutoff
  apply le_div_iff₀ hn |>.mpr
  simpa only [map_mul, norm_mul, mul_pow, mul_comm] using h

lemma outside_childFrequencyBall
    (hk : k ∉ childFrequencyBall a R) : R < ‖eisEmbedding <| a*k‖^2 :=
  lt_of_not_ge fun h => hk <| mem_childFrequencyBall a ha R k |>.mpr h

end

def nonzeroChildFrequencyBall (R : ℝ) : Finset Eis :=
  childFrequencyBall a R |>.erase 0

variable (ha : a ≠ 0) (R : ℝ)
include ha

lemma mem_nonzeroChildFrequencyBall (k : Eis) :
    k ∈ nonzeroChildFrequencyBall a R ↔
      0 < ‖eisEmbedding <| a*k‖^2 ∧ ‖eisEmbedding <| a*k‖^2 ≤ R := by
  have hn : 0 < ‖eisEmbedding <| a*k‖^2 ↔ k ≠ 0 := by
    rw [sq_pos_iff, norm_ne_zero_iff]
    constructor
    · grind
    · intro hk; exact ConcreteTraceCRT.eisEmbedding_ne_zero <| mul_ne_zero ha hk
  simp only [nonzeroChildFrequencyBall, Finset.mem_erase,
    mem_childFrequencyBall a ha, hn]

lemma nonzeroChildFrequencyBall_empty (hR : R < 1) :
    nonzeroChildFrequencyBall a R = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hm := mem_nonzeroChildFrequencyBall a ha R k |>.mp hk
  exact not_le_of_gt hR <| EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq
    (a*k) (mul_ne_zero ha <| by intro hk; simp [hk] at hm) |>.trans hm.2

end
open CompletedGauss

lemma actual_ideal_norm_pos (I : EisIdeal) (hI : I ≠ 0) : 0 < 𝒩 I := by
  exact_mod_cast Nat.pos_of_ne_zero fun hz => hI <| Ideal.absNorm_eq_zero_iff.mp hz

theorem actual_residual_norm_width (I Q : EisIdeal) (hI : I ≠ 0) :
    𝒩 (rowResidualPart I Q) *
      𝒩 (rowPowerfulPart I) ≤ 𝒩 I := by
  have hm : 1 ≤ 𝒩 (rowMaskPart I Q) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz =>
      squarefreeMaskPart_ne_zero (rowSimplePart I) Q <| Ideal.absNorm_eq_zero_iff.mp hz
  have he := congrArg (fun J => 𝒩 J)
    <| row_powerful_mask_residual_product I Q hI
  simp only [map_mul, Nat.cast_mul] at he
  nlinarith

variable {ι : Type*} [Fintype ι]

theorem actual_common_width_charge (I F Q : EisIdeal) (hI : I ≠ 0) (hQ : Q ≠ 0)
    (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal]
    (hcop : Pairwise fun i j => IsCoprime (P i) <| P j)
    (hpool : ∀ i, P i ∣ I * Q)
    (hres : ∀ i, ¬ P i ∣ rowResidualPart I Q) (e : ι → Fin 3) :
    𝒩 (rowResidualPart I Q)^2 *
      reflectionConductorCost P (fun i => completedLocalExponent I F <| P i) e ≤
      𝒩 I^2 / 𝒩 (rowPowerfulPart I) *
        𝒩 Q := by
  have hp := actual_ideal_norm_pos (rowPowerfulPart I) <| rowPowerfulPart_ne_zero I
  have hm := actual_ideal_norm_pos (rowMaskPart I Q)
    <| squarefreeMaskPart_ne_zero (rowSimplePart I) Q
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (reflectionConductorCost_bound I F Q hI hQ P hcop hpool hres e)
        <| sq_nonneg _) <| by rw [rowResidualPart_norm I Q hI]; field_simp

theorem actual_common_width_charge_label_puncture
    (I F rho S : EisIdeal) (hI : I ≠ 0) (hF : F ≠ 0) (hrho : rho ≠ 0) (hS : S ≠ 0)
    (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal]
    (hcop : Pairwise fun i j => IsCoprime (P i) <| P j)
    (hpool : ∀ i, P i ∣ I * (S * F * rho))
    (hres : ∀ i, ¬ P i ∣ rowResidualPart I (S * F * rho)) (e : ι → Fin 3) :
    𝒩 (rowResidualPart I <| S * F * rho)^2 *
      reflectionConductorCost P (fun i => completedLocalExponent I F <| P i) e ≤
      𝒩 S *
        (𝒩 I^2 / 𝒩 (rowPowerfulPart I)) *
        𝒩 F * 𝒩 rho := by
  convert actual_common_width_charge I F (S * F * rho) hI
    (mul_ne_zero (mul_ne_zero hS hF) hrho) P hcop hpool hres e using 1
  simp only [map_mul, Nat.cast_mul]
  ring

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding eisEmbedding_ne_zero)

theorem full_first_supported_remainder (A : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
      (_hinj : Function.Injective <| spans p)
      (hcop : CoprimeSpans p)
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯) (_hc : ∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (F B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool),Disjoint F B →
      ∀ (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ) (G₁ G₂ X₁ X₂ K P M₁ M₂ : ℝ),
      0≤G₁ → 0≤G₂ → 0<X₁ → 0<X₂ → 0<K → 0≤P →
      (∀N∈F.powerset,‖C₁ N‖≤G₁) → (∀N∈F.powerset,‖C₂ N‖≤G₂) →
      (∀N∈F.powerset,C₁ N≠0 → columnLog p X₁ N≤M₁) →
      (∀N∈F.powerset,C₂ N≠0 → columnLog p X₂ N≤M₂) →
      ∀(d : Eis),d≠0 → ∀ T : Finset Eis,
      (∀ N∈F.powerset,∀ Q∈F.powerset,Disjoint N Q → C₁ N≠0 → C₂ Q≠0 →
        ∀ h : Eis,h∉T → P≤(K/(‖eisEmbedding d‖^2*
          primeProductNorm p ((N∪Q)∪cubeActiveSupport B v ε₁ ε₂)))*‖eisEmbedding h‖^2) →
      let U₁ := X₁*Real.exp M₁
      let U₂ := X₂*Real.exp M₂
      let slow := K/(‖eisEmbedding d‖^2*primeProductNorm p (cubeActiveSupport B v ε₁ ε₂)*U₁*U₂)
      ‖∑'h:{h:Eis // h∉T},actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val‖≤
      (128*U₁)*(128*U₂)*(G₁*G₂*K)*
        ((C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          ((min 1 slow)^2*(1+P)^A)) := by
  obtain ⟨s,C,hC,hb⟩:=full_uniform_canonicalPairMode_remainder A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hinj hcop hg hc F B v ε₁ ε₂ hFB C₁ C₂ W G₁ G₂ X₁ X₂ K P M₁ M₂ hG₁ hG₂ hX₁ hX₂ hK hP hC₁ hC₂ hS₁ hS₂ d hd T hT
  dsimp only
  let U₁:=X₁*Real.exp M₁
  let U₂:=X₂*Real.exp M₂
  let S:=cubeActiveSupport B v ε₁ ε₂
  let slow:=K/(‖eisEmbedding d‖^2*primeProductNorm p S*U₁*U₂)
  let tail :=(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
    ((min 1 slow)^2*(1+P)^A)
  let Q :=G₁*G₂*K*tail
  have hU₁:0<U₁:=mul_pos hX₁ <| Real.exp_pos _
  have hU₂:0<U₂:=mul_pos hX₂ <| Real.exp_pos _
  have hNd :=sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hd
  have hslow :=div_pos hK <| mul_pos (mul_pos (mul_pos hNd <| primeProductNorm_pos p hp S) hU₁) hU₂
  have htail:0≤tail:=by dsimp [tail]; positivity
  have hQ :=mul_nonneg (mul_nonneg (mul_nonneg hG₁ hG₂) hK.le) htail
  let rem (N R:Finset ι):ℂ:=if Disjoint N R then
    ∑'h:{h:Eis // h∉T},canonicalPairMode p hp hcop hg N R B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val else 0
  have hnzero (N R:Finset ι) (hn:C₁ N=0):rem N R=0:=by
    simp [rem,canonicalPairMode,threeGaussRowFactor,hn]
  have hrzero (N R:Finset ι) (hr:C₂ R=0):rem N R=0:=by
    simp [rem,canonicalPairMode,threeGaussRowFactor,hr]
  have heq : (∑'h:{h:Eis // h∉T},actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val)=
      ∑N∈boundedPrimeSupports p F U₁,∑R∈boundedPrimeSupports p F U₂,rem N R := by
    rw [actualFirstKernel_complement_eq_pairs p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K hK d hd T]
    change (∑N∈F.powerset,∑R∈F.powerset,rem N R)=_
    calc
      _ = ∑N∈boundedPrimeSupports p F U₁,∑R∈F.powerset,rem N R := by
        symm
        apply Finset.sum_subset <| Finset.filter_subset _ _
        intro N hN hn
        have hz:C₁ N=0:=by
          by_contra h
          exact hn <| Finset.mem_filter.mpr ⟨hN,columnLog_norm_upper p hp X₁ M₁ hX₁ N <| hS₁ N hN h⟩
        simp [*]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro N hN
        symm
        apply Finset.sum_subset <| Finset.filter_subset _ _
        intro R hR hr
        have hz:C₂ R=0:=by
          by_contra h
          exact hr <| Finset.mem_filter.mpr ⟨hR,columnLog_norm_upper p hp X₂ M₂ hX₂ R <| hS₂ R hR h⟩
        exact hrzero N R hz
  have hrem (N:Finset ι) (hN:N∈boundedPrimeSupports p F U₁) (R:Finset ι) (hR:R∈boundedPrimeSupports p F U₂):‖rem N R‖≤Q:=by
    have hNF: N∈F.powerset:=(Finset.mem_filter.mp hN).1
    have hRF: R∈F.powerset:=(Finset.mem_filter.mp hR).1
    by_cases hn:C₁ N=0
    · rw [hnzero N R hn,norm_zero]; exact hQ
    by_cases hr:C₂ R=0
    · rw [hrzero N R hr,norm_zero]; exact hQ
    by_cases hNR:Disjoint N R
    · have hNB:=hFB.mono_left <| Finset.mem_powerset.mp hNF
      have hRB:=hFB.mono_left <| Finset.mem_powerset.mp hRF
      have hNS:Disjoint N S:=hNB.mono_right <| Finset.filter_subset _ _
      have hnorm:primeProductNorm p ((N∪R)∪S)=primeProductNorm p N*primeProductNorm p R*primeProductNorm p S:=by
        rw [primeProductNorm_union p _ _ <| Finset.disjoint_union_left.mpr ⟨hNS,(hRB.mono_right <| Finset.filter_subset _ _)⟩,primeProductNorm_union p _ _ hNR]
      have hscale:slow≤K/(‖eisEmbedding d‖^2*primeProductNorm p ((N∪R)∪S)):=by
        apply div_le_div_of_nonneg_left hK.le <| mul_pos hNd <| primeProductNorm_pos p hp _
        rw [hnorm]
        exact le_of_le_of_eq (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul (Finset.mem_filter.mp hN).2 (Finset.mem_filter.mp hR).2
              (primeProductNorm_pos p hp R).le hU₁.le) (primeProductNorm_pos p hp S).le) hNd.le) <| by ring
      have hpre:(K/‖eisEmbedding <| ∏i∈(N∪R)∪S,p i‖)*(‖C₁ N‖*‖C₂ R‖)≤G₁*G₂*K:=le_of_le_of_eq (mul_le_mul (div_le_self hK.le <| by
            have hx:=primeProductNorm_ge_one p hp <| (N∪R)∪S
            change 1≤‖eisEmbedding <| ∏i∈(N∪R)∪S,p i‖^2 at hx
            nlinarith [norm_nonneg (eisEmbedding <| ∏i∈(N∪R)∪S,p i)])
            (mul_le_mul (hC₁ N hNF) (hC₂ R hRF) (norm_nonneg _) hG₁)
            (mul_nonneg (norm_nonneg _) <| norm_nonneg _) hK.le) <| by ring
      have hfrac:(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          ((min 1 <| K/(‖eisEmbedding d‖^2*primeProductNorm p ((N∪R)∪S)))^2*(1+P)^A)≤tail:=by
        apply div_le_div_of_nonneg_left (by positivity)
          <| mul_pos (sq_pos_of_pos <| lt_min (by norm_num) hslow) <| pow_pos (by linarith) _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min zero_le_one hslow.le)
          (min_le_min_left 1 hscale) 2) <| pow_nonneg (by linarith) _
      have hpair:=hb p hp hcop hg hc N R B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1)
        X₁ X₂ K P hK hP d hd T <| hT N hNF R hRF hNR hn hr
      simp only [norm_one,one_mul] at hpair
      dsimp only [rem]
      rw [ite_eq_left hNR]
      exact hpair.trans <| mul_le_mul hpre hfrac (by positivity) <| mul_nonneg (mul_nonneg hG₁ hG₂) hK.le
    · simp only [rem,ite_eq_right hNR,norm_zero];exact hQ
  rw [heq]
  exact le_trans
    (le_trans
      ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun N hN=>norm_sum_le _ _)
      <| Finset.sum_le_sum fun N hN=>Finset.sum_le_sum <| hrem N hN)
    <| le_of_eq_of_le
      (by simp;ring)
      <| le_of_le_of_eq
        (mul_le_mul_of_nonneg_right
      (mul_le_mul (boundedPrimeSupports_card_positive p hp hinj F U₁ hU₁)
        (boundedPrimeSupports_card_positive p hp hinj F U₂ hU₂) (Nat.cast_nonneg _) <| by positivity) hQ)
        <| by ring

end

section
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

include hinj in
theorem residualPairWeight_bounded_test
    (Ψ : Eis →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (m c d : Eis)
    (Hcol : Finset ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hcol : ∀ U, ‖Hcol U‖ ≤ B) (G S T : Finset ι) :
    ‖residualPairWeight p hg Ψ Ψ m c d
      (fun U => Hcol <| G ∪ U) (fun U => Hcol <| G ∪ U) S T‖ ≤ B^2 := by
  simp only [residualPairWeight, norm_mul, norm_star, sourceSupportMobius_norm p hinj, one_mul]
  have hS := secondInputCoefficient_norm_le_test p hg Ψ hΨ m c d
    (fun U => Hcol <| G ∪ U) S |>.trans <| hcol _
  simpa only [pow_two] using mul_le_mul hS (secondInputCoefficient_norm_le_test p hg Ψ hΨ m c d
    (fun U => Hcol <| G ∪ U) T |>.trans <| hcol _) (norm_nonneg _) hB

include hp hinj

theorem residualTailCost_bounded_test
    (F G E : Finset ι) (hEG : E ⊆ G) (Ψ : Eis →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1)
    (m c d : Eis) (Hcol : Finset ι → ℂ) (B Y H lengthScale P : ℝ) (A : ℕ)
    (hB : 0 ≤ B) (hY : 0 < Y) (hH : 0 ≤ H) (hP : 0 ≤ P) (hL : 1 ≤ lengthScale)
    (hcol : ∀ U, ‖Hcol U‖ ≤ B) (hsupport : ∀ U, Hcol U ≠ 0 → primeProductNorm p U ≤ lengthScale) :
    residualTailCost p hg F G Ψ Ψ m c d
      (fun S => Hcol <| G∪S)
      (fun S => Hcol <| G∪S)
      (primeSubsetGenerator (spans p) E) Y H A P ≤
      if primeProductNorm p G ≤ lengthScale then
        (128*lengthScale)^2 * (B^2 *
          (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)) else 0 := by
  let C := B^2 * (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let w := residualPairWeight p hg Ψ Ψ m c d
    (fun S => Hcol <| G∪S)
    fun S => Hcol <| G∪S
  have hsupp (S T : Finset ι) (hw : w S T ≠ 0) :
      primeProductNorm p G ≤ lengthScale ∧ primeProductNorm p E ≤ lengthScale ∧
      primeProductNorm p S ≤ lengthScale ∧ primeProductNorm p T ≤ lengthScale := by
    obtain ⟨hS,hT⟩ := residualPairWeight_test_ne_zero p hg Ψ Ψ m c d _ _ S T hw
    have hGS := hsupport (G ∪ S) hS
    have hGT := hsupport (G ∪ T) hT
    have hG := primeProductNorm_mono p hp Finset.subset_union_left |>.trans hGS
    exact ⟨hG, primeProductNorm_mono p hp hEG |>.trans hG,
      primeProductNorm_mono p hp Finset.subset_union_right |>.trans hGS,
      primeProductNorm_mono p hp Finset.subset_union_right |>.trans hGT⟩
  by_cases hG : primeProductNorm p G ≤ lengthScale
  · rw [ite_eq_left hG]
    calc
      _ ≤ (boundedPrimeSupports p (F\G) lengthScale |>.card : ℝ)^2 * C :=
        le_of_le_of_eq (by
        unfold residualTailCost
        apply Finset.sum_le_sum
        intro S hS
        apply Finset.sum_le_sum
        intro T hT
        by_cases hd : Disjoint S T
        · rw [ite_eq_left hd]
          dsimp only
          by_cases hw : w S T = 0
          · change ‖w S T‖ * _ ≤ _
            rw [hw, norm_zero, zero_mul]
            split_ifs <;> positivity
          · obtain ⟨_,hE,hSn,hTn⟩ := hsupp S T hw
            rw [ite_eq_left ⟨hSn,hTn⟩]
            have hn2 := active_norm_sq_disjoint p S T hd
            have hn : 1 ≤ ‖eisEmbedding <| ∏ i : activeSupport T S, p i.val‖ := by
              have hpS := primeProductNorm_ge_one p hp S
              have hpST : 1 ≤ primeProductNorm p S * primeProductNorm p T := one_le_mul_of_one_le_of_one_le hpS <| primeProductNorm_ge_one p hp T
              rw [← hn2] at hpST
              nlinarith [norm_nonneg (eisEmbedding <| ∏ i : activeSupport T S, p i.val)]
            have hden : ‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2 *
                ‖eisEmbedding <| ∏ i : activeSupport T S, p i.val‖^2 ≤ lengthScale^3 := by
              rw [primeSubsetGenerator_norm_eq_productNorm, hn2]
              have hEST := mul_le_mul hE (mul_le_mul hSn hTn (FirstPassCubeLabels.primeProductNorm_pos p hp T).le
                <| zero_le_one.trans hL)
                (mul_nonneg (FirstPassCubeLabels.primeProductNorm_pos p hp S).le
                  (FirstPassCubeLabels.primeProductNorm_pos p hp T).le) <| zero_le_one.trans hL
              nlinarith
            have hscalar := tail_radial_scalar_le Y
              (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2)
              ‖eisEmbedding <| ∏ i : activeSupport T S, p i.val‖ lengthScale H P A hY (SecondPassIntegration.elementNorm_pos _ <| primeSubsetGenerator_ne_zero _ _) hn hL hden hH hP
            exact mul_le_mul (residualPairWeight_bounded_test p hg hinj Ψ hΨ m c d Hcol B hB hcol G S T)
              hscalar (by positivity) <| sq_nonneg _
        · rw [ite_eq_right hd]
          split_ifs <;> positivity) (sum_pair_indicator (F\G).powerset (primeProductNorm p · ≤ lengthScale) C)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (boundedPrimeSupports_card p hinj (F\G) lengthScale hL) 2) hC
  · rw [ite_eq_right hG]
    have hz : residualTailCost p hg F G Ψ Ψ m c d
        (fun S => Hcol <| G∪S)
        (fun S => Hcol <| G∪S)
        (primeSubsetGenerator (spans p) E) Y H A P = 0 := by
      unfold residualTailCost
      apply Finset.sum_eq_zero
      intro S hS
      apply Finset.sum_eq_zero
      intro T hT
      by_cases hd : Disjoint S T
      · rw [ite_eq_left hd]
        have hw : w S T = 0 := by
          by_contra hw
          exact hG (hsupp S T hw).1
        change ‖w S T‖ * _ = 0
        rw [hw, norm_zero, zero_mul]
      · rw [ite_eq_right hd]
    exact hz.le

theorem secondSourceTailCost_bounded_test
    (F : Finset ι) (Ψ : Eis →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1)
    (m c d : Eis) (Hcol : Finset ι → ℂ) (B Y H lengthScale P : ℝ) (A : ℕ)
    (hB : 0 ≤ B) (hY : 0 < Y) (hH : 0 ≤ H) (hP : 0 ≤ P) (hL : 1 ≤ lengthScale)
    (hcol : ∀ U, ‖Hcol U‖ ≤ B) (hsupport : ∀ U, Hcol U ≠ 0 → primeProductNorm p U ≤ lengthScale) :
    (∑ G ∈ F.powerset, ∑ E : G.powerset, ‖secondSourceCommonCoefficient p hg Ψ m c d G E.val‖ *
      residualTailCost p hg F G Ψ Ψ m c d
        (fun S => Hcol <| G∪S)
        (fun S => Hcol <| G∪S)
        (primeSubsetGenerator (spans p) E.val) Y H A P) ≤
      (128*lengthScale)^4 * (B^2 * (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)) := by
  let C := B^2 * (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ G ∈ F.powerset, if primeProductNorm p G ≤ lengthScale then (128*lengthScale)^3*C else 0 := by
      apply Finset.sum_le_sum
      intro G hG
      by_cases hGn : primeProductNorm p G ≤ lengthScale
      · rw [ite_eq_left hGn]
        have heq : boundedPrimeSupports p G lengthScale = G.powerset := by
          apply Finset.filter_eq_self.mpr
          intro E hE
          exact primeProductNorm_mono p hp (Finset.mem_powerset.mp hE) |>.trans hGn
        calc
          _ ≤ ∑ E : G.powerset, (128*lengthScale)^2*C := by
            apply Finset.sum_le_sum
            intro E hE
            have hr := residualTailCost_bounded_test p hp hg hinj F G E.val (Finset.mem_powerset.mp E.property)
              Ψ hΨ m c d Hcol B Y H lengthScale P A hB hY hH hP hL hcol hsupport
            rw [ite_eq_left hGn] at hr
            exact mul_le_mul_of_nonneg_left hr (norm_nonneg _) |>.trans
              <| by simpa only [one_mul] using mul_le_mul_of_nonneg_right (secondSourceCommonCoefficient_norm_le_one p hp hg hinj Ψ hΨ m c d G E.val) <| mul_nonneg (sq_nonneg _) hC
          _ = (G.powerset.card : ℝ)*((128*lengthScale)^2*C) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
            simpa only [heq] using boundedPrimeSupports_card p hinj G lengthScale hL) <| mul_nonneg (sq_nonneg _) hC
          _ = _ := by ring
      · rw [ite_eq_right hGn]
        apply Finset.sum_nonpos
        intro E hE
        have hr := residualTailCost_bounded_test p hp hg hinj F G E.val (Finset.mem_powerset.mp E.property)
          Ψ hΨ m c d Hcol B Y H lengthScale P A hB hY hH hP hL hcol hsupport
        rw [ite_eq_right hGn] at hr
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hr
    _ ≤ 128*lengthScale*((128*lengthScale)^3*C) :=
      le_of_eq_of_le (by
      rw [← Finset.sum_filter]
      simp only [boundedPrimeSupports, Finset.sum_const, nsmul_eq_mul]) <| mul_le_mul_of_nonneg_right (boundedPrimeSupports_card p hinj F lengthScale hL)
        <| mul_nonneg (pow_nonneg (by positivity) _) hC
    _ = _ := by ring

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)

theorem full_second_supported_tail (order : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (Ct : ℝ), 0 < Ct ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
      (F : Finset ι) (Ψ : Eis →* ℂ) (_hΨ : ∀ a, ‖Ψ a‖ ≤ 1)
      (m c d : Eis) (Hcol : Finset ι → ℂ) (W : 𝒮ℂ)
      (B Y H lengthScale : ℝ), 0 ≤ B → 0 < Y → 0 ≤ H → 1 ≤ lengthScale →
      (∀ U, ‖Hcol U‖ ≤ B) →
      (∀ U, Hcol U ≠ 0 → primeProductNorm p U ≤ lengthScale) →
      ∀ K : Finset ι → Finset ι → Finset Eis,
      (∀ G ∈ F.powerset, ∀ E : G.powerset,
        ∀ S ∈ (F\G).powerset, ∀ T ∈ (F\G).powerset, Disjoint S T →
        residualPairWeight p hg Ψ Ψ m c d (fun U => Hcol <| G∪U) (fun U => Hcol <| G∪U) S T ≠ 0 →
        ∀ k : Eis, k ∉ K G E.val →
          H ≤ Y / (‖eisEmbedding <| primeSubsetGenerator (spans p) E.val‖^2 *
            ‖eisEmbedding <| ∏ i : activeSupport T S, p i.val‖^2) * ‖eisEmbedding k‖^2) →
      ‖secondSourceTail p hp hg hinj F Ψ m c d Hcol W Y K‖ ≤
        (128*lengthScale)^4 * (B^2 *
          (Y*(Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)*
            (1+lengthScale^3/Y)^2/(1+H)^order)) := by
  obtain ⟨s,Ct,hCt,htail⟩ := full_uniform_secondSourceTail_bound order
  refine ⟨s,Ct,hCt,?_⟩
  intro ι _ p hp _ hg hinj hc F Ψ hΨ m c d Hcol W B Y H lengthScale hB hY hH hL hcol hsupp K hK
  exact htail p hp hg hinj hc F Ψ m c d Hcol W Y H hY hH K hK |>.trans
    <| secondSourceTailCost_bounded_test p hp hg hinj F Ψ hΨ m c d Hcol B Y H lengthScale
      (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) order hB hY hH (by positivity) hL hcol hsupp

end

section
open scoped Classical

lemma zero_mem_childFrequencyBall (a : Eis) (ha : a ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    (0 : Eis) ∈ childFrequencyBall a R := by
  apply mem_childFrequencyBall a ha R 0 |>.mpr
  simpa using hR

end
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)

theorem second_whole_column_denominator {ι : Type*} [DecidableEq ι]
    (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [MaximalSpans p] (G E S T : Finset ι)
    (hEG : E ⊆ G) (hGS : Disjoint G S) (hGT : Disjoint G T)
    (L : ℝ) (hL : 0 ≤ L)
    (hS : primeProductNorm p (G ∪ S) ≤ L)
    (hT : primeProductNorm p (G ∪ T) ≤ L) :
    primeProductNorm p E^2 * (primeProductNorm p S * primeProductNorm p T) ≤ L^2 := by
  have hE := primeProductNorm_mono p hp hEG
  have hE0 := primeProductNorm_pos p hp E |>.le
  have hS0 := primeProductNorm_pos p hp S |>.le
  have hT0 := primeProductNorm_pos p hp T |>.le
  rw [primeProductNorm_union p G S hGS] at hS
  rw [primeProductNorm_union p G T hGT] at hT
  exact le_trans
    (le_of_le_of_eq (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE0 hE 2) <| mul_nonneg hS0 hT0) <| by ring)
    <| le_of_le_of_eq (mul_le_mul hS hT (mul_nonneg (primeProductNorm_pos p hp G).le hT0) hL) <| by ring

open scoped SchwartzMap

theorem second_correlated_column_denominator {ι : Type*} [DecidableEq ι]
    (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [MaximalSpans p]
    (G E S T : Finset ι) (hGS : Disjoint G S) (hGT : Disjoint G T)
    (L : ℝ) (hL : 0 ≤ L)
    (hS : primeProductNorm p (G ∪ S) ≤ L)
    (hT : primeProductNorm p (G ∪ T) ≤ L) :
    primeProductNorm p E^2 * (primeProductNorm p S * primeProductNorm p T) ≤
      (primeProductNorm p E/primeProductNorm p G)^2 * L^2 := by
  have hG0 := primeProductNorm_pos p hp G |>.ne'
  exact le_of_eq_of_le (by
        field_simp)
    <| mul_le_mul_of_nonneg_left (second_whole_column_denominator p hp G G S T Finset.Subset.rfl hGS hGT L hL hS hT) <| sq_nonneg _

def correlatedSecondRadius {ι : Type*} [DecidableEq ι] (p : ι → Eis)
    (d : Eis) (G E : Finset ι) (L Y H : ℝ) : ℝ :=
  ‖eisEmbedding d‖^2 * (primeProductNorm p E/primeProductNorm p G)^2 * L^2 * H / Y

theorem full_second_correlated_tail (order : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (Ct : ℝ), 0 < Ct ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
      (F : Finset ι) (Ψ : Eis →* ℂ) (_hΨ : ∀ a, ‖Ψ a‖ ≤ 1)
      (m c d : Eis) (_hd : d ≠ 0) (Hcol : Finset ι → ℂ) (W : 𝒮ℂ)
      (B Y H L : ℝ) (R : Finset ι → Finset ι → ℝ), 0 ≤ B → 0 < Y → 0 ≤ H → 1 ≤ L →
      (∀ U, ‖Hcol U‖ ≤ B) →
      (∀ U, Hcol U ≠ 0 → primeProductNorm p U ≤ L) →
      (∀ G ∈ F.powerset, ∀ E : G.powerset,
        correlatedSecondRadius p d G E.val L Y H ≤ R G E.val) →
      ‖secondSourceTail p hp hg hinj F Ψ m c d Hcol W Y
        fun G E => childFrequencyBall
          (d*primeSubsetGenerator (spans p) E) <| R G E‖ ≤
        (128*L)^4 * (B^2 *
          (Y*(Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)*
            (1+L^3/Y)^2/(1+H)^order)) := by
  obtain ⟨s,Ct,hCt,htail⟩ := full_second_supported_tail order
  refine ⟨s,Ct,hCt,?_⟩
  intro ι _ p hp _ hg hinj hc F Ψ hΨ m c d hd Hcol W B Y H L R hB hY hH hL hcol hsupp hR
  apply htail p hp hg hinj hc F Ψ hΨ m c d Hcol W B Y H L hB hY hH hL hcol hsupp
  intro G hG E S hS T hT hST hw k hk
  obtain ⟨hGS,hGT⟩ := residualPairWeight_test_ne_zero p hg Ψ Ψ m c d _ _ S T hw
  have hdGS : Disjoint G S := Finset.disjoint_left.mpr <| by
    intro i hiG hiS
    exact Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hiS) |>.2 hiG
  have hdGT : Disjoint G T := Finset.disjoint_left.mpr <| by
    intro i hiG hiT
    exact Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hiT) |>.2 hiG
  have hden := second_correlated_column_denominator p hp G E.val S T hdGS hdGT L (zero_le_one.trans hL)
    (hsupp _ hGS) <| hsupp _ hGT
  let e := primeSubsetGenerator (spans p) E.val
  have he : e ≠ 0 := primeSubsetGenerator_ne_zero _ _
  have hde := mul_ne_zero hd he
  have hdN : 0 < ‖eisEmbedding d‖^2 := SecondPassIntegration.elementNorm_pos d hd
  have heN : 0 < ‖eisEmbedding e‖^2 := SecondPassIntegration.elementNorm_pos e he
  have henorm : ‖eisEmbedding e‖^2 = primeProductNorm p E.val :=
    primeSubsetGenerator_norm_eq_productNorm p E.val
  have hkR := outside_childFrequencyBall (d*e) hde (R G E.val) k hk |>.le
  have hR' : ‖eisEmbedding d‖^2 * (primeProductNorm p E.val/primeProductNorm p G)^2 * L^2 * H ≤
      Y * (‖eisEmbedding d‖^2 * ‖eisEmbedding e‖^2 * ‖eisEmbedding k‖^2) := by
    have hh := div_le_iff₀ hY |>.mp <| hR G hG E
    have hh' := mul_le_mul_of_nonneg_right hkR hY.le
    simp only [map_mul,norm_mul,mul_pow] at hh'
    nlinarith
  have hbound : H * (‖eisEmbedding e‖^2 *
      (primeProductNorm p S * primeProductNorm p T)) ≤ Y*‖eisEmbedding k‖^2 := by
    apply mul_le_mul_iff_right₀ (mul_pos hdN heN) |>.mp
    have hh := mul_le_mul_of_nonneg_left hden <| mul_nonneg hdN.le hH
    rw [←henorm] at hh
    rw [←henorm] at hR'
    nlinarith [hh,hR']
  rw [active_norm_sq_disjoint p S T hST,div_mul_eq_mul_div]
  apply le_div_iff₀ (mul_pos heN <| mul_pos (primeProductNorm_pos p hp S)
    <| primeProductNorm_pos p hp T) |>.mpr
  exact hbound

end OAI.SevenEighths.InverseMoment
