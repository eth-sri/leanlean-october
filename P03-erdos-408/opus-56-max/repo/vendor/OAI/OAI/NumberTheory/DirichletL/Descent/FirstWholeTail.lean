module

public import OAI.NumberTheory.DirichletL.Descent.MarkedTails

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open scoped SchwartzMap

open ConcreteTraceCRT (eisEmbedding eisEmbedding_ne_zero)

noncomputable section

local notation "O" => ActualEisensteinCubic.O

theorem full_first_supported_remainder (A) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
      (_hinj : Function.Injective (fun i=>Ideal.span {p i}))
      (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i}) (_hc : ∀i,ringChar (O⧸Ideal.span {p i})≠2)
      (F B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool),Disjoint F B →
      ∀ (C₁ C₂ : Finset ι→ℂ) (W : 𝓢(ℝ,ℂ)) (G₁ G₂ X₁ X₂ K P M₁ M₂ : ℝ),
      0≤G₁ → 0≤G₂ → 0<X₁ → 0<X₂ → 0<K → 0≤P →
      (∀N∈F.powerset,‖C₁ N‖≤G₁) → (∀N∈F.powerset,‖C₂ N‖≤G₂) →
      (∀N∈F.powerset,C₁ N≠0 → columnLog p X₁ N≤M₁) →
      (∀N∈F.powerset,C₂ N≠0 → columnLog p X₂ N≤M₂) →
      ∀(d : O),d≠0 → ∀ T : Finset O,
      (∀ N∈F.powerset,∀ Q∈F.powerset,Disjoint N Q → C₁ N≠0 → C₂ Q≠0 →
        ∀ h : O,h∉T → P≤ K/(‖eisEmbedding d‖^2*
          primeProductNorm p (N∪Q ∪cubeActiveSupport B v ε₁ ε₂)) *‖eisEmbedding h‖^2) →
      let U₁ := X₁*Real.exp M₁
      let U₂ := X₂*Real.exp M₂
      let slow := K/(‖eisEmbedding d‖^2*primeProductNorm p (cubeActiveSupport B v ε₁ ε₂)*U₁*U₂)
      ‖∑'h:{h:O // h∉T},actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val‖≤
      128*U₁ *(128*U₂)*(G₁*G₂*K)*
        (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
          (min 1 slow ^2*(1+P)^A)) := by
  obtain ⟨s,C,hC,hb⟩:=full_uniform_canonicalPairMode_remainder A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hinj hcop hg hc F B v ε₁ ε₂ hFB C₁ C₂ W G₁ G₂ X₁ X₂ K P M₁ M₂ hG₁ hG₂ hX₁ hX₂ hK hP hC₁ hC₂ hS₁ hS₂ d hd T hT
  dsimp only
  let U₁:=X₁*Real.exp M₁
  let U₂:=X₂*Real.exp M₂
  let S:=cubeActiveSupport B v ε₁ ε₂
  let slow:=K/(‖eisEmbedding d‖^2*primeProductNorm p S*U₁*U₂)
  let tail:ℝ:= C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
    (min 1 slow ^2*(1+P)^A)
  let Q:ℝ:=G₁*G₂*K*tail
  have hU₁:0<U₁:=by positivity
  have hU₂:0<U₂:=by positivity
  have hNd := sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hd))
  have hslow := div_pos hK (mul_pos (mul_pos (mul_pos hNd (primeProductNorm_pos p hp S)) hU₁) hU₂)
  have hQ:0≤Q:=by positivity
  let rem (N R:Finset ι):ℂ:=if Disjoint N R then
    ∑'h:{h:O // h∉T},canonicalPairMode p hp hcop hg N R B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val else 0
  have hnzero (N R:Finset ι) (hn:C₁ N=0):rem N R=0:=by
    simp [rem,canonicalPairMode,threeGaussRowFactor,hn]
  have hrzero (N R:Finset ι) (hr:C₂ R=0):rem N R=0:=by
    simp [rem,canonicalPairMode,threeGaussRowFactor,hr]
  have hrem (N:Finset ι) (hN:N∈boundedPrimeSupports p F U₁) (R:Finset ι) (hR:R∈boundedPrimeSupports p F U₂):‖rem N R‖≤Q:=by
    have hNF := (Finset.mem_filter.mp hN).1
    have hRF := (Finset.mem_filter.mp hR).1
    by_cases hn:C₁ N=0
    · rwa [hnzero N R hn,norm_zero]
    by_cases hr:C₂ R=0
    · rwa [hrzero N R hr,norm_zero]
    by_cases hNR:Disjoint N R
    · have hRS:Disjoint R S:=(hFB.mono_left (Finset.mem_powerset.mp hRF)).mono_right (Finset.filter_subset _ _)
      have hpair:=hb p hp hcop hg hc N R B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1)
        X₁ X₂ K P hK hP d hd T (hT N hNF R hRF hNR hn hr)
      simp only [norm_one,one_mul] at hpair
      dsimp only [rem]
      rw [ite_eq_left hNR]
      exact hpair.trans (mul_le_mul (by
          calc
            _ ≤ _:=mul_le_mul (div_le_self hK.le (by
                have hx:=primeProductNorm_ge_one p hp (N∪R ∪S)
                change 1≤‖eisEmbedding (∏i∈ N∪R ∪S,p i)‖^2 at hx
                nlinarith [norm_nonneg (eisEmbedding (∏i∈ N∪R ∪S,p i))]))
              (mul_le_mul (hC₁ N hNF) (hC₂ R hRF) (norm_nonneg _) hG₁)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK.le
            _ = _ := by ring) (by
          apply div_le_div_of_nonneg_left (by positivity)
            (mul_pos (sq_pos_of_pos (lt_min (by norm_num) hslow)) (pow_pos (by linarith) _))
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min zero_le_one hslow.le)
            (min_le_min_left 1 (by
                apply div_le_div_of_nonneg_left hK.le (mul_pos hNd (primeProductNorm_pos p hp _))
                rw [show primeProductNorm p (N∪R ∪S)=primeProductNorm p N*primeProductNorm p R*primeProductNorm p S by rw [primeProductNorm_union p _ _ (Finset.disjoint_union_left.mpr ⟨show Disjoint N S from (hFB.mono_left (Finset.mem_powerset.mp hNF)).mono_right (Finset.filter_subset _ _),hRS⟩),primeProductNorm_union p _ _ hNR]]
                calc
                  _ ≤ _:=mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (mul_le_mul (Finset.mem_filter.mp hN).2 (Finset.mem_filter.mp hR).2
                          (primeProductNorm_pos p hp R).le hU₁.le) (primeProductNorm_pos p hp S).le) hNd.le
                  _ = _ := by ring)) 2) (pow_nonneg (by linarith) _)) (by positivity) (mul_nonneg (mul_nonneg hG₁ hG₂) hK.le))
    · simp only [rem,ite_eq_right hNR,norm_zero];exact hQ
  rw [show ∑'h:{h:O // h∉T},actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val = ∑N∈boundedPrimeSupports p F U₁,∑R∈boundedPrimeSupports p F U₂,rem N R by
      rw [show ∑'h:{h:OAI.FirstPassCubeLabels.O // h∉T},actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val = ∑N∈F.powerset,∑Q∈F.powerset,if Disjoint N Q then ∑'h:{h:OAI.FirstPassCubeLabels.O // h∉T},canonicalPairMode p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val else 0 by
          have hs (N Q : Finset ι) : Summable (fun h:{h:O // h∉T}=>if Disjoint N Q then
              canonicalPairMode p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val else 0) := by
            by_cases hNQ : Disjoint N Q
            · simp only [hNQ,ite_true]
              exact (canonicalPairMode_summable p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K hK d hd).subtype _
            · simp only [hNQ,ite_false]
              exact summable_zero
          change (∑'h:{h:O // h∉T},∑N∈F.powerset,∑Q∈F.powerset,if Disjoint N Q then
            canonicalPairMode p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) X₁ X₂ K d h.val else 0)=_
          rw [Summable.tsum_finsetSum (fun N hN=>summable_sum (fun Q hQ=>hs N Q))]
          apply Finset.sum_congr rfl
          intro N hN
          rw [Summable.tsum_finsetSum (fun Q hQ=>hs N Q)]
          apply Finset.sum_congr rfl
          intro Q hQ
          split_ifs <;> simp]
      change ∑N∈F.powerset,∑R∈F.powerset,rem N R =_
      calc
        _ = ∑N∈boundedPrimeSupports p F U₁,∑R∈F.powerset,rem N R := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro N hN hn
          simp only [hnzero N _ (by
              by_contra h
              exact hn (Finset.mem_filter.mpr ⟨hN,columnLog_norm_upper p hp X₁ M₁ hX₁ N (hS₁ N hN h)⟩)),Finset.sum_const_zero]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro N hN
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro R hR hr
          exact hrzero N R (by
              by_contra h
              exact hr (Finset.mem_filter.mpr ⟨hR,columnLog_norm_upper p hp X₂ M₂ hX₂ R (hS₂ R hR h)⟩))]
  calc
    _ ≤ _ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun N hN=>norm_sum_le _ _))
    _ ≤ _:=
      Finset.sum_le_sum (fun N hN=>Finset.sum_le_sum (fun R hR=>hrem N hN R hR))
    _ = _:=by simp;ring
    _ ≤ _:=mul_le_mul_of_nonneg_right
      (mul_le_mul (boundedPrimeSupports_card_positive p hp hinj F U₁ hU₁)
        (boundedPrimeSupports_card_positive p hp hinj F U₂ hU₂) (Nat.cast_nonneg _) (by positivity)) hQ
    _ = _ := by ring
