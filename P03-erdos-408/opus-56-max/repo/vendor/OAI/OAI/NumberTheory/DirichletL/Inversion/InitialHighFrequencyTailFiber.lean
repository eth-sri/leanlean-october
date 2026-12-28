module

public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailCoefficient
public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailScale

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseInitialHighFrequencyTail

open ActualEisensteinCubic ConcreteTraceCRT FirstPassCubeLabels SecondPassArithmetic InverseMoment InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialKernelBridge InverseInitialProfile

local notation "O"=>ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

section
variable (p : ι→O) (k : Fin 5→Finset ι)

def keyNorms  :=
  fun i=>primeProductNorm p (k i)

omit [DecidableEq ι] in
theorem coordinates_sourcePoint (h : O) :
    coordinates p (sourcePoint k h)=
      ![keyNorms p k 0,keyNorms p k 1,keyNorms p k 2,‖eisEmbedding h‖^2,
        keyNorms p k 3,keyNorms p k 4] := by
  have hn (A : Finset ι) : (sourceIdeal p A).absNorm =primeProductNorm p A := by
    rw [sourceIdeal,←eisEmbedding_norm_sq_eq_absNorm_span]
    rfl
  funext i
  fin_cases i <;> simp [coordinates,sourcePoint,physicalCoordinates,keyNorms,hn]

end

theorem original_frequency_fiber_tail (A) :
    ∃ (s : Finset (ℕ×ℕ)) (C₀ : ℝ), 0<C₀ ∧
    ∀ {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
      (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
      (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
      (_hinj : Function.Injective (fun i=>Ideal.span {p i}))
      (_hc : ∀i,ringChar (O⧸Ideal.span {p i})≠2)
      (Ψ : O→*ℂ), (∀n,‖Ψ n‖≤1) → ∀ (j : O)
      (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ),
    (slots:Set σ).PairwiseDisjoint lists → (∀i∈slots,∀k∈lists i,‖a i k‖≤1) →
    ∀ (W₁ W₂ : ℝ→ℂ) (Φ : 𝓢(ℝ,ℂ)) (Z D m L T Γ B₁ B₂ : ℝ),
    0<Z → 1≤L → 0≤T → 0≤Γ → 0≤B₁ → 0≤B₂ →
    (∀x,‖W₁ x‖≤B₁) → (∀x,‖W₂ x‖≤B₂) →
    ∀ (k : Fin 5→Finset ι) (F : Finset O) (w : Point ι→ℂ) (ρ : SecondRayIndex),
    keyNorms p k 1≤L →
    keyNorms p k 0*keyNorms p k 2*keyNorms p k 3≤L →
    keyNorms p k 0*keyNorms p k 2*keyNorms p k 4≤L →
    (∀h∈F,Valid (sourcePoint k h)) → (∀h∈F,‖w (sourcePoint k h)‖≤Γ) →
    (∀h∈F,T≤ Z^m/(keyNorms p k 1* keyNorms p k 2 ^2*
      keyNorms p k 3*keyNorms p k 4) *‖eisEmbedding h‖^2) →
    ‖∑h∈F,w (sourcePoint k h)*physicalTerm p hp hcop hg Ψ j
      (primeMark slots lists a) W₁ W₂ Φ Z D m (sourcePoint k h) ρ‖ ≤
    Γ*‖secondRayCoefficient ρ‖*(128*L)^2 *Z^(m-D)*B₁*B₂*
      (C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
      (min 1 (Z^m/L^3) ^2*(1+T)^A) := by
  obtain ⟨s,C₀,hC₀,hbound⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C₀ : ℝ), 0<C₀ ∧ ∀ (W₁ W₂ : ℝ→ℂ) (Φ : 𝓢(ℝ,ℂ)) (Z D m C d v n₁ n₂ L T Γ B₁ B₂ : ℝ), 0<Z → 1≤C → 1≤d → 1≤v → 1≤n₁ → 1≤n₂ → 1≤L → d≤L → C*v*n₁≤L → C*v*n₂≤L → 0≤T → 0≤Γ → 0≤B₁ → 0≤B₂ → ‖W₁ (C*v*n₁/Z^D)‖≤B₁ → ‖W₂ (C*v*n₂/Z^D)‖≤B₂ → ∀ (F : Finset O) (a : O→ℂ), (∀h∈F,T≤ Z^m/(d*v^2*n₁*n₂) *‖eisEmbedding h‖^2) → (∀h∈F,‖a h‖≤Γ) → ‖∑h∈F,a h*physicalKernel W₁ W₂ Φ Z D m ![C,d,v,‖eisEmbedding h‖^2,n₁,n₂]‖ ≤ Γ*Z^(m-D)*B₁*B₂*(C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/ (min 1 (Z^m/L^3) ^2*(1+T)^A) by
      obtain ⟨s,C₀,hC₀,hbound⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C₀ : ℝ), 0<C₀ ∧ ∀ (W₁ W₂ : ℝ→ℂ) (Φ : 𝓢(ℝ,ℂ)) (Z D m C d v n₁ n₂ T Γ : ℝ), 0<Z → 0<d → 0<v → 0<n₁ → 0<n₂ → 0≤T → 0≤Γ → ∀ (F : Finset O) (a : O→ℂ), (∀h∈F,T≤ Z^m/(d*v^2*n₁*n₂) *‖eisEmbedding h‖^2) → (∀h∈F,‖a h‖≤Γ) → ‖∑h∈F,a h*physicalKernel W₁ W₂ Φ Z D m ![C,d,v,‖eisEmbedding h‖^2,n₁,n₂]‖ ≤ Γ*‖((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)* W₁ (C*v*n₁/Z^D)*W₂ (C*v*n₂/Z^D)‖ * (C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/ (min 1 (Z^m/(d*v^2*n₁*n₂)) ^2*(1+T)^A) by
          obtain ⟨s,C₀,hC₀,hbound⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧ ∀ (Φ : 𝓢(ℝ,ℂ)) (K T Γ : ℝ), 0<K → 0≤T → 0≤Γ → ∀ (F : Finset O) (a : O→ℂ), (∀h∈F,T≤K*‖eisEmbedding h‖^2) → (∀h∈F,‖a h‖≤Γ) → ‖∑h∈F,a h*OAI.EisensteinSchwartzPoisson.paperRadialFourier Φ (K*‖eisEmbedding h‖^2)‖ ≤ Γ*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/ (min 1 K ^2*(1+T)^A) by
              obtain ⟨s,C,hC,hbound⟩ := OAI.EisensteinSchwartzPoisson.paperRadialFourier_lattice_tail A
              refine ⟨s,C,hC,?_⟩
              intro Φ K T Γ hK hT hΓ F a hF ha
              calc
                _ ≤ _ := norm_sum_le _ _
                _ ≤ ∑h∈F,Γ*‖OAI.EisensteinSchwartzPoisson.paperRadialFourier Φ (K*‖eisEmbedding h‖^2)‖ := by
                  apply Finset.sum_le_sum
                  intro h hh
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (ha h hh) (norm_nonneg _)
                _ = Γ*∑h∈F,‖OAI.EisensteinSchwartzPoisson.paperRadialFourier Φ (K*‖eisEmbedding h‖^2)‖ := by rw [Finset.mul_sum]
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left ((show ∑ h ∈ F, (fun h => ‖OAI.EisensteinSchwartzPoisson.paperRadialFourier Φ (K * ‖eisEmbedding h‖^2)‖) h ≤ ∑' h : {h // (fun h => T ≤ K * ‖OAI.ConcreteTraceCRT.eisEmbedding h‖ ^ 2) h}, (fun h => ‖OAI.EisensteinSchwartzPoisson.paperRadialFourier Φ (K * ‖eisEmbedding h‖^2)‖) h.val by
                      let f : F → {h // (fun h => T ≤ K * ‖OAI.ConcreteTraceCRT.eisEmbedding h‖ ^ 2) h} := fun h => ⟨h.val, hF h.val h.property⟩
                      rw [← Finset.sum_coe_sort F]
                      simpa  using
                        ((hasSum_fintype _).summable).tsum_le_tsum_of_inj f (by
                            intro x y h
                            grind) (fun h _ => (fun _ => norm_nonneg _) h.val) (fun _ => le_rfl) ((OAI.EisensteinSchwartzPoisson.paperRadialFourier_lattice_summable_norm Φ K hK).subtype (fun h => T ≤ K * ‖eisEmbedding h‖^2))).trans (hbound Φ K T hK hT)) hΓ
                _ = _ := by ring
          refine ⟨s,C₀,hC₀,?_⟩
          intro W₁ W₂ Φ Z D m C d v n₁ n₂ T Γ hZ hd hv hn₁ hn₂ hT hΓ F a hF ha
          let b : ℂ := (Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ)*
                W₁ (C*v*n₁/Z^D)*W₂ (C*v*n₂/Z^D)
          simp_rw [physicalKernel_frequency,←mul_assoc]
          simpa only [b,←mul_assoc] using hbound Φ (Z^m/(d*v^2*n₁*n₂)) T _ (by positivity) hT
            (by positivity) F (fun h=>a h*b) hF (by
              intro h hh
              exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (ha h hh) (norm_nonneg _)))
      refine ⟨s,C₀,hC₀,?_⟩
      intro W₁ W₂ Φ Z D m C d v n₁ n₂ L T Γ B₁ B₂ hZ hC hd hv hn₁ hn₂ hL
        hdL h₁ h₂ hT hΓ hB₁ hB₂ hw₁ hw₂ F a hF ha
      have hd0 : 0<d := zero_lt_one.trans_le hd
      have hv0 := zero_lt_one.trans_le hv
      have hn₁0 := zero_lt_one.trans_le hn₁
      have hn₂0 := zero_lt_one.trans_le hn₂
      have hK : Z^m/L^3≤Z^m/(d*v^2*n₁*n₂) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by
            have hv := hv0.le
            have h₂' : v*n₂≤L := by nlinarith
            nlinarith [mul_le_mul (show v*n₁≤L by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg hv hn₁0.le)]) h₂' (mul_nonneg hv hn₂0.le) ((zero_lt_one.trans_le hL).le)])
      have hscalar := show ‖((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)‖≤Z^(m-D) by
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          apply (div_le_self (show 0≤Z^(-D)*Z^m by positivity) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hv) (by
                  rw [Real.one_le_sqrt]
                  nlinarith))).trans_eq
          rw [←Real.rpow_add hZ]
          congr 1
          ring
      apply (hbound W₁ W₂ Φ Z D m C d v n₁ n₂ T Γ hZ hd0 hv0 hn₁0 hn₂0 hT hΓ F a hF ha).trans
      simp only [norm_mul]
      have hnorm : ‖((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)‖*
          ‖W₁ (C*v*n₁/Z^D)‖*‖W₂ (C*v*n₂/Z^D)‖ ≤ Z^(m-D)*B₁*B₂ := by gcongr
      calc
        _ ≤ Γ*(Z^(m-D)*B₁*B₂)*(C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
            (min 1 (Z^m/L^3) ^2*(1+T)^A) := by
          gcongr
        _ = _ := by ring
  refine ⟨s,C₀,hC₀,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hc Ψ hΨ j slots lists a hdis ha
    W₁ W₂ Φ Z D m L T Γ B₁ B₂ hZ hL hT hΓ hB₁ hB₂ hW₁ hW₂ k F w ρ hd hleft hright hvalid hw htail
  have hn (i : Fin 5) : 1≤keyNorms p k i := primeProductNorm_ge_one p hp _
  have he : ∑h∈F,w (sourcePoint k h)*physicalTerm p hp hcop hg Ψ j
      (primeMark slots lists a) W₁ W₂ Φ Z D m (sourcePoint k h) ρ =
      ∑h∈F, w (sourcePoint k h)*originalCoefficient p hp hcop hg Ψ j
        (primeMark slots lists a) (sourcePoint k h) ρ *
        physicalKernel W₁ W₂ Φ Z D m
        ![keyNorms p k 0,keyNorms p k 1,keyNorms p k 2,‖eisEmbedding h‖^2,
          keyNorms p k 3,keyNorms p k 4] := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [show physicalTerm p hp hcop hg Ψ j (OAI.SevenEighths.InverseMoment.primeMark slots lists a) W₁ W₂ Φ Z D m (OAI.SevenEighths.InverseInitialHighFrequencyTail.sourcePoint k h) ρ = originalCoefficient p hp hcop hg Ψ j (OAI.SevenEighths.InverseMoment.primeMark slots lists a) (OAI.SevenEighths.InverseInitialHighFrequencyTail.sourcePoint k h) ρ * physicalKernel W₁ W₂ Φ Z D m (coordinates p (OAI.SevenEighths.InverseInitialHighFrequencyTail.sourcePoint k h)) by
        have hx := (hvalid h hh)
        unfold physicalTerm
        rw [sourceIdeal_union p _ _ hx.overlap_left,sourceIdeal_union p _ _ hx.overlap_right,
          physicalKernel_common_factor]
        rfl,
      coordinates_sourcePoint]
    ring
  rw [he]
  apply hbound W₁ W₂ Φ Z D m (keyNorms p k 0) (keyNorms p k 1)
    (keyNorms p k 2) (keyNorms p k 3) (keyNorms p k 4) L T
    (Γ*‖secondRayCoefficient ρ‖*(128*L)^2) B₁ B₂ hZ (hn 0) (hn 1) (hn 2)
    (hn 3) (hn 4) hL hd hleft hright hT (by positivity) hB₁ hB₂ (hW₁ _) (hW₂ _) F _ htail
  intro h hh
  rw [norm_mul]
  have hc := show ‖originalCoefficient p hp hcop hg Ψ j (primeMark slots lists a) (sourcePoint k h) ρ‖≤ ‖secondRayCoefficient ρ‖*(128*L)^2 by
      have hmark (N : Finset ι)
          (hN : primeProductNorm p (sourcePoint k h).common*primeProductNorm p (sourcePoint k h).overlap*primeProductNorm p N≤L) :
          ‖primeMark slots lists a ((sourcePoint k h).common∪((sourcePoint k h).overlap∪N))‖≤128*L := by
        apply marked_support_norm_bound p hp hinj slots lists a hdis ha _ L hL
        apply (primeProductNorm_union_le_mul p hp _ _).trans
        apply (mul_le_mul_of_nonneg_left (primeProductNorm_union_le_mul p hp _ _)
          (primeProductNorm_pos p hp _).le).trans
        linarith
      have hl := (initialColumn_mark_norm p hp hcop hg hc (secondRayMinus Ψ ρ)
        (fun n=>(secondRayMinus_norm_le Ψ ρ n).trans (hΨ n)) j (∏i∈(sourcePoint k h).common,p i)
        (divisor p (sourcePoint k h)) (sourcePoint k h).frequency (fun A=>primeMark slots lists a ((sourcePoint k h).common∪A))
        ((sourcePoint k h).overlap∪(sourcePoint k h).left)).trans (hmark (sourcePoint k h).left hleft)
      have hr := (initialColumn_mark_norm p hp hcop hg hc (secondRayPlus Ψ ρ)
        (fun n=>(secondRayPlus_norm_le Ψ ρ n).trans (hΨ n)) j (∏i∈(sourcePoint k h).common,p i)
        (divisor p (sourcePoint k h)) (-(sourcePoint k h).frequency) (fun A=>primeMark slots lists a ((sourcePoint k h).common∪A))
        ((sourcePoint k h).overlap∪(sourcePoint k h).right)).trans (hmark (sourcePoint k h).right hright)
      have hb := OAI.SevenEighths.InverseInitialEnergyCallerWeights.initialBeta_norm_le_one p Ψ hΨ j (sourcePoint k h).common
      have hm := QuadraticInitialBound.norm_ideal_moebius_le_one (sourceIdeal p (sourcePoint k h).divisor)
      have hv : ‖OAI.FirstCauchyArithmetic.supportMobius (fun i=>Ideal.span {p i}) (sourcePoint k h).overlap‖≤1 :=
        QuadraticInitialBound.norm_ideal_moebius_le_one _
      simp only [originalCoefficient,norm_mul,norm_star]
      calc
        _ ≤ 1*1*1*‖secondRayCoefficient ρ‖*(128*L)*(128*L) := by gcongr
        _ = _ := by ring
  calc
    _ ≤ Γ*(‖secondRayCoefficient ρ‖*(128*L)^2) := by gcongr; exact hw h hh
    _ = _ := by ring
