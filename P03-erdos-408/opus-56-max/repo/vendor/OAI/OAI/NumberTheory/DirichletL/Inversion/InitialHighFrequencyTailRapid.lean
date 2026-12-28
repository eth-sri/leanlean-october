module

public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTail
public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailPower

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseInitialHighFrequencyTail

open ConcreteTraceCRT FirstPassCubeLabels SecondPassArithmetic InverseMoment InverseInitialPhysicalMeasure

local notation "O"=>ActualEisensteinCubic.O

theorem original_physical_tail_rapid (Lcap saving τ : ℝ) (hτ : 0<τ) :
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
    ∀ (W₁ W₂ : ℝ→ℂ) (Φ : 𝓢(ℝ,ℂ)) (Z D m L Γ B₁ B₂ : ℝ),
    1≤Z → 1≤L → 0≤Lcap → L≤Z^Lcap → -m≤Lcap → m-D≤Lcap → 0≤Γ → 0≤B₁ → 0≤B₂ →
    (∀x,‖W₁ x‖≤B₁) → (∀x,‖W₂ x‖≤B₂) →
    ∀ (pool : Finset ι) (S : Finset (Point ι)) (w : Point ι→ℂ),
    (∀x∈S,Valid x) → (∀x∈S,‖w x‖≤Γ) →
    (∀x∈S,∀i,sourceKey x i⊆pool) →
    (∀x∈S,∀i,primeProductNorm p (sourceKey x i)≤L) →
    (∀x∈S,primeProductNorm p x.common*primeProductNorm p x.overlap*primeProductNorm p x.left≤L) →
    (∀x∈S,primeProductNorm p x.common*primeProductNorm p x.overlap*primeProductNorm p x.right≤L) →
    (∀x∈S,Z^τ≤ Z^m/(primeProductNorm p x.divisor* primeProductNorm p x.overlap ^2*
      primeProductNorm p x.left*primeProductNorm p x.right) *‖eisEmbedding x.frequency‖^2) →
    ‖physicalBlock p hp hcop hg S w Ψ j (primeMark slots lists a) W₁ W₂ Φ Z D m‖ ≤
      C₀*Γ*B₁*B₂*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*Z^(-saving) := by
  obtain ⟨A,hA⟩ := show ∃ A : ℕ, ∀ (Z L m D : ℝ), 1≤Z → 1≤L → 0≤Lcap → L≤Z^Lcap → -m≤Lcap → m-D≤Lcap → (128*L)^7*Z^(m-D)/(min 1 (Z^m/L^3) ^2*(1+Z^τ)^A) ≤ 128^7*Z^(-saving) by
      obtain ⟨A,hA⟩ := exists_nat_gt ((16*Lcap+saving)/τ)
      refine ⟨A,?_⟩
      intro Z L m D hZ hL hcap hsize hm hmd
      apply (show (128*L)^7*Z^(m-D)/(min 1 (Z^m/L^3) ^2*(1+Z^τ)^A) ≤ 128^7*Z^(16*Lcap-τ*A) by
          have hz := zero_lt_one.trans_le hZ
          have hbase : Z^(-4*Lcap)≤min 1 (Z^m/L^3) := by
            apply le_min
            · exact Real.rpow_le_one_of_one_le_of_nonpos hZ (by linarith)
            · calc
                _ = Z^(-Lcap)/(Z^Lcap)^3 := by
                  rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_sub hz]
                  ring
                _ ≤ Z^m/L^3 := by
                  gcongr ; linarith
          calc
            _ ≤ (128*Z^Lcap)^7*Z^Lcap/((Z^(-4*Lcap))^2*(Z^τ)^A) := by
              gcongr ; linarith
            _ = 128^7*Z^(16*Lcap-τ*A) := by
              rw [mul_pow,←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le,
                ←Real.rpow_mul_natCast hz.le, mul_assoc,←Real.rpow_add hz,←Real.rpow_add hz,mul_div_assoc,
                ←Real.rpow_sub hz]
              ring).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hZ
      nlinarith [(div_lt_iff₀ hτ).mp hA]
  obtain ⟨s,C₀,hC₀,hraw⟩ := original_physical_tail A
  let R : ℝ := ∑ρ : SecondRayIndex,‖secondRayCoefficient ρ‖
  have hR : 0≤R := by positivity
  refine ⟨s,128^7*(R+1)*C₀,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hc Ψ hΨ j slots lists a hdis ha W₁ W₂ Φ
    Z D m L Γ B₁ B₂ hZ hL hcap hsize hm hmd hΓ hB₁ hB₂ hW₁ hW₂ pool S w
    hvalid hw hpool hnorm hleft hright htail
  apply (hraw p hp hcop hg hinj hc Ψ hΨ j slots lists a hdis ha W₁ W₂ Φ
        Z D m L _ Γ B₁ B₂ (zero_lt_one.trans_le hZ) hL (by positivity) hΓ hB₁ hB₂ hW₁ hW₂
        pool S w hvalid hw hpool hnorm hleft hright htail).trans
  calc
    _ = (128*L)^7*Z^(m-D)/(min 1 (Z^m/L^3) ^2*(1+Z^τ)^A) *
        (Γ*R*B₁*B₂*C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (hA Z L m D hZ hL hcap hsize hm hmd) (by positivity)
    _ ≤ 128^7*Z^(-saving) *(Γ*(R+1)*B₁*B₂*C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ) := by
      gcongr
      linarith
    _ = _ := by ring
