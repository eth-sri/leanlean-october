module

public import OAI.NumberTheory.DirichletL.Reflection.TailAbsorption
public import OAI.NumberTheory.DirichletL.Reflection.LowWidth

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CubicEisenstein

theorem actual_row_tail_energy_budget {a c : Eis} {mode : Bool}
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (Lcap Lcount δ saving : ℝ) (hδ : 0<δ) :
    ∃ A : ℕ, ∀ {φ : Type*} [Fintype φ] (F : PrimeFamily φ)
      (Z X QK QP nrow nslot : ℝ),
      1≤Z → 0<X → 0≤QK → 0≤QP → 0≤nrow → 0≤nslot →
      𝒩 (∏ i,F.ideal i)≤Z^Lcap →
      QK≤Z^Lcap → QP≤Z^Lcap → X⁻¹≤Z^Lcap →
      nrow≤Z^Lcount → nslot≤Z^Lcount →
      nrow*(nslot*(𝒩 (∏ i,F.ideal i)*QK*QP)*
        (Z^δ)^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹)^2≤
      (27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2)^4*Z^(-saving) := by
  obtain ⟨A,hA⟩ := choose_weighted_rapid_tail_order (17*Lcap) Lcount δ ((saving+Lcount)/2) hδ
  refine ⟨A,?_⟩
  intro φ _ F Z X QK QP nrow nslot hZ hX hQK hQP hnrow hnslot hF hK hP hXi hrow hslot
  have hz := lt_of_lt_of_le zero_lt_one hZ
  let cusp := 27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2
  have hs := family_tail_polynomial_cap F s Z X QK QP Lcap hz hQK hQP hX hF hK hP hXi
  have hb : nslot*(𝒩 (∏ i,F.ideal i)*QK*QP)*(Z^δ)^(-(A:ℝ))*
        (familyRawScale F s X QK QP^2)⁻¹≤cusp^2*Z^(-((saving+Lcount)/2)) := by
    calc
      _ = nslot*(Z^δ)^(-(A:ℝ))*
          (𝒩 (∏ i,F.ideal i)*QK*QP*(familyRawScale F s X QK QP^2)⁻¹) := by ring
      _ ≤ nslot*(Z^δ)^(-(A:ℝ))*(cusp^2*Z^(17*Lcap)) := by
        gcongr
      _ = cusp^2*(nslot*(Z^δ)^(-(A:ℝ))*Z^(17*Lcap)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA Z nslot hZ hnslot hslot) <| sq_nonneg _
  calc
    _ ≤ Z^Lcount*(cusp^2*Z^(-((saving+Lcount)/2)))^2 := by gcongr
    _ = cusp^4*Z^(Lcount+(-((saving+Lcount)/2))*2) := by
      rw [mul_pow,←pow_mul,←Real.rpow_mul_natCast hz.le,Real.rpow_add hz]
      ring_nf
    _ = _ := by congr 2;ring

open CompletedGauss

lemma finite_ideal_count_polynomial (rows : EisIdeals) (Z H Lcap : ℝ)
    (hZ : 128≤Z) (hH : 1≤H) (hn : ∀ I∈rows,I≠0)
    (hbound : ∀ I∈rows,𝒩 I≤H) (hcap : H≤Z^Lcap) :
    (rows.card:ℝ)≤Z^(Lcap+1) := by
  have hz : 0<Z := by linarith
  exact le_trans
    (DescentFiberCost.finite_ideal_count_real rows H hH hn hbound)
    <| le_of_le_of_eq (mul_le_mul hZ hcap (by linarith) hz.le) <| by rw [Real.rpow_add hz,Real.rpow_one];ring

section
variable (J I Q Q₀ : EisIdeal) (hJ : J≠0) (hI : I≠0) (hQ : Q≠0)
  (hpower : rowPowerfulPart J=rowPowerfulPart I) (hmask : rowMaskPart J Q=rowMaskPart I Q)
  (A : Finset <| FreeReflection.pool J Q Q₀)
include hJ hI hQ hpower hmask

lemma original_pool_restricted_norm :
    𝒩 (∏ b : A,(poolPrimeFamily J Q Q₀ |>.restrict A).ideal b)≤
      𝒩 I*𝒩 Q := completed_conductor_norm_bound I Q hI hQ (poolPrimeFamily J Q Q₀ |>.restrict A).ideal
    (poolPrimeFamily J Q Q₀ |>.restrict_pairwise (poolPrimeFamily_pairwise J Q Q₀) A)
    (poolPrimeFamily_fiber_divides J I Q Q₀ hJ hI hQ hpower hmask ·.val)

lemma original_pool_restricted_cap (Z Li Lq : ℝ) (hZ : 0<Z)
    (hi : 𝒩 I≤Z^Li) (hq : 𝒩 Q≤Z^Lq) :
    𝒩 (∏ b : A,(poolPrimeFamily J Q Q₀ |>.restrict A).ideal b)≤Z^(Li+Lq) := by
  apply original_pool_restricted_norm J I Q Q₀ hJ hI hQ hpower hmask A |>.trans
  rw [Real.rpow_add hZ]
  gcongr

end

theorem actual_finite_source_tail_budget {a c : Eis} {mode : Bool}
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (Lcap δ saving : ℝ) (hδ : 0<δ) :
    ∃ A : ℕ, ∀ {φ : Type*} [Fintype φ] (F : PrimeFamily φ)
      (rows Pset : EisIdeals) (Z X QK QP : ℝ),
      128≤Z → 0<X → 1≤QK → 1≤QP →
      (∀ K∈rows,K≠0 ∧ 𝒩 K≤QK) →
      (∀ P∈Pset,P≠0 ∧ 𝒩 P≤QP) →
      𝒩 (∏ i,F.ideal i)≤Z^Lcap →
      QK≤Z^Lcap → QP≤Z^Lcap → X⁻¹≤Z^Lcap →
      (rows.card:ℝ)*(Pset.card*(𝒩 (∏ i,F.ideal i)*QK*QP)*
        (Z^δ)^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹)^2≤
      (27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2)^4*Z^(-saving) := by
  obtain ⟨A,hA⟩ := actual_row_tail_energy_budget s Lcap (Lcap+1) δ saving hδ
  refine ⟨A,?_⟩
  intro φ _ F rows Pset Z X QK QP hZ hX hQK hQP hrows hPs hF hK hP hXi
  exact hA F Z X QK QP rows.card Pset.card (by linarith) hX (by linarith) (by linarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hF hK hP hXi
    (finite_ideal_count_polynomial rows Z QK Lcap hZ hQK (fun K hK => hrows K hK |>.1) (fun K hK => hrows K hK |>.2) hK)
    <| finite_ideal_count_polynomial Pset Z QP Lcap hZ hQP (fun P hP => hPs P hP |>.1) (fun P hP => hPs P hP |>.2) hP

end OAI.SevenEighths.InverseReflectedPhase
