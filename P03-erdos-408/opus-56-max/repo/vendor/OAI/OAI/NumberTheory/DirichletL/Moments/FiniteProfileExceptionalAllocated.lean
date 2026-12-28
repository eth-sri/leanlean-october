module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalSlots
public import OAI.NumberTheory.DirichletL.Moments.AllocatedCenteredCapped

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFiniteProfileExceptional

open HeckeFamily CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentDivisorRawEnergy CenteredMomentDivisorRectangle CenteredMomentAllocatedCenteredCapped ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

theorem allocated_source_control (lo hi ε B:ℝ) (hlo:0<lo) (hhi:0≤hi) (hε:0<ε) (hB:0≤B):
    ∃J:ℕ,∃R:Finset (ℕ×ℕ),(0,0)∈R ∧ ∀Q:Ideal O,Q≠0 → ∃C:ℝ,0<C ∧
      ∀W₁ W₂:𝓢(ℝ,ℂ), Function.support W₁ ⊆Set.Icc lo hi →
      Function.support W₂ ⊆Set.Icc lo hi →
      ∀(ι:Type*) [Fintype ι] [DecidableEq ι],
      ∀Z:ℝ,1<Z → ∀η:Character,∀m A z:O,m≠0 → A≠0 → z≠0 → goodLambda∣m → 2 ∣m →
      HeckeRowClosure.rowConductorBound η m 1 (A*z) ≤Z^B →
      CenteredExceptionalProfile.FixedInducingRow η Q m A z →
      ∀(S:ι→Finset (Ideal O)) (β:ι→Ideal O→ℂ) (P b M:ι→ℝ),
      (∀i,1≤P i) → (∀i,0≤b i) → (∀i,0≤M i) →
      (∀i,∀I∈S i,‖β i I‖≤M i) →
      (∀i,∀I∈S i,β i I≠0 → Ideal.absNorm I ≤b i*P i) →
      ∀(L:Ideal O) (a:Allocation L Finset.univ),
      ∀h X₁ X₂ Y₁ Y₂ T r:ℝ,Z^r≤X₁ → Z^r≤X₂ → Z^r≤Y₁ → Z^r≤Y₂ →
      X₁*X₂=T → Y₁*Y₂=T →
      ‖residualCenteredRow η m A z h S β P L a
        W₁ W₂ X₁ X₂ Y₁ Y₂ T‖≤
      C*(sourceControl R W₁*sourceControl R W₂)*Z^ε*(1+‖h‖)^J*(∏i:liveIndices L a,128*b i*M i)*
        (Real.sqrt ((T*∏i,P i)/formalReductionFactor L a P)/
          Z^ max (r-Real.logb Z (formalReductionFactor L a P)) 0) :=by
  obtain ⟨J,R,hR,hJ⟩:=capped_slots_source_control lo hi ε B hlo hhi hε hB
  refine ⟨J,R,hR,?_⟩
  intro Q hQ
  obtain ⟨C,hC,hbound⟩:=hJ Q hQ
  refine ⟨C,hC,?_⟩
  intro W₁ W₂ hs₁ hs₂ ι _ _ Z hZ η m A z hm hA hz hmLam hm2 hcond hex S β P b M hP hb hM hβ hN
    L a h X₁ X₂ Y₁ Y₂ T r hX₁ hX₂ hY₁ hY₂ hXT hYT
  have hp (i:ι):0<P i:=zero_lt_one.trans_le (hP i)
  have hred:0<formalReductionFactor L a P:=mul_pos (selectedNorm_pos L a)
    (Finset.prod_pos (fun i _=>hp i))
  have hh:=hbound W₁ W₂ hs₁ hs₂ (liveIndices L a) Z hZ.le η m A z hm hA hz hmLam hm2 hcond hex
    (fun i=>S i) (fun i=>β i) (fun i=>P i) (fun i=>b i) (fun i=>M i)
    (fun i=>hp i) (fun i=>hb i) (fun i=>hM i) (fun i=>hβ i) (fun i=>hN i)
    h
    (X₁/Ideal.absNorm (selectedPlain L a 0)) (X₂/Ideal.absNorm (selectedPlain L a 1))
    (Y₁/Ideal.absNorm (selectedPlain L a 0)) (Y₂/Ideal.absNorm (selectedPlain L a 1))
    (T/selectedNorm L a) (Z^r/formalReductionFactor L a P)
    (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _) hred)
    (allocated_lower L a P hP Z r X₁ (zero_lt_one.trans hZ) hX₁ 0)
    (allocated_lower L a P hP Z r X₂ (zero_lt_one.trans hZ) hX₂ 1)
    (allocated_lower L a P hP Z r Y₁ (zero_lt_one.trans hZ) hY₁ 0)
    (allocated_lower L a P hP Z r Y₂ (zero_lt_one.trans hZ) hY₂ 1)
    (by rw [div_mul_div_comm,hXT];rfl) (by rw [div_mul_div_comm,hYT];rfl)
  rwa [show T/selectedNorm L a * ∏i:liveIndices L a,P i = (T*∏i,P i)/formalReductionFactor L a P by
      rw [Finset.prod_coe_sort]
      apply (eq_div_iff (mul_pos (selectedNorm_pos L a) (Finset.prod_pos (fun i _=>hp i))).ne').mpr
      exact raw_scale_identity L a T P, show max 1 (Z^r/ OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor L a P)=Z^ max (r-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor L a P)) 0 by
      have hz := zero_lt_one.trans hZ
      rw [show Z^r/ OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor L a P =Z^(r-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor L a P)) by rw [Real.rpow_sub hz,Real.rpow_logb hz hZ.ne' hred]]
      by_cases h : 0≤r-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor L a P)
      · rw [max_eq_left h,max_eq_right (Real.one_le_rpow hZ.le h)]
      · rw [max_eq_right (le_of_not_ge h),Real.rpow_zero,
          max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hZ.le (le_of_not_ge h))]] at hh
