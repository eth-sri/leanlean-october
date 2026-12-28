module

public import OAI.NumberTheory.DirichletL.Reflection.TailAbsorption

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedDyadic

noncomputable section

lemma familyRawScale_inverse {φ } [Fintype φ] {a c : Eis} {mode : Bool}
    (F : PrimeFamily φ) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (X QK QP) :
    (familyRawScale F s X QK QP)⁻¹=
      27* sourceCuspScale s.index ^2*(Ideal.absNorm (Ideal.span {c}):ℝ)^2 *
        (Ideal.absNorm (∏ i,F.ideal i):ℝ)^2*QK^2*QP^2*X⁻¹ := by
  unfold familyRawScale actualKernelCoefficient fixedKernelCoefficient
  simp only [ramifiedScale,pow_zero,map_mul,map_one,Nat.cast_mul,Nat.cast_one,one_pow,mul_one]
  grind

theorem geometry_source_scale_cap {γ : Type*} [Fintype γ]
    (a c : γ→Eis) (mode : γ→Bool)
    (s : ∀ i,FixedCuspShape (ControlledStratumArithmetic.fixedCusp (a i) (c i) (mode i))) :
    ∃ Z₀ : ℝ,1<Z₀ ∧ ∀ i : γ,∀ {φ : Type*} [Fintype φ] (F : PrimeFamily φ),
      ∀ Z X QK QP Lcap : ℝ,Z₀≤Z → 0<X → 0≤QK → 0≤QP →
      (Ideal.absNorm (∏ j,F.ideal j):ℝ)≤Z^Lcap → QK≤Z^Lcap → QP≤Z^Lcap → X⁻¹≤Z^Lcap →
      (familyRawScale F (s i) X QK QP)⁻¹≤Z^(7*Lcap+1) := by
  let b := fun i => 27* sourceCuspScale (s i).index ^2*(Ideal.absNorm (Ideal.span {c i}):ℝ)^2
  let Z₀ := ∑ i,b i +2
  have hb : ∀ i,0≤b i := fun i => by positivity
  have hz : 1<Z₀ := by
    linarith [Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => hb i)]
  refine ⟨Z₀,hz,?_⟩
  intro i φ _ F Z X QK QP Lcap hZ hX hK hP hFc hKc hPc hXc
  have hzpos : 0<Z := by linarith
  apply (show (familyRawScale F (s i) X QK QP)⁻¹≤ 27* sourceCuspScale (s i).index ^2*(Ideal.absNorm (Ideal.span { c i }):ℝ)^2 *Z^(7*Lcap) by
      rw [familyRawScale_inverse]
      calc
        _ ≤ 27* sourceCuspScale (s i).index ^2* Ideal.absNorm (Ideal.span { c i }) ^2 *
            (Z^Lcap)^2*(Z^Lcap)^2*(Z^Lcap)^2*Z^Lcap := by gcongr
        _ = 27* sourceCuspScale (s i).index ^2* Ideal.absNorm (Ideal.span { c i }) ^2 *(Z^Lcap)^7 := by ring
        _ = _ := by
          rw [←Real.rpow_mul_natCast hzpos.le]
          congr 2
          ring).trans
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (show b i≤Z by linarith [Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)]) (Real.rpow_nonneg hzpos.le _)
    _ = _ := by rw [Real.rpow_add hzpos,Real.rpow_one];ring
