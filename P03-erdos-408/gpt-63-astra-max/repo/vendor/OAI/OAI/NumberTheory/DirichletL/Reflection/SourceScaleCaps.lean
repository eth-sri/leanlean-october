module

public import OAI.NumberTheory.DirichletL.Reflection.TailAbsorption

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CubicEisenstein CompletedDyadic

section
variable {φ : Type*} [Fintype φ] {a c : Eis} {mode : Bool} (F : PrimeFamily φ)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)

lemma familyRawScale_inverse (X QK QP : ℝ) :
    (familyRawScale F s X QK QP)⁻¹=
      27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2*
        𝒩 (∏ i,F.ideal i)^2*QK^2*QP^2*X⁻¹ := by
  unfold familyRawScale actualKernelCoefficient fixedKernelCoefficient
  simp only [ramifiedScale,pow_zero,map_mul,map_one,Nat.cast_mul,Nat.cast_one,one_pow,mul_one]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow]
  ring

lemma familyRawScale_inverse_cap
    (Z X QK QP Lcap : ℝ) (hZ : 0<Z) (hX : 0<X) (hK : 0≤QK) (hP : 0≤QP)
    (hFcap : 𝒩 (∏ i,F.ideal i)≤Z^Lcap)
    (hKcap : QK≤Z^Lcap) (hPcap : QP≤Z^Lcap) (hXcap : X⁻¹≤Z^Lcap) :
    (familyRawScale F s X QK QP)⁻¹≤
      27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2*Z^(7*Lcap) := by
  rw [familyRawScale_inverse]
  calc
    _ ≤ 27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2*
        (Z^Lcap)^2*(Z^Lcap)^2*(Z^Lcap)^2*Z^Lcap := by gcongr
    _ = 27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2*(Z^Lcap)^7 := by ring
    _ = _ := by
      rw [←Real.rpow_mul_natCast hZ.le]
      congr 2
      ring

end

theorem geometry_source_scale_cap {γ : Type*} [Fintype γ]
    (a c : γ→Eis) (mode : γ→Bool)
    (s : ∀ i,FixedCuspShape <| ControlledStratumArithmetic.fixedCusp (a i) (c i) <| mode i) :
    ∃ Z₀ : ℝ,1<Z₀ ∧ ∀ i : γ,∀ {φ : Type*} [Fintype φ] (F : PrimeFamily φ),
      ∀ Z X QK QP Lcap : ℝ,Z₀≤Z → 0<X → 0≤QK → 0≤QP →
      𝒩 (∏ j,F.ideal j)≤Z^Lcap → QK≤Z^Lcap → QP≤Z^Lcap → X⁻¹≤Z^Lcap →
      (familyRawScale F (s i) X QK QP)⁻¹≤Z^(7*Lcap+1) := by
  let b := fun i => 27*sourceCuspScale (s i).index^2*𝒩 ⟮c i⟯^2
  let Z₀ := (∑ i,b i)+2
  have hb : ∀ i,0≤b i := fun i => by positivity
  have hz : 1<Z₀ := by
    have hh := Finset.sum_nonneg fun i (_ : i∈Finset.univ) => hb i
    dsimp only [Z₀]
    linarith
  refine ⟨Z₀,hz,?_⟩
  intro i φ _ F Z X QK QP Lcap hZ hX hK hP hFc hKc hPc hXc
  have hzpos := lt_trans zero_lt_one <| lt_of_lt_of_le hz hZ
  have hc : b i≤Z := by
    have hh : b i≤∑ j,b j := Finset.single_le_sum (fun j _ => hb j) <| Finset.mem_univ i
    dsimp only [Z₀] at hZ
    linarith
  apply familyRawScale_inverse_cap F (s i) Z X QK QP Lcap hzpos hX hK hP hFc hKc hPc hXc |>.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hc <| Real.rpow_nonneg hzpos.le _) <| by rw [Real.rpow_add hzpos,Real.rpow_one];ring

end OAI.SevenEighths.InverseReflectedPhase
