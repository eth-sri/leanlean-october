module

public import OAI.NumberTheory.DirichletL.Reflection.UniformTail
public import OAI.NumberTheory.DirichletL.Reflection.TruncatedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CompletedDyadic CanonicalQuadraticSieve
universe u v
variable {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

section
variable (F : PrimeFamily φ)

section
variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)

def familyRawScale (X QK QP : ℝ) : ℝ :=
  actualKernelCoefficient F s 0 X/(QK^2*QP^2)

lemma familyRawScale_pos (hc : c≠0)
    (X QK QP : ℝ) (hX : 0<X) (hQK : 0<QK) (hQP : 0<QP) : 0<familyRawScale F s X QK QP :=
  div_pos (actualKernelCoefficient_pos F s hc 0 X hX) <| mul_pos (sq_pos_of_pos hQK) <| sq_pos_of_pos hQP

end

variable (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ)

section
variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)

lemma literalRawScale_reflected (X : ℝ) :
    literalRawScale (F.reflected K hK S) s X=
      actualKernelCoefficient F s 0 X/(𝒩 K^2*𝒩 (∏ i,S.ideal i)^2) := by
  simpa only [map_one,Nat.cast_one,one_pow,mul_one,ramifiedScale,pow_zero,literalRawScale] using (actual_theta_kernel_argument F K hK S s 0 X 1 1)

lemma familyRawScale_le_literal (hc : c≠0)
    (X QK QP : ℝ) (hX : 0<X)
    (hKr : 𝒩 K≤QK) (hPr : 𝒩 (∏ i,S.ideal i)≤QP) :
    familyRawScale F s X QK QP≤literalRawScale (F.reflected K hK S) s X := by
  rw [literalRawScale_reflected]
  have hk : (0:ℝ)<Ideal.absNorm K := by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hK.1
  have hp : (0:ℝ)<Ideal.absNorm (∏ i,S.ideal i) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| S.ideal i
  apply div_le_div_of_nonneg_left (actualKernelCoefficient_pos F s hc 0 X hX).le <| by positivity
  gcongr

end

lemma reflected_norm_le_centers (QK QP : ℝ) (hKr : 𝒩 K≤QK)
    (hPr : 𝒩 (∏ i,S.ideal i)≤QP) :
    𝒩 (∏ i,(F.reflected K hK S).ideal i)≤
      𝒩 (∏ i,F.ideal i)*QK*QP := by
  rw [F.reflected_product]
  simp only [map_mul,Nat.cast_mul]
  have hk := le_trans (Nat.cast_nonneg _) hKr
  gcongr

end

theorem original_family_dyadic_tail (lo hi : ℝ) (hlo : 0<lo) (A : ℕ)
    (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) :
    ∃ (degree : ℕ) (C : ℝ), 0<C ∧
    ∀ {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ]
      (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ)
      (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
      (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0),
      (9:Eis)*c∣N → (if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1) →
      (∀ i, ringChar (Eis⧸(F.reflected K hK S).ideal i)≠2) →
    ∀ jF : φ→ℕ, (∀ i, jF i<6) → ∀ (u : Eisˣ) (θ X T QK QP : ℝ),
      0<X → 0<T → 0<QK → 0<QP →
      𝒩 K≤QK → 𝒩 (∏ i,S.ideal i)≤QP →
      ‖∑' i : ℕ×ℕ×ℕ, if i∉retainedDyads (familyRawScale F s X QK QP) (16*T) then
        literalDyadicBlock (F.reflected K hK S) D s hc (reflectedExponent jF)
          (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i else 0‖≤
        C*(1+‖θ‖)^degree*(𝒩 (∏ i,F.ideal i)*QK*QP)*
          T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹ := by
  obtain ⟨degree,C,hC,hbound⟩ := literal_dyadic_tail_uniform_height_type_uniform
    (N:=N) (a:=a) (c:=c) (mode:=mode) lo hi hlo A W hWs hW
  refine ⟨degree,C,hC,?_⟩
  intro φ σ _ _ F K hK S D s hc hN hbase hchar jF hj u θ X T QK QP hX hT hQK hQP hKr hPr
  have hs := familyRawScale_le_literal F K hK S s hc X QK QP hX hKr hPr
  have hsp := familyRawScale_pos F s hc X QK QP hX hQK hQP
  have hcut (i : ℕ×ℕ×ℕ) (hi : i∉retainedDyads (familyRawScale F s X QK QP) (16*T)) :
      16*T≤rawDyadicCenter (literalRawScale (F.reflected K hK S) s X) i := by
    apply lt_of_not_ge (fun h => hi <| mem_retainedDyads _ _ hsp i |>.mpr h) |>.le.trans
    unfold rawDyadicCenter
    rw [ramifiedScale_one_cube]
    gcongr
  have hj' : ∀ i : φ ⊕ (PrimeIndex K ⊕ σ), reflectedExponent jF i<6 := by
    intro i
    rcases i with f | k | p
    · exact hj f
    · norm_num [reflectedExponent]
    · positivity
  have hh := hbound (F.reflected K hK S) D s hc hN hbase hchar (reflectedExponent jF) hj'
    (slotIndices φ (PrimeIndex K) σ) u θ X T hX hT
    (·∉retainedDyads (familyRawScale F s X QK QP) (16*T)) hcut
  have hleft : ‖∑' i : ℕ×ℕ×ℕ, if i∉retainedDyads (familyRawScale F s X QK QP) (16*T) then
        literalDyadicBlock (F.reflected K hK S) D s hc (reflectedExponent jF)
          (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i else 0‖≤
      C*(1+‖θ‖)^degree*𝒩 (∏ i,(F.reflected K hK S).ideal i)*T^(-(A:ℝ))*
        (literalRawScale (F.reflected K hK S) s X^2)⁻¹ := by
    apply le_trans ?_ hh
    apply le_of_eq
    congr 1
    apply tsum_congr
    intro i
    by_cases hi : i∈retainedDyads (familyRawScale F s X QK QP) (16*T) <;> simp [hi]
  apply hleft.trans
  have hnorm := reflected_norm_le_centers F K hK S QK QP hKr hPr
  gcongr

end OAI.SevenEighths.InverseReflectedPhase
