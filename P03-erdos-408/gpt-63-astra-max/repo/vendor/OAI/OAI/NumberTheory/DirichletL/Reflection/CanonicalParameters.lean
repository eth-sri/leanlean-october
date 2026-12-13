module

public import OAI.NumberTheory.DirichletL.Reflection.ActualSizeCaps
public import OAI.NumberTheory.DirichletL.Reflection.SourceScaleCaps

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CompletedGauss

lemma canonical_mask_norm_cap (B F R : EisIdeal) (Z V Q L : ℝ)
    (hZ : 1≤Z) (hB : 𝒩 B≤Z)
    (hF : 𝒩 F≤Z^V) (hR : 𝒩 R≤Z^Q)
    (hV : V≤L) (hQ : Q≤L) :
    𝒩 (B*F*R)≤Z^(2*L+1) := by
  have hz := lt_of_lt_of_le zero_lt_one hZ
  rw [map_mul,map_mul,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ Z^(1+V+Q) :=
      le_of_le_of_eq (mul_le_mul
      (mul_le_mul hB hF (Nat.cast_nonneg _) hz.le) hR (Nat.cast_nonneg _) <| by positivity) <| by rw [Real.rpow_add hz,Real.rpow_add hz,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ <| by linarith

theorem canonical_actual_arithmetic_caps (L : ℝ) (hL : 0≤L)
    (J I B F R Q₀ : EisIdeal) (hJ : J≠0) (hI : I≠0) (hB : B≠0) (hF : F≠0) (hR : R≠0)
    (hpower : rowPowerfulPart J=rowPowerfulPart I)
    (hmask : rowMaskPart J (B*F*R)=rowMaskPart I (B*F*R))
    (A : Finset <| FreeReflection.pool J (B*F*R) Q₀)
    (Z M V Q z N hhat QK QP : ℝ) (hZ : 2≤Z)
    (hBn : 𝒩 B≤Z)
    (hIn : 𝒩 I≤Z^M)
    (hFn : 𝒩 F≤Z^V)
    (hRn : 𝒩 R≤Z^Q)
    (hM : M≤L) (hV : V≤L) (hQ : Q≤L) (hz : z≤L)
    (hN : 0≤N) (hh : hhat≤L)
    (hK : QK≤2*Z^M) (hP : QP≤2*Z^z) :
    𝒩 (∏ b : A,(poolPrimeFamily J (B*F*R) Q₀ |>.restrict A).ideal b)≤Z^(4*L+2) ∧
      QK≤Z^(4*L+2) ∧ QP≤Z^(4*L+2) ∧ (Z^(N-3*hhat))⁻¹≤Z^(4*L+2) := by
  have hZ1 : 1≤Z := by linarith
  have hZp : 0<Z := by linarith
  have hfrozen := original_pool_restricted_cap J I (B*F*R) Q₀ hJ hI
    (mul_ne_zero (mul_ne_zero hB hF) hR) hpower hmask A Z M (2*L+1) hZp hIn <| canonical_mask_norm_cap B F R Z V Q L hZ1 hBn hFn hRn hV hQ
  refine ⟨hfrozen.trans <| Real.rpow_le_rpow_of_exponent_le hZ1 <| by linarith,?_,?_,?_⟩
  · calc
      QK ≤ 2*Z^M := hK
      _ ≤ Z*Z^M := mul_le_mul_of_nonneg_right hZ <| Real.rpow_nonneg hZp.le _
      _ = Z^(M+1) := by rw [Real.rpow_add hZp,Real.rpow_one];ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ1 <| by linarith
  · calc
      QP ≤ 2*Z^z := hP
      _ ≤ Z*Z^z := mul_le_mul_of_nonneg_right hZ <| Real.rpow_nonneg hZp.le _
      _ = Z^(z+1) := by rw [Real.rpow_add hZp,Real.rpow_one];ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ1 <| by linarith
  · rw [←Real.rpow_neg hZp.le]
    exact Real.rpow_le_rpow_of_exponent_le hZ1 <| by linarith

end
open InverseMoment

theorem canonical_reflection_parameters (L c η : ℝ)
    (hL : 0≤L) (hc : 0<c) (hη : 0<η) (hη1 : η≤1) (hηc : η≤c/100000) :
    ∃ ε ρ κ δ π : ℝ,0<ε ∧ 0<ρ ∧ 0<κ ∧ 0<δ ∧
      0≤δ+(7*L+1) ∧ η≤c/1000 ∧ δ+η≤c/1000 ∧ π≤c/1000 ∧
      ε*(L+L+2*(δ+(7*L+1)+η))+η/2≤π ∧ κ+ρ*L≤c/16 := by
  let ε := c/(100000*(L+1))
  let ρ := c/(64*(L+1))
  let κ := c/64
  refine ⟨ε,ρ,κ,η,c/1000,div_pos hc <| by positivity,div_pos hc <| by positivity,
    div_pos hc <| by norm_num,hη,by positivity,by linarith,by linarith,le_refl _,?_,?_⟩
  · have hep := div_pos hc (by positivity : 0<100000*(L+1)) |>.le
    have hed : ε*(L+1)=c/100000 := by dsimp [ε];field_simp
    have hb : L+L+2*(η+(7*L+1)+η)≤22*(L+1) := by linarith
    nlinarith
  · have hrp := div_pos hc (by positivity : 0<64*(L+1)) |>.le
    have hrd : ρ*(L+1)=c/64 := by dsimp [ρ];field_simp
    grind

lemma canonical_reflected_target_positive (F M Q z margin c O : ℝ)
    (h : CanonicalMargins F M Q z margin) (hM : 0≤M) (hQ : 0≤Q) (hz : 0≤z)
    (hc : 0<c) (hm : c/2≤margin) (hO : O≤M) :
    0<F-3*c/16-O/2 := by
  obtain ⟨hfirst,hsecond⟩ := h
  linarith

end OAI.SevenEighths.InverseReflectedPhase
