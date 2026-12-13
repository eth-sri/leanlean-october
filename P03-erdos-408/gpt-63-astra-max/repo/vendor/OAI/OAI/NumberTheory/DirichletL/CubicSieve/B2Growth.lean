module

public import OAI.NumberTheory.DirichletL.CubicSieve.FullNorm

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

section

lemma cube_scale_power (M T a : ℝ) (hT : 0 < T) (hTM : T ≤ M) (ha : (1/3 : ℝ) ≤ a) :
    (M/T) ^ᵣ (1/3) * T^a ≤ M^a := by
  have hM := hT.trans_le hTM
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_div hT |>.mpr hTM) ha) <| Real.rpow_nonneg hT.le _) <| by
      rw [Real.div_rpow hM.le hT.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT a).ne']

lemma extracted_monomial_le (W U T a : ℝ) (hW : 1 ≤ W) (hU : 0 ≤ U)
    (hWT : W^2*U ≤ T) (ha : (1/2 : ℝ) ≤ a) : W*U^a ≤ T^a := by
  have hW0 : 0 ≤ W := by linarith
  exact le_trans
    (mul_le_mul_of_nonneg_right (by
      rw [← Real.rpow_natCast_mul hW0]
      conv_lhs => rw [← Real.rpow_one W]
      exact Real.rpow_le_rpow_of_exponent_le hW <| by norm_num; linarith) <| Real.rpow_nonneg hU _)
    <| le_of_eq_of_le
      (Real.mul_rpow (sq_nonneg _) hU).symm
      <| Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) hU) hWT <| by linarith

lemma extracted_linear_le (W T : ℝ) (hW : 0 ≤ W) (hWT : W^3 ≤ T) :
    W ≤ T ^ᵣ (1/3) := by
  have hh := Real.rpow_le_rpow (pow_nonneg hW 3) hWT (by norm_num : (0 : ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast_mul hW] at hh
  norm_num at hh
  exact hh

lemma extraction_selected_shape (M N W U T ξ : ℝ) (hN : 0 ≤ N)
    (hW : 1 ≤ W) (hU : 0 ≤ U) (hT : 0 < T) (hTM : T ≤ M)
    (hWT : W^2*U ≤ T) (hWcube : W^3 ≤ T) (hξ : 1 ≤ ξ) :
    (M/T) ^ᵣ (1/3) * W * (U^ξ + N + (U*N) ^ᵣ (2/3)) ≤
      M^ξ + M ^ᵣ (1/3)*N + (M*N) ^ᵣ (2/3) := by
  have hM0 := hT.trans_le hTM
  have hH : 0 ≤ (M/T) ^ᵣ (1/3) := Real.rpow_nonneg (by positivity) _
  have hp : (M/T) ^ᵣ (1/3)*W*U^ξ ≤ M^ξ := le_of_eq_of_le
      (by ring)
      <| le_trans
        (mul_le_mul_of_nonneg_left
        (extracted_monomial_le W U T ξ hW hU hWT <| by linarith) hH)
        <| cube_scale_power M T ξ hT hTM <| by linarith
  have hn : (M/T) ^ᵣ (1/3)*W*N ≤ M ^ᵣ (1/3)*N := by
    apply mul_le_mul_of_nonneg_right _ hN
    exact le_trans (mul_le_mul_of_nonneg_left
        (extracted_linear_le W T (by linarith) hWcube) hH)
      <| cube_scale_power M T (1/3) hT hTM le_rfl
  have hc : (M/T) ^ᵣ (1/3)*W*(U*N) ^ᵣ (2/3) ≤ (M*N) ^ᵣ (2/3) := by
    rw [Real.mul_rpow hU hN, Real.mul_rpow (hT.le.trans hTM) hN]
    exact le_of_eq_of_le
      (by ring)
      <| le_trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (extracted_monomial_le W U T (2/3) hW hU hWT <| by norm_num) hH)
          <| Real.rpow_nonneg hN _)
        <| mul_le_mul_of_nonneg_right (cube_scale_power M T (2/3) hT hTM <| by norm_num)
        <| Real.rpow_nonneg hN _
  nlinarith

theorem extraction_min_shape (M N X Y ξ : ℝ) (hN : 0 ≤ N)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X*Y^2 ≤ M) (hξ : 1 ≤ ξ) :
    (M/(X*Y^2)) ^ᵣ (1/3) *
      min (Y*(X^ξ + N + (X*N) ^ᵣ (2/3))) (X*(Y^ξ + N + (Y*N) ^ᵣ (2/3))) ≤
      M^ξ + M ^ᵣ (1/3)*N + (M*N) ^ᵣ (2/3) := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hT : 0 < X*Y^2 := by positivity
  have hM0 := hT.trans_le hXY
  have hH : 0 ≤ (M/(X*Y^2)) ^ᵣ (1/3) := Real.rpow_nonneg (by positivity) _
  by_cases hyx : Y ≤ X
  · apply mul_le_mul_of_nonneg_left (min_le_left _ _) hH |>.trans
    rw [← mul_assoc]
    exact extraction_selected_shape M N Y X (X*Y^2) ξ hN hY hX0.le hT hXY
      (by nlinarith) (by nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sq_nonneg Y)]) hξ
  · have hxy := lt_of_not_ge hyx |>.le
    apply mul_le_mul_of_nonneg_left (min_le_right _ _) hH |>.trans
    rw [← mul_assoc]
    exact extraction_selected_shape M N X Y (X*Y^2) ξ hN hX hY0.le hT hXY
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hX0.le hY0.le)])
      (by nlinarith [sq_le_sq₀ hX0.le hY0.le |>.mpr hxy]) hξ

lemma cubic_cross_shape_absorb (M N ξ : ℝ) (hM : 1 ≤ M) (hN : 0 ≤ N)
    (hξ : (4/3 : ℝ) ≤ ξ) :
    (M*N) ^ᵣ (2/3) ≤ M ^ᵣ (1/3)*N + M^ξ := by
  have hM0 : 0 < M := by linarith
  by_cases hMN : M ≤ N
  · have hN0 := hM0.trans_le hMN
    have hh := Real.rpow_le_rpow hM0.le hMN (by norm_num : (0 : ℝ) ≤ 1/3)
    have hm : M ^ᵣ (2/3) = M ^ᵣ (1/3)*M ^ᵣ (1/3) := by
      rw [← Real.rpow_add hM0]
      congr 1
      ring
    have hn : N ^ᵣ (1/3)*N ^ᵣ (2/3) = N := by
      rw [← Real.rpow_add hN0]
      norm_num
    apply le_trans _ <| le_add_of_nonneg_right <| Real.rpow_nonneg hM0.le _
    rw [Real.mul_rpow hM0.le hN, hm]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh <| Real.rpow_nonneg hM0.le _)
          <| Real.rpow_nonneg hN _) <| by rw [mul_assoc, hn]
  · have hNM := lt_of_not_ge hMN |>.le
    apply le_trans _ <| le_add_of_nonneg_left <| mul_nonneg (Real.rpow_nonneg hM0.le _) hN
    exact le_trans
      (Real.rpow_le_rpow (mul_nonneg hM0.le hN)
        (mul_le_mul_of_nonneg_left hNM hM0.le) <| by norm_num)
      <| le_of_eq_of_le (by
        rw [Real.mul_rpow hM0.le hM0.le, ← Real.rpow_add hM0]
        congr 1
        ring) <| Real.rpow_le_rpow_of_exponent_le hM hξ

theorem extraction_min_two_power (M N X Y ξ : ℝ) (hM : 1 ≤ M) (hN : 0 ≤ N)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X*Y^2 ≤ M) (hξ : (4/3 : ℝ) ≤ ξ) :
    (M/(X*Y^2)) ^ᵣ (1/3) *
      min (Y*(X^ξ + N + (X*N) ^ᵣ (2/3))) (X*(Y^ξ + N + (Y*N) ^ᵣ (2/3))) ≤
      2*(M ^ᵣ (1/3)*N + M^ξ) := by
  have hh := extraction_min_shape M N X Y ξ hN hX hY hXY <| by linarith
  have hc := cubic_cross_shape_absorb M N ξ hM hN hξ
  linarith

open scoped Classical

def HasCubicExponent (ξ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      sieveNorm M N ≤ C*(M*N)^ε*(M + N^ξ + (M*N) ^ᵣ (2/3))

theorem hasCubicExponent_initial : HasCubicExponent 2 := by
  intro ε hε
  let C := QuadraticInitialBound.initialSieveConstant
  have hC := QuadraticInitialBound.initialSieveConstant_pos
  refine ⟨4*C, by positivity, ?_⟩
  intro M N hM hN
  have hN0 : 0 ≤ N := by linarith
  have hceil : (⌈N⌉₊ : ℝ) ≤ 2*N := by
    have hh := Nat.ceil_lt_add_one hN0
    linarith
  have hn : (⌈N⌉₊ : ℝ)^2 ≤ 4*N^2 := by nlinarith [sq_nonneg ((⌈N⌉₊ : ℝ) - 2*N)]
  have hp : 1 ≤ (M*N)^ε := Real.one_le_rpow (by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hN)]) hε.le
  have hx : 0 ≤ (M*N) ^ᵣ (2/3) := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ _ := sieveNorm_initial M N hM hN
    _ ≤ 4*C*(M + N ^ᵣ 2 + (M*N) ^ᵣ (2/3)) := by
      rw [Real.rpow_two]
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hn), mul_nonneg hC.le hx]
    _ ≤ _ := by
      have hs : 0 ≤ M + N ^ᵣ 2 + (M*N) ^ᵣ (2/3) := by positivity
      nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4*C) hs) (sub_nonneg.mpr hp)]

variable {ξ : ℝ} (h : HasCubicExponent ξ) (ε : ℝ) (hε : 0 < ε)
include h hε

lemma HasCubicExponent.swapped : ∃ C : ℝ, 0 < C ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        sieveNorm M N ≤ C*(M*N)^ε*(M^ξ + N + (M*N) ^ᵣ (2/3)) := by
  obtain ⟨C,hC,hb⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro M N hM hN
  rw [sieveNorm_reciprocity]
  grind

lemma HasCubicExponent.doubled : ∃ C : ℝ, 0 < C ∧
      ∀ X N : ℝ, 1 ≤ X → 1 ≤ N →
        sieveNorm (2*X) N ≤ C*(X*N)^ε*(X^ξ + N + (X*N) ^ᵣ (2/3)) := by
  obtain ⟨C,hC,hb⟩ := h.swapped ε hε
  let A := 1 + (2:ℝ)^ξ + (2:ℝ) ^ᵣ (2/3)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C*(2:ℝ)^ε*A, by positivity, ?_⟩
  intro X N hX hN
  have hX0 : 0 ≤ X := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hxξ := Real.rpow_nonneg hX0 ξ
  have hcross := Real.rpow_nonneg (mul_nonneg hX0 hN0) (2/3 : ℝ)
  have hshape : (2*X)^ξ + N + (2*X*N) ^ᵣ (2/3) ≤
      A*(X^ξ+N+(X*N) ^ᵣ (2/3)) := by
    rw [Real.mul_rpow (by norm_num) hX0,
      show 2*X*N = 2*(X*N) by ring, Real.mul_rpow (by norm_num) <| mul_nonneg hX0 hN0]
    dsimp only [A]
    nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) ξ) hN0,
      mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) ξ) hcross,
      mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (2/3 : ℝ)) hN0,
      mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (2/3 : ℝ)) hxξ]
  calc
    _ ≤ C*(2*X*N)^ε*(A*(X^ξ+N+(X*N) ^ᵣ (2/3))) :=
      le_trans (hb (2*X) N (by linarith) hN) <| mul_le_mul_of_nonneg_left hshape <| by positivity
    _ = _ := by
      rw [show 2*X*N = 2*(X*N) by ring, Real.mul_rpow (by norm_num) <| mul_nonneg hX0 hN0]
      ring

end
open scoped Classical
open ActualEisensteinCubic

theorem elementSieveNorm_two_power_log (ξ ε A M N : ℝ)
    (hξ : (4/3 : ℝ) ≤ ξ) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hB1 : ∀ X : ℝ, 1 ≤ X → sieveNorm (2*X) N ≤
      A*(X*N)^ε*(X^ξ + N + (X*N) ^ᵣ (2/3))) :
    elementSieveNorm M N ≤ (384*128^2 : ℝ) * A *
      (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2 *
      (M*N)^ε * (M ^ᵣ (1/3)*N + M^ξ) := by
  have hN0 : 0 < N := by linarith
  let R := elementRange M
  have hRne : R.Nonempty := by
    refine ⟨1, ?_⟩
    rw [mem_elementRange]
    refine ⟨one_ne_zero, ?_⟩
    simpa using hM
  have hR :=
    fun z hz => mem_elementRange M z |>.mp hz
  apply FiniteSieveOperator.squared_norm_le_of_energy <| elementMatrix M N
  · positivity
  intro a
  obtain ⟨X,Y,hX,hY,hXY,he⟩ := full_element_dyadic_extraction R hRne M N hR
    (fun j => j.val) Subtype.val_injective
    (fun j => mem_idealRange.mp j.property) a
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hXM : X ≤ M := by nlinarith [sq_nonneg (Y-1)]
  have hYM : Y ≤ M := by nlinarith [sq_nonneg (Y-1)]
  let B := A*(M*N)^ε
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (U : ℝ) (hU : 1 ≤ U) (hUM : U ≤ M) :
      sieveNorm (2*U) N ≤ B*(U^ξ+N+(U*N) ^ᵣ (2/3)) := by
    apply hB1 U hU |>.trans
    apply mul_le_mul_of_nonneg_right _ <| by positivity
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hUM hN0.le) hε) hA
  have hmin : min (Y*sieveNorm (2*X) N) (X*sieveNorm (2*Y) N) ≤
      B*min (Y*(X^ξ+N+(X*N) ^ᵣ (2/3))) (X*(Y^ξ+N+(Y*N) ^ᵣ (2/3))) := by
    rw [mul_min_of_nonneg _ _ hB]
    apply min_le_min
    · convert mul_le_mul_of_nonneg_left (hb X hX hXM) hY0.le using 1; ring
    · convert mul_le_mul_of_nonneg_left (hb Y hY hYM) hX0.le using 1; ring
  have hopt := extraction_min_two_power M N X Y ξ hM hN0.le hX hY hXY hξ
  have hi (z : Eis) : (∑ j : idealRange N, a j * elementCharacter j.val (mem_idealRange.mp j.property).1.2 z) =
      ∑ j : idealRange N, cubicRow j.val z * a j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  simp_rw [hi] at he
  have hE : 0 ≤ ∑ j : idealRange N, ‖a j‖^2 := by positivity
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin <| show 0 ≤ (192*128^2 : ℝ)*
      (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2*(M/(X*Y^2)) ^ᵣ (1/3) by positivity) hE
  have hbnd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hopt <| show 0 ≤ (192*128^2 : ℝ)*
      (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2*B by positivity) hE
  have he' := he.trans hh
  rw [← Finset.sum_coe_sort] at he'
  apply he'.trans
  convert hbnd using 1 <;> dsimp only [B] <;> ring

theorem HasCubicExponent.full_element_bound {ξ : ℝ} (h : HasCubicExponent ξ)
    (hξ : (4/3 : ℝ) ≤ ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      elementSieveNorm M N ≤ C*(M*N)^ε*(M ^ᵣ (1/3)*N + M^ξ) := by
  obtain ⟨A,hA,hb⟩ := h.doubled (ε/2) <| by positivity
  let D := 2 + 1/(ε/4*Real.log 2)
  refine ⟨(384*128^2 : ℝ)*A*D^2, by positivity, ?_⟩
  intro M N hM hN
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hLP : (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2 ≤ D^2*M^(ε/2) := by
    have hh := pow_le_pow_left₀ (by positivity) (CanonicalQuadraticSieve.columnDyadicLength_small_power (ε/4) (by positivity) M hM) 2
    rw [mul_pow, ← Real.rpow_mul_natCast hM0.le] at hh
    rw [show ε/4*(2:ℕ) = ε/2 by push_cast; ring] at hh
    exact hh
  have hMP : M^(ε/2) ≤ (M*N)^(ε/2) := Real.rpow_le_rpow hM0.le
    (by nlinarith) <| by positivity
  have hprod : (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2 * (M*N)^(ε/2) ≤
      D^2*(M*N)^ε := by
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hLP <| Real.rpow_nonneg (by positivity) _
      _ ≤ _ :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP <| sq_nonneg _)
          <| Real.rpow_nonneg (by positivity) _) <| by
        rw [mul_assoc, ← Real.rpow_add <| mul_pos hM0 hN0]
        congr 2
        ring
  calc
    _ ≤ (384*128^2 : ℝ)*A*
        ((CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2*(M*N)^(ε/2))*
        (M ^ᵣ (1/3)*N+M^ξ) :=
      le_of_le_of_eq (elementSieveNorm_two_power_log ξ (ε/2) A M N hξ (by positivity) hA.le hM hN
          fun X hX => hb X N hX hN) <| by ring
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod <| by positivity) <| by positivity) <| by ring

end OAI.SevenEighths.CubicSieve
