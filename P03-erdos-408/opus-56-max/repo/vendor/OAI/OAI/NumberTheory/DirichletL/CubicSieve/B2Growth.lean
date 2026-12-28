module

public import OAI.NumberTheory.DirichletL.CubicSieve.Growth

public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss

open scoped Classical

noncomputable section

local notation "O" => ActualEisensteinCubic.O

theorem HasCubicExponent.full_element_bound {ξ } (h : HasCubicExponent ξ)
    (hξ : 4/3 ≤ ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ M N, 1 ≤ M → 1 ≤ N →
      elementSieveNorm M N ≤ C*(M*N)^ε*(M^(1/3 : ℝ)*N + M^ξ) := by
  obtain ⟨A,hA,hb⟩ := h.doubled (ε/2) (by positivity)
  let D : ℝ := 2 + 1/(ε/4 *Real.log 2)
  refine ⟨384*128^2 *A*D^2, by positivity, ?_⟩
  intro M N hM hN
  have hM0 : 0 < M := by linarith
  calc
    _ ≤ _ := show elementSieveNorm M N ≤ (384*128^2 : ℝ) * A * (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2 * (M*N)^(ε/2) * (M^(1/3 : ℝ)*N + M^ξ) by
        have hM0 : 0 < M := by linarith
        have hN0 : 0 < N := by linarith
        let R := elementRange M
        apply FiniteSieveOperator.squared_norm_le_of_energy (elementMatrix M N)
        · positivity
        intro a
        obtain ⟨X,Y,hX,hY,hXY,he⟩ := full_element_dyadic_extraction R (by
            refine ⟨1, ?_⟩
            rw [mem_elementRange]
            refine ⟨one_ne_zero, ?_⟩
            simpa using hM) M N (fun z hz => (mem_elementRange M z).mp hz)
          (fun j => j.val) Subtype.val_injective
          (fun j => mem_idealRange.mp j.property) a
        let B := A*(M*N)^(ε/2)
        have hb (U : ℝ) (hU : 1 ≤ U) (hUM : U ≤ M) :
            sieveNorm (2*U) N ≤ B*(U^ξ+N+(U*N)^(2/3 : ℝ)) := by
          apply ((fun X hX => hb X N hX hN) U hU).trans
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_right hUM hN0.le) (by positivity)) hA.le
        have hopt := extraction_min_two_power M N X Y ξ hM hN0.le hX hY hXY hξ
        have hi (z : O) : ∑ j : idealRange N, a j * elementCharacter j.val (mem_idealRange.mp j.property).1.2 z =
            ∑ j : idealRange N, cubicRow j.val z * a j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact mul_comm _ _
        simp_rw [hi] at he
        have hE : 0 ≤ ∑ j : idealRange N, ‖a j‖^2 := by positivity
        have hbnd := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hopt (show 0 ≤ (192*128^2 : ℝ)*
            (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ)^2*B by positivity)) hE
        have he' := he.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (show min (Y*sieveNorm (2*X) N) (X*sieveNorm (2*Y) N) ≤ B*min (Y*(X^ξ+N+(X*N)^(2/3 : ℝ))) (X*(Y^ξ+N+(Y*N)^(2/3 : ℝ))) by
                  rw [mul_min_of_nonneg _ _ (by positivity)]
                  apply min_le_min
                  · convert mul_le_mul_of_nonneg_left (hb X hX (by nlinarith [sq_nonneg (Y-1)])) (show 0 < Y by linarith).le using 1; ring
                  · convert mul_le_mul_of_nonneg_left (hb Y hY (by nlinarith)) (show 0 < X by linarith).le using 1; ring) (by positivity)) hE)
        rw [← Finset.sum_coe_sort] at he'
        change ∑ z : elementRange M, ‖∑ j : idealRange N, cubicRow j.val z.val * a j‖^2 ≤ _
        apply he'.trans
        grind
    _ = 384*128^2 *A *
        ((CanonicalQuadraticSieve.columnDyadicLength M + 1)^2*(M*N)^(ε/2))*
        (M^(1/3 : ℝ)*N+M^ξ) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (CanonicalQuadraticSieve.columnDyadicLength M + 1)^2 * (M*N)^(ε/2) ≤ D^2*(M*N)^ε by
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (show (CanonicalQuadraticSieve.columnDyadicLength M + 1)^2 ≤ D^2*M^(ε/2) by
                  have hh := pow_le_pow_left₀ (by positivity) (CanonicalQuadraticSieve.columnDyadicLength_small_power (ε/4) (by positivity) M hM) 2
                  rw [mul_pow, ← Real.rpow_mul_natCast hM0.le] at hh
                  grind) (Real.rpow_nonneg (by positivity) _)
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show M^(ε/2) ≤ (M*N)^(ε/2) from Real.rpow_le_rpow hM0.le
                    (by nlinarith) (by positivity)) (sq_nonneg _))
                (Real.rpow_nonneg (by positivity) _)
            _ = _ := by
              rw [mul_assoc, ← Real.rpow_add (mul_pos hM0 (by linarith))]
              congr 2
              ring) (by positivity)) (by positivity)
    _ = _ := by ring
