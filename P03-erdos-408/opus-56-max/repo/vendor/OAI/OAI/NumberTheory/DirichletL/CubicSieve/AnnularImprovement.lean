module

public import OAI.NumberTheory.DirichletL.CubicSieve.CostGrowth
public import OAI.NumberTheory.DirichletL.CubicSieve.ColumnShells

public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CanonicalQuadraticSieve IdealMobiusDivisorSum SecondPassArithmetic EisensteinSchwartzPoisson SevenEighths.CubicDyadicDecay

noncomputable section

local notation "O" => ActualEisensteinCubic.O

theorem HasCubicExponent.annular_improved {ξ } (h : HasCubicExponent ξ)
    (hξ : 4/3 ≤ ξ) (hξ2 : ξ ≤ 2)
    (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : Type} [Fintype n] [DecidableEq n]
      (M N : ℝ), 1 ≤ M → 1 ≤ N → ∀ (cols : n → Ideal O), Function.Injective cols →
      (∀ j, Admissible (cols j)) →
      (∀ j, N/2 ≤ Ideal.absNorm (cols j) ∧ Ideal.absNorm (cols j) ≤ N) →
      ∀ (a : n → ℂ) (R : Finset O),
        (∀ z ∈ R, Ideal.absNorm (Ideal.span {z}) ≤ M) →
        ∑ z ∈ R, ‖∑ j, cubicRow (cols j) z*a j‖^2 ≤
          K*N^(6*θ)*(M+(M*N)^(2/3 : ℝ)+M^(1-ξ)*N^(2*ξ-1))*∑ j, ‖a j‖^2 := by
  obtain ⟨C,hC,hcf⟩ := cubic_common_factor_frequency_bound
  obtain ⟨A,hA,hfb⟩ := h.frequencyCost_bound hξ hξ2 θ hθ hθsmall
  let Z := ‖paperRadialFourier rowMajorant 0‖
  let P := decayConstant (1/3+θ)
  let Q := decayConstant (ξ+θ)
  let H := 2*C*IdealCoprimeSieveOperator.supportConstant θ hθ*A
  let V := 1+2*Z+H*(P+Q)
  let Dv := DivisorBlockCauchy.divisorConstant θ hθ
  have hZ : 0 ≤ Z := norm_nonneg _
  have hP : 0 ≤ P := (decayConstant_pos _ (by linarith) (by linarith)).le
  have hQ : 0 ≤ Q := (decayConstant_pos _ (by linarith) (by linarith)).le
  have hH : 0 ≤ H := by
    have hs := (IdealCoprimeSieveOperator.supportConstant_pos θ hθ).le
    positivity
  have hV : 0 < V := by positivity
  have hDv : 0 < Dv := DivisorBlockCauchy.divisorConstant_pos θ hθ
  refine ⟨V*Dv^2, by positivity, ?_⟩
  intro n _ _ M N hM hN cols hinj hc hcols a R hR
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  let S := M+(M*N)^(2/3 : ℝ)+M^(1-ξ)*N^(2*ξ-1)
  have hS : 0 ≤ S := by positivity
  let U := V*N^(4*θ)*S
  have hU : 0 ≤ U := by positivity
  have hcost (D : Ideal O) (hD : D ∈ gcdPool cols) (E : Ideal O) (hE : E ∈ idealDivisors D) :
      frequencyCost C θ hθ (M/(Ideal.absNorm E : ℝ)) (N/(Ideal.absNorm D : ℝ)) ≤ U := by
    have hc0 (j : n) : cols j ≠ 0 := primaryGenerator_ne_zero_ideal _ (hc j).2
    have hD0 := gcdPool_ne_zero cols hc0 D hD
    have hDE := (mem_idealDivisors hD0).mp hE
    have he1 : 1 ≤ (Ideal.absNorm E : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (ne_zero_of_dvd_ne_zero hD0 hDE))
    have hed : (Ideal.absNorm E : ℝ) ≤ (Ideal.absNorm D : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD0))
        (map_dvd Ideal.absNorm hDE)
    have hdN := (columnDivisorPool_norm_bounds cols hc0 N (fun j => (hcols j).2) D
      (gcdPool_subset_columnDivisorPool cols hc0 hD)).2
    have hd0 : 0 < (Ideal.absNorm D : ℝ) := by linarith
    have he0 : 0 < (Ideal.absNorm E : ℝ) := by linarith
    have hb := show 2*M*Z + H*N^θ*(N^(3*θ)*M^(-θ)* (P*(M*N)^(2/3 : ℝ)+Q*M^(1-ξ)*N^(2*ξ-1))) ≤ (2*Z+H*(P+Q))*N^(3*θ+θ)*(M+(M*N)^(2/3 : ℝ)+M^(1-ξ)*N^(2*ξ-1)) by
        have hN0 : 0 < N := by linarith
        let X := (M*N)^(2/3 : ℝ)
        let Y := M^(1-ξ)*N^(2*ξ-1)
        let S := M+X+Y
        have hX : 0 ≤ X := by positivity
        have hY : 0 ≤ Y := by positivity
        have hS : 0 ≤ S := by positivity
        have hloss : 1 ≤ N^(3*θ+θ) := Real.one_le_rpow hN (by positivity)
        have hunit : 2*M*Z ≤ 2*Z*N^(3*θ+θ)*S := by
          have hmS : M ≤ S := by linarith
          calc
            _ = 2*Z*M := by ring
            _ ≤ 2*Z*S := mul_le_mul_of_nonneg_left hmS (by positivity)
            _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*Z) hS) (sub_nonneg.mpr hloss)]
        have htail : H*N^θ*(N^(3*θ)*M^(-θ)*(P*X+Q*Y)) ≤
            H*(P+Q)*N^(3*θ+θ)*S := by
          have hpow : N^θ*N^(3*θ) = N^(3*θ+θ) := by
            rw [← Real.rpow_add hN0]
            congr 1
            ring
          calc
            _ = H*(N^θ*N^(3*θ))*(M^(-θ)*(P*X+Q*Y)) := by ring
            _ ≤ H*(N^θ*N^(3*θ))*((P+Q)*S) := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hM (by linarith))).trans (by nlinarith)) (by positivity)
            _ = _ := by grind
        grind
    have hx : 3*θ+θ = 4*θ := by ring
    rw [hx] at hb
    apply ((frequencyCost_descendant_of_bound C θ A θ ξ M N
          (Ideal.absNorm D) (Ideal.absNorm E) hC hθ hA.le hθ.le (by linarith)
          (by linarith) (by linarith) hM0 hN0 he1 hed hdN (hfb C θ hC hθ (M/(Ideal.absNorm E : ℝ)) (N/(Ideal.absNorm D : ℝ))
                (div_pos hM0 he0) ((one_le_div hd0).mpr hdN))).trans hb).trans
    change (2*Z+H*(P+Q))*N^(4*θ)*S ≤ V*N^(4*θ)*S
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [V]; linarith) (Real.rpow_nonneg hN0.le _)) hS
  have hp : N^(4*θ)*(N^θ)^2 = N^(6*θ) := by
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
    ring
  calc
    _ ≤ U*(Dv*N^θ)^2*∑ j, ‖a j‖^2 := (hcf θ hθ M N hM0 cols hinj hc hcols a R hR).trans
          (common_factor_uniform_cost C θ U M N hθ hU hN0.le cols hc (fun j => (hcols j).2) a hcost)
    _ = V*Dv^2 *(N^(4*θ)*(N^θ)^2)*S*∑ j, ‖a j‖^2 := by ring
    _ = _ := by rw [hp]
