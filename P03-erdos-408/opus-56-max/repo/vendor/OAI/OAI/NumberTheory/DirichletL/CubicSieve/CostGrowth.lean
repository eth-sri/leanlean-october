module

public import OAI.NumberTheory.DirichletL.CubicSieve.B2Growth
public import OAI.NumberTheory.DirichletL.CubicSieve.DescendantBounds
public import OAI.NumberTheory.DirichletL.CubicDyadicDecay

public section

namespace OAI.SevenEighths.CubicSieve

open SecondPassArithmetic EisensteinSchwartzPoisson SevenEighths.CubicDyadicDecay

noncomputable section

theorem HasCubicExponent.frequencyCost_bound {ξ } (h : HasCubicExponent ξ)
    (hξ : 4/3 ≤ ξ) (hξ2 : ξ ≤ 2) (δ) (hδ : 0 < δ) (hδ1 : δ < 1/2) :
    ∃ A, 0 < A ∧ ∀ C ε, 0 ≤ C → ∀ hε,
      ∀ X Y, 0 < X → 1 ≤ Y →
        frequencyCost C ε hε X Y ≤
          X*(2/Y) *‖paperRadialFourier rowMajorant 0‖ +
          2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A * Y^ε *
            (Y^(3*δ)*X^(-δ) * (decayConstant (1/3+δ)*(X*Y)^(2/3 : ℝ) +
              decayConstant (ξ+δ)*X^(1-ξ)*Y^(2*ξ-1))) := by
  obtain ⟨A,hA,hb⟩ := h.full_element_bound hξ δ hδ
  refine ⟨A,hA,?_⟩
  intro C ε hC hε X Y hX hY
  have hY0 : 0 < Y := by linarith
  have hs := sieve_poisson_bound (fun K => elementSieveNorm K Y) A X Y δ ξ hA.le hX hY0
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun K hK => elementSieveNorm_nonneg K Y)
    (fun K hK => by simpa only [mul_comm Y (K^(1/3 : ℝ))] using hb K Y hK hY)
  convert add_le_add_left (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*C*IdealCoprimeSieveOperator.supportConstant ε hε*Y^ε by
          have hp := (IdealCoprimeSieveOperator.supportConstant_pos ε hε).le
          positivity)) (X*(2/Y) *‖paperRadialFourier rowMajorant 0‖) using 1 <;> try dsimp only [frequencyCost, frequencyMajorant]
  all_goals ring

theorem frequencyCost_descendant_of_bound (C ε A δ ξ M N d e)
    (hC : 0 ≤ C) (hε : 0 < ε) (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) (hξ : 1 ≤ ξ) (hα3 : 1/3+δ < 3) (hβ3 : ξ+δ < 3)
    (hM : 0 < M) (hN : 0 < N) (he : 1 ≤ e) (hed : e ≤ d) (hdN : d ≤ N)
    (hb : frequencyCost C ε hε (M/e) (N/d) ≤
      M/e *(2/(N/d)) *‖paperRadialFourier rowMajorant 0‖ +
      2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A *(N/d)^ε*
        ((N/d)^(3*δ)*(M/e)^(-δ) *
          (decayConstant (1/3+δ)*(M/e *(N/d))^(2/3 : ℝ) +
            decayConstant (ξ+δ)*(M/e)^(1-ξ)*(N/d)^(2*ξ-1)))) :
    frequencyCost C ε hε (M/e) (N/d) ≤
      2*M*‖paperRadialFourier rowMajorant 0‖ +
      2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A *N^ε*
        (N^(3*δ)*M^(-δ) *
          (decayConstant (1/3+δ)*(M*N)^(2/3 : ℝ) +
            decayConstant (ξ+δ)*M^(1-ξ)*N^(2*ξ-1))) := by
  have hd := he.trans hed
  have hp := (decayConstant_pos (1/3+δ) (by linarith) hα3).le
  have hq := (decayConstant_pos (ξ+δ) (by linarith) hβ3).le
  have hny : (N/d)^ε ≤ N^ε := Real.rpow_le_rpow (by positivity) (div_le_self hN.le hd) hε.le
  have hfac : 0 ≤ 2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A := by
    have hp := (IdealCoprimeSieveOperator.supportConstant_pos ε hε).le
    positivity
  apply hb.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by
      have hM := hM.le
      calc
        _ ≤ _ := mul_le_mul (div_le_self hM he) (div_le_self (by norm_num) ((one_le_div (by linarith)).mpr hdN)) (by positivity) hM
        _ = _ := mul_comm _ _) (norm_nonneg _)
  · apply mul_le_mul
    · gcongr
    · have hm := mul_le_mul_of_nonneg_left (show (N/d)^(3*δ)*(M/e)^(-δ)*(M/e *(N/d))^(2/3 : ℝ) ≤ N^(3*δ)*M^(-δ)*(M*N)^(2/3 : ℝ) by
          rw [mixed_monomial_identity _ _ δ (div_pos hM (by linarith)) (div_pos hN (by linarith)),
            mixed_monomial_identity M N δ hM hN]
          grind [monomial_descendant_le]) hp
      have hs := mul_le_mul_of_nonneg_left
        (show (N/d)^(3*δ)*(M/e)^(-δ)*(M/e)^(1-ξ)*(N/d)^(2*ξ-1) ≤ N^(3*δ)*M^(-δ)*M^(1-ξ)*N^(2*ξ-1) by
            rw [secondary_monomial_identity _ _ δ ξ (div_pos hM (by linarith)) (div_pos hN (by linarith)),
              secondary_monomial_identity M N δ ξ hM hN]
            grind [monomial_descendant_le]) hq
      grind
    · positivity
    · positivity
