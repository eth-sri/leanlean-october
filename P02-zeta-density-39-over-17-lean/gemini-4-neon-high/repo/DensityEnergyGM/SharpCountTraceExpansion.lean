module
public import DensityEnergyGM.SharpCountMonomials

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset
namespace Montgomery.RationalMoment

theorem fractional_constant_le_one_add {C d : ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hd1 : d ≤ 1) : C^d ≤ 1+C := by
  by_cases hC1 : 1 ≤ C
  · linarith [Real.rpow_le_self_of_one_le hC1 hd1]
  · linarith [Real.rpow_le_one hC (le_of_not_ge hC1) hd]

theorem traceEnergy_common_bound_general {m : ℕ} {T R E C σ a x δ ell η gap : ℝ}
    (tA tB tG tD : Fin m → ℝ)
    (hT : 1 ≤ T) (hC : 0 ≤ C) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (hSR : T^(3*a*(1-σ)) ≤ R)
    (hd : ∀ j, 0 < tD j) (hd1 : ∀ j, tD j ≤ 1)
    (hsub : ∀ j i, tG j + tD j * gmEnergyR i ≤ 2 - gap)
    (hMono : ∀ j i, (T^x)^3*T^(tA j)*(T^ell)^(tB j)*R^(tG j)*
      (gmEnergyTerm T (T^x) (T^(σ*x-2*δ)) R i)^(tD j) ≤
      T^(16*δ)*(T^(3*a*(1-σ)))^(2-tG j-tD j*gmEnergyR i)*
        (T^(σ*x-2*δ))^4*R^(tG j+tD j*gmEnergyR i))
    (hEnergy : E ≤ C*T^η*fiveTermEnergyExpression T (T^x) (T^(σ*x-2*δ)) R) :
    (∑ j : Fin m, (T^x)^3*T^(tA j)*(T^ell)^(tB j)*R^(tG j)*E^(tD j)) ≤
      (5*m)*(1+C)*T^η*(T^(16*δ)*(T^(3*a*(1-σ)))^gap*R^(2-gap)*(T^(σ*x-2*δ))^4) := by
  have hTp : 0 < T := by linarith
  have hS : 0 < T^(3*a*(1-σ)) := by positivity
  have hR : 0 < R := hS.trans_le hSR
  let M := T^(16*δ)*(T^(3*a*(1-σ)))^gap*R^(2-gap)*(T^(σ*x-2*δ))^4
  have hj (j : Fin m) : (T^x)^3*T^(tA j)*(T^ell)^(tB j)*R^(tG j)*E^(tD j) ≤ (1+C)*T^η*(5*M) := by
    have hExp := gmEnergy_fractional_expansion hTp.le (by positivity) (by positivity)
      hR.le hE hC (hd j) (hd1 j) hEnergy
    let F := (T^x)^3*T^(tA j)*(T^ell)^(tB j)*R^(tG j)
    have hF : 0 ≤ F := by positivity
    have hCoeff : C^(tD j)*T^(η*tD j) ≤ (1+C)*T^η :=
      mul_le_mul (fractional_constant_le_one_add hC (hd j).le (hd1 j))
        (Real.rpow_le_rpow_of_exponent_le hT (by nlinarith [hd1 j])) (by positivity) (by positivity)
    have hEach (i : Fin 5) : F*(gmEnergyTerm T (T^x) (T^(σ*x-2*δ)) R i)^(tD j) ≤ M := by
      have hDom := sublinear_monomial_domination hS hSR (hsub j i)
      have hDom' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hDom (by positivity : 0 ≤ (T^(σ*x-2*δ))^4))
        (by positivity : 0 ≤ T^(16*δ))
      have hm := hMono j i
      rw [show 2-tG j-tD j*gmEnergyR i = 2-(tG j+tD j*gmEnergyR i) by ring] at hm
      exact hm.trans (by dsimp [M]; nlinarith only [hDom'])
    calc _ = F*E^(tD j) := rfl
      _ ≤ F*(C^(tD j)*T^(η*tD j)*∑ i : Fin 5, (gmEnergyTerm T (T^x) (T^(σ*x-2*δ)) R i)^(tD j)) :=
          mul_le_mul_of_nonneg_left hExp hF
      _ = (C^(tD j)*T^(η*tD j))*∑ i : Fin 5, F*(gmEnergyTerm T (T^x) (T^(σ*x-2*δ)) R i)^(tD j) := by
          rw [← mul_sum]; ring
      _ ≤ ((1+C)*T^η)*∑ i : Fin 5, F*(gmEnergyTerm T (T^x) (T^(σ*x-2*δ)) R i)^(tD j) :=
          mul_le_mul_of_nonneg_right hCoeff (sum_nonneg fun i _ =>
            mul_nonneg hF (Real.rpow_nonneg (gmEnergyTerm_nonneg hTp.le (by positivity) (by positivity) hR.le i) _))
      _ ≤ ((1+C)*T^η)*∑ _i : Fin 5, M := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hEach i) (by positivity)
      _ = _ := by norm_num
  calc _ ≤ ∑ _j : Fin m, (1+C)*T^η*(5*M) := sum_le_sum fun j _ => hj j
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [M]; ring

theorem gmTraceEnergy_common_bound {T R E C σ a x δ ell η : ℝ}
    (hT : 1 ≤ T) (hC : 0 ≤ C) (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hSR : T^(3*a*(1-σ)) ≤ R) (hell : 3*a*(1-σ)+(2*σ-1)*x ≤ ell)
    (hm : ∀ j : Fin 3, ∀ i : Fin 5, 0 ≤ gmTraceEnergyMargin σ a x j i)
    (hEnergy : E ≤ C*T^η*fiveTermEnergyExpression T (T^x) (T^(σ*x-2*δ)) R) :
    (∑ j : Fin 3, (T^x)^3*T^(gmTraceA j)*(T^ell)^(gmTraceB j)*
      R^(gmTraceG j)*E^(gmTraceD j)) ≤
      15*(1+C)*T^η*(T^(16*δ)*(T^(3*a*(1-σ)))^(1/4:ℝ)*
        R^(7/4:ℝ)*(T^(σ*x-2*δ))^4) := by
  have hR : 0 < R := (by positivity : 0 < T^(3*a*(1-σ))).trans_le hSR
  have h := traceEnergy_common_bound_general (gap := 1/4) gmTraceA gmTraceB gmTraceG gmTraceD
    hT hC hE hη hSR (fun j => by fin_cases j <;> norm_num [gmTraceD])
    (fun j => by fin_cases j <;> norm_num [gmTraceD])
    (fun j i => by linarith [gmTraceEnergy_sublinearity j i])
    (fun j i => gmExpandedTerm_budget hT hR hδ j i hell (hm j i)) hEnergy
  convert h using 1; norm_num

end Montgomery.RationalMoment
