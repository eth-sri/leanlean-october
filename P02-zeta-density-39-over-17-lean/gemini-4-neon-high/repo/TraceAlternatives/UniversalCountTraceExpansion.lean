module
public import TraceAlternatives.UniversalCountMonomials
public import DensityEnergyGM.SharpCountTraceExpansion

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset
namespace Montgomery.RationalMoment

theorem universalTraceEnergy_common_bound {T R E C σ a x δ ell η : ℝ}
    (hT : 1 ≤ T) (hC : 0 ≤ C) (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hSR : T^(3*a*(1-σ)) ≤ R) (hell : 3*a*(1-σ)+(2*σ-1)*x ≤ ell)
    (hm : ∀ j : Fin 3, ∀ i : Fin 5, 0 ≤ universalTraceEnergyMargin σ a x j i)
    (hEnergy : E ≤ C*T^η*fiveTermEnergyExpression T (T^x) (T^(σ*x-2*δ)) R) :
    (∑ j : Fin 3, (T^x)^3*T^(universalTraceA j)*(T^ell)^(universalTraceB j)*
      R^(universalTraceG j)*E^(universalTraceD j)) ≤
      15*(1+C)*T^η*(T^(16*δ)*(T^(3*a*(1-σ)))^(1/8:ℝ)*
        R^(15/8:ℝ)*(T^(σ*x-2*δ))^4) := by
  have hR : 0 < R := (by positivity : 0 < T^(3*a*(1-σ))).trans_le hSR
  have h := traceEnergy_common_bound_general (gap := 1/8) universalTraceA universalTraceB universalTraceG universalTraceD
    hT hC hE hη hSR (fun j => by fin_cases j <;> norm_num [universalTraceD])
    (fun j => by fin_cases j <;> norm_num [universalTraceD])
    (fun j i => by linarith [universalTraceEnergy_sublinearity j i])
    (fun j i => universalExpandedTerm_budget hT hR hδ j i hell (hm j i)) hEnergy
  convert h using 1; norm_num

end Montgomery.RationalMoment
