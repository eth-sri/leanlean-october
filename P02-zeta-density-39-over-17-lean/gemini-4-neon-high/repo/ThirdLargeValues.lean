module
public import ThirdAbsorption
public import ThirdMonomialBudgets
public import ThirdUpperValues

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

theorem third_lower_large_values {σ a p α δ : ℝ}
    (hw : ThirdWindow σ a p α) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → T^a ≤ N → N ≤ T^α →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) := by
  obtain ⟨A,hA,hc⟩ := finite_cubic_large_value_general MathCollab.Density.comparisonCutoff
    (K:=4) (by norm_num) hδ
  obtain ⟨B,hB,he⟩ := discrete_energy_adjacent_unrestricted hδ
  refine lower_large_values_of_above (by linarith [hw.a_low]) hδ (by positivity : 0 ≤ A*(6+4*B)) ?_
  intro T N t₀ b W hT ht htp hn1 hn hlo hhi hb hloc hsep hlarge hrs
  obtain ⟨L,hnl,hll,hlt,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    third_monomial_budgets hw hδ.le (by linarith) hn hlo hhi
  have hv : 0 < N^σ*T^(-2*δ) := by positivity
  have hcubic := hc T t₀ N L hT hn1 hnl hll hlt b hb W _ hv.le hloc hlarge hsep
  norm_num [adjacentCenteredBudget] at hcubic
  rw [mul_add,mul_add] at hcubic
  have hcubic' : (W.card:ℝ)^3*(N^σ*T^(-2*δ))^6 ≤ A*T^δ*((N*L)^3+
      (N^4*T^2/L)*(W.card:ℝ)*Real.sqrt (W.card:ℝ)+
      N^4*T*Real.sqrt (W.card:ℝ)*Real.sqrt (discreteAdditiveEnergy W:ℝ)+
      N^4*L*(W.card:ℝ)^2+N^4*T*(W.card:ℝ)^((7:ℝ)/4)+
      N^4*L*T^((1:ℝ)/8)*(W.card:ℝ)^((71:ℝ)/40)) := by
    convert hcubic using 1 <;> ring_nf
  exact third_scalar_absorption hn (hn.trans_le hnl) htp hv (by positivity) hrs
    (Real.one_le_rpow ht (by positivity)) (Real.one_le_rpow ht hδ.le) hA.le hB.le
    (Nat.cast_nonneg _) (he T t₀ N (by linarith) hn (hnl.trans hlt) b W _ hb hv hlarge hloc hsep)
    hcubic' h1 h2 h3 h4 h5 h6 h7 h8 h9



theorem third_full_window_large_values {σ a p α δ : ℝ}
    (hw : ThirdWindow σ a p α) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → 2 ≤ N → T^a ≤ N → N ≤ T^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) :=
  full_window_large_values_of_split (third_lower_large_values hw hδ)
    (third_upper_large_values hw hδ hδ')

end Montgomery.RationalMoment
