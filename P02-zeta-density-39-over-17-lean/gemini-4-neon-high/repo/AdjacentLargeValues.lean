module
public import AdjacentAbsorption
public import AdjacentMonomialBudgets
public import AdjacentUpperValues

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

theorem adjacent_lower_large_values {σ a p α δ : ℝ}
    (hw : AdjacentWindow σ a p α) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → T^a ≤ N → N ≤ T^α →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) := by
  obtain ⟨A,hA,hc⟩ := finite_cubic_large_value_bound MathCollab.Density.comparisonCutoff
    (K:=4) (by norm_num) hδ
  obtain ⟨B,hB,he⟩ := discrete_energy_adjacent_unrestricted hδ
  refine lower_large_values_of_above (by linarith [hw.a_low]) hδ (by positivity : 0 ≤ A*(4+4*B)) ?_
  intro T N t₀ b W hT ht htp hn1 hn hlo hhi hb hloc hsep hlarge hrs
  let L := twoTermAmplifier T N σ p
  obtain ⟨hnl,hll,hlt,hs,hen⟩ := adjacent_amplifier_budgets hw ht hn hlo hhi
  have hv : 0 < N^σ*T^(-2*δ) := by positivity
  have hrange : T^(((4:ℝ)+1)/(2*4+1)) ≤ (W.card:ℝ) := by norm_num; exact hs.trans hrs
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := adjacent_monomial_budgets hw hδ.le ht hn hlo hhi
  exact adjacent_scalar_absorption hn (hn.trans_le hnl) htp hv (by positivity) hrs
    (Real.one_le_rpow ht (by positivity)) (Real.one_le_rpow ht hδ.le) hA.le hB.le
    (Nat.cast_nonneg _) (he T t₀ N (by linarith) hn (hnl.trans hlt) b W _ hb hv hlarge hloc hsep)
    (hc T t₀ N L hT hn1 hnl hll hlt b hb W _ hv.le hrange (hen.trans hrs) hloc hlarge hsep)
    h1 h2 h3 h4 h5 h6 h7



theorem adjacent_full_window_large_values {σ a p α δ : ℝ}
    (hw : AdjacentWindow σ a p α) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → 2 ≤ N → T^a ≤ N → N ≤ T^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) :=
  full_window_large_values_of_split (adjacent_lower_large_values hw hδ)
    (adjacent_upper_large_values hw hδ hδ')

end Montgomery.RationalMoment
