module
public import TwoTermAbsorption
public import AdjacentUpperValues

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

/-- The proved energy theorem and actual signed finite cubic bound imply the
large-value count uniformly over every real length in the lower window. -/
theorem two_term_lower_large_values {σ a p α δ : ℝ}
    (hw : TwoTermWindow σ a p α) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → T^a ≤ N → N ≤ T^α →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) := by
  obtain ⟨A,hA,hc⟩ := finite_cubic_large_value_bound MathCollab.Density.comparisonCutoff
    (K:=2) (by norm_num) hδ
  obtain ⟨B,hB,he⟩ := discrete_additive_energy_two_term (K:=2) (by norm_num) hδ
  refine lower_large_values_of_above (by linarith [hw.a_low]) hδ (by positivity : 0 ≤ A*(4+2*B)) ?_
  intro T N t₀ b W hT ht htp hn1 hn hlo hhi hb hloc hsep hlarge hrs
  let L := twoTermAmplifier T N σ p
  obtain ⟨hnl,hll,hlt,hs,hen⟩ := two_term_amplifier_budgets hw ht hn hlo hhi
  have hv : 0 < N^σ*T^(-2*δ) := by positivity
  have hrange : T^(((2:ℝ)+1)/(2*2+1)) ≤ (W.card:ℝ) := by norm_num; exact hs.trans hrs
  have hlen : (T/L)^2 ≤ (W.card:ℝ) :=
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left htp.le hn hnl) 2).trans (hen.trans hrs)
  obtain ⟨h1,h2,h3,h4,h5⟩ := two_term_monomial_budgets hw hδ.le ht hn hlo hhi
  exact two_term_scalar_absorption hn (hn.trans_le hnl) htp hv (by positivity) hrs
    (Real.one_le_rpow ht (by positivity)) (Real.one_le_rpow ht hδ.le) hA.le hB.le
    (Nat.cast_nonneg _) (he T t₀ N (by linarith) hn (hnl.trans hlt) b W _ hrange (hen.trans hrs) hb hv hlarge hloc hsep)
    (hc T t₀ N L hT hn1 hnl hll hlt b hb W _ hv.le hrange hlen hloc hlarge hsep)
    h1 h2 h3 h4 h5


theorem two_term_upper_large_values {σ a p α δ : ℝ}
    (hw : TwoTermWindow σ a p α) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ H → 2 ≤ N → H^α ≤ N → N ≤ H^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+H) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*H^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*H^(p+18*δ) :=
  rational_upper_large_values hw.sigma_low hw.sigma_high hw.a_high hw.p_identity hw.mean_identity hδ hδ'

theorem two_term_full_window_large_values {σ a p α δ : ℝ}
    (hw : TwoTermWindow σ a p α) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      2 ≤ T → 2 ≤ N → T^a ≤ N → N ≤ T^(3*a/2+δ) →
      (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+T) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(p+18*δ) :=
  full_window_large_values_of_split (two_term_lower_large_values hw hδ)
    (two_term_upper_large_values hw hδ hδ')

end Montgomery.RationalMoment
