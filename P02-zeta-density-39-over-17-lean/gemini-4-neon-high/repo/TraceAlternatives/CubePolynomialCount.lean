module
public import DensityEnergyGM.SharpPolynomialCount
public import TraceAlternatives.CubeCountTraceExpansion
public import TraceAlternatives.CubeQuadraticLargeValues

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Finset GuthMaynard.Improvement GuthMaynard.NativeMoment
namespace Montgomery.RationalMoment

theorem cubeTraceExpression_eq_sum (T N L R E : ℝ) :
    N^3*T/L*R^(2/3:ℝ)*E^(1/3:ℝ)+N^3*T^(1/3:ℝ)*R^(2/3:ℝ)*E^(1/3:ℝ) =
    ∑ j : Fin 2, N^3*T^(cubeTraceA j)*L^(cubeTraceB j)*R^(cubeTraceG j)*E^(cubeTraceD j) := by
  conv_rhs => norm_num [Fin.sum_univ_succ,cubeTraceA,cubeTraceB,cubeTraceG,cubeTraceD]
  simp only [Real.rpow_neg_one, div_eq_mul_inv]

theorem cube_polynomial_count_loss {σ a δ : ℝ}
    (hσ : 4/5 ≤ σ) (hσ1 : σ < 1) (ha : 1/2 ≤ a) (ha1 : a < 2/3)
    (hδ : 0 < δ) (hδa : δ ≤ (1-3*a/2)/2)
    (hm : ∀ x : ℝ, a ≤ x → ∀ j : Fin 2, ∀ i : Fin 5, 0 ≤ cubeTraceEnergyMargin σ a x j i) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N : ℝ, 2 ≤ T → T^a ≤ N → N ≤ T^(3*a/2+δ) →
      ∀ b : ℕ → ℂ, (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) → (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∀ t ∈ W, N^σ*T^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
      (W.card:ℝ) ≤ C*T^(3*a*(1-σ)+72*δ) :=
  quarter_gap_polynomial_count_loss cubeTraceA cubeTraceB cubeTraceG cubeTraceD hσ hσ1 ha ha1 hδ hδa
    (by
      obtain ⟨A,hA,hQ⟩ := finite_quadratic_large_value_cube_native δ hδ
      exact ⟨A,hA,fun T t₀ N L hT hN hNL hLs hLT b hb W V hV hW hL hS =>
        (hQ T t₀ N L hT hN hNL hLs hLT b hb W V hV hW hL hS).trans_eq
          (by rw [← cubeTraceExpression_eq_sum]; ring)⟩)
    fun hT1 hC hE hSR hxa hEll he => by
      convert cubeTraceEnergy_common_bound hT1 hC hE hδ.le hδ.le hSR hEll (hm _ hxa) he using 1; norm_num

end Montgomery.RationalMoment
