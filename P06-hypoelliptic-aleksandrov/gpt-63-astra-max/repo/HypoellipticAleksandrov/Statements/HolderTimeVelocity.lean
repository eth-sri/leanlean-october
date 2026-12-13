module

public import HypoellipticAleksandrov.Statements.KineticAleksandrovTimeVelocityLocalised

/-!
# Hölder continuity for time–velocity coefficients

Companion paper, Corollary 9.9. The Hörmander hypoellipticity theorem is supplied by the
`hormander` package and classical Dirichlet solvability (Lieberman, Theorem 5.14) is proved
in this library, so the statement carries no extra hypotheses.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory Holder
open scoped MatrixOrder

/-- Companion paper, Corollary 9.9. -/
theorem kinetic_holder_timeVelocity
    d (hd : 1 ≤ d) lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ alpha C : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧
      ∀ A : CoefficientField d,
        IsBorelCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticityAE lam A → HasUpperEllipticityAE Lam A →
      ∀ Omega, IsOpen Omega →
      ∀ u,
        (∃ M, ∀ P ∈ Omega, |u P| ≤ M) →
        Parabolic.IsKineticC112On u Omega →
        (∀ᵐ P ∂(volume.restrict Omega),
          backwardOperatorOfTimeVelocityCoefficient A u P = 0) →
      ∀ K, K ⊆ Omega → IsCompact K →
      ∀ R₀, 0 < R₀ →
        (∀ P ∈ K, closure (backwardCylinder P (2 * R₀)) ⊆ Omega) →
      ∀ P ∈ K, ∀ P' ∈ K,
        |u P - u P'| ≤ C * oscillationOn u (holderNeighbourhood R₀ K) *
          (quasiDistance P P' / R₀) ^ alpha := by
  let p : ℝ := 2 * d + 2
  obtain ⟨M, -, hest⟩ := kinetic_aleksandrov_timeVelocity_localised d hd lam Lam p hlam hLam
    (by dsimp [p]; linarith)
  obtain ⟨α, C, hα, h1, h⟩ := kinetic_holder_of_aleksandrov_aux d hd lam Lam p M hlam hLam
    (by dsimp [p]; linarith)
  refine ⟨α, C, hα, h1, ?_⟩
  intro A ha hs hl hu O hO u hb hj he
  have hm : Measurable (fullKineticCoefficientAt (ofTimeVelocityCoefficient A)) :=
    Measurable.comp ha (continuous_time.measurable.prodMk continuous_velocity.measurable)
  have hlo := borel_timeVelocity_ae_lift (d := d) hl
  have hhi := borel_timeVelocity_ae_lift (d := d) hu
  apply h _ hm (fun P => hs P.time P.velocity) hlo hhi O hO u hb
  exact admissible_of_localised hO hj he hlam hLam hm hlo hhi fun P R hR => hest P R hR A ha hs hl hu

end HypoellipticAleksandrov.KineticAleksandrov
