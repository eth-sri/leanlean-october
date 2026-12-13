module

public import HypoellipticAleksandrov.Statements.KineticAleksandrovAutonomousLocalised

/-!
# Hölder continuity for autonomous coefficients (d = 1)

Companion paper, Corollary 9.10. The Hörmander hypoellipticity theorem is supplied by the
`hormander` package and classical Dirichlet solvability (Lieberman, Theorem 5.14) is proved
in this library, so the statement carries no extra hypotheses.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Autonomous
open Set MeasureTheory Holder
open scoped MatrixOrder

/-- Companion paper, Corollary 9.10. -/
theorem kinetic_holder_autonomous
    lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ alpha C : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧
      ∀ a,
        Measurable (Function.uncurry a) →
        (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ Omega, IsOpen Omega →
      ∀ u,
        (∃ M, ∀ P ∈ Omega, |u P| ≤ M) →
        Parabolic.IsKineticC112On u Omega →
        (∀ᵐ P ∂(volume.restrict Omega), autonomousScalarOperator a u P = 0) →
      ∀ K, K ⊆ Omega → IsCompact K →
      ∀ R₀, 0 < R₀ →
        (∀ P ∈ K, closure (backwardCylinder P (2 * R₀)) ⊆ Omega) →
      ∀ P ∈ K, ∀ P' ∈ K,
        |u P - u P'| ≤ C * oscillationOn u (holderNeighbourhood R₀ K) *
          (quasiDistance P P' / R₀) ^ alpha := by
  obtain ⟨M, -, hest⟩ := kinetic_aleksandrov_autonomous_localised lam Lam 6 hlam hLam (by
    have hc := (criticalP_bounds ⟨Lam / lam, (le_div_iff₀ hlam).2 (by simpa using hLam)⟩).2
    change 1 + bellmanAdjointExponent _ _ < 4 at hc
    linarith only [hc])
  obtain ⟨α, C, hα, h1, h⟩ := kinetic_holder_of_aleksandrov_aux
    1 (by norm_num) lam Lam 6 M hlam hLam (by norm_num)
  refine ⟨α, C, hα, h1, ?_⟩
  intro a ha hb O hO u hu hj he
  have hl := Filter.Eventually.of_forall (f := ae volume) fun P => (autonomous_lift_elliptic hb P).1
  have hh := Filter.Eventually.of_forall (f := ae volume) fun P => (autonomous_lift_elliptic hb P).2
  apply h _ (autonomous_lift_measurable ha) (autonomous_lift_symm a) hl hh O hO u hu
  apply admissible_of_localised hO hj _ hlam hLam (autonomous_lift_measurable ha) hl hh
  · intro P R hR
    simpa only [backwardOperator_autonomous, show 4 * ((1 : ℕ) : ℝ) + 2 = 6 by norm_num] using hest P R hR a ha hb
  · simpa only [backwardOperator_autonomous] using he

end HypoellipticAleksandrov.KineticAleksandrov
