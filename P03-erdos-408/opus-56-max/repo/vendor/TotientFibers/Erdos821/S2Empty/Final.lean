module

public import Erdos821.S2Empty.BoundaryBound
public import Erdos821.S2.AnalyticParametersTasks

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Empty

open Erdos821.Blueprint.Graph

theorem EmptyBoundaryMassTask_proof : Erdos821.S2Core.EmptyBoundaryMassTask := by
  intro F J
  let M : ℕ := J + F.ell
  rcases Filter.eventually_atTop.1 (eventually_big_deficit_budget F M) with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  intro x hx P hP m A
  let e : ℝ := (N x + 1) / Real.exp (L x ^ F.c)
  rcases hx₀ x hx with ⟨hL, hT, hTle, hN, hdecay, hbudgetRaw⟩
  have hBigCard : Fintype.card P.BigGroup ≤ F.C₀ * T x := by
    rw [show Fintype.card P.BigGroup = P.bigGroups.card by
        unfold PrimeGroups.BigGroup PrimeGroups.bigGroups
        exact Fintype.card_of_subtype
          (Finset.univ.filter (fun g => P.big g = true))
          (by simp)]
    exact hP.2.2.2.1
  exact initial_boundary_mass_le_two_of_budget F P J m (N x) A e
    (by
        dsimp [e]
        calc
          _ ≤ _ :=
            div_le_div_of_nonneg_right hN (Real.exp_pos _).le
          _ ≤ _ :=
            div_le_div_of_nonneg_right (show 5 * L x ≤ 5 * L x ^ 2 by nlinarith) (Real.exp_pos _).le
          _ = _ := by
            rw [div_eq_mul_inv, Real.exp_neg]
          _ ≤ _ := le_of_lt hdecay) (by
        calc
          _ ≤ (J + F.ell) * (F.C₀ * T x) * e := by
            gcongr
          _ = (J + F.ell) * F.C₀ * T x *
              (N x + 1) / Real.exp (L x ^ F.c) := by
            ring
          _ ≤ 1 / 2 := by
            grind) (by
        intro g
        exact lt_of_lt_of_le F.vMin_pos (hP.2.2.2.2.1 g).1) (by
        intro g p
        have h := baseline_prime_floor_of_admissible F P x hP g p
        omega)
