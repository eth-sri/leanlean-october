module

public import Mathlib
public import PottsDiscontinuity.BetheAnsatz.Defs

/-!
# Corollary 3.4: normalized Bethe eigenvalue

The inverse parameter is `ε = 1/Δ`.  The normalized `L` and `M` factors below are the
continuous extensions of `L/(-2Δ)` and `M/(-2Δ)`.  In the odd case, the derivative in the
zero-root eigenvalue formula is written in a rational form that is continuous at `ε=0`.
-/

@[expose] public section

open Finset Complex Filter Topology
open scoped BigOperators

namespace PottsDiscontinuity.SixVertex

/-- The rational continuation of the derivative correction in the odd zero-root formula. -/
noncomputable def cor34_derivativeCorrection (ε y : ℝ) : ℝ :=
  2 * ε * (ε * (1 + y.cos) - 2) /
    ((ε * (1 + y.cos) - 2) ^ 2 + ε ^ 2 * y.sin ^ 2)

/-- Continuous normalized regular `L` factor. -/
noncomputable def cor34_normalizedL (ε x : ℝ) : ℂ :=
  (-ε / 2 : ℝ) + (1 - ε : ℝ) *
    BetheAnsatz.z x / (1 - BetheAnsatz.z x)

/-- Continuous normalized regular `M` factor. -/
noncomputable def cor34_normalizedM (ε x : ℝ) : ℂ :=
  (-ε / 2 : ℝ) - (1 - ε : ℝ) /
    (1 - BetheAnsatz.z x)

/-- Regular eigenvalue expression after division by `(-2Δ)^n`. -/
noncomputable def cor34_normalizedRegularEigenvalue {n : ℕ} (ε : ℝ)
    (p : Fin n → ℝ) : ℂ :=
  (∏ j : Fin n, cor34_normalizedL ε (p j)) +
    ∏ j : Fin n, cor34_normalizedM ε (p j)

private theorem cor34_momentum_tendsto {n : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (j : Fin n) :
    Tendsto (fun ε => BetheAnsatz.z (p ε j)) (𝓝 0)
      (𝓝 (BetheAnsatz.z (p 0 j))) := by
  have hz : Continuous fun x  => BetheAnsatz.z x := by
    dsimp [BetheAnsatz.z]
    fun_prop
  exact hz.continuousAt.tendsto.comp ((continuous_apply j).continuousAt.tendsto.comp hp)

/-- The normalized regular `L` factor has the source limit at any nonzero base momentum. -/
theorem cor34_normalizedL_tendsto {n : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (j : Fin n) (hz : BetheAnsatz.z (p 0 j) ≠ 1) :
    Tendsto (fun ε => cor34_normalizedL ε (p ε j)) (𝓝 0)
      (𝓝 (BetheAnsatz.z (p 0 j) / (1 - BetheAnsatz.z (p 0 j)))) := by
  have hZ := cor34_momentum_tendsto hp j
  have hDen : Tendsto (fun ε  => 1 - BetheAnsatz.z _)
      _ _ := tendsto_const_nhds.sub hZ
  have hScale : Tendsto (fun ε  => ((-ε / 2 : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun ε  => ((-ε / 2 : ℝ) : ℂ) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hOneMinus : Tendsto (fun ε  => ((1 - ε : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun ε  => ((1 - ε : ℝ) : ℂ) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hsum := hScale.add (hOneMinus.mul (hZ.div hDen (by grind)))
  simp_all [cor34_normalizedL, div_eq_mul_inv, mul_assoc]

/-- The normalized regular `M` factor has the source limit at any nonzero base momentum. -/
theorem cor34_normalizedM_tendsto {n : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (j : Fin n) (hz : BetheAnsatz.z (p 0 j) ≠ 1) :
    Tendsto (fun ε => cor34_normalizedM ε (p ε j)) (𝓝 0)
      (𝓝 (-1 / (1 - BetheAnsatz.z (p 0 j)))) := by
  have hDen : Tendsto (fun ε  => 1 - BetheAnsatz.z _)
      _ _ := tendsto_const_nhds.sub (cor34_momentum_tendsto hp j)
  have hOne : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝 0) _ := tendsto_const_nhds
  have hScale : Tendsto (fun ε  => ((-ε / 2 : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun ε  => ((-ε / 2 : ℝ) : ℂ) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hOneMinus : Tendsto (fun ε  => ((1 - ε : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun ε  => ((1 - ε : ℝ) : ℂ) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hsub := hScale.sub (hOneMinus.mul (hOne.div hDen (by grind)))
  simp_all [cor34_normalizedM, div_eq_mul_inv]

/-- The normalized regular eigenvalue converges for every continuous momentum family whose
base momenta avoid zero. -/
theorem cor34_normalizedRegularEigenvalue_tendsto {n : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (hz : ∀ j, BetheAnsatz.z (p 0 j) ≠ 1) :
    Tendsto (fun ε => cor34_normalizedRegularEigenvalue ε (p ε)) (𝓝 0)
      (𝓝 ((∏ j : Fin n, BetheAnsatz.z (p 0 j) /
              (1 - BetheAnsatz.z (p 0 j))) +
            ∏ j : Fin n, (-1) / (1 - BetheAnsatz.z (p 0 j)))) := by
  have hL : Tendsto (fun ε => ∏ j : Fin n, cor34_normalizedL ε (p ε j))
      (𝓝 0) (𝓝 (∏ j : Fin n,
        BetheAnsatz.z (p 0 j) / (1 - BetheAnsatz.z (p 0 j)))) := by
    apply tendsto_finsetProd Finset.univ
    simp_all [cor34_normalizedL_tendsto]
  have hM : Tendsto (fun ε => ∏ j : Fin n, cor34_normalizedM ε (p ε j))
      (𝓝 0) (𝓝 (∏ j : Fin n,
        (-1) / (1 - BetheAnsatz.z (p 0 j)))) := by
    apply tendsto_finsetProd Finset.univ
    simp_all [cor34_normalizedM_tendsto]
  have hsum := hL.add hM
  assumption

end PottsDiscontinuity.SixVertex
