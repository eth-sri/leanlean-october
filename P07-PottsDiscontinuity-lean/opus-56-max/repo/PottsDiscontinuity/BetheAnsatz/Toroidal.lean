module

public import PottsDiscontinuity.BetheAnsatz.Cyclic
public import PottsDiscontinuity.BetheAnsatz.OneParticle

/-!
# Toroidal change of variables

Companion paper, Proposition `prop:changeOfVariables`. The test function is allowed to
be complex valued, as required by the later use in Lemma T₀. Positions may be arbitrary
integers. If `x` is increasing, the shifted positions are `(x_last-N,x_0,...,x_penultimate)`.
-/

@[expose] public section

open Finset Complex

namespace PottsDiscontinuity.BetheAnsatz

/-- The predecessor coordinates on the universal cover of the periodic row. -/
def cyclicPredecessorPositions {n : ℕ} (N : ℕ) (x : Fin (n + 1) → ℤ) :
    Fin (n + 1) → ℤ :=
  fun k => x ((finRotate _).symm k) - if k = 0 then (N : ℤ) else 0

/-- Permuting momenta cyclically is the inverse permutation of the coordinates. -/
theorem planeWave_rotate {n : ℕ} (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℤ) :
    planeWave p (σ * finRotate (n + 1)) x =
      planeWave p σ fun k => x ((finRotate (n + 1)).symm k) := by
  unfold planeWave
  simpa  using
    (Equiv.prod_comp (finRotate _) fun k =>
      Complex.exp (I * (p _) * (x ((finRotate _).symm k))))

/-- The wraparound coordinate contributes precisely the inverse Bethe boundary phase. -/
theorem planeWave_cyclicPredecessorPositions {n : ℕ} (N : ℕ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℤ) :
    planeWave p σ (cyclicPredecessorPositions N x) =
      planeWave p (σ * finRotate (n + 1)) x * (z (p (σ 0)) ^ N)⁻¹ := by
  classical
  have hp : (z (p (σ 0)) ^ N)⁻¹ = Complex.exp (-(I * N * (p (σ 0)))) := by
    rw [z, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    ring
  have h : ∀ k, Complex.exp (I * (p (σ k)) * (cyclicPredecessorPositions N x k)) =
      Complex.exp (I * (p (σ k)) * (x ((finRotate _).symm k))) *
        (if k = 0 then (z (p (σ 0)) ^ N)⁻¹ else 1) := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp  [cyclicPredecessorPositions, hp]
      rw [← Complex.exp_add]
      ring
    grind [cyclicPredecessorPositions]
  rw [planeWave, planeWave_rotate]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', mem_univ]
  rfl

/-- The amplitude and plane-wave boundary phases cancel exactly. -/
theorem amplitude_planeWave_rotate {N n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N Δ p)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℤ) :
    amplitude Δ p (σ * finRotate (n + 1)) * planeWave p (σ * finRotate (n + 1)) x =
      amplitude Δ p σ * planeWave p σ (cyclicPredecessorPositions N x) := by
  grind [amplitude_rotate, planeWave_cyclicPredecessorPositions]

/-- Proposition `prop:changeOfVariables`, with the complex codomain used in Lemma T₀. -/
theorem toroidal_change_of_variables {N n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N Δ p)
    (x : Fin (n + 1) → ℤ) (f : Equiv.Perm (Fin (n + 1)) → ℂ) :
    (∑ σ, amplitude Δ p σ * f σ * planeWave p σ x) =
      ∑ σ, amplitude Δ p σ * f (σ * finRotate (n + 1)) *
        planeWave p σ (cyclicPredecessorPositions N x) := by
  calc
    _ = ∑ σ, amplitude Δ p (σ * finRotate _) * f (σ * finRotate _) *
        planeWave p (σ * finRotate _) x :=
      (Equiv.sum_comp (Equiv.mulRight _) _).symm
    _ = _ := by
      grind [amplitude_planeWave_rotate]

end PottsDiscontinuity.BetheAnsatz
