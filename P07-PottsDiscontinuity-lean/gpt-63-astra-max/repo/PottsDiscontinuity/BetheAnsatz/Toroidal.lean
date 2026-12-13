module

public import PottsDiscontinuity.BetheAnsatz.Amplitude

@[expose] public section

namespace PottsDiscontinuity.BetheAnsatz

open Finset Complex Matrix SixVertex Bethe
open scoped Classical

/-!
# Cyclic permutation of the coordinate Bethe amplitudes

Companion paper, Lemma `lem:ratios`, equation (11). The cyclic permutation is
`finRotate`: it sends the last index to zero and each other index to its successor.
-/

private theorem pair_product_succ (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℂ) :
    ∏ i, ∏ j ∈ Ioi i, f i j =
      (∏ j : Fin n, f 0 j.succ) * (∏ i : Fin n, ∏ j ∈ Ioi i, f i.succ j.succ) := by
  rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  congr 1
  exact Finset.prod_congr rfl fun i _ => Fin.prod_Ioi_succ (f i.succ) i

private theorem pair_product_last (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℂ) :
    ∏ i, ∏ j ∈ Ioi i, f i j =
      (∏ i : Fin n, ∏ j ∈ Ioi i, f i.castSucc j.castSucc) *
        (∏ i : Fin n, f i.castSucc (Fin.last n)) := by
  have hi : ∀ i : Fin n, ∏ j ∈ Ioi i.castSucc, f i.castSucc j =
      (∏ j ∈ Ioi i, f i.castSucc j.castSucc) * f i.castSucc (Fin.last n) := by
    intro i
    rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_last, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
    rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  have hl : Ioi (Fin.last n) = ∅ := by
    ext j
    simpa using not_lt_of_ge (Fin.le_last j)
  rw [Fin.prod_univ_castSucc]
  simp [hl, Finset.prod_empty, mul_one]
  simp_rw [hi]
  exact Finset.prod_mul_distrib

/-- Moving the first index to the end reverses exactly its pair factors. -/
theorem pair_product_rotate (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℂ) :
    (∏ i, ∏ j ∈ Ioi i, f (finRotate (n + 1) i) (finRotate (n + 1) j)) *
      (∏ j : Fin n, f 0 j.succ) =
      (∏ i, ∏ j ∈ Ioi i, f i j) * (∏ j : Fin n, f j.succ 0) := by
  have hr : ∀ i : Fin n, finRotate (n + 1) i.castSucc = i.succ := fun i =>
    finRotate_of_lt i.isLt
  rw [pair_product_last, pair_product_succ]
  simp_rw [hr, finRotate_last]
  ring

/-- Cyclic amplitude relation before imposing BE. The phase sum is over all root labels. -/
theorem amplitude_rotate_phase {n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    amplitude Δ p (σ * finRotate (n + 1)) =
      (-1) ^ n * Complex.exp (I * (∑ k, Bethe.theta Δ (p (σ 0)) (p k))) *
        amplitude Δ p σ := by
  let f := fun i j =>
    z (p (σ i)) * scattering Δ (p (σ i)) (p (σ j))
  let U := ∏ j : Fin n, f 0 j.succ
  let V := ∏ j : Fin n, f j.succ 0
  have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    mul_ne_zero (z_ne_zero _) (scattering_ne_zero hΔ _ _)
  have hs : ∑ j : Fin n, Bethe.theta Δ (p (σ 0)) (p (σ j.succ)) =
      ∑ k, Bethe.theta Δ (p (σ 0)) (p k) := by
    calc
      _ = ∑ j : Fin (n + 1), Bethe.theta Δ (p (σ 0)) (p (σ j)) := by
        rw [Fin.sum_univ_succ, Bethe.theta_self, zero_add]
      _ = _ := Equiv.sum_comp σ (fun k => Bethe.theta Δ (p (σ 0)) (p k))
  have he : Complex.exp (I * (∑ k, Bethe.theta Δ (p (σ 0)) (p k))) = V / U := by
    rw [← hs]
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    simp_rw [exp_I_theta_eq_scattering hΔ]
    rw [Finset.prod_div_distrib]
  have hsign : Equiv.Perm.sign (σ * finRotate (n + 1)) =
      Equiv.Perm.sign σ * (-1 : ℂ) ^ n := by
    simp [Equiv.Perm.sign_mul]
  have hcross : amplitude Δ p (σ * finRotate (n + 1)) * U =
      (-1) ^ n * amplitude Δ p σ * V := by
    unfold amplitude
    rw [hsign]
    change ((Equiv.Perm.sign σ * (-1) ^ n) *
      (∏ i, ∏ j ∈ Ioi i, f (finRotate (n + 1) i) (finRotate (n + 1) j))) * U =
      _
    linear_combination (Equiv.Perm.sign σ * (-1) ^ n) * pair_product_rotate n f
  grind

/-- The cyclic amplitude relation from BE, valid also for one particle. -/
theorem amplitude_rotate {N n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N Δ p)
    (σ : Equiv.Perm (Fin (n + 1))) :
    amplitude Δ p (σ * finRotate (n + 1)) =
      (z (p (σ 0)) ^ N)⁻¹ * amplitude Δ p σ := by
  have hp : z (p (σ 0)) ^ N = (-1) ^ n *
      Complex.exp (-(I * (∑ k, Bethe.theta Δ (p (σ 0)) (p k)))) := by
    calc
      _ = Complex.exp (I * N * p (σ 0)) := by
        rw [z, ← Complex.exp_nat_mul]
        ring
      _ = _ := hBE ..
  have hi := congrArg (fun w : ℂ => w⁻¹) hp
  simp [_root_.mul_inv_rev, Complex.exp_neg, inv_inv] at hi
  have hsign_inv : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by
    rw [← inv_pow]
    norm_num
  rw [hsign_inv] at hi
  have he : (-1) ^ n *
      Complex.exp (I * (∑ k, Bethe.theta Δ (p (σ 0)) (p k))) =
      (z (p (σ 0)) ^ N)⁻¹ := by simpa [mul_comm] using hi.symm
  rw [amplitude_rotate_phase hΔ p σ, he]

/-!
# Toroidal change of variables

Companion paper, Proposition `prop:changeOfVariables`. The test function is allowed to
be complex valued, as required by the later use in Lemma T₀. Positions may be arbitrary
integers. If `x` is increasing, the shifted positions are `(x_last-N,x_0,...,x_penultimate)`.
-/

/-- The predecessor coordinates on the universal cover of the periodic row. -/
def cyclicPredecessorPositions {n : ℕ} (N : ℕ) (x : Fin (n + 1) → ℤ) :
    Fin (n + 1) → ℤ :=
  fun k => x ((finRotate (n + 1)).symm k) - if k = 0 then (N : ℤ) else 0

/-- Permuting momenta cyclically is the inverse permutation of the coordinates. -/
theorem planeWave_rotate {n : ℕ} (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℤ) :
    planeWave p (σ * finRotate (n + 1)) x =
      planeWave p σ (fun k => x ((finRotate (n + 1)).symm k)) := by
  unfold planeWave
  simpa [Equiv.Perm.mul_apply, Equiv.symm_apply_apply] using
    (Equiv.prod_comp (finRotate (n + 1)) (fun k =>
      Complex.exp (I * p (σ k) * x ((finRotate (n + 1)).symm k))))

/-- The wraparound coordinate contributes precisely the inverse Bethe boundary phase. -/
theorem planeWave_cyclicPredecessorPositions {n : ℕ} (N : ℕ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℤ) :
    planeWave p σ (cyclicPredecessorPositions N x) =
      planeWave p (σ * finRotate (n + 1)) x * (z (p (σ 0)) ^ N)⁻¹ := by
  have hp : (z (p (σ 0)) ^ N)⁻¹ = Complex.exp (-(I * N * p (σ 0))) := by
    rw [z, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    ring
  have h : ∀ k, Complex.exp (I * p (σ k) * cyclicPredecessorPositions N x k) =
      Complex.exp (I * p (σ k) * x ((finRotate (n + 1)).symm k)) *
        (if k = 0 then (z (p (σ 0)) ^ N)⁻¹ else 1) := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp [cyclicPredecessorPositions, ↓reduceIte, hp]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [cyclicPredecessorPositions, hk]
  rw [planeWave, planeWave_rotate]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', mem_univ, ↓reduceIte]
  rfl

/-- The amplitude and plane-wave boundary phases cancel exactly. -/
theorem amplitude_planeWave_rotate {N n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N Δ p)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℤ) :
    amplitude Δ p (σ * finRotate (n + 1)) * planeWave p (σ * finRotate (n + 1)) x =
      amplitude Δ p σ * planeWave p σ (cyclicPredecessorPositions N x) := by
  rw [amplitude_rotate hΔ p hBE σ, planeWave_cyclicPredecessorPositions]
  ring

/-- Proposition `prop:changeOfVariables`, with the complex codomain used in Lemma T₀. -/
theorem toroidal_change_of_variables {N n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N Δ p)
    (x : Fin (n + 1) → ℤ) (f : Equiv.Perm (Fin (n + 1)) → ℂ) :
    ∑ σ, amplitude Δ p σ * f σ * planeWave p σ x =
      ∑ σ, amplitude Δ p σ * f (σ * finRotate (n + 1)) *
        planeWave p σ (cyclicPredecessorPositions N x) := by
  calc
    _ = ∑ σ, amplitude Δ p (σ * finRotate (n + 1)) * f (σ * finRotate (n + 1)) *
        planeWave p (σ * finRotate (n + 1)) x :=
      (Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1))) _).symm
    _ = _ := by
      grind [amplitude_planeWave_rotate]

end PottsDiscontinuity.BetheAnsatz
