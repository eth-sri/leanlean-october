module

public import PottsDiscontinuity.Bethe.RatioProducts
public import PottsDiscontinuity.BetheAnsatz.GapTransfer
public import PottsDiscontinuity.BetheAnsatz.NonconstantWords

/-!
# The non-degenerate coordinate Bethe Ansatz

The full transfer action is the finite gap sum. Its word encoding and pairwise
cancellation leave the two constant words, giving the regular eigenvalue.
-/

@[expose] public section

open Finset Complex Matrix Classical

namespace PottsDiscontinuity.BetheAnsatz

/-- The all-M coefficient is independent of the permutation. -/
theorem wordCoefficient_false {n : ℕ} (c : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordCoefficient c p σ (fun _ => false) = ∏ j, M c (z (p j)) := by
  simpa  [wordCoefficient, Bool.false_eq_true] using
    Equiv.prod_comp σ fun j => M c (z _)

/-- The all-L coefficient is independent of the permutation. -/
theorem wordCoefficient_true {n : ℕ} (c : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordCoefficient c p σ (fun _ => true) = ∏ j, L c (z (p j)) := by
  simpa  [wordCoefficient] using
    Equiv.prod_comp (σ * finRotate (n + 1)) fun j => L c (z _)

/-- The all-M phase is the ordinary plane wave. -/
theorem wordPhase_false {N n : ℕ} (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordPhase (N := N) x p σ (fun _ => false) = planeWave p σ x := by
  rfl

/-- The all-L phase is the plane wave at the lifted predecessor coordinates. -/
theorem wordPhase_true {N n : ℕ} (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordPhase (N := N) x p σ (fun _ => true) =
      planeWave p σ (cyclicPredecessorPositions N x) := by
  rfl

/-- Contribution of the constant M word. -/
theorem sum_wordTerm_false {N n : ℕ} (c : ℝ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) :
    (∑ σ, wordTerm (N := N) c x p σ (fun _ => false)) =
      (∏ j, M c (z (p j))) * coordinateWave (anisotropy c) p x := by
  grind [wordTerm, wordCoefficient_false, wordPhase_false, coordinateWave, Finset.mul_sum]

/-- Contribution of the constant L word, using the toroidal Bethe relation. -/
theorem sum_wordTerm_true {N n : ℕ} {c : ℝ} (hc : 2 < c) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N (anisotropy c) p) :
    (∑ σ, wordTerm (N := N) c x p σ (fun _ => true)) =
      (∏ j, L c (z (p j))) * coordinateWave (anisotropy c) p x := by
  rw [coordinateWave_cyclicPredecessor (anisotropy_lt_neg_one hc) p hBE x]
  grind [wordTerm, wordCoefficient_true, wordPhase_true, coordinateWave, Finset.mul_sum]

/-- The regular eigenvalue identity for the finite cyclic gap expression, n≥2. -/
theorem sum_amplitude_cyclicGapSum_regular {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (x : Fin (n + 2) → ℤ) (hx : StrictMono x)
    (hspan : x (Fin.last (n + 1)) - x 0 < N)
    (p : Fin (n + 2) → ℝ) (hp : ∀ j, z (p j) ≠ 1)
    (hBE : BetheEquations N (anisotropy c) p) :
    (∑ σ, amplitude (anisotropy c) p σ * cyclicGapSum c N x p σ) =
      eigenvalueRegular c p * coordinateWave (anisotropy c) p x := by
  simp_rw [cyclicGapSum_eq_sum_words c x p _ hx hspan hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc]
  change (∑ w, ∑ σ, wordTerm  c x p σ w) = _
  simp_all [sum_wordTerms_eq_constant_words, sum_wordTerm_true, sum_wordTerm_false, eigenvalueRegular, add_mul]

/-- Theorem 3.1, non-degenerate branch for n≥2, on the actual full complex matrix.
Distinctness and the half-filling bound are not needed for this identity. -/
theorem betheAnsatz_regular {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (p : Fin (n + 2) → ℝ) (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi)
    (hp0 : ∀ j, p j ≠ 0) (hBE : BetheEquations N (anisotropy c) p) :
    (SixVertex.transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ betheVector (anisotropy c) p =
      eigenvalueRegular c p • betheVector (anisotropy c) p := by
  funext x
  by_cases hx : x.card = n + 2
  · let s : SixVertex.State N _ := ⟨x, hx⟩
    have ht := transfer_betheVector_eq_cyclicGapSum c (anisotropy_lt_neg_one hc) p hBE s
    rw [sum_amplitude_cyclicGapSum_regular hc _ (positions_strictMono s)
      (positions_span_lt s) p (by grind [z_ne_one]) hBE] at ht
    change ((SixVertex.transferMatrix N c).map _ *ᵥ
      extendByZero _) s.1 =
      eigenvalueRegular c p * extendByZero _ s.1
    rwa [extendByZero_coe]
  rw [complex_transfer_mulVec_supported c _ _
    (by grind [betheVector_eq_zero]) x hx]
  simp_all [betheVector_eq_zero]

end PottsDiscontinuity.BetheAnsatz
