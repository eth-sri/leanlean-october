/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.FilteredDeterminant
import CCDN.Determinant.HypersurfaceHilbert

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def hypersurfaceMultiplicityExponent (n μ s : ℕ) : ℕ :=
  Finset.univ.sum fun k : Fin s => s - μ * (n + k.val).choose n

lemma sum_cumulative_binomial (n K : ℕ) :
    (∑ k ∈ Finset.range K, (n + k).choose n) = (n + K).choose (n + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, show n + (K + 1) = (n + K) + 1 by omega, Nat.choose_succ_succ']; omega

theorem hypersurfaceMultiplicityExponent_cutoff (n s K : ℕ) {μ : ℕ} (hμ : 0 < μ) :
    s * K ≤ hypersurfaceMultiplicityExponent (n + 1) μ s +
      μ * (n + 1 + K).choose (n + 2) := by
  have hsum := Finset.sum_le_sum (s := Finset.range K) (f := fun _ => s)
    (g := fun k => (s - μ * (n + 1 + k).choose (n + 1)) + μ * (n + 1 + k).choose (n + 1)) (fun _ _ => by omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cumulative_binomial] at hsum
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hdef : (∑ k ∈ Finset.range K, (s - μ * (n + 1 + k).choose (n + 1))) ≤
      hypersurfaceMultiplicityExponent (n + 1) μ s := by
    unfold hypersurfaceMultiplicityExponent
    rw [Fin.sum_univ_eq_sum_range (fun k => s - μ * (n + 1 + k).choose (n + 1))]
    by_cases hK : K ≤ s
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hK)
    · refine le_of_eq (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
      have hs : s ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
      have h := Nat.choose_le_choose k (show 1 + k ≤ n + 1 + k by omega)
      rw [Nat.add_comm 1 k, Nat.choose_succ_self_right] at h
      have hc : k + 1 ≤ μ * (n + 1 + k).choose (n + 1) := by
        rw [Nat.choose_symm_add (a := n + 1)]; exact h.trans (Nat.le_mul_of_pos_left _ hμ)
      omega
  nlinarith

theorem hypersurface_pow_dvd_det_mod {p n μ s : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 2)) ℤ)
    (hf : map (Int.castRingHom (ZMod p)) f ∈ idealOfVars (Fin (n + 2)) (ZMod p) ^ μ)
    (hμ : homogeneousComponent μ (map (Int.castRingHom (ZMod p)) f) ≠ 0)
    (x : Fin s → Fin (n + 2) → ℤ) (hx : ∀ i j, (p : ℤ) ∣ x i j)
    (hfx : ∀ i, (p : ℤ) ^ hypersurfaceMultiplicityExponent (n + 1) μ s ∣ eval (x i) f)
    (F : Fin s → MvPolynomial (Fin (n + 2)) ℤ) :
    (p : ℤ) ^ hypersurfaceMultiplicityExponent (n + 1) μ s ∣
      (Matrix.of fun i j => eval (x i) (F j)).det :=
  origin_filtration_pow_dvd_det_mod f x hx (Finset.sum_le_sum fun k _ => by
    have h := originLayer_cumulative_le _ hf hμ k.val
    rw [show n + k.val + 1 = n + 1 + k.val by omega] at h
    exact Nat.sub_le_sub_left h s) hfx F

end
end CCDN
