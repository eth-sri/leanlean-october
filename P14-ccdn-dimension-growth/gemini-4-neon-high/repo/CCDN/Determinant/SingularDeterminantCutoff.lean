/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Analysis.PrimeCutoff
public import CCDN.Determinant.SingularReduction
import CCDN.Determinant.PrimeAggregation
import CCDN.Determinant.SingularDeterminant

@[expose] public section
namespace CCDN
noncomputable section
open Finset Real MvPolynomial

lemma singular_correction_absorb {d p : ℕ} (hd : 0 < d) {L : ℝ}
    (hdL : (d : ℝ) ^ 4 ≤ L) (hpL : L < (p : ℝ)) :
    ((d ^ 2 * (d - 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 * Real.sqrt p := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by nlinarith [sq_nonneg ((d : ℝ) ^ 2 - 1)]
  have hs : (d : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (hpow.trans (hdL.trans hpL.le))
  push_cast
  exact mul_le_mul_of_nonneg_left ((by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ d).trans hs) (sq_nonneg _)

def degreeFourDeterminantError (C : ℝ) : ℝ :=
  Real.log 27 + 2 * mertensError + 2 * primeBlockMass * (C + 1) + 2 * (Real.log 4 + 4)

theorem singular_determinant_log_lower_at_rank {s N : ℕ} (hs : 0 < s)
    (f : MvPolynomial (Fin 2) ℤ) (hd : 0 < f.totalDegree)
    (g : Fin N → MvPolynomial (Fin 2) ℤ) (z : Fin s → Fin 2 → ℤ)
    (hz : ∀ i, eval (z i) f = 0)
    (hrows : LinearIndependent ℚ
      ((Matrix.of fun i k => eval (z i) (g k)).map ((↑) : ℤ → ℚ)).row)
    {C : ℝ} (hC : 0 ≤ C) (B : Finset ℕ)
    (hf : ∀ p ∈ ((Ioc 0 s).filter Nat.Prime) \ B,
      stepanovThreshold (f.totalDegree : ℝ) < (p : ℝ) →
      Irreducible (map (Int.castRingHom (ZMod p)) f))
    (hupper : ∀ p ∈ ((Ioc 0 s).filter Nat.Prime) \ B,
      stepanovThreshold (f.totalDegree : ℝ) < (p : ℝ) →
      (Nat.card (PlaneResidue f p) : ℝ) ≤ p + C * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p) :
    (s : ℝ) ^ 2 / 2 * (Real.log s - 4 * Real.log f.totalDegree -
      (∑ p ∈ B, Real.log p / p) - degreeFourDeterminantError C) ≤
      Real.log (Int.Matrix.minorGcd (Matrix.of fun i k => eval (z i) (g k))) := by
  have hd1 : (1 : ℝ) ≤ f.totalDegree := by exact_mod_cast hd
  have hd4 : (f.totalDegree : ℝ) ≤ (f.totalDegree : ℝ) ^ 4 := by nlinarith [sq_nonneg ((f.totalDegree : ℝ) ^ 2 - 1)]
  have hdL : (f.totalDegree : ℝ) ^ 4 ≤ stepanovThreshold (f.totalDegree : ℝ) :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  let m : ℕ → ℝ := fun p => (Nat.card (PlaneResidue f p) + f.totalDegree ^ 2 * (f.totalDegree - 1) : ℕ)
  have hlocal (p : ℕ) (hp : p ∈ ((Ioc 0 ⌊(s : ℝ)⌋₊).filter Nat.Prime) \ B)
      (hpL : stepanovThreshold (f.totalDegree : ℝ) < (p : ℝ)) :
      0 < m p ∧ ∃ e : ℕ, (s : ℝ) ^ 2 / 2 / m p - s ≤ e ∧
        (p : ℤ) ^ e ∣ Int.Matrix.minorGcd (Matrix.of fun i k => eval (z i) (g k)) := by
    have : Fact p.Prime := ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2⟩
    obtain ⟨hm, e, he, hdiv⟩ := singular_reduction_minorGcd_card_bound hs f g z hz
      (hf p (by simpa only [Nat.floor_natCast] using hp) hpL)
      (by exact_mod_cast hd4.trans_lt (hdL.trans_lt hpL))
    exact ⟨by dsimp only [m]; exact_mod_cast hm, e, by rwa [div_div], hdiv⟩
  have h := determinant_log_lower_of_local_divisors (x := (s : ℝ)) (by exact_mod_cast hs) hd hdL
    (by linarith : 0 ≤ C + 1) (by positivity : 0 ≤ (s : ℝ) ^ 2 / 2) (Nat.cast_nonneg s) B ∅ (empty_subset B)
    (by simp) 0 m (one_pos.trans_le (Int.Matrix.one_le_minorGcd hrows))
    (fun p hp hpL => (hlocal p hp hpL).1)
    (fun p hp hpL => by
      have := singular_correction_absorb hd hdL hpL
      have := hupper p (by simpa only [Nat.floor_natCast] using hp) hpL
      dsimp only [m]; rw [Nat.cast_add]; nlinarith)
    (fun p hp hpL => (hlocal p hp hpL).2) (by simp)
  rw [sum_empty, add_zero, stepanovThreshold, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  dsimp only [degreeFourDeterminantError]; linarith

end
end CCDN
