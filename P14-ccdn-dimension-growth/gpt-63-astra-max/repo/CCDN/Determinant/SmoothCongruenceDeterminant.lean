/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.HypersurfaceDeterminantRank
public import CCDN.Height.CountingHypotheses
import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeCoordinates
import CCDN.Determinant.HypersurfaceMultiplicityEstimate
import CCDN.Determinant.SmoothProjectiveCongruence

/-!
The global determinant bound with simultaneous smooth congruence
conditions. Bad reductions and local exponents are derived from the equation.

Congruence-refined global hypersurface determinant bounds.
-/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

/-- The higher-dimensional rank-cutoff form of Proposition 3.2.6 for
maximal minors and common-degree homogeneous evaluation columns. -/
private theorem hypersurface_determinant_log_lower_at_rank_congruence {n s N d M : ℕ} (hs : 0 < s)
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    {F : Fin N → MvPolynomial (Fin (n + 3)) ℤ} {z : Fin s → IntPoint (n + 3)}
    (hev : IsIndependentEvaluation f M F z)
    (bad : Finset ℕ)
    (P : Finset ℕ) (hPbad : P ⊆ bad) (hP : ∀ p ∈ P, p.Prime)
    (v : ℕ → ℕ)
    (hcong : ∀ p ∈ P, (p : ℤ) ^ v p ∣
      Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j)))
    (hred : ∀ (p : ℕ) [Fact p.Prime],
      p ∈ ((Ioc 0 ⌊(s : ℝ) ^ (1 / (n + 1 : ℝ))⌋₊).filter Nat.Prime) \ bad →
      stepanovThreshold (d : ℝ) < p →
      HasGoodReduction f p) :
    hypersurfaceRankLowerBound n s d (∑ p ∈ bad, Real.log p / p) +
      (∑ p ∈ P, (v p : ℝ) * Real.log p) ≤
      Real.log (Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j))) := by
  refine hypersurface_log_lower_at_rank_of_local_divisors_congruence hs hd bad P hPbad hP v
    (one_pos.trans_le (Int.Matrix.one_le_minorGcd hev.rows_linearIndependent))
    (fun p hp hcut => ?_) hcong
  have : Fact p.Prime := ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2⟩
  obtain ⟨hf0, hir⟩ := hred p hp hcut
  simpa only [hypersurfaceDeterminantMain_div] using
    projective_hypersurface_minorGcd_dvd f hf hd hf0 hir hcut F hev.isHomogeneous z hev.primitive
      hev.eval_eq_zero

end
end CCDN

namespace CCDN
noncomputable section
open MvPolynomial Finset

abbrev primeCharge (P : Finset ℕ) : ℝ := ∑ p ∈ P, Real.log p / p
abbrev logMod (P : Finset ℕ) : ℝ := ∑ p ∈ P, Real.log p

lemma logMod_nonneg (P : Finset ℕ) : 0 ≤ logMod P :=
  sum_nonneg fun p _ => Real.log_natCast_nonneg p

/-- The global determinant contribution and all prescribed smooth-prime
contributions hold simultaneously. -/
theorem smooth_determinant_lower
    {n s N d M : ℕ} (hs : 0 < s)
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (bad : Finset ℕ) (hbad : ∀ p, stepanovThreshold d < p → HypersurfaceBadReduction f p → p ∈ bad)
    {F : Fin N → MvPolynomial (Fin (n + 3)) ℤ} {z : Fin s → IntPoint (n + 3)}
    (hev : IsIndependentEvaluation f M F z)
    (P : Finset ℕ) (a : ℕ → IntPoint (n+2))
    (ha : IsSmoothResidueFamily (affineChart _ f) P a (fun i j => z i j.succ))
    (h0 : ∀ p ∈ P, ∀ i, z i 0 = 1) :
      hypersurfaceRankLowerBound n s d (primeCharge (bad ∪ P)) +
        (hypersurfaceDeterminantMain n s - (n + 2 : ℝ) * s) * logMod P ≤
        Real.log (Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j))) := by
  have hchart : projectiveHypersurfaceChart 0 f = affineChart _ f := by
    simp [projectiveHypersurfaceChart]
  have hcong (p : ℕ) (hp : p ∈ P) :
      (p : ℤ) ^ hypersurfaceMultiplicityExponent (n + 1) 1 s ∣
        Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j)) := by
    let : Fact p.Prime := ⟨ha.prime p hp⟩
    exact smooth_projective_hypersurface_congruence_minorGcd f hf F hev.isHomogeneous z
      0 (a p) (hchart.symm ▸ ha.eval_eq_zero p hp) (by rw [hchart]; exact ha.smooth p hp)
      (by simp [h0 p hp, isCoprime_one_right]) (by simpa [h0 p hp] using ha.dvd_sub p hp) hev.eval_eq_zero
  have hh := hypersurface_determinant_log_lower_at_rank_congruence hs f hf hd hev
    (bad ∪ P) P subset_union_right ha.prime
    (fun _ => hypersurfaceMultiplicityExponent (n + 1) 1 s) hcong ?_
  · have he : hypersurfaceDeterminantMain n s - (n + 2 : ℝ) * s ≤
        (hypersurfaceMultiplicityExponent (n + 1) 1 s : ℝ) := by
      have he := hypersurfaceMultiplicityExponent_lower_bound (n + 1) s (by omega)
        (show 0 < (1 : ℕ) by omega)
      simpa only [Nat.cast_one, div_one, hypersurfaceDeterminantMain,
        Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = n + 2 by ring] using he
    have hsum : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) :=
      sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hmul := mul_le_mul_of_nonneg_right he hsum
    rw [← mul_sum] at hh
    exact (add_le_add le_rfl hmul).trans hh
  · intro p hpprime hp hcut
    apply hypersurface_good_reduction f p
    intro hb
    exact (mem_sdiff.mp hp).2 (mem_union_left P (hbad p (by exact_mod_cast hcut) hb))

end
end CCDN
