/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import CCDN.Algebra.CharZeroOrGT
import CCDN.ForMathlib.MvPolynomialDerivative
import CCDN.Plane.Bezout

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem pderiv_totalDegree_le {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) (i : σ) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hd := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul (coeff_pderiv (i := i) f m ▸ mem_support_iff.mp hm)))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hd; omega

theorem not_dvd_pderiv_of_pderiv_ne_zero {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} (hf : f ≠ 0) {i : σ} (hi : pderiv i f ≠ 0) : ¬ f ∣ pderiv i f := by
  rintro ⟨q, he⟩
  have hq : q ≠ 0 := by rintro rfl; exact hi (by rw [he, mul_zero])
  have hpos : 0 < f.totalDegree := Nat.pos_of_ne_zero fun h0 => hi (by rw [totalDegree_eq_zero_iff_eq_C.mp h0, pderiv_C])
  have htotal := totalDegree_mul_of_isDomain hf hq
  rw [← he] at htotal
  have := pderiv_totalDegree_le f i; omega

theorem plane_singular_points_card_le {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [CharP K p] (f : MvPolynomial (Fin 2) K) (hf : Irreducible f)
    (hpos : 0 < f.totalDegree) (hchar : f.totalDegree < p)
    (z : ι → Fin 2 → K) (hz : Function.Injective z)
    (hzf : ∀ i, eval (z i) f = 0)
    (hzsing : ∀ i j, eval (z i) (pderiv j f) = 0) :
    Fintype.card ι ≤ f.totalDegree * (f.totalDegree - 1) := by
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero hpos (CharZeroOrGT.of_charP hchar)
  exact (plane_common_zeros_card_le f (pderiv j f) hf (not_dvd_pderiv_of_pderiv_ne_zero hf.ne_zero hj)
    z hz hzf (fun i => hzsing i j)).trans (Nat.mul_le_mul_left _ (pderiv_totalDegree_le f j))

end
end CCDN
