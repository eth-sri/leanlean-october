/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CharZeroOrGT
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
import CCDN.Noether.DifferentialResidue

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Differential
open scoped Differential

theorem differential_constant_mem_base_of_relation
    {F L : Type*} [Field F] [IsAlgClosed F] [Field L] [Algebra F L] [Differential L]
    (hbase : ∀ a : F, (algebraMap F L a)′ = 0)
    (t x : L) (ht : t′ = 1) (hx : x′ = 0)
    (R : F[X][X]) (hR : R ≠ 0) (hchar : CharZeroOrGT L R.natDegree)
    (hroot : (R.map (aeval x).toRingHom).eval t = 0) :
    x ∈ (algebraMap F L).range := by
  have hmap : Differential.mapCoeffs (R.map (aeval x).toRingHom) = 0 := by
    ext i; simp only [Differential.coeff_mapCoeffs, coeff_map, coeff_zero]
    induction R.coeff i using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, hf, hg, add_zero]
    | monomial n a => change ((aeval x) (monomial n a))′ = 0; rw [aeval_monomial]; simp [Derivation.leibniz, hbase, hx]
  have hpoly : ∀ (n : ℕ) (f : L[X]), f.natDegree = n → CharZeroOrGT L f.natDegree →
      Differential.mapCoeffs f = 0 → f.eval t = 0 → f = 0 := fun n =>
    Nat.strong_induction_on n fun n ih f hn hc hm hr => by
      by_cases hn0 : n = 0
      · have he := eq_C_of_natDegree_eq_zero (hn.trans hn0); rw [he, eval_C] at hr; rw [he, hr, C_0]
      · have hderroot : f.derivative.eval t = 0 := by
          have h := Differential.deriv_aeval_eq t f
          simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at h
          rw [hr, map_zero, hm, eval_zero, ht, mul_one, zero_add] at h; exact h.symm
        have hlt : f.derivative.natDegree < n := hn ▸ natDegree_derivative_lt (by omega)
        have hdz := ih _ hlt f.derivative rfl (hc.mono (by omega))
          (by rw [← derivative_differential_mapCoeffs, hm, derivative_zero]) hderroot
        have he : f = C (f.coeff 0) := by
          ext i; by_cases hi : i = 0
          · subst i; simp
          · rw [coeff_C, ite_eq_right hi]
            by_cases hlarge : f.natDegree < i
            · exact coeff_eq_zero_of_natDegree_lt hlarge
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
              have h := congrArg (fun q : L[X] => q.coeff j) hdz
              simp only [coeff_derivative, coeff_zero] at h
              exact (mul_eq_zero.mp h).resolve_right (by simpa only [Nat.cast_succ] using hc.natCast_ne_zero hi (Nat.le_of_not_gt hlarge))
        rw [he, eval_C] at hr; rw [he, hr, C_0]
  have hz := hpoly _ _ rfl (hchar.mono natDegree_map_le) hmap hroot
  exact (IsAlgClosed.splits (R.coeff R.natDegree)).mem_range_of_isRoot (leadingCoeff_ne_zero.mpr hR)
    (by simpa only [coeff_map, coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsRoot, eval_map, aeval_def] using
      congrArg (fun f : L[X] => f.coeff R.natDegree) hz)

end
end CCDN
