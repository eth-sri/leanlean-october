/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousMonomials
public import CCDN.Determinant.Minors
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CCDN.Algebra.HomogeneousEvaluation
import CCDN.Algebra.RowSelection
import CCDN.AuxiliaryPolynomial.WeightedMonomialDeterminant
import CCDN.Determinant.KernelMinor
import CCDN.Hilbert.HomogeneousHilbert
import Mathlib.Tactic.Linarith

/-!
# Exact rank and the coefficient obstruction

In the absence of an auxiliary, a basis for the integral kernel is given by the
monomial multiples of the equation. Their leading terms give a triangular minor.
In degree `d` itself this minor has size one, and we can use *any* coefficient.
-/

@[expose] public section
namespace CCDN
open MvPolynomial Matrix

/-- Symmetry gives the total exponent of any fixed variable. -/
lemma homogeneous_weight (n M : ℕ) (u : Fin (n+1)) :
    (∑ j, (homogeneousMonomials n M j u : ℝ)) * (n+1 : ℝ) = (n + M).choose M * (M : ℝ) := by
  let m := homogeneousMonomials n M
  have h (i : Fin (n+1)) : ∑ j, m j u = ∑ j, m j i := by
    let e := Equiv.swap u i
    let E := homogeneousExponentEquiv n M
    let p : Equiv.Perm {x : Fin (n+1) →₀ ℕ // x.degree = M} :=
      (Finsupp.domCongr e).toEquiv.subtypeEquiv fun x => by
        simp [Finsupp.degree_eq_sum, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
          Equiv.sum_comp]
    refine Fintype.sum_equiv (E.trans (p.trans E.symm)) _ _ fun j => ?_
    change (E j).val u = (E (E.symm (p (E j)))).val i
    simp [p, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, e]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_comm (f := fun i j => m j i)] at hh
  simp only [← Finsupp.degree_eq_sum, m, homogeneousMonomials_degree, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hh
  rw [mul_comm]
  exact_mod_cast hh

theorem homogeneous_no_auxiliary_box_comparison {n d M t : ℕ}
    (order : MonomialOrder (Fin (n + 1)))
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hdM : d ≤ M)
    (points : Fin t → (Fin (n + 1) → ℤ)) (hzero : ∀ i, eval (points i) f = 0)
    {B : ℝ} (hB : 1 ≤ B) (hp : ∀ i, InBox (points i) B)
    (hrel : ∀ g : MvPolynomial (Fin (n + 1)) ℤ, g.IsHomogeneous M →
      (∀ i, eval (points i) g = 0) → f ∣ g)
    {m : Fin (n + 1) →₀ ℕ} (hm : m ∈ f.support) (hm' : m = order.degree f ∨ M = d)
    (u : Fin (n+1)) {ρ : ℝ} (hρ : 0 < ρ) (hu : ∀ i, |(points i u : ℝ)| * ρ ≤ B)
    (hm0 : m u = 0 ∨ ρ = 1) :
    ∃ (s : ℕ) (a : Fin s → Fin t),
      s + (n + (M - d)).choose (M - d) = (n + M).choose M ∧
      LinearIndependent ℚ
        ((evaluationMatrix (homogeneousMonomials n M) (points ∘ a)).map ((↑) : ℤ → ℚ)).row ∧
      Real.log (Int.Matrix.minorGcd
        (evaluationMatrix (homogeneousMonomials n M) (points ∘ a)) : ℝ) ≤
        s * Real.log (s : ℝ) + s * M * Real.log B -
          (s * M + d * ((n + (M - d)).choose (M - d) : ℝ)) / (n+1 : ℝ) * Real.log ρ -
          ((n + (M - d)).choose (M - d) : ℝ) * Real.log |(f.coeff m : ℝ)| := by
  classical
  let mon := homogeneousMonomials n M
  obtain ⟨s, a, _, hi, hspan, _⟩ := exists_independent_spanning_rows
    ((evaluationMatrix mon points).map ((↑) : ℤ → ℚ))
  let A := evaluationMatrix mon (points ∘ a)
  change LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row at hi
  let k := (n + (M - d)).choose (M - d)
  let z := homogeneousMonomials n (M - d)
  let K := Matrix.of fun i j => (f * monomial (z j) 1).coeff (mon i)
  have hz : A * K = 0 := by
    ext i j
    have hh : (f * monomial (z j) 1).IsHomogeneous M := by
      simpa [Nat.add_sub_of_le hdM] using hf.mul
        (isHomogeneous_monomial (1 : ℤ) (homogeneousMonomials_degree n (M - d) j))
    exact congrFun (homogeneous_evaluation_kernel _ hh (points ∘ a)
      (fun i => by simp [hzero])) i
  have hk (x) (hx : A *ᵥ x = 0) : ∃ y, K *ᵥ y = x := by
    have hg := polynomialOfCoefficients_homogeneous n M x
    obtain ⟨u, hu⟩ := hrel _ hg fun i => by
      apply vanishes_of_evaluation_row_mem_span mon (points ∘ a) x hx
      rw [show Submodule.span ℚ (Set.range (A.map ((↑) : ℤ → ℚ)).row) = _ from hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hh := homogeneous_multiplier hf hf0 (hu ▸ hg) hdM
    refine ⟨fun j => u.coeff (z j), ?_⟩
    ext i
    rw [← coefficient_polynomialOfCoefficients mon (homogeneousMonomials_injective n M) x i,
      hu]
    conv_rhs => rw [homogeneous_eq_sum_coeff u hh, Finset.mul_sum, coeff_sum]
    simp [K, mon, z, Matrix.mulVec, dotProduct, coeff_mul_monomial', ite_mul]
  have hmdeg : m.degree = d := by_contra fun h => mem_support_iff.mp hm (hf.coeff_eq_zero h)
  choose p hp' using fun j => homogeneousMonomials_surjective n M (m + z j)
    (by rw [map_add, hmdeg, homogeneousMonomials_degree, Nat.add_sub_of_le hdM])
  have hdet : (K.submatrix p id).det = f.coeff m ^ k := by
    let _ : LinearOrder (Fin k) := LinearOrder.lift' (order.toSyn ∘ z)
      (order.toSyn.injective.comp (homogeneousMonomials_injective _ _))
    rw [det_of_isUpperTriangular]
    · simp [K, mon, hp', coeff_mul_monomial, k]
    intro i j hij
    change order.toSyn (z j) < order.toSyn (z i) at hij
    change (f * monomial (z j) 1).coeff (homogeneousMonomials n M (p i)) = 0
    rw [hp']
    rcases hm' with rfl | h
    · apply order.coeff_eq_zero_of_lt
      rw [order.degree_mul hf0 (by simp), order.degree_monomial, ite_eq_right one_ne_zero,
        map_add, map_add]
      exact add_lt_add_right hij _
    · have h1 : (n + (M - d)).choose (M - d) = 1 := by simp [h]
      have he : i = j := Fin.ext (by omega)
      exact (ne_of_lt hij (by rw [he])).elim
  have hne := mem_support_iff.mp hm
  obtain ⟨hr, c, hw, hc, hdiv⟩ := complementary_minor A hi K hz hk p
    (by rw [hdet]; exact pow_ne_zero _ hne)
  refine ⟨s, a, hr, hi, ?_⟩
  rw [hdet] at hdiv
  have hD : (0 : ℝ) < Int.Matrix.minorGcd A := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (Int.Matrix.one_le_minorGcd hi)
  have hL : (0 : ℝ) < |(f.coeff m : ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  have hd := Nat.cast_le (α := ℝ) |>.mpr (Int.natAbs_le_of_dvd_ne_zero hdiv hc)
  simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_pow,
    abs_mul, abs_pow, abs_of_pos hD] at hd
  have hlog := Real.log_le_log (mul_pos hD (pow_pos hL k)) hd
  rw [Real.log_mul hD.ne' (pow_pos hL k).ne', Real.log_pow] at hlog
  have harch := weighted_evaluation_det_log_bound (mon ∘ c)
    (fun _ => homogeneousMonomials_degree _ _ _) (points ∘ a) hB (fun i => hp (a i))
    u hρ (fun i => hu (a i)) hc
  apply le_sub_iff_add_le.mpr
  refine hlog.trans (harch.trans_eq ?_)
  simp only [Function.comp_apply]
  rcases hm0 with hu0 | rfl
  · have hsum := hw (fun i => (mon i u : ℝ))
    simp only [mon, hp', Finsupp.add_apply, hu0, zero_add] at hsum
    have hr' : (s : ℝ) + k = (n + M).choose M := by exact_mod_cast hr
    have hs := homogeneous_weight n M u
    rw [← hr'] at hs
    have hz := homogeneous_weight n (M-d) u
    rw [Nat.cast_sub hdM] at hz
    congr 2
    apply (eq_div_iff (by positivity : (n : ℝ)+1 ≠ 0)).mpr
    change (∑ j, (homogeneousMonomials n M (c j) u : ℝ)) * _ = s * M + d * k
    change (∑ j, (homogeneousMonomials n M (c j) u : ℝ)) +
      (∑ j, (homogeneousMonomials n (M-d) j u : ℝ)) = _ at hsum
    rw [← hsum, add_mul] at hs
    linarith only [hs, hz]
  · simp

end CCDN
