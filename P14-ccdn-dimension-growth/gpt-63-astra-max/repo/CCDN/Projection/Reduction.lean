/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Projection.LinearPowers
public import CCDN.Algebra.IntegerLinearForms
public import CCDN.Hilbert.LinearProjectionFiltration
public import CCDN.Hilbert.FilteredHilbertPolynomial
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.PolynomialComparison
import CCDN.Projection.HilbertLowDegreeEquation
import CCDN.Algebra.IntegerPolynomialAvoidance

/-! Bounded linear parameters, with a simultaneous bound on the
degree of a finite family of module generators. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Submodule

variable {n r m d D : ℕ} {I : Ideal (CoordinatePolynomial n)}

def Reduces (I : Ideal (CoordinatePolynomial n)) (a : Fin r → CoordinatePolynomial n)
    (D : ℕ) : Prop := ∀ t, filteredCoordinateSpace I t ≤
    generators (projectionCoordinateMap I a) ^ t * filteredCoordinateSpace I D

lemma projection_span_le (I : Ideal (CoordinatePolynomial n)) (a : Fin r → CoordinatePolynomial n)
    (ha : ∀ i, (a i).totalDegree ≤ 1) :
    generators (projectionCoordinateMap I a) ≤ generators (Ideal.Quotient.mkₐ ℚ I) := by
  refine generators_mono (generators_one _) (fun i => ?_)
  have h := projectionCoordinateMap_filtered (M := 1) I a ha (X i) (by simp)
  rwa [filtered_pow, _root_.pow_one] at h

lemma Reduces.dim [I.IsPrime] {a : Fin r → CoordinatePolynomial n}
    (h : Reduces I a D) (ha : ∀ i, (a i).totalDegree ≤ 1) :
    (filteredHilbertPolynomial (RingHom.ker (projectionCoordinateMap I a))).natDegree =
    (filteredHilbertPolynomial I).natDegree := by
  let ψ := projectionCoordinateMap I a
  let J := RingHom.ker ψ
  have hI := Ideal.IsPrime.ne_top ‹I.IsPrime›
  refine le_antisymm (filteredHilbertPolynomial_natDegree_le _ _ (RingHom.ker_ne_top _)
    (linear_projection_filtered_finrank_le I a ha)) ?_
  let k := Module.finrank ℚ (filteredCoordinateSpace I D)
  let P := filteredHilbertPolynomial J
  apply (polynomial_natDegree_le_of_eventual_nat_eval_le _ (P * Polynomial.C (k : ℚ))
    (filteredHilbertPolynomial_leadingCoeff_pos I hI) ?_).trans
    ((Polynomial.natDegree_mul_le).trans (by simp [P, J, ψ]))
  obtain ⟨M,hM⟩ := filteredHilbertPolynomial_spec I
  obtain ⟨N,hN⟩ := filteredHilbertPolynomial_spec J
  refine ⟨M+N, fun t ht => ?_⟩
  rw [hM t (by omega), Polynomial.eval_mul, Polynomial.eval_C, hN t (by omega)]
  have hfin : Module.Finite ℚ ↥(generators ψ ^ t) := by rw [power_generators]; infer_instance
  have hh := rank_product_bound (h t)
  rw [power_generators_rank] at hh
  exact_mod_cast hh

lemma Reduces.degree [I.IsPrime] {a : Fin r → CoordinatePolynomial n}
    (h : Reduces I a D) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hd : HasAffineDimensionDegree I m d) :
    ∃ e ≤ d, HasAffineDimensionDegree (RingHom.ker (projectionCoordinateMap I a)) m e := by
  have hj := RingHom.ker_ne_top (projectionCoordinateMap I a)
  obtain ⟨e,_,_,he⟩ := filteredHilbertPolynomial_positive_multiplicity _ hj
  have hh := filteredHilbertPolynomial_leadingCoeff_le _ _ hj (Ideal.IsPrime.ne_top ‹I.IsPrime›)
    (h.dim ha) (linear_projection_filtered_finrank_le I a ha)
  have hm := (h.dim ha).trans hd.natDegree_eq
  rw [hm] at he
  rw [he, hd.leadingCoeff_eq, div_le_div_iff_of_pos_right (by positivity)] at hh
  exact ⟨e,by exact_mod_cast hh,hm,he⟩

abbrev intForms (c : Fin r → Fin n → ℤ) := fun i => integerLinearForm (c i)

private lemma reduction_step [I.IsPrime] {c : Fin (r+1) → Fin n → ℤ}
    (h : Reduces I (intForms c) D) (hd : HasProjectiveDimensionDegree I m d) (hm : m < r) :
    ∃ b : Fin r → ℤ, (∀ i, |b i| ≤ d) ∧ Reduces I
      (intForms fun i j => c i.succ j - b i * c 0 j) (d + D) := by
  let ψ := projectionCoordinateMap I (intForms c)
  let J := RingHom.ker ψ
  have : J.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  have hl : ∀ i, (intForms c i).totalDegree ≤ 1 := fun i => linearForm_totalDegree_le _
  obtain ⟨e,he,hdeg⟩ := h.degree hl hd
  obtain ⟨f,hf,hfJ,hfe⟩ := exists_mem_ideal_degree_le_multiplicity J e hdeg (by simp; omega)
  let g := homogeneousComponent f.totalDegree f
  have hg := homogeneousComponent_isHomogeneous f.totalDegree f
  have hg0 : affineChart r g ≠ 0 := fun h0 => homogeneousComponent_totalDegree_ne_zero hf
    (affineChart_injective_on_homogeneous hg (isHomogeneous_zero ..) (h0.trans (map_zero _).symm))
  obtain ⟨b,hb,hb0⟩ := exists_integer_grid_eval_ne_zero_of_totalDegree _ hg0 d
    ((affineChart_totalDegree_le _).trans (hg.totalDegree_le.trans (hfe.trans he)))
  rw [affineChart_eval] at hb0
  let a : Fin r → Fin n → ℤ := fun i j => c i.succ j - b i * c 0 j
  let U := generators (projectionCoordinateMap I (intForms a))
  let V := generators ψ
  let z := ψ (X 0)
  let x : Fin (r+2) → _ := Fin.cons 1 fun i => ψ (X i)
  let v : Fin (r+2) → ℚ := Fin.cons 0 (Fin.cons 1 fun i => b i)
  have hz : ∀ i, x i - v i • z ∈ U := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simpa [x,v] using Submodule.one_le.mp (generators_one (projectionCoordinateMap I (intForms a)))
    · simp [x,v,z]
    · have eq : integerLinearForm (a k) = integerLinearForm (c k.succ) -
          (b k : ℚ) • integerLinearForm (c 0) := by
        simp [integerLinearForm, linearForm, a, sub_mul, Finset.sum_sub_distrib,
          smul_eq_C_mul, Finset.mul_sum, mul_assoc]
      simpa only [x, v, z, ψ, U, Fin.cons_succ, projectionCoordinateMap,
        AlgHom.comp_apply, aeval_X, intForms, eq, map_sub, map_smul] using
        generator_mem (projectionCoordinateMap I (intForms a)) k
  have hpos := totalDegree_pos_of_ne_zero_of_not_isUnit hf
    (fun hu => this.ne_top (Ideal.eq_top_of_isUnit_mem J hfJ hu))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hzero : aeval x (scaledHomogenize (k+1) (1:ℚ) f) = 0 := by
    have hx : (aeval x : CoordinatePolynomial (r+2) →ₐ[ℚ] _) =
        ψ.comp (aeval (Fin.cons 1 X)) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [x]
    rw [hx]
    change ψ (affineChart (r+1) _) = _
    rw [affineChart_scaledHomogenize_one]
    exact hfJ
  have hr : V ^ (k+1) ≤ U * V ^ k :=
    power_reduction v z U hz (generator_mem ψ 0) (scaledHomogenize_homogeneous _ _ hk.le)
      hzero (by unfold v; rw [scaledHomogenize_one_eval_at_infinity f hk.le, ← hk]; exact hb0)
  refine ⟨b, fun i => by rw [abs_of_nonneg (hb i).1]; exact (hb i).2, fun t => (h t).trans ?_⟩
  have hv : V ^ k ≤ filteredCoordinateSpace I d := by
    rw [filtered_pow]
    exact (pow_le_pow_left' (projection_span_le I _ hl) k).trans
      (pow_le_pow_right' (generators_one _) (by omega))
  refine (mul_le_mul' (power_iterate (generators_one ψ) hr t) le_rfl).trans ?_
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  apply (mul_le_mul' hv le_rfl).trans
  rw [filtered_pow, filtered_pow, filtered_pow, _root_.pow_add]

/-- After k eliminations the height is at most (d+1)^k and the generators of the
coordinate ring as a module have degree at most kd. -/
theorem bounded_reduction (r k : ℕ) {I : Ideal (CoordinatePolynomial (r+k))} [I.IsPrime]
    (hd : HasProjectiveDimensionDegree I m d) (hr : m < r) :
    ∃ c : Fin r → Fin (r+k) → ℤ, (∀ i j, |c i j| ≤ ((d : ℤ) + 1) ^ k) ∧
      Reduces I (intForms c) (k*d) := by
  induction k generalizing r with
  | zero =>
    let c : Fin r → Fin r → ℤ := fun i j => if j = i then 1 else 0
    refine ⟨c, fun i j => by simp [c]; split <;> simp, fun t => ?_⟩
    have eq : projectionCoordinateMap I (intForms c) = Ideal.Quotient.mkₐ ℚ I := by
      ext; simp [intForms, projectionCoordinateMap, c, integerLinearForm_identity]
    rw [eq]; simp [filtered_pow]
  | succ k ih =>
    revert I; rw [show r + (k+1) = r+1+k by omega]; intro I _ hd
    obtain ⟨c,hc,h⟩ := ih (r+1) hd (by omega)
    obtain ⟨b,hb,h'⟩ := reduction_step h hd hr
    rw [Nat.succ_mul, Nat.add_comm (k*d)]
    refine ⟨_,fun i j => ?_,h'⟩
    apply (abs_sub _ _).trans
    rw [abs_mul, _root_.pow_succ]
    calc
      _ ≤ _ + (d:ℤ) * ((d:ℤ) + 1) ^ k := add_le_add (hc _ _) (by gcongr; apply hb; apply hc)
      _ = _ := by ring

end
end CCDN
