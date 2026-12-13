/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Projection.InfinityParameterReduction
import CCDN.ForMathlib.LinearMap

/-! The certified affine Hilbert degree bounds the number of geometric infinity points in each chart. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private def homogeneousPointEvaluation {K L σ ι : Type*} [Field K] [Field L]
    [Algebra K L] (z : ι → σ → L) (m : ℕ) :
    homogeneousSubmodule σ K m →ₗ[K] (ι → L) :=
  LinearMap.pi fun i => (aeval (z i)).toLinearMap.comp (homogeneousSubmodule σ K m).subtype

private theorem infinity_evaluation_span_finrank_le {K L σ ι : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype σ] (I : Ideal (MvPolynomial σ K))
    (z : ι → σ → L) (hz : ∀ i, z i ∈ MvPolynomial.zeroLocus L (leadingInfinityIdeal I)) (m : ℕ) :
    Module.finrank L (Submodule.span L (Set.range (homogeneousPointEvaluation (K := K) z (m + 1)))) ≤
      Module.finrank K (infinityGradedSpace I m) := by
  let V := homogeneousSubmodule σ K (m + 1)
  let : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg σ K (m + 1))
  let f := (infinityCoordinateMap I).toLinearMap.comp V.subtype
  refine (LinearMap.finrank_span_range_le_of_ker_le f (homogeneousPointEvaluation (K := K) z (m + 1))
    fun p hp => LinearMap.mem_ker.mpr (funext fun i => hz i _ hp)).trans (Submodule.finrank_mono ?_)
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨(Ideal.Quotient.mk I) p, ⟨p, (mem_restrictTotalDegree _ _ _).mpr p.2.totalDegree_le, rfl⟩⟩, ?_⟩
  change Ideal.Quotient.mk (projectiveInfinityIdeal I) (projectiveMonomialMap I (m + 1) _) =
    Ideal.Quotient.mk (projectiveInfinityIdeal I) (quotientRadialMap I p)
  rw [quotientRadialMap_homogeneous I p (m + 1) p.2]

private lemma homogeneous_chart_evaluation_span_eq_top {K L σ ι : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype ι] (z : ι → σ → L) (hz : Function.Injective z)
    (j : σ) (hj : ∀ i, z i j = 1) (m : ℕ) (hm : Fintype.card ι ≤ m) :
    Submodule.span L (Set.range (homogeneousPointEvaluation (K := K) z m)) = ⊤ := by
  classical
  let W := Submodule.span L (Set.range (homogeneousPointEvaluation (K := K) z m))
  let b := Pi.basisFun L ι
  have hmem (p : MvPolynomial σ L) (hp : p.IsHomogeneous m) :
      (fun i => eval (z i) p) ∈ W := by
    have hsum : (fun i => eval (z i) p) = ∑ e ∈ p.support, fun i => eval (z i) (monomial e (p.coeff e)) :=
      funext fun i => by simpa only [Finset.sum_apply, map_sum] using congrArg (eval (z i)) p.as_sum
    rw [hsum]
    refine W.sum_mem fun e he => ?_
    have hdeg : e.degree = m := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hp (mem_support_iff.mp he)
    let q : homogeneousSubmodule σ K m := ⟨monomial e 1, isHomogeneous_monomial 1 hdeg⟩
    have hval : (fun i => eval (z i) (monomial e (p.coeff e))) =
        p.coeff e • homogeneousPointEvaluation (K := K) z m q :=
      funext fun i => by simp [homogeneousPointEvaluation, q, eval_monomial, aeval_monomial]
    rw [hval]; exact W.smul_mem _ (Submodule.subset_span ⟨q, rfl⟩)
  have hb (i : ι) : b i ∈ W := by
    have hdiff (k : ι) (hik : i ≠ k) : ∃ q : σ, z i q ≠ z k q := by
      by_contra! he; exact hik (hz (funext he))
    let q (k : ι) (hik : i ≠ k) := (hdiff k hik).choose
    have hq (k : ι) (hik : i ≠ k) : z i (q k hik) - z k (q k hik) ≠ 0 := sub_ne_zero.mpr (hdiff k hik).choose_spec
    let l (k : ι) : MvPolynomial σ L := if hik : i = k then X j else
      C ((z i (q k hik) - z k (q k hik))⁻¹) * (X (q k hik) - C (z k (q k hik)) * X j)
    have hl (k : ι) : (l k).IsHomogeneous 1 := by
      dsimp [l]; split_ifs
      · exact isHomogeneous_X L j
      · exact ((isHomogeneous_X L _).sub (isHomogeneous_C_mul_X _ _)).C_mul _
    let p := (∏ k, l k) * X j ^ (m - Fintype.card ι)
    have hp : p.IsHomogeneous m := by
      have hh : (∏ k, l k).IsHomogeneous (Fintype.card ι) := by
        simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
          IsHomogeneous.prod Finset.univ l (fun _ => 1) fun k _ => hl k
      simpa only [Nat.add_sub_of_le hm] using hh.mul (isHomogeneous_X_pow j (m - Fintype.card ι))
    have heq : (fun k => eval (z k) p) = b i := funext fun k => by
      by_cases hik : i = k
      · subst k; simp only [p, eval_mul, map_prod, eval_pow, eval_X, hj, one_pow, mul_one, b,
          Pi.basisFun_apply, Pi.single_eq_same]
        exact Finset.prod_eq_one fun t _ => by
          dsimp [l]; split_ifs with ht
          · simp [hj]
          · simp [hj, hq t ht]
      · have h0 : ∏ t, eval (z k) (l t) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by simp [l, hik, hj])
        simp [p, h0, b, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hik)]
    exact heq ▸ hmem p hp
  exact top_unique fun v _ => by rw [← b.sum_repr v]; exact W.sum_mem fun i _ => W.smul_mem _ (hb i)

private theorem infinity_chart_card_le_degree {K L σ ι : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype σ] [Fintype ι] (I : Ideal (MvPolynomial σ K)) (d : ℕ)
    (hdegree : HasFilteredCurveDegree I d) (z : ι → σ → L)
    (hz : ∀ i, z i ∈ MvPolynomial.zeroLocus L (leadingInfinityIdeal I))
    (hinj : Function.Injective z) (j : σ) (hj : ∀ i, z i j = 1) : Fintype.card ι ≤ d := by
  obtain ⟨N, c, hN⟩ := hdegree
  let m := N + Fintype.card ι
  have hb := (infinity_evaluation_span_finrank_le I z hz m).trans_eq
    (infinityGradedSpace_eventually_degree I hN m (by omega))
  rw [homogeneous_chart_evaluation_span_eq_top z hinj j hj (m + 1) (by omega)] at hb
  simpa only [finrank_top, Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] using hb

theorem exists_finite_infinity_chart {K L σ : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype σ] (I : Ideal (MvPolynomial σ K)) (d : ℕ)
    (hdegree : HasFilteredCurveDegree I d) (j : σ) :
    ∃ S : Finset (σ → L), S.card ≤ d ∧ ∀ z,
      z ∈ S ↔ z ∈ MvPolynomial.zeroLocus L (leadingInfinityIdeal I) ∧ z j = 1 := by
  classical
  let T := {z : σ → L | z ∈ MvPolynomial.zeroLocus L (leadingInfinityIdeal I) ∧ z j = 1}
  have hT : T.Finite := by
    by_contra hn
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq hn (d + 1)
    have hb := infinity_chart_card_le_degree I d hdegree (fun z : S => z.1)
      (fun z => (hS z.2).1) Subtype.val_injective j (fun z => (hS z.2).2)
    rw [Fintype.card_coe, hc] at hb; omega
  refine ⟨hT.toFinset, ?_, fun _ => hT.mem_toFinset⟩
  simpa only [Fintype.card_coe] using infinity_chart_card_le_degree I d hdegree
    (fun z : hT.toFinset => z.1) (fun z => (hT.mem_toFinset.mp z.2).1) Subtype.val_injective j
    (fun z => (hT.mem_toFinset.mp z.2).2)

end
end CCDN
