/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Surface.Chain
import CCDN.ForMathlib.MvPolynomialDerivative
import CCDN.Determinant.PlaneSingularities
import CCDN.Hypersurface.NonabsoluteHypersurfaceCount
import CCDN.Hypersurface.IntegerHyperplaneSlices
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount

/-! Large curves in the finitely many degrees below sixteen. Outside
a proper partial derivative section we can always choose the required
smooth primes, unless the height already allows a small cut. -/

@[expose] public section
namespace CCDN.Surface
noncomputable section
open MvPolynomial Real Finset

abbrev budget (d : ℕ) (B : ℝ) :=
  auxiliaryConstant 1 * (d : ℝ)^(9/2 : ℝ) * B^(1 / degreeRoot 1 d)

variable {B U : ℝ} {d : ℕ}

lemma root_ge (hd : 5 ≤ d) : 20/9 ≤ degreeRoot 1 d := by
  norm_num [degreeRoot,← sqrt_eq_rpow]
  exact le_sqrt_of_sq_le (by exact le_trans (by norm_num : (20/9:ℝ)^2 ≤ 5) (by exact_mod_cast hd))

lemma budget_le (hd : 5 ≤ d) (hB : 1 ≤ B) (hU : 1 ≤ U) (hu : 1+log B = 200*log U) :
    budget d B ≤ auxiliaryConstant 1 * (d : ℝ)^(9/2 : ℝ) * U^90 := by
  have := auxiliaryConstant_pos 1
  have hd' := root_ge hd
  unfold budget
  gcongr
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity),log_pow,one_div, inv_mul_le_iff₀ (by linarith)]
  push_cast
  nlinarith [log_nonneg hU]

lemma residual : ∃ L C : ℝ, 200 ≤ L ∧ 0 < C ∧
    ∀ f : Equation, Irreducible (rat f) → HasAbsIrreducibleTopForm f →
      PrimitiveIntegerPolynomial f → 5 ≤ f.totalDegree → f.totalDegree ≤ 16 →
    ∀ B U : ℝ, 1 ≤ B → 1 ≤ U → 1+log B = 200*log U → U^200 = exp 1*B →
    ∀ (S : Finset Curve) (δ : Curve → ℕ),
      (∀ I ∈ S, IsSurfaceCurve (rat f) I (δ I) ∧ L*U < δ I) →
      (↑(∑ I ∈ S, δ I) : ℝ) ≤ budget f.totalDegree B →
    ∀ T : Finset (IntPoint 3), (∀ x ∈ T, InBox x B ∧ eval x f = 0 ∧
        ∃ I ∈ S, rationalPoint x ∈ idealZeroLocus I) → (T.card : ℝ) ≤ C*B := by
  classical
  obtain ⟨m,hm⟩ := exists_gt (100090 : ℕ)
  obtain ⟨E,hE,hwin⟩ := window m
  have hA := auxiliaryConstant_pos 1
  let D := degreeAllowance 1 16 (200+90*E)
  have hD : 0 ≤ D := by unfold D degreeAllowance; positivity
  let K := 1 + 16*E^2*(16*D^2+1)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  let M := auxiliaryConstant 1 * (16 : ℝ)^(9/2 : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨200+16*D, (2 : ℝ)^m*((M*D+K^90)*exp 1) + 2304, by linarith, by positivity,?_⟩
  intro f hir htop hprim hd hd' B U hB hU hu huB S δ hS hb T ht
  have hdR : (f.totalDegree : ℝ) ≤ 16 := by exact_mod_cast hd'
  have hd0 : 0 < (rat f).totalDegree := by rw [rat,rational_map_totalDegree]; omega
  obtain ⟨j,hj⟩ := exists_pderiv_ne_zero hd0 fun n hn _ => Nat.cast_ne_zero.mpr hn.ne'
  rw [add_mul,← card_filter_add_card_filter_not (s := T) (fun x => eval x (pderiv j f) ≠ 0),
    Nat.cast_add]
  refine add_le_add ?_ ?_
  case refine_2 =>
    have hh : (rat f).totalDegree ≤ 16 := by rwa [rat, rational_map_totalDegree]
    have hl := proper_intersection_count_le_box _ _ hir.prime
      (not_dvd_pderiv_of_pderiv_ne_zero hir.ne_zero hj) hh
        ((pderiv_totalDegree_le _ _).trans (by omega)) (show 0 ≤ B by linarith)
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hl.trans (by norm_num; linarith))
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨hxb,hxf,_⟩ := ht x hx
    rw [rat,pderiv_map]
    exact mem_integralPoints.mpr ⟨hxb,
      (mem_integralPoints.mp (mem_integer_zeros.mpr ⟨hxb,hxf⟩)).2,
      (mem_integralPoints.mp (mem_integer_zeros.mpr ⟨hxb,not_not.mp h⟩)).2⟩
  obtain ⟨W,hW,hw⟩ := hwin U hU
  let choices := W.powerset.filter fun R => R.card ≤ 90 ∧ (R.card = 90 ∨ Tall f B)
  have hcard : (choices.card : ℝ) ≤ 2^m := by
    have h := card_filter_le (s := W.powerset) (fun R => R.card ≤ 90 ∧ (R.card = 90 ∨ Tall f B))
    rw [card_powerset,hW] at h
    exact_mod_cast h
  rw [mul_assoc]
  refine (pieces _ choices (fun R x => ∀ p ∈ R, Smooth f x p) ?_ ?_).trans
    (mul_le_mul_of_nonneg_right hcard (by positivity))
  · intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    by_cases hh : Tall f B
    · exact ⟨∅, by simp [choices,hh],by simp⟩
    obtain ⟨R,hr,hk,hs⟩ := smooth_subset hd' hh hB hU hu (W := W) (by omega)
      (fun p h => ⟨(hw p h).1,(hw p h).2.1⟩) x (ht x hx).1 j hne
    exact ⟨R,mem_filter.mpr ⟨mem_powerset.mpr hr,hk.le,.inl hk⟩,hs⟩
  intro R hr t ht'
  obtain ⟨hw',hk,hk'⟩ := mem_filter.mp hr
  have hs (x) (h : x ∈ t) := ht x (mem_filter.mp (ht' x h).1).1
  have hm : log B ≤ degreeRoot 1 f.totalDegree * (logMod ∅ + R.card * log U) ∨ Tall f B := by
    refine hk'.imp_left fun h => ?_
    rw [h,logMod,sum_empty,zero_add]
    push_cast
    nlinarith [log_nonneg hU, root_ge hd]
  have hcost : degreeAllowance 1 f.totalDegree (1+log B+logMod ∅+R.card*(E*U)) ≤ D*U := by
    unfold D degreeAllowance
    rw [hu,logMod,sum_empty,add_zero,mul_assoc (_ * _),add_mul,mul_assoc 90]
    have : (R.card : ℝ) ≤ 90 := by exact_mod_cast hk
    have := log_le_self (show 0 ≤ U by linarith)
    have := log_nonneg hU
    gcongr
  have h := chain hir htop hprim (by omega) hd' hB hU hD hK hE (by unfold K; linarith)
    R (fun p h => hw p (mem_powerset.mp hw' h)) ∅ 0 (by simp) (by simp) (by simp) hm hcost
    S (δ := δ) (fun I h => ⟨(hS I h).1,by linarith [(hS I h).2]⟩) t (fun x h =>
      ⟨mem_affineCongruencePoints.mpr ⟨(hs x h).1,(hs x h).2.1,by simp⟩,(ht' x h).2,(hs x h).2.2⟩)
  have hb' : (↑(∑ I ∈ S, δ I) : ℝ) ≤ M*U^90 := by
    refine hb.trans ((budget_le hd hB hU hu).trans ?_)
    unfold M
    gcongr
  apply h.trans
  calc
    _ ≤ M*U^90*(D*U^91) + K^90*U^183 := by gcongr <;> omega
    _ = M*D*U^181 + K^90*U^183 := by rw [mul_mul_mul_comm M,← pow_add]
    _ ≤ M*D*U^200 + K^90*U^200 := by gcongr <;> norm_num
    _ = _ := by rw [← add_mul,huB,mul_assoc _ _ B]

end
end CCDN.Surface
