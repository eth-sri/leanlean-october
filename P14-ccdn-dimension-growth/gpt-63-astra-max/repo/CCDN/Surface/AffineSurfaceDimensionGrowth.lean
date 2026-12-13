/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Height.Box
import CCDN.Surface.Large
import CCDN.Surface.CompleteIntersectionDegreeBudget
import CCDN.Surface.DegreeOneCount
import CCDN.Curve.CurveCounts
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.Algebra.PrimitiveNormalization
import CCDN.Hypersurface.IntegerHyperplaneSlices

/-! A single log-free cut works in all degrees. Count lines by direction,
small curves by the affine curve theorem, and large curves either by
their fourth moment or, for surface degree below sixteen, recursively. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real Finset
namespace Surface

variable {d e : ℕ} {B U L A : ℝ}

private def weight (d : ℕ) (L U B : ℝ) :=
  L^3 * (200+L) * U^104 + 2 * exp 1 * (if 16 ≤ d then budget d B else 0)^3

private lemma curve_cost (hL : 200 ≤ L) (hB : 1 ≤ B) (hU : 1 ≤ U) (hu : 1+log B = 200*log U)
    (he : 2 ≤ e) (hcap : (e : ℝ) ≤ L*U ∨ 16 ≤ d) (hb : (e : ℝ) ≤ budget d B) :
    curveBound e B ≤ e * weight d L U B := by
  have he' : (2:ℝ) ≤ e := by exact_mod_cast he
  have hlog : log B ≤ 200*U := by linarith [log_le_self (show 0 ≤ U by linarith)]
  have hlog' := log_nonneg hB
  have h₀ := auxiliaryConstant_pos 1
  have hw : 0 ≤ (if 16 ≤ d then budget d B else 0) := by unfold budget; split <;> positivity
  unfold curveBound weight
  by_cases hs : (e : ℝ) ≤ L*U
  · have hp : B^(1/(e:ℝ)) ≤ U^100 := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_rpow (by positivity), log_pow, one_div, inv_mul_le_iff₀ (by positivity)]
      push_cast
      nlinarith [log_nonneg hU]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith))
    calc
      _ ≤ (L*U)^3 * U^100 * (200*U + L*U) := by gcongr
      _ = L^3 * (200+L) * U^104 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have heB : log B ≤ (e : ℝ) := hlog.trans ((by gcongr : 200*U ≤ L*U).trans (by linarith))
  have hp : B^(1/(e : ℝ)) ≤ exp 1 := by
    rw [rpow_def_of_pos (by positivity),mul_one_div,exp_le_exp]
    exact (div_le_one (by positivity)).mpr heB
  rw [ite_eq_left (hcap.resolve_left hs)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
    (Nat.cast_nonneg e))
  calc
    _ ≤ budget d B ^ 3 * exp 1 * (2*e) := by gcongr; linarith
    _ = _ := by ring

private lemma total_cost (hd : 5 ≤ d) (hL : 200 ≤ L) (hA : 0 < A)
    (hB : 1 ≤ B) (hU : 1 ≤ U) (hu : 1+log B = 200*log U) (huB : U^200 = exp 1*B) :
    budget d B + A * (budget d B * weight d L U B) ≤
      ((1+A*(L^3*(200+L)))*auxiliaryConstant 1*exp 1 + A*2*exp 1*auxiliaryConstant 1^4) *
        (d:ℝ)^18 * B := by
  have h₀ := auxiliaryConstant_pos 1
  have hb : 0 ≤ budget d B := by unfold budget; positivity
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd18 : (d : ℝ)^(9/2 : ℝ) ≤ (d:ℝ)^18 := by
    simpa using rpow_le_rpow_of_exponent_le hd1 (by norm_num : (9/2:ℝ) ≤ 18)
  have h1 : budget d B * U^104 ≤ auxiliaryConstant 1 * (d:ℝ)^18 * (exp 1 * B) := by
    calc
      _ ≤ auxiliaryConstant 1 * (d:ℝ)^18 * U^90 * U^104 :=
        mul_le_mul_of_nonneg_right ((budget_le hd hB hU hu).trans (by gcongr)) (by positivity)
      _ ≤ _ := by rw [mul_assoc (_ * _),← pow_add,← huB]; gcongr; norm_num
  have h2 : budget d B * (if 16 ≤ d then budget d B else 0)^3 ≤
      auxiliaryConstant 1^4 * (d:ℝ)^18 * B := by
    split
    · next h =>
      have hr : 1/degreeRoot 1 d ≤ 1/4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        norm_num [degreeRoot,← sqrt_eq_rpow]
        exact le_sqrt_of_sq_le (by exact_mod_cast h)
      rw [← pow_succ',budget,mul_pow,mul_pow,← rpow_mul_natCast (by positivity : (0:ℝ) ≤ d),
        ← rpow_mul_natCast (by positivity : (0:ℝ) ≤ B)]
      norm_num [show (9/2:ℝ)*4 = 18 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using rpow_le_rpow_of_exponent_le hB (show 1/degreeRoot 1 d * 4 ≤ 1 by linarith)
    · simp; positivity
  have h3 := (le_mul_of_one_le_right hb (one_le_pow₀ hU)).trans h1
  unfold weight
  linarith only [h3, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A*(L^3*(200+L))),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ A*2*exp 1)]

private lemma components (f : Equation) (hir : Irreducible (rat f))
    (htop : HasAbsIrreducibleTopForm f) (hp : PrimitiveIntegerPolynomial f)
    (hd : 5 ≤ f.totalDegree) (hB : 1 ≤ B) :
    ∃ (S : Finset Curve) (δ : Curve → ℕ),
      (∀ I ∈ S, IsSurfaceCurve (rat f) I (δ I) ∧ 0 < δ I) ∧
      (↑(∑ I ∈ S, δ I) : ℝ) ≤ budget f.totalDegree B ∧
      ∀ x ∈ integralPoints (zeroLocus (rat f)) B, ∃ I ∈ S, rationalPoint x ∈ idealZeroLocus I := by
  obtain ⟨g,⟨_,hg,hz⟩,hdeg⟩ := affine_hypersurface_auxiliary f hir (by omega) hB (K := 1)
    (.inr ⟨rfl,.inl htop⟩)
  obtain ⟨S,δ,hS,he,h⟩ := exists_completeIntersection_curve_components _ (rat g) hir
    (mt hp.rational_map_dvd_iff.mp hg)
  refine ⟨S,δ,fun I hi => ⟨(hS I hi).toIsSurfaceCurve,(hS I hi).pos⟩,?_,?_⟩
  · rw [rat,rat,rational_map_totalDegree,rational_map_totalDegree] at h
    apply (Nat.cast_le.mpr h).trans
    rw [Nat.cast_mul,one_mul] at *
    apply (mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg f.totalDegree)).trans
    have hpos : (f.totalDegree : ℝ) ≠ 0 := by positivity
    have hr : (9/2 : ℝ) = 4-1/((1:ℕ)+1:ℝ)+1 := by norm_num
    rw [budget,hr,rpow_add_one hpos, degreeAllowance]; exact le_of_eq (by ring)
  intro x hx
  obtain ⟨hxb,hxf⟩ := mem_integer_zeros.mp hx
  have hm : rationalPoint x ∈ zeroLocus (rat f) ∩ zeroLocus (rat g) :=
    ⟨(mem_integralPoints.mp hx).2,(mem_integralPoints.mp
      (mem_integer_zeros.mpr ⟨hxb,hz x hxb hxf⟩)).2⟩
  simpa [he] using hm

private lemma primitive_bound : ∃ C : ℝ, 0 < C ∧ ∀ f : Equation, PrimitiveIntegerPolynomial f →
    HasAbsIrreducibleTopForm f → 5 ≤ f.totalDegree → ∀ B : ℝ, 1 ≤ B →
    (count (zeroLocus (rat f)) B : ℝ) ≤ C*(f.totalDegree : ℝ)^18*B := by
  classical
  obtain ⟨L,C,hL,hC,hr⟩ := residual
  obtain ⟨A,hA,ha⟩ := affine_curve_count 3 (by omega)
  obtain ⟨J,hJ,hj⟩ := surface_degree_one_component_contribution
  let c := auxiliaryConstant 1
  have hc : 0 < c := auxiliaryConstant_pos 1
  let M := (1+A*(L^3*(200+L)))*c*exp 1 + A*2*exp 1*c^4
  have hM : 0 < M := by unfold M; positivity
  refine ⟨J+M+C,by positivity,?_⟩
  intro f hp htop hd B hB
  have hir := rational_irreducible_of_charZero_map _
    (absolute_irreducible_of_top_homogeneousComponent_irreducible f htop)
  obtain ⟨S,δ,hS,hb,hcover⟩ := components f hir htop hp hd hB
  let d := f.totalDegree
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by unfold d; omega)
  let U := exp ((1+log B)/200)
  have hu : 1+log B = 200*log U := by unfold U; rw [log_exp]; ring
  have hU : 1 ≤ U := one_le_exp_iff.mpr (by linarith [log_nonneg hB])
  have huB : U^200 = exp 1 * B := by
    apply (log_injOn_pos (by simp; positivity) (by simp; positivity))
    rw [log_pow,log_mul (by positivity) (by positivity),log_exp]
    simp; ring
  let S₁ := S.filter fun I => δ I = 1
  let S₂ := S.filter fun I => 2 ≤ δ I ∧ ((δ I : ℝ) ≤ L*U ∨ 16 ≤ d)
  let S₃ := S.filter fun I => L*U < δ I ∧ d < 16
  let T := (integralPoints (zeroLocus (rat f)) B).filter fun x =>
    ∃ I ∈ S₃, rationalPoint x ∈ idealZeroLocus I
  have hpart : (count (zeroLocus (rat f)) B : ℝ) ≤
      count (⋃ I ∈ S₁, idealZeroLocus I) B + (count (⋃ I ∈ S₂, idealZeroLocus I) B : ℝ) + T.card := by
    norm_cast
    apply le_trans _ (Nat.add_le_add_right (card_union_le ..) _)
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro x hx
    obtain ⟨I,hI,hi⟩ := hcover x hx
    have htr : I ∈ S₁ ∨ I ∈ S₂ ∨ I ∈ S₃ := by
      have := (hS I hI).2
      simp only [S₁,S₂,S₃,mem_filter]; grind
    have hxb := (mem_integralPoints.mp hx).1
    rcases htr with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_integralPoints.mpr
        ⟨hxb,Set.mem_iUnion₂.mpr ⟨I,h,hi⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_integralPoints.mpr
        ⟨hxb,Set.mem_iUnion₂.mpr ⟨I,h,hi⟩⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,I,h,hi⟩)
  have hsub (V : Finset Curve) (hv : V ⊆ S) : (↑(∑ I ∈ V, δ I) : ℝ) ≤ budget d B :=
    (Nat.cast_le.mpr (sum_le_sum_of_subset hv)).trans hb
  have h₁ : (count (⋃ I ∈ S₁, idealZeroLocus I) B : ℝ) ≤ J*(d:ℝ)^18*B + budget d B := by
    apply (hj f htop (by omega) B (by positivity) S₁ ?_ ?_).trans
    · have hcard : S₁.card ≤ ∑ I ∈ S₁, δ I := by
        simpa using sum_le_sum (f := fun _ => (1 : ℕ)) (g := δ) (s := S₁) (fun I hi => (hS I (mem_filter.mp hi).1).2)
      exact add_le_add (by unfold d at *; gcongr; norm_num)
        ((Nat.cast_le.mpr hcard).trans (hsub _ (filter_subset ..)))
    · intro I hi
      obtain ⟨hI,he⟩ := mem_filter.mp hi
      have h := (hS I hI).1
      exact ⟨h.isPrime,h.height_eq,he ▸ h.degree⟩
    · exact fun I h => (hS I (mem_filter.mp h).1).1.mem
  have h₂ : (count (⋃ I ∈ S₂, idealZeroLocus I) B : ℝ) ≤ A*(budget d B * weight d L U B) := by
    have hw : 0 ≤ weight d L U B := by
      unfold weight budget
      have := auxiliaryConstant_pos 1
      split <;> positivity
    apply (Nat.cast_le.mpr (count_biUnion_finset_le S₂ _ B)).trans
    rw [Nat.cast_sum]
    have he := hsub S₂ (filter_subset ..)
    rw [Nat.cast_sum] at he
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hw) hA.le)
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro I hi
    obtain ⟨hi,hn,hret⟩ := mem_filter.mp hi
    obtain ⟨h,hpos⟩ := hS I hi
    exact (ha I h.isPrime _ hpos h.degree B hB).trans (mul_le_mul_of_nonneg_left
      (curve_cost hL hB hU hu hn hret ((Nat.cast_le.mpr (single_le_sum
        (fun _ _ => Nat.zero_le _) hi)).trans hb)) hA.le)
  have h₃ : (T.card : ℝ) ≤ C*(d:ℝ)^18 *B := by
    by_cases he : d < 16
    · apply le_trans _ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le
        (one_le_pow₀ hd1)) (by positivity))
      refine hr f hir htop hp hd he.le B U hB hU hu huB S₃ δ (fun I hi =>
        ⟨(hS I (mem_filter.mp hi).1).1,(mem_filter.mp hi).2.1⟩) (hsub _ (filter_subset ..)) T ?_
      intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact ⟨(mem_integer_zeros.mp hx).1,(mem_integer_zeros.mp hx).2,h⟩
    simp [T,S₃,he]; positivity
  have ht : budget d B + A*(budget d B*weight d L U B) ≤ M*(d:ℝ)^18*B :=
    total_cost hd hL hA hB hU hu huB
  apply hpart.trans
  change _ ≤ (J+M+C)*(d:ℝ)^18*B
  linarith only [h₁,h₂,h₃,ht]

end Surface
open Surface

/-- The affine surface bound, uniformly in the equation and degree. -/
theorem affine_surface_dimension_growth :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : MvPolynomial (Fin 3) ℤ,
      HasAbsIrreducibleTopForm f →
      5 ≤ f.totalDegree → ∀ B : ℝ, 1 ≤ B →
      (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
        C * (f.totalDegree : ℝ) ^ 18 * B := by
  obtain ⟨C,hC,h⟩ := primitive_bound
  refine ⟨C,hC,?_⟩
  intro f htop hd B hB
  obtain ⟨c,u,hc,hp,he⟩ := exists_primitive_integer_factor f (by aesop)
  obtain ⟨hu,ht⟩ := absolute_top_irreducible_of_integer_scalar_factor hc he htop
  have hz : zeroLocus (map (Int.castRingHom ℚ) f) = zeroLocus (rat u) := by
    ext x
    change eval x (map (Int.castRingHom ℚ) f) = 0 ↔ eval x (rat u) = 0
    simp [he,hc,rat]
  rw [hz,← hu]
  exact h u hp ht (by omega) B hB

end
end CCDN
