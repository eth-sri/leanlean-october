/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hypersurface.IntegerHyperplaneSlices
public import CCDN.Statements
import CCDN.Hypersurface.GoodHyperplane
import CCDN.Algebra.PolynomialPredicates
import CCDN.Hypersurface.AffineHyperplaneSlice

/-!
A dimension induction with a cubic degree cost per hyperplane slice,
using the plane-section detector.

Integer equations for every parallel level of a good hyperplane whose
normal has cubic degree height.
-/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- Renaming the variables of an integer polynomial along an equivalence preserves absolute
irreducibility of its top-degree form. -/
lemma integer_top_irreducible_rename {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ ℤ)
    (hir : HasAbsIrreducibleTopForm f) :
    HasAbsIrreducibleTopForm (rename e f) := by
  dsimp only [HasAbsIrreducibleTopForm, AbsolutelyIrreducible]
  rw [show (rename e f).totalDegree = f.totalDegree from totalDegree_renameEquiv e f,
    ← rename_homogeneousComponent, map_rename]
  exact (MulEquiv.irreducible_iff (f := renameEquiv _ e)).mpr hir

private theorem count_by_graph_slices {m : ℕ} (f : MvPolynomial (Fin (m+1)) ℤ)
    (a : Fin m → ℤ) {H C B : ℝ} (hH : 0 ≤ H) (hB : 1 ≤ B) (hC : 0 ≤ C) (ha : InBox a H)
    (bound : ∀ k, (count (zeroLocus (map (Int.castRingHom ℚ)
      (affineGraphHyperplaneSlice a k (rename (finSuccEquiv m) f)))) B : ℝ) ≤ C) :
    (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
      C * (2 * (B + m * (H*B)) + 1) := by
  let e := finSuccEquiv m
  let z (x : IntPoint (m+1)) := x ∘ e.symm
  let y x := fun i => z x (some i)
  let level x := z x none - ∑ i, a i * y x i
  let S := integralPoints (zeroLocus (map (Int.castRingHom ℚ) f)) B
  apply card_le_of_integer_fibers S level (by positivity) hC
  · intro x hx
    have h := (mem_integer_zeros.mp hx).1
    simp only [level, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    apply (abs_sub _ _).trans
    apply add_le_add (h _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ (H*B) ?_).trans
    · simp
    · intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (h _) (abs_nonneg _) hH
  intro k
  apply le_trans _ (bound k)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn y
  · intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hb, hf⟩ := mem_integer_zeros.mp hx
    apply mem_integer_zeros.mpr
    refine ⟨fun i => hb _, ?_⟩
    have h : (fun i => Option.elim i ((∑ j, a j * y x j) + k) (y x)) = z x := by
      funext i
      cases i with
      | some i => rfl
      | none => change (∑ j, a j * y x j) + k = _; unfold level at he; omega
    rw [affineGraphHyperplaneSlice_eval, h, eval_rename]
    simpa [z, e, Function.comp_def] using hf
  · intro x hx x' hx' hy
    have h := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
    unfold level at h
    rw [hy] at h
    have he : z x = z x' := by
      funext i
      cases i with
      | some i => exact congrFun hy i
      | none => exact sub_left_inj.mp h
    exact funext fun i => by simpa [z] using congrFun he (e i)

private theorem AffineHypersurfaceGrowth.succ {n e : ℕ} (h : AffineHypersurfaceGrowth n e) :
    AffineHypersurfaceGrowth (n + 1) (e + 3) := by
  obtain ⟨C, hC, hbound⟩ := h
  rw [show n + 3 = 3 + n by omega] at hbound
  unfold AffineHypersurfaceGrowth
  rw [show n + 1 + 3 = 3 + n + 1 by omega]
  refine ⟨C * (4 * (3 + n : ℕ) + 3), by positivity, ?_⟩
  intro f hir hd B hB
  let F := rename (finSuccEquiv (3+n)) f
  have hF : F.totalDegree = f.totalDegree := totalDegree_renameEquiv _ _
  have hIr : HasAbsIrreducibleTopForm F := integer_top_irreducible_rename _ f hir
  let T := homogeneousComponent F.totalDegree F
  have ht : T.totalDegree = F.totalDegree :=
    (homogeneousComponent_isHomogeneous _ F).totalDegree (by
      intro hz; exact hIr.ne_zero (by rw [show homogeneousComponent F.totalDegree F = 0 from hz, map_zero]))
  obtain ⟨a, ha, hg⟩ := exists_geometrically_good_hyperplane T hIr (by omega)
  rw [ht, hF] at ha
  have hab : InBox a (2 * (f.totalDegree : ℝ)^3) := fun i => by exact_mod_cast ha i
  apply (count_by_graph_slices f a (by positivity) hB
    (show 0 ≤ C * (f.totalDegree : ℝ)^e * B^(n+1) by positivity) hab ?_).trans
  · have hd1 : (1 : ℝ) ≤ f.totalDegree := by exact_mod_cast (by omega : 1 ≤ f.totalDegree)
    have hB' := le_mul_of_one_le_left (by linarith : 0 ≤ B) (one_le_pow₀ (n := 3) hd1)
    rw [pow_add (f.totalDegree : ℝ), pow_succ B (n+1)]
    apply le_trans (b := C * (f.totalDegree : ℝ)^e * B^(n+1) *
      ((4 * (3+n : ℕ) + 3) * (f.totalDegree : ℝ)^3 * B)) _ (le_of_eq (by ring))
    gcongr
    linarith
  intro k
  have hdeg := affineGraphHyperplaneSlice_degree a k F (by
    intro hz; exact hg.ne_zero (by rw [show graphHyperplaneRestriction a T = 0 from hz, map_zero]))
  have htop : HasAbsIrreducibleTopForm (affineGraphHyperplaneSlice a k F) := by
    unfold HasAbsIrreducibleTopForm
    rwa [hdeg, affineGraphHyperplaneSlice_top]
  simpa only [hdeg, hF] using hbound _ htop (by omega) B hB

/-- Bounded good hyperplanes lift a surface bound with degree exponent `e` to every
higher dimension; each slice adds three to the exponent. -/
theorem affineHypersurfaceGrowth_of_surface {e : ℕ} (h : AffineHypersurfaceGrowth 0 e) :
    ∀ n, AffineHypersurfaceGrowth n (e + 3 * n)
  | 0 => h
  | n + 1 => (affineHypersurfaceGrowth_of_surface h n).succ

end
end CCDN
