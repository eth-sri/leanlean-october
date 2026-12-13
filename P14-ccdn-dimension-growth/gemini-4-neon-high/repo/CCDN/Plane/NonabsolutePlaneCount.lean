/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
import CCDN.Algebra.PolynomialLinearDescent
import CCDN.ForMathlib.MvPolynomial
import CCDN.Plane.Bezout
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Irreducible base-field plane curves that split over an extension have at most d² points. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private lemma plane_extension_section_card_le {k K τ : Type*}
    [Field k] [Field K] [Algebra k K] [Fintype τ] [DecidableEq τ]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f)
    (q : MvPolynomial (Fin 2) K) (hq : q ≠ 0) (hqd : q.totalDegree < f.totalDegree)
    (w : τ → Fin 2 → k) (hwi : Function.Injective w)
    (hwf : ∀ i, eval (w i) f = 0) (hwq : ∀ i, eval (algebraMap k K ∘ w i) q = 0) :
    Fintype.card τ ≤ f.totalDegree * q.totalDegree := by
  obtain ⟨g₀, hg₀, hdeg₀, hzero⟩ := exists_nonzero_polynomial_linear_descent (k := k) q hq
  exact (plane_common_zeros_card_le f g₀ hf (fun hdiv => by have := totalDegree_le_of_dvd_of_isDomain hdiv hg₀; omega)
    w hwi hwf fun i => hzero (w i) (hwq i)).trans (Nat.mul_le_mul_left _ hdeg₀)

theorem nonabsolute_plane_points_card_le {k K ι : Type*}
    [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) (hd : 0 < f.totalDegree)
    (hred : ¬ Irreducible (MvPolynomial.map (algebraMap k K) f))
    (z : ι → Fin 2 → k) (hinj : Function.Injective z) (hz : ∀ i, eval (z i) f = 0) :
    Fintype.card ι ≤ f.totalDegree ^ 2 := by
  classical
  have hmap0 : MvPolynomial.map (algebraMap k K) f ≠ 0 := fun he =>
    hf.ne_zero ((map_injective _ (algebraMap k K).injective) (by simpa using he))
  have hmapu : ¬ IsUnit (MvPolynomial.map (algebraMap k K) f) := fun hu =>
    hd.ne' <| by simpa only [totalDegree_map_of_injective (algebraMap k K).injective] using
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have hfac : ∃ g h : MvPolynomial (Fin 2) K, MvPolynomial.map (algebraMap k K) f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra! hn; exact hred ⟨hmapu, fun g h he => (em (IsUnit g)).imp_right (hn g h he)⟩
  obtain ⟨g, h, hfac, hgu, hhu⟩ := hfac
  have hg : g ≠ 0 := fun he => hmap0 (by simp [hfac, he])
  have hh : h ≠ 0 := fun he => hmap0 (by simp [hfac, he])
  have hgd := totalDegree_pos_of_ne_zero_of_not_isUnit hg hgu
  have hhd := totalDegree_pos_of_ne_zero_of_not_isUnit hh hhu
  have hdegree : g.totalDegree + h.totalDegree = f.totalDegree := by
    have hm := totalDegree_map_of_injective (algebraMap k K).injective f
    rwa [hfac, totalDegree_mul_of_isDomain hg hh] at hm
  let S := Finset.univ.filter fun i : ι => eval (algebraMap k K ∘ z i) g = 0
  let T := Finset.univ.filter fun i : ι => ¬ eval (algebraMap k K ∘ z i) g = 0
  have hs := plane_extension_section_card_le f hf g hg (by omega)
    (fun i : S => z i.1) (hinj.comp Subtype.val_injective) (fun i => hz i.1) (fun i => (Finset.mem_filter.mp i.2).2)
  have ht := plane_extension_section_card_le f hf h hh (by omega)
    (fun i : T => z i.1) (hinj.comp Subtype.val_injective) (fun i => hz i.1) fun i => by
      have he := congrArg (algebraMap k K) (hz i.1)
      rw [map_eval, hfac, eval_mul, map_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (Finset.mem_filter.mp i.2).2
  simp only [Fintype.card_coe] at hs ht
  have hsum : S.card + T.card = Fintype.card ι := by
    simpa only [Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : ι => eval (algebraMap k K ∘ z i) g = 0)
  calc Fintype.card ι = S.card + T.card := hsum.symm
    _ ≤ f.totalDegree * g.totalDegree + f.totalDegree * h.totalDegree := Nat.add_le_add hs ht
    _ = f.totalDegree ^ 2 := by rw [← Nat.mul_add, hdegree, pow_two]

end
end CCDN
