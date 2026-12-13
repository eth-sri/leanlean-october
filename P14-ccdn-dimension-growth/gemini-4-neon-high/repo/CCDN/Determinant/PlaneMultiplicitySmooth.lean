/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.SingularReduction
import CCDN.Determinant.PlaneSingularities

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem singular_of_origin_order_ge_two {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) (a : σ → K) {μ : ℕ} (hμ : 2 ≤ μ)
    (hf : originShift a f ∈ idealOfVars σ K ^ μ) :
    ∀ j, eval a (pderiv j f) = 0 := fun j => by
  rw [← eval_zero_originShift, ← pderiv_originShift, eval_zero]
  have hz {u : MvPolynomial σ K} (hu : u ∈ idealOfVars σ K) : constantCoeff u = 0 :=
    (Ideal.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ by simp : idealOfVars σ K ≤ RingHom.ker constantCoeff) hu
  have h2 : originShift a f ∈ idealOfVars σ K * idealOfVars σ K := by rw [← sq]; exact Ideal.pow_le_pow_right hμ hf
  exact Submodule.mul_induction_on h2 (fun u hu v hv => by simp [hz hu, hz hv])
    (fun _ _ h₁ h₂ => by simp [h₁, h₂])

theorem origin_order_eq_one_of_smooth {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) (a : σ → K) {μ : ℕ} (hμ : 0 < μ)
    (hf : originShift a f ∈ idealOfVars σ K ^ μ)
    (hs : ∃ j, eval a (pderiv j f) ≠ 0) : μ = 1 := by
  by_contra h; obtain ⟨j, hj⟩ := hs; exact hj (singular_of_origin_order_ge_two f a (by omega) hf j)

theorem planeTotalMultiplicity_le_card_add_correction {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) ℤ)
    (hf : Irreducible (map (Int.castRingHom (ZMod p)) f))
    (hpos : 0 < (map (Int.castRingHom (ZMod p)) f).totalDegree)
    (hchar : f.totalDegree < p) :
    planeTotalMultiplicity f p hf.ne_zero ≤
      Fintype.card (PlaneResidue f p) + f.totalDegree ^ 2 * (f.totalDegree - 1) := by
  classical
  let S := Finset.univ.filter fun a : PlaneResidue f p => 2 ≤ planeResidueMultiplicity f p hf.ne_zero a
  have hd : (map (Int.castRingHom (ZMod p)) f).totalDegree ≤ f.totalDegree := by
    rw [map_eq_eval₂Hom_C_comp]; exact linear_eval₂_totalDegree_le _ X (fun j => (totalDegree_X j).le) f
  have hS : S.card ≤ f.totalDegree * (f.totalDegree - 1) := by
    have hc := plane_singular_points_card_le (p := p) _ hf hpos (hd.trans_lt hchar)
      (fun a : S => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
      (fun a => by rw [eval_map]; exact a.val.property)
      (fun a j => by
        have hp := (planeResidueMultiplicity_spec f p hf.ne_zero a.val).2.2.1
        change map (Int.castRingHom (ZMod p)) (originShift (planeResidueLift a.val) f) ∈ _ at hp
        rw [originShift_map, show (fun j => (Int.castRingHom (ZMod p)) (planeResidueLift a.val j)) = a.val.val from
          funext (cast_planeResidueLift a.val)] at hp
        exact singular_of_origin_order_ge_two _ a.val.val (Finset.mem_filter.mp a.property).2 hp j)
    exact (by simpa using hc : S.card ≤ _).trans (Nat.mul_le_mul hd (Nat.sub_le_sub_right hd 1))
  have hsum : planeTotalMultiplicity f p hf.ne_zero ≤ Fintype.card (PlaneResidue f p) + S.card * f.totalDegree := by
    calc _ ≤ ∑ a : PlaneResidue f p, (1 + if a ∈ S then f.totalDegree else 0) :=
          Finset.sum_le_sum fun a _ => by
            have := (planeResidueMultiplicity_spec f p hf.ne_zero a).2.1
            by_cases ha : a ∈ S
            · rw [ite_eq_left ha]; omega
            · rw [ite_eq_right ha]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha; omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have := Nat.mul_le_mul_right f.totalDegree hS; nlinarith

end
end CCDN
