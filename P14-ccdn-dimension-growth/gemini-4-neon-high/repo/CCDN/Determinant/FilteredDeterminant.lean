/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.SingularTangent
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial
import CCDN.Determinant.LocalDeterminant
import CCDN.Determinant.ModularOriginGenerators
import CCDN.Determinant.SingularApproximation
import CCDN.ForMathlib.Matrix

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def filtrationExponent (r : ℕ → ℕ) (s : ℕ) : ℕ :=
  Finset.univ.sum fun k : Fin s => s - (Finset.univ.sum fun j : Fin (k.val + 1) => r j.val)

lemma sum_weight_tail_counts_le {s : ℕ} (w : Fin s → ℕ) (K : ℕ) :
    (∑ k : Fin K, (Finset.univ.filter fun i => k.val < w i).card) ≤ ∑ i, w i := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Finset.card_image_of_injective _ Fin.val_injective]
    exact (Finset.card_le_card fun _ hx => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans (by simp)

lemma low_weight_card_le {s N : ℕ} (r : ℕ → ℕ)
    (t : Fin s ↪ ((j : Fin N) × Fin (r j.val))) (k : ℕ) :
    (Finset.univ.filter fun i => (t i).1.val ≤ k).card ≤
      ∑ j : Fin (k + 1), r j.val := by
  classical
  let φ : {i : Fin s // (t i).1.val ≤ k} → ((j : Fin (k + 1)) × Fin (r j.val)) :=
    fun i => ⟨⟨(t i.val).1.val, by omega⟩, (t i.val).2⟩
  have hφ : Function.Injective φ := fun a b h => by
    simp only [φ, Sigma.mk.inj_iff, Fin.mk.injEq] at h
    exact Subtype.ext (t.injective (Sigma.ext (Fin.ext h.1) h.2))
  simpa only [Fintype.card_subtype, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ

theorem pow_dvd_det_of_weighted_factorization_fintype {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {s : ℕ}
    (U : Matrix (Fin s) ι R) (V : Matrix ι (Fin s) R)
    (p : R) (weight : ι → ℕ) (e : ℕ)
    (hV : ∀ i j, p ^ weight i ∣ V i j)
    (he : ∀ t : Fin s ↪ ι, e ≤ ∑ i, weight (t i)) :
    p ^ e ∣ (U * V).det := by
  classical
  let a := (Fintype.equivFin ι).symm
  rw [show U * V = U.submatrix id a * V.submatrix a id from
    Matrix.ext fun i j => (Equiv.sum_comp a fun z => U i z * V z j).symm]
  exact pow_dvd_det_of_weighted_factorization _ _ p (fun z => weight (a z)) e
    (fun i j => hV (a i) j) fun t => he (t.toEmbedding.trans a.toEmbedding)

theorem origin_filtration_pow_dvd_det_mod {p n s e : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (x : Fin s → Fin (n + 1) → ℤ) (hx : ∀ i j, (p : ℤ) ∣ x i j)
    (he : e ≤ filtrationExponent
      (fun k => Module.finrank (ZMod p) (originLayer (map (Int.castRingHom (ZMod p)) f) k)) s)
    (hfx : ∀ i, (p : ℤ) ^ e ∣ eval (x i) f)
    (F : Fin s → MvPolynomial (Fin (n + 1)) ℤ) :
    (p : ℤ) ^ e ∣ (Matrix.of fun i j => eval (x i) (F j)).det := by
  classical
  obtain ⟨r, g, hr, hg, hrep⟩ := exists_integer_hypersurface_generators (p := p) f
  rw [← show r = fun k => Module.finrank (ZMod p) (originLayer (map (Int.castRingHom (ZMod p)) f) k) from funext hr] at he
  choose c hc using fun j => integer_generators_approximate_mod f r g (hrep e) (F j)
  choose U hU using fun (i : Fin s) (z : (k : Fin e) × Fin (r k.val)) =>
    origin_power_eval_dvd (p : ℤ) (x i) (hx i) (homogeneous_mem_origin_power (hg z.1.val z.2))
  let V : Matrix ((k : Fin e) × Fin (r k.val)) (Fin s) ℤ := fun z j => (p : ℤ) ^ z.1.val * c j z.1 z.2
  have hdet : (p : ℤ) ^ e ∣ (Matrix.of U * V).det :=
    pow_dvd_det_of_weighted_factorization_fintype (Matrix.of U) V (p : ℤ) (fun z => z.1.val) e
      (fun _ _ => dvd_mul_right _ _) fun t => he.trans <| le_trans
        (Finset.sum_le_sum fun k _ => by
          have := low_weight_card_le r t k.val
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin s))) (p := fun i => (t i).1.val ≤ k.val)
          simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart; omega)
        (sum_weight_tail_counts_le (fun i => (t i).1.val) s)
  have hd := Matrix.dvd_det_sub_det_of_dvd_sub (Matrix.of fun i j => eval (x i) (F j)) (Matrix.of U * V) ((p : ℤ) ^ e)
    fun i j => by
      rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma]
      have hprod : ∑ k : Fin e, ∑ l, Matrix.of U i ⟨k, l⟩ * V ⟨k, l⟩ j = ∑ k : Fin e, ∑ l, c j k l * eval (x i) (g k.val l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [Matrix.of_apply, hU i ⟨k, l⟩]; dsimp only [V]; ring
      rw [hprod]; exact hc j (x i) (hfx i) (hx i)
  simpa only [sub_add_cancel] using dvd_add hd hdet

end
end CCDN
