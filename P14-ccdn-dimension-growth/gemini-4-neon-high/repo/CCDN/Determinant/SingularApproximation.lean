/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.MvPolynomial.Ideal
import CCDN.Determinant.ModularOriginGenerators
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma origin_power_eval_dvd {σ : Type*} (p : ℤ) (x : σ → ℤ) (hx : ∀ j, p ∣ x j)
    {N : ℕ} {u : MvPolynomial σ ℤ} (hu : u ∈ idealOfVars σ ℤ ^ N) :
    p ^ N ∣ eval x u := by
  have hI : idealOfVars σ ℤ ≤ (Ideal.span {p}).comap (eval x) :=
    Ideal.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ by change eval x (X j) ∈ Ideal.span {p}; rw [eval_X]; exact Ideal.mem_span_singleton.mpr (hx j)
  have hmem : eval x u ∈ (Ideal.span {p}) ^ N := ((pow_le_pow_left' hI N).trans (Ideal.le_comap_pow (eval x) N)) hu
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem

lemma integer_generators_approximate_mod {σ : Type*} {p N : ℕ} (f : MvPolynomial σ ℤ)
    (r : ℕ → ℕ) (g : (k : ℕ) → Fin (r k) → MvPolynomial σ ℤ)
    (hrep : ∀ u, ∃ (c : (k : Fin N) → Fin (r k.val) → ℤ) (h v w : MvPolynomial σ ℤ),
      v ∈ idealOfVars σ ℤ ^ N ∧
      u - ∑ k : Fin N, ∑ j, c k j • g k.val j = f * h + v + C (p : ℤ) * w)
    (u : MvPolynomial σ ℤ) :
    ∃ c : (k : Fin N) → Fin (r k.val) → ℤ, ∀ x : σ → ℤ,
      (p : ℤ) ^ N ∣ eval x f → (∀ j, (p : ℤ) ∣ x j) →
      (p : ℤ) ^ N ∣ eval x u - ∑ k : Fin N, ∑ j, c k j * eval x (g k.val j) := by
  suffices hprec : ∀ k ≤ N, ∀ u : MvPolynomial σ ℤ,
      ∃ c : (j : Fin N) → Fin (r j.val) → ℤ, ∀ x : σ → ℤ,
        (p : ℤ) ^ N ∣ eval x f → (∀ j, (p : ℤ) ∣ x j) →
        (p : ℤ) ^ k ∣ eval x u - ∑ j : Fin N, ∑ l, c j l * eval x (g j.val l) from hprec N le_rfl u
  intro k; induction k with
  | zero => exact fun _ _ => ⟨fun _ _ => 0, fun _ _ _ => by simp⟩
  | succ k ih =>
    intro hk u
    obtain ⟨c, h, v, w, hv, he⟩ := hrep u
    obtain ⟨b, hb⟩ := ih (by omega) w
    refine ⟨fun j l => c j l + (p : ℤ) * b j l, fun x hfx hx => ?_⟩
    have heval := congrArg (eval x) he
    simp only [eval_sub, eval_add, map_sum, smul_eq_C_mul, eval_mul, eval_C] at heval
    rw [show eval x u - ∑ j : Fin N, ∑ l, (c j l + (p : ℤ) * b j l) * eval x (g j.val l) =
      eval x f * eval x h + eval x v + (p : ℤ) * (eval x w - ∑ j : Fin N, ∑ l, b j l * eval x (g j.val l)) by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; linear_combination heval]
    exact dvd_add (dvd_add ((pow_dvd_pow (p : ℤ) hk).trans (dvd_mul_of_dvd_left hfx _))
      ((pow_dvd_pow (p : ℤ) hk).trans (origin_power_eval_dvd (p : ℤ) x hx hv)))
      (by simpa only [pow_succ, mul_comm (p : ℤ)] using mul_dvd_mul_left (p : ℤ) (hb x hfx hx))

theorem exists_singular_plane_approximation_mod {p μ : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) ℤ)
    (hf : map (Int.castRingHom (ZMod p)) f ∈ idealOfVars (Fin 2) (ZMod p) ^ μ)
    (hμ : homogeneousComponent μ (map (Int.castRingHom (ZMod p)) f) ≠ 0) :
    ∃ (r : ℕ → ℕ) (g : (k : ℕ) → Fin (r k) → MvPolynomial (Fin 2) ℤ),
      (∀ k, r k ≤ μ) ∧ (∀ k j, (g k j).IsHomogeneous k) ∧
      ∀ N u, ∃ c : (k : Fin N) → Fin (r k.val) → ℤ, ∀ x : Fin 2 → ℤ,
        (p : ℤ) ^ N ∣ eval x f → (∀ j, (p : ℤ) ∣ x j) →
        (p : ℤ) ^ N ∣ eval x u - ∑ k : Fin N, ∑ j, c k j * eval x (g k.val j) := by
  obtain ⟨r, g, hr, hg, hrep⟩ := exists_integer_origin_generators f hf hμ
  exact ⟨r, g, hr, hg, fun N u => integer_generators_approximate_mod f r g (hrep N) u⟩

end
end CCDN
