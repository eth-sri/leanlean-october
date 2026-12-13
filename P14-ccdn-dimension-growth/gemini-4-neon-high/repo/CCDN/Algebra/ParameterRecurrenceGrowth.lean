/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ParameterPowerSpan
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.SimpleRing.Principal
import CCDN.Hilbert.AffineCurveDegree

@[expose] public section
namespace CCDN
noncomputable section

theorem parameter_recurrence_slope_le {K A F : Type*} [Field K]
    [AddCommGroup A] [Module K A] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Module.Finite (RatFunc K) F]
    (V : ℕ → Submodule K A) [∀ n, Module.Finite K (V n)]
    (L : A →ₗ[K] A) (φ : A →ₗ[K] F) (hφ : Function.Injective φ)
    (hL : ∀ x, φ (L x) = algebraMap (RatFunc K) F RatFunc.X * φ x)
    (N : ℕ) (hrec : ∀ n ≥ N, V (n + 1) = V n ⊔ (V n).map L)
    (d : ℕ) (hdegree : ∃ M : ℕ, ∃ c : ℤ, ∀ n ≥ M, (Module.finrank K (V n) : ℤ) = (d : ℤ) * n + c) :
    d ≤ Module.finrank (RatFunc K) F := by
  classical
  let b := Module.finBasis K (V N)
  let u := algebraMap (RatFunc K) F RatFunc.X
  let v := Module.finBasis (RatFunc K) F
  let r := Module.finrank (RatFunc K) F
  obtain ⟨q₀, hq₀⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial K))
    (fun t : Fin (Module.finrank K (V N)) × Fin r => v.repr (φ (b t.1).val) t.2)
  choose p hp using hq₀
  let D := Finset.univ.sup (fun t : Fin (Module.finrank K (V N)) × Fin r => (p t).natDegree)
  let q := algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) q₀.val)
  have hq : q ≠ 0 := (map_ne_zero_iff (algebraMap (RatFunc K) F) (algebraMap (RatFunc K) F).injective).mpr
    (RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp q₀.property))
  have hpeval (P : Polynomial K) : algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) P) = Polynomial.aeval u P :=
    congrArg (fun f => f P) (Polynomial.algHom_ext (by simp [u, RatFunc.algebraMap_X]) :
      (IsScalarTower.toAlgHom K (RatFunc K) F).comp (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)) = Polynomial.aeval u)
  have hD (j : Fin (Module.finrank K (V N))) : q * φ (b j).val ∈ parameterPowerSpan K u v D := by
    rw [← v.sum_repr (φ (b j).val), Finset.mul_sum]
    refine (parameterPowerSpan K u v D).sum_mem fun i _ => ?_
    have he : q * (v.repr (φ (b j).val) i • v i) = Polynomial.aeval u (p (j, i)) * v i := by
      rw [Algebra.smul_def, ← mul_assoc]
      change (algebraMap (RatFunc K) F _ * algebraMap (RatFunc K) F _) * _ = _
      rw [← map_mul, ← (hp (j, i)).trans (Algebra.smul_def _ _), hpeval]
    rw [he]
    exact polynomial_parameter_mul_mem u v i (p (j, i)) D
      (Finset.le_sup (f := fun t : Fin (Module.finrank K (V N)) × Fin r => (p t).natDegree) (Finset.mem_univ (j, i)))
  let T := (LinearMap.mulLeft K q).comp φ
  have hTi : Function.Injective T := fun _ _ h => hφ (mul_left_cancel₀ hq h)
  have hbound (m : ℕ) : ∀ x ∈ V (N + m), T x ∈ parameterPowerSpan K u v (D + m) := by
    induction m with
    | zero =>
      intro x hx
      have he : T x = ∑ i, b.repr ⟨x, hx⟩ i • (q * φ (b i).val) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, T, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, Finset.mul_sum, mul_smul_comm] using
            (congrArg (fun z : V N => T z.val) (b.sum_repr ⟨x, hx⟩)).symm
      rw [he]; exact (parameterPowerSpan K u v D).sum_mem fun i _ => (parameterPowerSpan K u v D).smul_mem _ (hD i)
    | succ m ih =>
      intro x hx
      rw [show N + (m + 1) = (N + m) + 1 by omega, hrec (N + m) (by omega)] at hx
      obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, show T (L z) = u * T z by change q * φ (L z) = u * (q * φ z); rw [hL]; ring]
      exact (parameterPowerSpan K u v (D + (m + 1))).add_mem (parameterPowerSpan_mono u v (by omega) (ih y hy))
        (by simpa only [Nat.add_assoc] using parameterPowerSpan_mul_mem u v (D + m) (ih z hz))
  obtain ⟨M, c, hc⟩ := hdegree
  exact eventual_linear_slope_le (fun m => Module.finrank K (V (N + m))) (fun m => r * (D + m + 1)) d r
    ⟨M, (d : ℤ) * N + c, fun m hm => by rw [hc (N + m) (by omega)]; push_cast; ring⟩
    ⟨0, (r : ℤ) * (D + 1), fun _ _ => by push_cast; ring⟩ fun m =>
      (LinearMap.finrank_le_finrank_of_injective (f := (T.comp (V (N + m)).subtype).codRestrict _ fun x => hbound m x.val x.property)
        fun _ _ h => Subtype.ext (hTi (congrArg Subtype.val h))).trans
          (by simpa only [Fintype.card_fin, Nat.add_assoc] using parameterPowerSpan_finrank_le u v (D + m))

end
end CCDN
