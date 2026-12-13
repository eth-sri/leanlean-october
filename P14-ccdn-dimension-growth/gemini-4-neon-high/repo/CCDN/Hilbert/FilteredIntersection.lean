/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import CCDN.ForMathlib.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Filtered multiples in a two-equation ideal. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def filteredMultiples {K σ : Type*} [Field K] (f : MvPolynomial σ K) (N : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  (restrictTotalDegree σ K (N - f.totalDegree)).map (LinearMap.mulLeft K f)

lemma mem_filteredMultiples {K σ : Type*} [Field K] (f x : MvPolynomial σ K) (N : ℕ) :
    x ∈ filteredMultiples f N ↔ ∃ u, u.totalDegree ≤ N - f.totalDegree ∧ f * u = x := by
  simp [filteredMultiples, Submodule.mem_map, mem_restrictTotalDegree, LinearMap.mulLeft_apply]

lemma filteredMultiples_le_degree {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    {N : ℕ} (hN : f.totalDegree ≤ N) : filteredMultiples f N ≤ restrictTotalDegree σ K N := by
  intro x hx; obtain ⟨u, hu, rfl⟩ := (mem_filteredMultiples f x N).mp hx
  rw [mem_restrictTotalDegree]; exact (totalDegree_mul _ _).trans (by omega)

instance filteredMultiples_finite {K σ : Type*} [Field K] [Finite σ]
    (f : MvPolynomial σ K) (N : ℕ) : Module.Finite K (filteredMultiples f N) := by
  unfold filteredMultiples; infer_instance

lemma filteredMultiples_finrank {K σ : Type*} [Field K] (f : MvPolynomial σ K)
    (hf : f ≠ 0) (N : ℕ) :
    Module.finrank K (filteredMultiples f N) =
      Module.finrank K (restrictTotalDegree σ K (N - f.totalDegree)) :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft K f) (fun _ _ h => mul_left_cancel₀ hf h) _).finrank_eq.symm

lemma finrank_map_add_kernel_subspace_le {K M W : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]
    (φ : M →ₗ[K] W) (V U : Submodule K M) [Module.Finite K V]
    (hUV : U ≤ V) (hUker : U ≤ φ.ker) :
    Module.finrank K (V.map φ) + Module.finrank K U ≤ Module.finrank K V := by
  have := φ.finrank_map_add_finrank_inf_ker V
  have := Submodule.finrank_mono (le_inf hUV hUker); omega

def filteredCoordinateSpace {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (N : ℕ) : Submodule K (MvPolynomial σ K ⧸ I) :=
  (restrictTotalDegree σ K N).map (Ideal.Quotient.mkₐ K I).toLinearMap

instance filteredCoordinateSpace_finite {K σ : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (N : ℕ) : Module.Finite K (filteredCoordinateSpace I N) := by
  unfold filteredCoordinateSpace; infer_instance

def HasFilteredCurveDegree {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) (d : ℕ) :
    Prop :=
  ∃ N : ℕ, ∃ c : ℤ, ∀ M ≥ N,
    (Module.finrank K (filteredCoordinateSpace I M) : ℤ) = (d : ℤ) * M + c

theorem filteredCoordinateSpace_finrank_bound {K σ : Type*} [Field K] [Finite σ]
    {f g : MvPolynomial σ K} (hf : Prime f) (hfg : ¬ f ∣ g)
    (I : Ideal (MvPolynomial σ K)) (hIf : f ∈ I) (hIg : g ∈ I)
    {N : ℕ} (hN : f.totalDegree + g.totalDegree ≤ N) :
    Module.finrank K (filteredCoordinateSpace I N) +
      Module.finrank K (restrictTotalDegree σ K (N - f.totalDegree)) +
      Module.finrank K (restrictTotalDegree σ K (N - g.totalDegree)) ≤
      Module.finrank K (restrictTotalDegree σ K N) +
      Module.finrank K (restrictTotalDegree σ K (N - (f.totalDegree + g.totalDegree))) := by
  have hg : g ≠ 0 := fun h => hfg (h ▸ dvd_zero f)
  have hprod := totalDegree_mul_of_isDomain hf.ne_zero hg
  have hinf : filteredMultiples f N ⊓ filteredMultiples g N = filteredMultiples (f * g) N := by
    ext x; constructor
    · rintro ⟨hxf, hxg⟩
      obtain ⟨u, hu, hux⟩ := (mem_filteredMultiples f x N).mp hxf
      obtain ⟨v, hv, hvx⟩ := (mem_filteredMultiples g x N).mp hxg
      obtain ⟨w, hw⟩ := (hf.dvd_or_dvd ⟨u, hux.trans hvx.symm |>.symm⟩).resolve_left hfg
      have huw : u = g * w := mul_left_cancel₀ hf.ne_zero (by rw [hux, ← hvx, hw]; ring)
      refine (mem_filteredMultiples (f * g) x N).mpr ⟨w, ?_, by rw [mul_assoc, ← huw, hux]⟩
      rw [hprod]; by_cases hw0 : w = 0
      · simp [hw0]
      · rw [hw, totalDegree_mul_of_isDomain hf.ne_zero hw0] at hv; omega
    · intro hx; obtain ⟨w, hw, hwx⟩ := (mem_filteredMultiples (f * g) x N).mp hx; rw [hprod] at hw
      exact ⟨(mem_filteredMultiples f x N).mpr ⟨g * w, (totalDegree_mul _ _).trans (by omega), by simpa [mul_assoc] using hwx⟩,
        (mem_filteredMultiples g x N).mpr ⟨f * w, (totalDegree_mul _ _).trans (by omega), by simpa [mul_assoc, mul_comm, mul_left_comm] using hwx⟩⟩
  have heq := Submodule.finrank_sup_add_finrank_inf_eq (filteredMultiples f N) (filteredMultiples g N)
  rw [hinf, filteredMultiples_finrank _ hf.ne_zero, filteredMultiples_finrank _ hg,
    filteredMultiples_finrank _ (mul_ne_zero hf.ne_zero hg), hprod] at heq
  let φ := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hker (p : MvPolynomial σ K) (hp : p ∈ I) : filteredMultiples p N ≤ φ.ker := fun x hx => by
    obtain ⟨u, _, rfl⟩ := (mem_filteredMultiples p x N).mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right u hp)
  have hbound := finrank_map_add_kernel_subspace_le φ (restrictTotalDegree σ K N)
    (filteredMultiples f N ⊔ filteredMultiples g N)
    (sup_le (filteredMultiples_le_degree f (by omega)) (filteredMultiples_le_degree g (by omega)))
    (sup_le (hker f hIf) (hker g hIg))
  change Module.finrank K (filteredCoordinateSpace I N) + _ ≤ _ at hbound; omega

theorem exists_filtered_polynomial_basis {K σ : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (D : ℕ) :
    ∃ h : Fin (Module.finrank K (filteredCoordinateSpace I D)) → MvPolynomial σ K,
      (∀ i, (h i).totalDegree ≤ D) ∧
      LinearIndependent K (fun i => (Ideal.Quotient.mkₐ K I) (h i)) := by
  classical
  let b := Module.finBasis K (filteredCoordinateSpace I D)
  have hlift (i) : ∃ h : MvPolynomial σ K, h.totalDegree ≤ D ∧ (Ideal.Quotient.mkₐ K I) h = (b i).1 := by
    obtain ⟨h, hh, he⟩ := Submodule.mem_map.mp (b i).2
    exact ⟨h, (mem_restrictTotalDegree _ _ _).mp hh, he⟩
  choose h hd he using hlift
  refine ⟨h, hd, ?_⟩; simp only [he]
  exact b.linearIndependent.map' (filteredCoordinateSpace I D).subtype (Submodule.ker_subtype _)

lemma filteredCoordinateSpace_finrank_antitone_ideal
    {K σ : Type*} [Field K] [Fintype σ]
    (I J : Ideal (MvPolynomial σ K)) (hIJ : I ≤ J) (N : ℕ) :
    Module.finrank K (filteredCoordinateSpace J N) ≤
      Module.finrank K (filteredCoordinateSpace I N) := by
  let φ : (MvPolynomial σ K ⧸ I) →ₐ[K] (MvPolynomial σ K ⧸ J) :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ K J)
      (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hf))
  have hmap : (filteredCoordinateSpace I N).map φ.toLinearMap = filteredCoordinateSpace J N := by
    ext x; constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact Submodule.mem_map.mpr ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact Submodule.mem_map.mpr ⟨Ideal.Quotient.mk I f, Submodule.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
  have hh := finrank_map_add_kernel_subspace_le φ.toLinearMap (filteredCoordinateSpace I N) ⊥ bot_le bot_le
  rw [hmap] at hh; simpa using hh

end
end CCDN
