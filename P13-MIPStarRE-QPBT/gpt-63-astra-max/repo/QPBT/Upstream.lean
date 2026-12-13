module

public import MIPStarRE.Quantum.Measurement
public import MIPStarRE.Quantum.FiniteMatrix.BlockDiagonal
public import MIPStarRE.LDT.Basic.DistributionAvg
public import MIPStarRE.LDT.Basic.TensorPlacement
public import MIPStarRE.LDT.Preliminaries.FiniteFields

/-!
# Public helpers for the upstream LIDT interface

These finite-sum and measurement lemmas support the QPBT without modifying its LIDT dependency.
The marginal-state construction and rank-zero argument adapt the private proofs in
`LionSR/MIPStarRE`, commit `5fc363bc8b77b1a6bbdaaeea634f1b0f3ff0ad79`, module
`MIPStarRE.LDT.MakingMeasurementsProjective.LocalityPreservingRepair`.
The remaining lemmas are QPBT extensions of the upstream measurement and distribution APIs.
Their proofs use the public definitions and Mathlib finite-dimensional linear algebra.
-/

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.Quantum.Measurement
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {α β : Type*} [Fintype α] [Fintype β]

/-- A complete measurement is determined by its effects. -/
theorem ext {M N : Measurement α d} (h : ∀ a, M.effect a = N.effect a) :
    M = N := by
  cases M with
  | mk M hM =>
      cases N with
      | mk N hN =>
          cases M with
          | mk effectM posM leM =>
              cases N with
              | mk effectN posN leN =>
                  simp only at h
                  have heffect := funext h
                  subst effectN
                  rfl

/-- Relabeling along `f` and then along `g` is relabeling along `g ∘ f`: the
fiber of `g ∘ f` over `c` is the disjoint union of the fibers of `f` over the
fiber of `g` over `c`, and regrouping a finite sum of effects along it does not
change the sum. -/
theorem postprocess_comp {γ : Type*} [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : Measurement α d) (f : α → β) (g : β → γ) :
    (M.postprocess f).postprocess g = M.postprocess (fun a => g (f a)) := by
  classical
  apply ext
  intro c
  calc
    ((M.postprocess f).postprocess g).effect c =
        ∑ b : β, if g b = c then
          ∑ a : α, if f a = b then M.effect a else 0
        else 0 := by
          change (∑ b ∈ Finset.univ.filter (fun b : β => g b = c),
            ∑ a ∈ Finset.univ.filter (fun a : α => f a = b), M.effect a) = _
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hgb : g b = c
          · simp only [hgb, ite_true]
            rw [Finset.sum_filter]
          · simp [hgb]
    _ = ∑ b : β, ∑ a : α,
        if g b = c ∧ f a = b then M.effect a else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hgc : g b = c <;> simp [hgc]
    _ = ∑ a : α, ∑ b : β,
        if g b = c ∧ f a = b then M.effect a else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ a : α,
        if g (f a) = c then M.effect a else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases hgc : g (f a) = c
          · rw [Finset.sum_eq_single (f a)]
            · simp
            · intro b _ hba
              by_cases hfa : f a = b
              · exact (hba hfa.symm).elim
              · simp [hfa]
            · simp
          · have hzero :
                (∑ b : β,
                  if g b = c ∧ f a = b then M.effect a else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro b _
              by_cases hfa : f a = b
              · subst b
                simp [hgc]
              · simp [hfa]
            simp [hgc, hzero]
    _ = (M.postprocess (fun a => g (f a))).effect c := by
          change _ = ∑ a ∈ Finset.univ.filter (fun a : α => g (f a) = c), _
          rw [Finset.sum_filter]

end MIPStarRE.Quantum.Measurement

namespace MIPStarRE.LDT

/-- A uniform average over a finite type is its normalized finite sum. -/
theorem avgOver_uniform_eq_inv_card_mul_sum {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] (f : α → ℝ) :
    avgOver (uniformDistribution α) f = (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := by
  unfold avgOver uniformDistribution Distribution.uniformOnFinset
  simp [Finset.mem_univ, ite_true, Finset.card_univ, one_div, Finset.mul_sum]

end MIPStarRE.LDT

namespace MIPStarRE.LDT.Preliminaries

variable {p : ℕ} [Fact p.Prime]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourier orthogonality for the canonical character over an arbitrary finite
coordinate type. This is the finite-index reindexing of
`prop:fourier-fact-vector`. -/
theorem expect_ffChar_sum_mul (v : ι → F) :
    𝔼 u : (ι → F), ffChar (p := p) (F := F) (∑ i, u i * v i) =
      if v = 0 then (1 : ℂ) else 0 := by
  let eι := Fintype.equivFin ι
  let reindex : (ι → F) ≃ (Fin (Fintype.card ι) → F) :=
    { toFun := fun u j => u (eι.symm j)
      invFun := fun u i => u (eι i)
      left_inv := fun u => by
        funext i
        simp
      right_inv := fun u => by
        funext j
        simp }
  let v' := reindex v
  trans 𝔼 u : (Fin (Fintype.card ι) → F),
      ffVecChar (p := p) (F := F) v' u
  · refine Finset.expect_equiv reindex (by simp) ?_
    intro u _
    rw [ffVecChar_apply]
    congr 2
    exact Fintype.sum_equiv eι
      (fun i => u i * v i)
      (fun j => reindex u j * v' j)
      (fun i => by simp [reindex, v'])
  rw [fourier_fact_vector v']
  have reindex_zero : reindex (0 : ι → F) = 0 := by
    ext j
    rfl
  by_cases hv : v = 0
  · subst v
    rw [show v' = 0 by exact reindex_zero]
    simp
  · have hv' : v' ≠ 0 := by
      intro hv'
      apply hv
      apply reindex.injective
      assumption
    simp [hv, hv']

end MIPStarRE.LDT.Preliminaries

namespace MIPStarRE.LDT.MakingMeasurementsProjective
open MIPStarRE.LDT

end MIPStarRE.LDT.MakingMeasurementsProjective
