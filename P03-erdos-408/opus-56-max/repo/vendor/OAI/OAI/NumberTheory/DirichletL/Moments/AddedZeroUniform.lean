module

public import OAI.NumberTheory.DirichletL.Moments.AddedZero

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAddedZeroUniform

open CenteredMomentAddedZero CenteredMomentRectangle

local notation "O" => ActualEisensteinCubic.O

abbrev Tuple (ι : Type*) := ι ⊕ Fin 2 → Ideal O

variable {ι : Type*}

section
variable {n : ℕ} (e : ι ≃ Fin n)

def coordinateEquiv :
    ι ⊕ Fin 2 ≃ Fin (n + 2) := (e.sumCongr (Equiv.refl (Fin 2))).trans finSumFinEquiv

def tupleEquiv :
    Tuple ι ≃ (Fin (n + 2) → Ideal O) :=
  (coordinateEquiv e).arrowCongr (Equiv.refl (Ideal O))

end

def finiteTupleProduct [Fintype ι] (v : Tuple ι)  := ∏ i, v i

lemma tupleEquiv_plain {n : ℕ} (e : ι ≃ Fin n) (v : Tuple ι) (j : Fin 2) :
    tupleEquiv e v (j.natAdd n) = v (Sum.inr j) := by
  change v _ = _
  have h : coordinateEquiv e (Sum.inr j) = j.natAdd n := by
    simp only [coordinateEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right, Equiv.refl_apply]
  grind

variable [Fintype ι]

theorem tupleProduct_reindex {n : ℕ}
    (e : ι ≃ Fin n) (v : Tuple ι) :
    tupleProduct (tupleEquiv e v) = finiteTupleProduct v := (coordinateEquiv e).symm.prod_comp v

def originalFiniteCoefficient
    (c) (χ) (R) (t)
    (ν : ι → Ideal O → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (b₁ b₂ s) (v)  :=
  (∏ j, ν j (v (Sum.inl j)) * Wslot j (Ideal.absNorm (v (Sum.inl j)) / P j)) *
    idealWeight c χ R t (finiteTupleProduct v) *
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (b₁ * v (Sum.inr 0)) (b₂ * v (Sum.inr 1)) *
    if s ∣ finiteTupleProduct v then 1 else 0

theorem originalCoefficient_reindex {n }
    (e) (c) (χ)
    (R) (t) (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (b₁ b₂ s) (v : Tuple ι) :
    originalCoefficient n c χ R t (fun j => ν (e.symm j)) (fun j => Wslot (e.symm j))
      (fun j => P (e.symm j)) W₁ W₂ X₁ X₂ Y₁ Y₂ b₁ b₂ s (tupleEquiv e v) =
    originalFiniteCoefficient c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ b₁ b₂ s v := by
  have hslot (j : Fin n) : tupleEquiv e v (j.castAdd 2) = v (Sum.inl (e.symm j)) := by
    simpa only [Equiv.apply_symm_apply] using by
        change v _ = _
        have h : coordinateEquiv e (Sum.inl (e.symm j)) = (e (e.symm j)).castAdd 2 := by
          simp only [coordinateEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, finSumFinEquiv_apply_left]
        grind
  have hp₀ : ⟨n, by omega⟩ = (0 : Fin 2).natAdd n := by ext; simp
  have hp₁ : ⟨n + 1, by omega⟩ = (1 : Fin 2).natAdd n := by ext; simp
  simp only [originalCoefficient, originalFiniteCoefficient, tupleProduct_reindex,
    hslot, hp₀, hp₁, tupleEquiv_plain]
  rw [e.symm.prod_comp (fun j => ν j (v _) * Wslot j (Ideal.absNorm (v _) / P j))]
