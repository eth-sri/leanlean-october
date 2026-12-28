module

public import OAI.NumberTheory.DirichletL.Reflection.OriginalChosen
public import OAI.NumberTheory.DirichletL.Reflection.MarkedChosenDual

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalRowCompletion

open scoped Classical

noncomputable section

section
variable {X Y : Type*} {D : Y→Type*} (f : X→Y)

def sourceDependentExtension (C : ∀ x, D (f x)) (fallback : ∀ y, D y) (y)  :=
  if h : ∃ x, f x=y then h.choose_spec ▸ C h.choose else fallback y

lemma sourceDependentExtension_at (hinj : Function.Injective f) (C : ∀ x, D (f x))
    (fallback : ∀ y, D y) (x) :
    sourceDependentExtension f C fallback (f x)=C x := by
  have h : ∃ z, f z=f x := by simp
  unfold sourceDependentExtension
  grind

end

variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype σ]

theorem exists_marked_source_selection (e : α⊕β≃γ)
    (D : Finset (γ⊕σ)→Type*) (fallback : ∀ A, D A)
    (C : ∀ B : Finset β, ∀ T : Finset σ, D (markedActiveSet e B T)) :
    ∃ E : ∀ A, D A, ∀ B T, E (markedActiveSet e B T)=C B T := by
  refine ⟨sourceDependentExtension (fun q : Finset β×Finset σ => markedActiveSet e q.1 q.2)
    (fun q => C q.1 q.2) fallback,?_⟩
  intro B T
  exact sourceDependentExtension_at _ (by
      intro x y he
      have hh := congrArg (optionalPrimeActive (joinedFiberEquiv e)) he
      dsimp only at hh
      rw [← complete_marked_set,← complete_marked_set,
        optionalPrimeActive_completeActiveSet,optionalPrimeActive_completeActiveSet] at hh
      apply Prod.ext
      · simpa using congrArg Finset.toLeft hh
      · simpa using congrArg Finset.toRight hh) _ _ (B,T)
