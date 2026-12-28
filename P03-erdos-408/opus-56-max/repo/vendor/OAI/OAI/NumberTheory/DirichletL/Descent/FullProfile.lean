module

public import OAI.NumberTheory.DirichletL.Descent.RootWindows

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open scoped SchwartzMap ContDiff

noncomputable section

section
variable {ι : Type*} (U : ι → ℝ → ℂ) (hU : ∀ i, ContDiff ℝ ∞ (U i)) (hS : ∀ i, HasCompactSupport (U i)) (i : ι)

def rootSchwartz  := (hS i).toSchwartzMap (hU i)

@[simp] theorem rootSchwartz_apply (y : ℝ) : rootSchwartz U hU hS i y = U i y := rfl

end

def secondRootSchwartz (V : Fin 6 → ℝ → ℂ)
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hS : ∀ i, HasCompactSupport (V i))  :=
  rootSchwartz (secondRootWindows V)
    (fun i => (secondRootWindows_smooth_compact V hV hS i).1)
    (fun i => (secondRootWindows_smooth_compact V hV hS i).2)
