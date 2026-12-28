module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

def zeroMark (x : F) : ℂ := if x = 0 then 1 else 0

def localFourier (f : F → ℂ) (ψ : AddChar F ℂ) (h : F)  :=
  ∑ t : F, f t * ψ (-(h * t))

theorem localFourier_zeroMark (ψ) (h : F) :
    localFourier zeroMark ψ h = 1 := by
  simp [localFourier, zeroMark]

def localReflectionActive (f) (χ : MulChar F ℂ)
    (ψ : AddChar F ℂ) (σ ε : Fˣ) (x)  :=
  (Fintype.card F : ℂ)⁻¹ * ∑ h : Fˣ,
    localFourier f ψ h * (χ⁻¹ ^ 2) (σ * h) *
      ψ (ε * x * h⁻¹)
