module

public import Erdos821.P3Clean.FiniteFourier

/-! A finite residue translation lift preserves a uniform Fourier-fibre norm. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

variable {α G : Type*} [Fintype α] [AddCommGroup G] [Fintype G]

section
variable (H : α → α → G → ℂ)

def fourierFibre (ψ : AddChar G ℂ) (a b)  :=
  ∑ d : G, H a b d * ψ d

def translationLift (a b : α × G)  :=
  H a.1 b.1 (b.2 - a.2)

end

variable (mass : α → ℝ)

theorem weighted_fourier_parseval (f : α × G → ℂ) :
    ∑ ψ : AddChar G ℂ, ∑ a : α,
      mass a * ‖finiteFourier (fun r => f (a, r)) ψ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ a : α, ∑ r : G, mass a * ‖f (a, r)‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, finiteFourier_parseval, ← Finset.mul_sum]
  ring

variable (H : α → α → G → ℂ) (f g : α × G → ℂ)

theorem weighted_fourier_form :
    ∑ ψ : AddChar G ℂ, ∑ a : α, ∑ b : α,
      mass a * star (finiteFourier (fun r => f (a, r)) ψ) *
        fourierFibre H ψ a b * finiteFourier (fun r => g (b, r)) ψ =
      Fintype.card G * ∑ a : α, ∑ b : α, ∑ r : G, ∑ d : G,
        mass a * star (f (a, r)) * H a b d * g (b, r + d) := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (mass a : ℂ) * ∑ ψ : AddChar G ℂ,
        star (finiteFourier (fun r => f (a, r)) ψ) *
          (∑ d : G, H a b d * ψ d) * finiteFourier (fun r => g (b, r)) ψ := by
      simp only [fourierFibre, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [finiteFourier_convolution_form]
    _ = _ := by
      simp only [Finset.mul_sum]
      ring

theorem translationLift_form :
    ∑ a : α × G, ∑ b : α × G,
      mass a.1 * star (f a) * translationLift H a b * g b =
      ∑ a : α, ∑ b : α, ∑ r : G, ∑ d : G,
        mass a * star (f (a, r)) * H a b d * g (b, r + d) := by
  classical
  simp only [Fintype.sum_prod_type, translationLift]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft r)
  intro d
  simp
