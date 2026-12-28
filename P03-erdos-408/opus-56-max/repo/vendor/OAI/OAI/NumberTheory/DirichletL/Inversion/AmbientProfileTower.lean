module

public import OAI.NumberTheory.DirichletL.Inversion.KernelSourceUniform
public import OAI.NumberTheory.DirichletL.Descent.WindowFourier
public import OAI.NumberTheory.DirichletL.Descent.DescentHeight
public import OAI.NumberTheory.DirichletL.Descent.FullProfile

@[expose] public section

namespace OAI.SevenEighths.InverseAmbientProfileTower

open MeasureTheory JointLogSeparation SevenEighths.InverseMoment

open scoped SchwartzMap FourierTransform

noncomputable section

abbrev Ambient (ι : Type*) := Frequency × (ι → ℝ)

section
variable {ι : Type*}

section
variable [Fintype ι] (J : ℕ)

section
variable (p : Ambient ι)

def ambientWeight  :=
  (1 + ‖p.1.1‖)^J * (1 + ‖p.1.2.1‖)^J * (1 + ‖p.1.2.2‖)^J *
    ∏ i, (1 + ‖p.2 i‖)^J

theorem ambientWeight_eq_pow :
    ambientWeight J p = ambientWeight 1 p ^J := by
  simp [ambientWeight, mul_pow, Finset.prod_pow]

theorem ambientWeight_one_le :
    1 ≤ ambientWeight J p := by
  unfold ambientWeight
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
        (one_le_pow₀ (by simp)))
        (one_le_pow₀ (by simp)))
    (Finset.one_le_prod₀ (fun i _ => one_le_pow₀ (by simp)))

end

theorem ambientWeight_add (K) (p : Ambient ι) :
    ambientWeight (J + K) p = ambientWeight J p * ambientWeight K p := by
  grind [ambientWeight_eq_pow]

end

section
variable (i : ι) (p : Ambient ι)

def inheritedLeft  :=
  p.2 i + p.1.1 - p.1.2.2

def inheritedRight  :=
  -(p.2 i + p.1.2.1 - p.1.2.2)

end

end

private theorem one_add_norm_add_le (x y : ℝ) :
    1 + ‖x + y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  nlinarith [norm_add_le x y, norm_nonneg x, norm_nonneg y]

section
variable {ι : Type*} [Fintype ι]

section
variable (i : ι) (p : Ambient ι)

theorem inheritedLeft_bound :
    1 + ‖inheritedLeft i p‖ ≤ ambientWeight 1 p := by
  have h := (one_add_norm_add_le (p.2 i + p.1.1) (-p.1.2.2)).trans
    (mul_le_mul_of_nonneg_right (one_add_norm_add_le (p.2 i) p.1.1) (by positivity))
  have hh := mul_le_mul (by
      simpa  using
        Finset.le_prod_max_one (Finset.mem_univ i) (fun j => 1 + ‖p.2 j‖)) (show (1 + ‖p.1.1‖) * (1 + ‖p.1.2.2‖) ≤ (1 + ‖p.1.1‖) * (1 + ‖p.1.2.1‖) * (1 + ‖p.1.2.2‖) by nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1 + ‖p.1.1‖ by positivity) (norm_nonneg p.1.2.1)) (show 0 ≤ 1 + ‖p.1.2.2‖ by positivity)]) (by positivity)
    (Finset.prod_nonneg (fun j _ => by positivity))
  exact h.trans (by simpa [ambientWeight, inheritedLeft, mul_comm, mul_left_comm, mul_assoc] using hh)

theorem inheritedRight_bound :
    1 + ‖inheritedRight i p‖ ≤ ambientWeight 1 p := by
  have h := inheritedLeft_bound i ((p.1.2.1, p.1.1, p.1.2.2), p.2)
  change 1 + ‖-(p.2 i + p.1.2.1 - p.1.2.2)‖ ≤ _
  rw [norm_neg]
  simpa [inheritedLeft, ambientWeight, mul_comm, mul_left_comm, mul_assoc] using h

end

section
variable (g : ι → 𝓢(ℝ, ℂ))

def twistedFullDensity (g₁ g₂ b₃)
    (θ : ℝ × ℝ) (p : Ambient ι)  :=
  fullProfileDensity g (𝓕 (frequencyTwist g₁ θ.1))
    (𝓕 (frequencyTwist g₂ θ.2)) b₃ p

theorem fullProfileDensity_weighted_integrable (b₁ b₂ b₃) (J) :
    Integrable (fun p =>
      ambientWeight J p * ‖fullProfileDensity g b₁ b₂ b₃ p‖) := by
  convert (tripleCoefficient_weighted_integrable b₁ b₂ b₃ J).mul_prod
    (coordinate_density_weighted_integrable g J) using 1
  funext p
  simp only [ambientWeight, fullProfileDensity, norm_mul]
  ring

end

end

section
variable (p : Ambient (Fin 9))

theorem first_inherited_left_eq :
    inheritedLeft 7 p = profileHeight firstLeftSlope firstRightSlope firstKernelSlope p.1 p.2 7 := by
  simp [inheritedLeft, profileHeight, firstLeftSlope, firstRightSlope, firstKernelSlope]
  ring

theorem first_inherited_right_eq :
    inheritedRight 8 p = -profileHeight firstLeftSlope firstRightSlope firstKernelSlope p.1 p.2 8 := by
  simp [inheritedRight, profileHeight, firstLeftSlope, firstRightSlope, firstKernelSlope]
  ring

end

variable (p : Ambient (Fin 6))

theorem second_inherited_left_eq :
    inheritedLeft 4 p = profileHeight secondLeftSlope secondRightSlope secondKernelSlope p.1 p.2 4 := by
  simp [inheritedLeft, profileHeight, secondLeftSlope, secondRightSlope, secondKernelSlope]
  ring

theorem second_inherited_right_eq :
    inheritedRight 5 p = -profileHeight secondLeftSlope secondRightSlope secondKernelSlope p.1 p.2 5 := by
  simp [inheritedRight, profileHeight, secondLeftSlope, secondRightSlope, secondKernelSlope]
  ring
