module

public import OAI.NumberTheory.DirichletL.Descent.ActualProfiles
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open MeasureTheory FourierBridge JointLogSeparation

open scoped SchwartzMap FourierTransform

noncomputable section

variable {ι : Type*} [Fintype ι]

def coordinateDensity (g : ι → 𝓢(ℝ, ℂ)) (t : ι → ℝ)  :=
  ∏ i, (𝓕 (g i)) (t i)

def coordinatePhase (t y : ι → ℝ)  := ∏ i, logPhase (t i) (y i)

theorem coordinate_density_weighted_integrable (g) (J) :
    Integrable (fun t : ι → ℝ => (∏ i, (1 + ‖t i‖)^J) * ‖coordinateDensity g t‖) := by
  have hi (i : ι) := AnalyticBridge.schwartz_fourier_one_plus_integrable (g i) J
  convert Integrable.fintype_prod hi using 1
  funext t
  simp only [coordinateDensity, norm_prod, Finset.prod_mul_distrib]

def pureProfileMode (a₁ a₂ ak y : ι → ℝ)
    (t : Frequency) (u : ι → ℝ)  :=
  ∏ i, logPhase (u i) (y i) * logPhase t.1 (a₁ i * y i) *
    logPhase t.2.1 (a₂ i * y i) * logPhase t.2.2 (ak i * y i)

theorem profileMode_coordinate_separation (g)
    (a₁ a₂ ak y) (t) :
    profileMode (fun i => g i) a₁ a₂ ak y t =
      ∫ u : ι → ℝ, coordinateDensity g u * pureProfileMode a₁ a₂ ak y t u := by
  simp only [profileMode, pureProfileMode, Finset.prod_mul_distrib]
  simp only [← mul_assoc]
  rw [integral_mul_const, integral_mul_const, integral_mul_const]
  have he := show ∏ i, g i (y i) = ∫ t : ι → ℝ, coordinateDensity g t * coordinatePhase t y by
      simp only [coordinateDensity, coordinatePhase, ← Finset.prod_mul_distrib]
      rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
            (fun i t => (𝓕 (g i) : 𝓢(ℝ, ℂ)) t * logPhase t (y i))]
      apply Finset.prod_congr rfl
      intro i hi
      simpa only [mul_comm] using schwartz_logPhase_inversion (g i) (y i)
  simp only [coordinatePhase] at he
  grind

theorem pureProfileMode_norm (a₁ a₂ ak y : ι → ℝ)
    (t) (u) : ‖pureProfileMode a₁ a₂ ak y t u‖ = 1 := by
  simp [pureProfileMode, norm_prod,  logPhase_norm]

def fullProfileDensity (g) (b₁ b₂ b₃)
    (p : Frequency × (ι → ℝ))  :=
  tripleCoefficient b₁ b₂ b₃ p.1 * coordinateDensity g p.2

section
variable (J : ℕ)

def tripleHeight (t : Frequency)  :=
  (1 + ‖t.1‖)^J * (1 + ‖t.2.1‖)^J * (1 + ‖t.2.2‖)^J

def coordinateHeight (u : ι → ℝ)  := ∏ i, (1 + ‖u i‖)^J

end

section
variable (g : ι → 𝓢(ℝ, ℂ)) (b₁ b₂ b₃ : 𝓢(ℝ, ℂ))

section
variable (J : ℕ)

theorem fullProfileDensity_weighted_integrable :
    Integrable (fun p =>
      tripleHeight J p.1 * coordinateHeight J p.2 * ‖fullProfileDensity g b₁ b₂ b₃ p‖) := by
  convert (tripleCoefficient_weighted_integrable b₁ b₂ b₃ J).mul_prod
    (coordinate_density_weighted_integrable g J) using 1
  funext p
  simp only [tripleHeight, coordinateHeight, fullProfileDensity, norm_mul]
  ring

theorem fullProfileDensity_weighted_integral :
    ∫ p : Frequency × (ι → ℝ),
      tripleHeight J p.1 * coordinateHeight J p.2 * ‖fullProfileDensity g b₁ b₂ b₃ p‖ =
      (∫ t : Frequency, tripleHeight J t * ‖tripleCoefficient b₁ b₂ b₃ t‖) *
      ∏ i, ∫ u : ℝ, (1 + ‖u‖)^J * ‖(𝓕 (g i)) u‖ := by
  have he (p : Frequency × (ι → ℝ)) :
      tripleHeight J p.1 * coordinateHeight J p.2 * ‖fullProfileDensity g b₁ b₂ b₃ p‖ =
        tripleHeight J p.1 * ‖tripleCoefficient b₁ b₂ b₃ p.1‖ *
        (coordinateHeight J p.2 * ‖coordinateDensity g p.2‖) := by
    simp only [fullProfileDensity, norm_mul]
    ring
  simp_rw [he]
  simp only [Measure.volume_eq_prod]
  rw [integral_prod_mul (fun t => tripleHeight J t * ‖tripleCoefficient b₁ b₂ b₃ t‖)
    (fun u => coordinateHeight J u * ‖coordinateDensity g u‖)]
  simp only [coordinateHeight]
  rw [show ∫ t : ι → ℝ, (∏ i, (1 + ‖t i‖)^J) * ‖coordinateDensity g t‖ = ∏ i, ∫ t : ℝ, (1 + ‖t‖)^J * ‖(𝓕 (g i)) t‖ by
      simp only [coordinateDensity, norm_prod, ← Finset.prod_mul_distrib]
      exact integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ)
        (fun i t => (1 + ‖t‖)^J * ‖(𝓕 (g i)) t‖)]

end

theorem profile_integral_coordinate_absorption (a₁ a₂ ak y) :
    ∫ t₁ : ℝ, ∫ t₂ : ℝ, ∫ t₃ : ℝ,
      tripleCoefficient b₁ b₂ b₃ (t₁,t₂,t₃) *
        profileMode (fun i => g i) a₁ a₂ ak y (t₁,t₂,t₃) =
    ∫ t₁ : ℝ, ∫ t₂ : ℝ, ∫ t₃ : ℝ, ∫ u : ι → ℝ,
      fullProfileDensity g b₁ b₂ b₃ ((t₁,t₂,t₃),u) *
        pureProfileMode a₁ a₂ ak y (t₁,t₂,t₃) u := by
  apply integral_congr_ae
  filter_upwards with t₁
  apply integral_congr_ae
  filter_upwards with t₂
  apply integral_congr_ae
  filter_upwards with t₃
  rw [profileMode_coordinate_separation, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [fullProfileDensity]
  ring

end

def profileHeight (a₁ a₂ ak : ι → ℝ) (t : Frequency) (u : ι → ℝ) (i)  :=
  u i + a₁ i * t.1 + a₂ i * t.2.1 + ak i * t.2.2

lemma logPhase_scaled_coordinate (t a y) : logPhase t (a*y) = logPhase (a*t) y := by
  unfold logPhase
  ring

theorem pureProfileMode_height (a₁ a₂ ak y) (t) (u : ι → ℝ) :
    pureProfileMode a₁ a₂ ak y t u = ∏ i, logPhase (profileHeight a₁ a₂ ak t u i) (y i) := by
  apply Finset.prod_congr rfl
  intro i hi
  simp only [profileHeight, logPhase_add_frequency, logPhase_scaled_coordinate]
