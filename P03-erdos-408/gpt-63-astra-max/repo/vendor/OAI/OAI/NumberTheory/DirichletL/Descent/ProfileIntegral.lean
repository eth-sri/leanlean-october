module

public import Mathlib.MeasureTheory.Integral.Pi
public import OAI.NumberTheory.DirichletL.Descent.GeneratorTransport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical SchwartzMap FourierTransform ContDiff
open MeasureTheory FourierBridge EisensteinSchwartzPoisson JointLogSeparation

lemma schwartz_logPhase_inversion (g : 𝒮ℂ) (x : ℝ) :
    g x = ∫ t : ℝ, logPhase t x * 𝓕 g t := by
  convert schwartz_log_inversion g x using 1
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  simp only [logPhase, Real.inner_apply]
  congr 1
  push_cast
  ring

theorem descent_profile_identity {ι : Type*} [Fintype ι]
    (g₁ g₂ W : 𝒮ℂ) (V : ι → ℝ → ℂ) (a₁ a₂ ak : ι → ℝ)
    (R : ℝ) (b : 𝒮ℂ)
    (he : ∀ y : ι → ℝ,
      (∏ i, V i (y i)) * paperRadialFourier W (R * Real.exp (∑ i, ak i * y i)) =
        ∫ t : ℝ, (∏ i, V i (y i) * logPhase t (ak i * y i)) * b t) :
    ∀ y : ι → ℝ,
      (∏ i, V i (y i)) * g₁ (∑ i, a₁ i * y i) * g₂ (∑ i, a₂ i * y i) *
        paperRadialFourier W (R * Real.exp (∑ i, ak i * y i)) =
      ∫ t₁ : ℝ, ∫ t₂ : ℝ, ∫ t₃ : ℝ,
        tripleCoefficient (𝓕 g₁) (𝓕 g₂) b (t₁, t₂, t₃) *
          (∏ i, V i (y i) * logPhase t₁ (a₁ i * y i) *
            logPhase t₂ (a₂ i * y i) * logPhase t₃ (ak i * y i)) := by
  intro y
  let P := ∏ i, V i (y i)
  let x₁ := ∑ i, a₁ i * y i
  let x₂ := ∑ i, a₂ i * y i
  let xk := ∑ i, ak i * y i
  have hphase (t : ℝ) (a : ι → ℝ) :=
    logPhase_sum Finset.univ t (fun i => a i * y i) |>.symm
  have hk' : P * paperRadialFourier W (R * Real.exp xk) =
      ∫ t : ℝ, P * logPhase t xk * b t := by
    simpa only [Finset.prod_mul_distrib, hphase, P, xk] using he y
  have hprod (t₁ t₂ t₃ : ℝ) :
      (∏ i, V i (y i) * logPhase t₁ (a₁ i * y i) *
        logPhase t₂ (a₂ i * y i) * logPhase t₃ (ak i * y i)) =
      P * logPhase t₁ x₁ * logPhase t₂ x₂ * logPhase t₃ xk := by
    simp only [Finset.prod_mul_distrib, hphase, P, x₁, x₂, xk]
  simp only [hprod, tripleCoefficient]
  have hinner (t₁ t₂ : ℝ) :
      (∫ t₃ : ℝ, 𝓕 g₁ t₁ * (𝓕 g₂ t₂ * b t₃) *
        (P * logPhase t₁ x₁ * logPhase t₂ x₂ * logPhase t₃ xk)) =
      𝓕 g₁ t₁ * 𝓕 g₂ t₂ * logPhase t₁ x₁ * logPhase t₂ x₂ *
        (P * paperRadialFourier W (R * Real.exp xk)) := by
    rw [hk', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t₃
    ring
  simp_rw [hinner]
  have hmid (t₁ : ℝ) :
      (∫ t₂ : ℝ, 𝓕 g₁ t₁ * 𝓕 g₂ t₂ * logPhase t₁ x₁ * logPhase t₂ x₂ *
        (P * paperRadialFourier W (R * Real.exp xk))) =
      logPhase t₁ x₁ * 𝓕 g₁ t₁ * g₂ x₂ *
        (P * paperRadialFourier W (R * Real.exp xk)) := by
    rw [schwartz_logPhase_inversion g₂ x₂, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t₂
    ring
  simp_rw [hmid]
  rw [integral_mul_const, integral_mul_const, ← schwartz_logPhase_inversion]
  ring

section
variable (b₁ b₂ b₃ : 𝒮ℂ) (J : ℕ)

theorem tripleCoefficient_weighted_integrable :
    Integrable fun t : Frequency =>
      (1 + ‖t.1‖)^J * (1 + ‖t.2.1‖)^J * (1 + ‖t.2.2‖)^J *
        ‖tripleCoefficient b₁ b₂ b₃ t‖ := by
  have hi (b : 𝒮ℂ) : Integrable fun t : ℝ => (1 + ‖t‖)^J * ‖b t‖ := by
    simpa only [show (𝓕 <| 𝓕⁻ b : 𝒮ℂ) = b by simp] using AnalyticBridge.schwartz_fourier_one_plus_integrable (𝓕⁻ b) J
  convert hi b₁ |>.mul_prod <| hi b₂ |>.mul_prod <| hi b₃ using 1
  funext t
  simp only [tripleCoefficient, norm_mul]
  ring

theorem tripleCoefficient_weighted_integral :
    (∫ t : Frequency,
      (1 + ‖t.1‖)^J * (1 + ‖t.2.1‖)^J * (1 + ‖t.2.2‖)^J *
        ‖tripleCoefficient b₁ b₂ b₃ t‖) =
      (∫ t : ℝ, (1 + ‖t‖)^J * ‖b₁ t‖) *
      (∫ t : ℝ, (1 + ‖t‖)^J * ‖b₂ t‖) *
      (∫ t : ℝ, (1 + ‖t‖)^J * ‖b₃ t‖) := by
  have he (t : Frequency) :
      (1 + ‖t.1‖)^J * (1 + ‖t.2.1‖)^J * (1 + ‖t.2.2‖)^J *
        ‖tripleCoefficient b₁ b₂ b₃ t‖ =
      (1 + ‖t.1‖)^J * ‖b₁ t.1‖ *
        ((1 + ‖t.2.1‖)^J * ‖b₂ t.2.1‖ * ((1 + ‖t.2.2‖)^J * ‖b₃ t.2.2‖)) := by
    simp only [tripleCoefficient, norm_mul]
    ring
  simp_rw [he]
  simp only [Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_mul
    (fun t : ℝ => (1 + ‖t‖)^J * ‖b₁ t‖)
    fun t : ℝ × ℝ => (1 + ‖t.1‖)^J * ‖b₂ t.1‖ * ((1 + ‖t.2‖)^J * ‖b₃ t.2‖)]
  rw [MeasureTheory.integral_prod_mul
    (fun t => (1 + ‖t‖)^J * ‖b₂ t‖) fun t => (1 + ‖t‖)^J * ‖b₃ t‖]
  ring

end

section
variable (V : ℝ → ℂ) (y : ℝ)

def inverseNormWindow : ℂ := V y / (Real.exp y : ℂ)
def inverseRootWindow : ℂ := V y / (Real.sqrt <| Real.exp y : ℂ)

end

def firstRootWindows (V : Fin 9 → ℝ → ℂ) : Fin 9 → ℝ → ℂ :=
  ![V 0, V 1, V 2, inverseNormWindow (V 3), inverseRootWindow (V 4),
    inverseNormWindow (V 5), V 6, inverseRootWindow (V 7), inverseRootWindow (V 8)]

def firstLeftSlope : Fin 9 → ℝ := ![1, 0, 1, 0, 0, 1, 0, 1, 0]
def firstRightSlope : Fin 9 → ℝ := ![0, 1, 1, 0, 0, 1, 0, 0, 1]
def firstKernelSlope : Fin 9 → ℝ := ![0, 0, 0, -1, -1, -2, 1, -1, -1]

def secondRootWindows (V : Fin 6 → ℝ → ℂ) : Fin 6 → ℝ → ℂ :=
  ![V 0, inverseNormWindow (V 1), inverseNormWindow (V 2), V 3,
    inverseRootWindow (V 4), inverseRootWindow (V 5)]

def secondLeftSlope : Fin 6 → ℝ := ![1, 0, 1, 0, 1, 0]
def secondRightSlope : Fin 6 → ℝ := ![1, 0, 1, 0, 0, 1]
def secondKernelSlope : Fin 6 → ℝ := ![0, -1, -2, 1, -1, -1]

section
variable (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ)

def firstPoissonProfile (V : Fin 9 → ℝ → ℂ) (R : ℝ) (y : Fin 9 → ℝ) : ℂ :=
  (∏ i, firstRootWindows V i (y i)) *
    W₁ (Real.exp <| ∑ i, firstLeftSlope i * y i) *
    W₂ (Real.exp <| ∑ i, firstRightSlope i * y i) *
    paperRadialFourier Φ (R * Real.exp (∑ i, firstKernelSlope i * y i))

def secondPoissonProfile (V : Fin 6 → ℝ → ℂ) (R : ℝ) (y : Fin 6 → ℝ) : ℂ :=
  (∏ i, secondRootWindows V i (y i)) *
    W₁ (Real.exp <| ∑ i, secondLeftSlope i * y i) *
    W₂ (Real.exp <| ∑ i, secondRightSlope i * y i) *
    paperRadialFourier Φ (R * Real.exp (∑ i, secondKernelSlope i * y i))

end

def profileMode {ι : Type*} [Fintype ι] (V : ι → ℝ → ℂ)
    (a₁ a₂ ak : ι → ℝ) (y : ι → ℝ) (t : Frequency) : ℂ :=
  ∏ i, V i (y i) * logPhase t.1 (a₁ i * y i) *
    logPhase t.2.1 (a₂ i * y i) * logPhase t.2.2 (ak i * y i)

theorem frequencyTwist_fourier_moment (J : ℕ) (g : 𝒮ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ,
      (∫ t : ℝ, (1 + ‖t‖)^J * ‖(𝓕 <| frequencyTwist g θ) t‖) ≤
        C * (1 + ‖θ‖)^(J + (volume : Measure ℝ).integrablePower) := by
  let K := J + (volume : Measure ℝ).integrablePower
  let D := twistSourceBound g K
  have hD := twistSourceBound_nonneg g K
  let C := (2 : ℝ)^J * (coefficientMomentBound 0 D + coefficientMomentBound J D)
  refine ⟨C, (mul_nonneg (by positivity) <| add_nonneg
    (coefficientMomentBound_nonneg 0 D hD) <| coefficientMomentBound_nonneg J D hD), ?_⟩
  intro θ
  let H := (1 + ‖θ‖)^K
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hs : ∀ i ≤ K,
      (SchwartzMap.seminorm ℝ 0 i) (frequencyTwist g θ) +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) (frequencyTwist g θ) ≤ D * H := fun i hi => (source_le_profileSourceBound (frequencyTwist g θ) K i hi).trans
      <| profileSourceBound_frequencyTwist g θ K
  have hh := uniform_fourier_one_plus_moment (frequencyTwist g θ) J 1 (D * H)
    (by norm_num) (mul_nonneg hD hH) fun i hi => by simpa using hs i hi
  have hlin (j : ℕ) : coefficientMomentBound j (D * H) = coefficientMomentBound j D * H := by
    unfold coefficientMomentBound
    ring
  simpa only [one_mul, hlin, add_mul, C, H, K, mul_assoc, mul_add] using hh

end

section
open scoped Classical SchwartzMap FourierTransform ContDiff
open MeasureTheory FourierBridge JointLogSeparation
variable {ι : Type*} [Fintype ι]

def coordinateDensity (g : ι → 𝒮ℂ) (t : ι → ℝ) : ℂ :=
  ∏ i, (𝓕 <| g i) (t i)

def coordinatePhase (t y : ι → ℝ) : ℂ := ∏ i, logPhase (t i) (y i)

section
variable (g : ι → 𝒮ℂ)

theorem coordinate_fourier_inversion (y : ι → ℝ) :
    (∏ i, g i (y i)) = ∫ t : ι → ℝ, coordinateDensity g t * coordinatePhase t y := by
  simp only [coordinateDensity, coordinatePhase, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    fun (i : ι) (t : ℝ) => (𝓕 <| g i : 𝒮ℂ) t * logPhase t (y i)]
  apply Finset.prod_congr rfl
  intro i hi
  simpa only [mul_comm] using schwartz_logPhase_inversion (g i) <| y i

theorem coordinate_density_weighted_integrable (J : ℕ) :
    Integrable fun t : ι → ℝ => (∏ i, (1 + ‖t i‖)^J) * ‖coordinateDensity g t‖ := by
  have hi (i : ι) := AnalyticBridge.schwartz_fourier_one_plus_integrable (g i) J
  convert Integrable.fintype_prod hi using 1
  funext t
  simp only [coordinateDensity, norm_prod, Finset.prod_mul_distrib]

theorem coordinate_density_weighted_integral (J : ℕ) :
    (∫ t : ι → ℝ, (∏ i, (1 + ‖t i‖)^J) * ‖coordinateDensity g t‖) =
      ∏ i, ∫ t : ℝ, (1 + ‖t‖)^J * ‖(𝓕 <| g i) t‖ := by
  simp only [coordinateDensity, norm_prod, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    fun i t => (1 + ‖t‖)^J * ‖(𝓕 <| g i) t‖

end

def pureProfileMode (a₁ a₂ ak : ι → ℝ) (y : ι → ℝ)
    (t : Frequency) (u : ι → ℝ) : ℂ :=
  ∏ i, logPhase (u i) (y i) * logPhase t.1 (a₁ i * y i) *
    logPhase t.2.1 (a₂ i * y i) * logPhase t.2.2 (ak i * y i)

section
variable (g : ι → 𝒮ℂ) (a₁ a₂ ak y : ι → ℝ) (t : Frequency)

theorem profileMode_coordinate_separation :
    profileMode (fun i => g i) a₁ a₂ ak y t =
      ∫ u : ι → ℝ, coordinateDensity g u * pureProfileMode a₁ a₂ ak y t u := by
  simp only [profileMode, pureProfileMode, Finset.prod_mul_distrib]
  simp only [← mul_assoc]
  rw [integral_mul_const, integral_mul_const, integral_mul_const]
  have he := coordinate_fourier_inversion g y
  simp only [coordinatePhase] at he
  rw [← he]

theorem pureProfileMode_norm (u : ι → ℝ) : ‖pureProfileMode a₁ a₂ ak y t u‖ = 1 := by
  simp [pureProfileMode, norm_prod,  logPhase_norm]

end

def fullProfileDensity (g : ι → 𝒮ℂ) (b₁ b₂ b₃ : 𝒮ℂ)
    (p : Frequency × (ι → ℝ)) : ℂ :=
  tripleCoefficient b₁ b₂ b₃ p.1 * coordinateDensity g p.2

def tripleHeight (J : ℕ) (t : Frequency) : ℝ :=
  (1 + ‖t.1‖)^J * (1 + ‖t.2.1‖)^J * (1 + ‖t.2.2‖)^J

def coordinateHeight (J : ℕ) (u : ι → ℝ) : ℝ := ∏ i, (1 + ‖u i‖)^J

section
variable (g : ι → 𝒮ℂ) (b₁ b₂ b₃ : 𝒮ℂ)

theorem fullProfileDensity_weighted_integrable (J : ℕ) :
    Integrable fun p : Frequency × (ι → ℝ) =>
      tripleHeight J p.1 * coordinateHeight J p.2 * ‖fullProfileDensity g b₁ b₂ b₃ p‖ := by
  convert tripleCoefficient_weighted_integrable b₁ b₂ b₃ J |>.mul_prod
    <| coordinate_density_weighted_integrable g J using 1
  funext p
  simp only [tripleHeight, coordinateHeight, fullProfileDensity, norm_mul]
  ring

theorem fullProfileDensity_weighted_integral (J : ℕ) :
    (∫ p : Frequency × (ι → ℝ),
      tripleHeight J p.1 * coordinateHeight J p.2 * ‖fullProfileDensity g b₁ b₂ b₃ p‖) =
      (∫ t : Frequency, tripleHeight J t * ‖tripleCoefficient b₁ b₂ b₃ t‖) *
      (∏ i, ∫ u : ℝ, (1 + ‖u‖)^J * ‖(𝓕 <| g i) u‖) := by
  have he (p : Frequency × (ι → ℝ)) :
      tripleHeight J p.1 * coordinateHeight J p.2 * ‖fullProfileDensity g b₁ b₂ b₃ p‖ =
        (tripleHeight J p.1 * ‖tripleCoefficient b₁ b₂ b₃ p.1‖) *
        (coordinateHeight J p.2 * ‖coordinateDensity g p.2‖) := by
    simp only [fullProfileDensity, norm_mul]
    ring
  simp_rw [he]
  simp only [Measure.volume_eq_prod]
  rw [integral_prod_mul (fun t => tripleHeight J t * ‖tripleCoefficient b₁ b₂ b₃ t‖)
    fun u => coordinateHeight J u * ‖coordinateDensity g u‖]
  simp only [coordinateHeight]
  rw [coordinate_density_weighted_integral g J]

theorem profile_integral_coordinate_absorption (a₁ a₂ ak y : ι → ℝ) :
    (∫ t₁ : ℝ, ∫ t₂ : ℝ, ∫ t₃ : ℝ,
      tripleCoefficient b₁ b₂ b₃ (t₁,t₂,t₃) *
        profileMode (fun i => g i) a₁ a₂ ak y (t₁,t₂,t₃)) =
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

def profileHeight (a₁ a₂ ak : ι → ℝ) (t : Frequency) (u : ι → ℝ) (i : ι) : ℝ :=
  u i + a₁ i * t.1 + a₂ i * t.2.1 + ak i * t.2.2

lemma logPhase_scaled_coordinate (t a y : ℝ) : logPhase t (a*y) = logPhase (a*t) y := by
  unfold logPhase
  congr 1
  push_cast
  ring

theorem pureProfileMode_height (a₁ a₂ ak y : ι → ℝ) (t : Frequency) (u : ι → ℝ) :
    pureProfileMode a₁ a₂ ak y t u = ∏ i, logPhase (profileHeight a₁ a₂ ak t u i) (y i) := by
  apply Finset.prod_congr rfl
  intro i hi
  simp only [profileHeight, logPhase_add_frequency, logPhase_scaled_coordinate]

end

section
open scoped Classical ContDiff

section
variable (V : ℝ → ℂ)

theorem inverseNormWindow_contDiff (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ <| inverseNormWindow V := by
  unfold inverseNormWindow
  have hn : ∀ y : ℝ, (Real.exp y : ℂ) ≠ 0 := by
    intro y
    exact_mod_cast Real.exp_ne_zero y
  exact hV.mul <| Complex.ofRealCLM.contDiff.comp Real.contDiff_exp |>.inv hn

theorem inverseRootWindow_contDiff (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ <| inverseRootWindow V := by
  unfold inverseRootWindow
  have hs : ContDiff ℝ ∞ fun y : ℝ => Real.sqrt <| Real.exp y :=
    Real.contDiff_exp.sqrt Real.exp_ne_zero
  have hn : ∀ y : ℝ, (Real.sqrt <| Real.exp y : ℂ) ≠ 0 := by
    intro y
    exact_mod_cast ne_of_gt <| Real.sqrt_pos.2 <| Real.exp_pos y
  exact hV.mul <| Complex.ofRealCLM.contDiff.comp hs |>.inv hn

theorem inverseNormWindow_compact (hV : HasCompactSupport V) :
    HasCompactSupport <| inverseNormWindow V := by
  apply hV.mono
  intro y hy
  exact div_ne_zero_iff.mp hy |>.1

theorem inverseRootWindow_compact (hV : HasCompactSupport V) :
    HasCompactSupport <| inverseRootWindow V := by
  apply hV.mono
  intro y hy
  exact div_ne_zero_iff.mp hy |>.1

end

theorem secondRootWindows_smooth_compact (V : Fin 6 → ℝ → ℂ)
    (hV : ∀ i, ContDiff ℝ ∞ <| V i) (hS : ∀ i, HasCompactSupport <| V i) :
    ∀ i, ContDiff ℝ ∞ (secondRootWindows V i) ∧ HasCompactSupport (secondRootWindows V i) := by
  intro i
  fin_cases i <;> first
    | exact ⟨hV _, hS _⟩
    | exact ⟨inverseNormWindow_contDiff _ <| hV _, inverseNormWindow_compact _ <| hS _⟩
    | exact ⟨inverseRootWindow_contDiff _ <| hV _, inverseRootWindow_compact _ <| hS _⟩

open scoped SchwartzMap

section
variable {ι : Type*} (U : ι → ℝ → ℂ) (hU : ∀ i, ContDiff ℝ ∞ <| U i)
  (hS : ∀ i, HasCompactSupport <| U i) (i : ι)

def rootSchwartz : 𝒮ℂ := hS i |>.toSchwartzMap <| hU i
@[simp] theorem rootSchwartz_apply (y : ℝ) : rootSchwartz U hU hS i y = U i y := rfl

end

def secondRootSchwartz (V : Fin 6 → ℝ → ℂ)
    (hV : ∀ i, ContDiff ℝ ∞ <| V i) (hS : ∀ i, HasCompactSupport <| V i) :
    Fin 6 → 𝒮ℂ :=
  rootSchwartz (secondRootWindows V)
    (fun i => secondRootWindows_smooth_compact V hV hS i |>.1)
    fun i => secondRootWindows_smooth_compact V hV hS i |>.2

end

section
open scoped Classical SchwartzMap
open FirstPassCubeLabels EisensteinSchwartzPoisson
open ConcreteTraceCRT (eisEmbedding)

section
variable (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (V : Fin 9 → ℝ → ℂ) (R : ℝ) (q : Fin 9 → ℝ)

def firstNormProfile : ℂ :=
  (∏ i, V i (Real.log <| q i)) * W₁ (q 0*q 2*q 5*q 7) *
    W₂ (q 1*q 2*q 5*q 8) *
    paperRadialFourier Φ (R*q 6/(q 3*q 4*q 5^2*q 7*q 8)) /
      ((q 3:ℂ)*(Real.sqrt <| q 4:ℂ)*(q 5:ℂ)*
        (Real.sqrt <| q 7:ℂ)*(Real.sqrt <| q 8:ℂ))

theorem firstPoissonProfile_log (hq : ∀ i, 0 < q i) :
    firstPoissonProfile W₁ W₂ Φ V R (fun i => Real.log <| q i) =
      firstNormProfile W₁ W₂ Φ V R q := by
  have hl : (∑ i, firstLeftSlope i * Real.log (q i)) =
      Real.log (q 0)+Real.log (q 2)+Real.log (q 5)+Real.log (q 7) := by
    simp [Fin.sum_univ_succ,firstLeftSlope]; ring
  have hr : (∑ i, firstRightSlope i * Real.log (q i)) =
      Real.log (q 1)+Real.log (q 2)+Real.log (q 5)+Real.log (q 8) := by
    simp [Fin.sum_univ_succ,firstRightSlope]; ring
  have hk : (∑ i, firstKernelSlope i * Real.log (q i)) =
      Real.log (q 6) - (Real.log (q 3)+Real.log (q 4)+Real.log (q 5)+
        Real.log (q 5)+Real.log (q 7)+Real.log (q 8)) := by
    simp [Fin.sum_univ_succ,firstKernelSlope]; ring
  unfold firstPoissonProfile firstNormProfile
  rw [hl,hr,hk]
  simp only [Real.exp_add,Real.exp_sub,Real.exp_log <| hq _]
  rw [show R*(q 6/(q 3*q 4*q 5*q 5*q 7*q 8)) =
    R*q 6/(q 3*q 4*q 5^2*q 7*q 8) from by ring]
  simp only [Fin.prod_univ_succ,firstRootWindows,inverseNormWindow,inverseRootWindow,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue,Real.exp_log <| hq _,
    Fin.prod_univ_zero,mul_one]
  simp only [Fin.succ,Fin.val_mk]
  norm_num
  ring

end

theorem canonicalPairMode_whole_profile {ι : Type*} [DecidableEq ι]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
    (hcop : CoprimeSpans p)
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
    (N P B : Finset ι) (hNP : Disjoint N P) (hNB : Disjoint N B) (hPB : Disjoint P B)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (C₁ C₂ : Finset ι → ℂ)
    (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (A₁ A₂ C K : ℝ) (d h : Eis) :
    (‖eisEmbedding d‖^2 : ℂ)⁻¹ *
      canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ Φ
        (fun y => W₁ <| A₁*C*Real.exp y) (fun y => W₂ <| A₂*C*Real.exp y) 1 1 K d h =
    (K:ℂ) * firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K
      ![A₁,A₂,C,‖eisEmbedding d‖^2,primeProductNorm p (cubeActiveSupport B v ε₁ ε₂),
        1,‖eisEmbedding h‖^2,primeProductNorm p N,primeProductNorm p P] *
      threeGaussRowFactor p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h := by
  have hNC : Disjoint N <| cubeActiveSupport B v ε₁ ε₂ :=
    hNB.mono_right <| Finset.filter_subset _ _
  have hPC : Disjoint P <| cubeActiveSupport B v ε₁ ε₂ :=
    hPB.mono_right <| Finset.filter_subset _ _
  have hs (S : Finset ι) : ‖eisEmbedding <| ∏ i ∈ S,p i‖ =
      Real.sqrt (primeProductNorm p S) := by
    simp only [primeProductNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg <| norm_nonneg _]
  unfold canonicalPairMode firstNormProfile
  simp only [columnLog,div_one,Real.exp_log <| primeProductNorm_pos p hp _,
    Matrix.cons_val_zero,Fin.isValue,
    Finset.prod_const_one,one_mul,]
  rw [primeProductNorm_union p (N ∪ P) _ <| Finset.disjoint_union_left.mpr ⟨hNC,hPC⟩,
    primeProductNorm_union p N P hNP,
    Finset.prod_union <| Finset.disjoint_union_left.mpr ⟨hNC,hPC⟩,Finset.prod_union hNP]
  simp only [map_mul,norm_mul,hs]
  rw [show K*‖eisEmbedding h‖^2 /
      (‖eisEmbedding d‖^2*(primeProductNorm p N*primeProductNorm p P*
        primeProductNorm p (cubeActiveSupport B v ε₁ ε₂))) =
      K*‖eisEmbedding h‖^2 /
      (‖eisEmbedding d‖^2*primeProductNorm p (cubeActiveSupport B v ε₁ ε₂)*
        primeProductNorm p N*primeProductNorm p P) from by ring]
  push_cast
  ring_nf

end

section
open scoped Classical SchwartzMap ContDiff
open MeasureTheory FourierBridge JointLogSeparation
variable {ι : Type*} [Fintype ι]

section
variable (g : ι → 𝒮ℂ) (b₁ b₂ b₃ : 𝒮ℂ)

lemma full_density_integrable :
    Integrable <| fullProfileDensity g b₁ b₂ b₃ := by
  have hc : Continuous <| fullProfileDensity g b₁ b₂ b₃ := by
    unfold fullProfileDensity coordinateDensity tripleCoefficient
    fun_prop
  apply integrable_norm_iff hc.aestronglyMeasurable |>.mp
  simpa only [tripleHeight,coordinateHeight,pow_zero,Finset.prod_const_one,mul_one,one_mul] using
    fullProfileDensity_weighted_integrable g b₁ b₂ b₃ 0

variable (a₁ a₂ ak y : ι → ℝ)

lemma full_density_mode_integrable :
    Integrable fun p : Frequency × (ι → ℝ) => fullProfileDensity g b₁ b₂ b₃ p *
      pureProfileMode a₁ a₂ ak y p.1 p.2 := by
  have hc : Continuous fun p : Frequency × (ι → ℝ) => pureProfileMode a₁ a₂ ak y p.1 p.2 := by
    unfold pureProfileMode logPhase
    fun_prop
  exact full_density_integrable g b₁ b₂ b₃ |>.mul_bdd hc.aestronglyMeasurable
    <| Filter.Eventually.of_forall fun p => pureProfileMode_norm a₁ a₂ ak y p.1 p.2 |>.le

theorem full_density_mode_fubini :
    (∫ p : Frequency × (ι → ℝ), fullProfileDensity g b₁ b₂ b₃ p *
      pureProfileMode a₁ a₂ ak y p.1 p.2) =
    ∫ t₁ : ℝ, ∫ t₂ : ℝ, ∫ t₃ : ℝ, ∫ u : ι → ℝ,
      fullProfileDensity g b₁ b₂ b₃ ((t₁,t₂,t₃),u) *
        pureProfileMode a₁ a₂ ak y (t₁,t₂,t₃) u := by
  let f := fun p => fullProfileDensity g b₁ b₂ b₃ p *
    pureProfileMode a₁ a₂ ak y p.1 p.2
  have hf : Integrable f <| volume.prod volume := by
    simpa only [Measure.volume_eq_prod] using full_density_mode_integrable g b₁ b₂ b₃ a₁ a₂ ak y
  change (∫ p, f p) = _
  rw [Measure.volume_eq_prod, integral_prod _ hf]
  have ht : Integrable (fun t : Frequency => ∫ u, f (t,u)) <| volume.prod volume := by
    simpa only [Measure.volume_eq_prod] using hf.integral_prod_left
  rw [Measure.volume_eq_prod, integral_prod _ ht]
  apply integral_congr_ae
  filter_upwards [ht.prod_right_ae] with t₁ ht₁
  exact integral_prod (fun t : ℝ×ℝ => ∫ u, f ((t₁,t.1,t.2),u)) ht₁

end

theorem full_density_finite_sum {κ : Type*} (s : Finset κ)
    (g : ι → 𝒮ℂ) (b₁ b₂ b₃ : 𝒮ℂ) (a₁ a₂ ak : ι → ℝ)
    (c : κ → ℂ) (y : κ → ι → ℝ) :
    (∑ k ∈ s, c k * ∫ p : Frequency × (ι → ℝ), fullProfileDensity g b₁ b₂ b₃ p *
      pureProfileMode a₁ a₂ ak (y k) p.1 p.2) =
    ∫ p : Frequency × (ι → ℝ), fullProfileDensity g b₁ b₂ b₃ p *
      ∑ k ∈ s, c k * pureProfileMode a₁ a₂ ak (y k) p.1 p.2 := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum s fun k hk =>
    full_density_mode_integrable g b₁ b₂ b₃ a₁ a₂ ak (y k) |>.const_mul <| c k]
  apply integral_congr_ae
  filter_upwards with p
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

end

section
open scoped Classical SchwartzMap
open FirstPassCubeLabels SecondPassArithmetic EisensteinSchwartzPoisson
open ConcreteTraceCRT (eisEmbedding)

section
variable (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (V : Fin 6 → ℝ → ℂ) (R : ℝ) (q : Fin 6 → ℝ)

def secondNormProfile : ℂ :=
  (∏ i, V i (Real.log <| q i)) * W₁ (q 0*q 2*q 4) * W₂ (q 0*q 2*q 5) *
    paperRadialFourier Φ (R*q 3/(q 1*q 2^2*q 4*q 5)) /
      ((q 1:ℂ)*(q 2:ℂ)*(Real.sqrt <| q 4:ℂ)*(Real.sqrt <| q 5:ℂ))

lemma secondPoissonProfile_log (hq : ∀ i, 0 < q i) :
    secondPoissonProfile W₁ W₂ Φ V R (fun i => Real.log <| q i) =
      secondNormProfile W₁ W₂ Φ V R q := by
  have hleft : (∑ i, secondLeftSlope i * Real.log (q i)) =
      Real.log (q 0)+Real.log (q 2)+Real.log (q 4) := by
    simp [Fin.sum_univ_succ,secondLeftSlope]; ring
  have hright : (∑ i, secondRightSlope i * Real.log (q i)) =
      Real.log (q 0)+Real.log (q 2)+Real.log (q 5) := by
    simp [Fin.sum_univ_succ,secondRightSlope]; ring
  have hker : (∑ i, secondKernelSlope i * Real.log (q i)) =
      Real.log (q 3) - (Real.log (q 1)+Real.log (q 2)+Real.log (q 2)+Real.log (q 4)+Real.log (q 5)) := by
    simp [Fin.sum_univ_succ,secondKernelSlope]; ring
  unfold secondPoissonProfile secondNormProfile
  rw [hleft,hright,hker]
  simp only [Real.exp_add,Real.exp_sub,Real.exp_log <| hq _]
  have hk : R * (q 3/(q 1*q 2*q 2*q 4*q 5)) = R*q 3/(q 1*q 2^2*q 4*q 5) := by ring
  rw [hk]
  simp only [Fin.prod_univ_succ,secondRootWindows,inverseNormWindow,inverseRootWindow,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue,Real.exp_log <| hq _,Fin.prod_univ_zero,mul_one]
  simp only [Fin.succ,  Fin.val_mk]
  norm_num
  ring

end

theorem secondSourcePairKernel_profile {ι : Type*} [DecidableEq ι]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0)
    (G V N M : Finset ι) (hVN : Disjoint V N) (hVM : Disjoint V M)
    (e k : Eis) (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (Y : ℝ) :
    (‖eisEmbedding e‖^2 : ℂ)⁻¹ * secondSourcePairKernel p e k
      (fun U => W₁ <| primeProductNorm p G * primeProductNorm p U)
      (fun U => W₂ <| primeProductNorm p G * primeProductNorm p U) Φ Y (V ∪ N) (V ∪ M) =
    secondNormProfile (fun x => star <| W₁ x) W₂ Φ (fun _ _ => 1) Y
      ![primeProductNorm p G, ‖eisEmbedding e‖^2, primeProductNorm p V,
        ‖eisEmbedding k‖^2, primeProductNorm p N, primeProductNorm p M] := by
  have hs (S : Finset ι) : ‖eisEmbedding <| ∏ i ∈ S, p i‖ = Real.sqrt (primeProductNorm p S) := by
    simp only [primeProductNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg <| norm_nonneg _]
  have hV := (primeProductNorm_pos p hp V).le
  have hroots : Real.sqrt (primeProductNorm p V*primeProductNorm p N) *
      Real.sqrt (primeProductNorm p V*primeProductNorm p M) =
      primeProductNorm p V * Real.sqrt (primeProductNorm p N) * Real.sqrt (primeProductNorm p M) := by
    rw [Real.sqrt_mul hV, Real.sqrt_mul hV]
    trans (Real.sqrt <| primeProductNorm p V)^2 * Real.sqrt (primeProductNorm p N) * Real.sqrt (primeProductNorm p M)
    · ring
    · rw [Real.sq_sqrt hV]
  unfold secondSourcePairKernel secondNormProfile
  simp only [hs,primeProductNorm_union p V N hVN,primeProductNorm_union p V M hVM,
    Matrix.cons_val_zero,  Fin.isValue, Finset.prod_const_one, one_mul]
  have harg : Y * ‖eisEmbedding k‖^2 /
      (‖eisEmbedding e‖^2 * (primeProductNorm p V*primeProductNorm p N *
        (primeProductNorm p V*primeProductNorm p M))) =
      Y * ‖eisEmbedding k‖^2 / (‖eisEmbedding e‖^2 * (primeProductNorm p V)^2 *
        primeProductNorm p N * primeProductNorm p M) := by ring
  rw [harg, ← Complex.ofReal_mul, hroots]
  push_cast
  ring_nf

theorem secondNormProfile_nominal (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ)
    (G₀ E₀ V₀ K₀ X₀ Y : ℝ)
    (_hG : 0 < G₀) (hE : 0 < E₀) (hV : 0 < V₀) (hK : 0 < K₀) (hX : 0 < X₀)
    (q : Fin 6 → ℝ) (hq : ∀ i, 0 < q i) :
    secondNormProfile (fun x => W₁ <| x/(G₀*V₀*X₀))
      (fun x => W₂ <| x/(G₀*V₀*X₀)) Φ (fun _ _ => 1) Y q =
      ((E₀*V₀*X₀ : ℝ):ℂ)⁻¹ *
        secondNormProfile W₁ W₂ Φ (fun _ _ => 1)
          (Y*K₀/(E₀*V₀^2*X₀^2))
          ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] := by
  have hleft : q 0/G₀*(q 2/V₀)*(q 4/X₀) = q 0*q 2*q 4/(G₀*V₀*X₀) := by ring
  have hright : q 0/G₀*(q 2/V₀)*(q 5/X₀) = q 0*q 2*q 5/(G₀*V₀*X₀) := by ring
  have harg : Y*K₀/(E₀*V₀^2*X₀^2)*(q 3/K₀)/
      (q 1/E₀*(q 2/V₀)^2*(q 4/X₀)*(q 5/X₀)) =
      Y*q 3/(q 1*q 2^2*q 4*q 5) := by
    field_simp
  have hroot : Real.sqrt (q 4/X₀)*Real.sqrt (q 5/X₀) =
      Real.sqrt (q 4)*Real.sqrt (q 5)/X₀ := by
    rw [Real.sqrt_div (hq 4).le,Real.sqrt_div (hq 5).le,
      div_mul_div_comm, ← pow_two, Real.sq_sqrt hX.le]
  have hc0 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (0:Fin 6) = q 0/G₀ := rfl
  have hc1 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (1:Fin 6) = q 1/E₀ := rfl
  have hc2 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (2:Fin 6) = q 2/V₀ := rfl
  have hc3 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (3:Fin 6) = q 3/K₀ := rfl
  have hc4 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (4:Fin 6) = q 4/X₀ := rfl
  have hc5 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (5:Fin 6) = q 5/X₀ := rfl
  unfold secondNormProfile
  simp only [Finset.prod_const_one,one_mul,hc0,hc1,hc2,hc3,hc4,hc5]
  rw [hleft,hright,harg]
  have hrootC : (Real.sqrt <| q 4/X₀:ℂ)*(Real.sqrt <| q 5/X₀:ℂ) =
      (Real.sqrt <| q 4:ℂ)*(Real.sqrt <| q 5:ℂ)/(X₀:ℂ) := by exact_mod_cast hroot
  rw [show (↑(q 1/E₀):ℂ)*↑(q 2/V₀)*↑(Real.sqrt <| q 4/X₀)*↑(Real.sqrt <| q 5/X₀) =
      (↑(q 1/E₀):ℂ)*↑(q 2/V₀)*(↑(Real.sqrt <| q 4/X₀)*↑(Real.sqrt <| q 5/X₀)) from by ring,
    hrootC]
  have hEc := Complex.ofReal_ne_zero.mpr hE.ne'
  have hVc := Complex.ofReal_ne_zero.mpr hV.ne'
  have hXc := Complex.ofReal_ne_zero.mpr hX.ne'
  push_cast
  field_simp [hEc,hVc,hXc]

end
open scoped Classical SchwartzMap ContDiff

section
variable (q : Fin 6 → ℝ)

section
variable (G E V K X : ℝ)

def secondRelativeNorm : Fin 6 → ℝ :=
  ![q 0/G,q 1/E,q 2/V,q 3/K,q 4/X,q 5/X]

def secondRelativeLog (i : Fin 6) : ℝ :=
  Real.log <| secondRelativeNorm q G E V K X i

end

lemma secondRelativeNorm_pos (hq : ∀ i, 0 < q i)
    (G E V K X : ℝ) (hG : 0 < G) (hE : 0 < E) (hV : 0 < V) (hK : 0 < K) (hX : 0 < X) :
    ∀ i, 0 < secondRelativeNorm q G E V K X i := by
  intro i
  fin_cases i
  · exact div_pos (hq 0) hG
  · exact div_pos (hq 1) hE
  · exact div_pos (hq 2) hV
  · exact div_pos (hq 3) hK
  · exact div_pos (hq 4) hX
  · exact div_pos (hq 5) hX

end

lemma secondNormProfile_eq_full_of_windows (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ)
    (V : Fin 6 → ℝ → ℂ) (R : ℝ) (q : Fin 6 → ℝ) (hq : ∀ i, 0 < q i)
    (hV : ∀ i, V i (Real.log <| q i) = 1) :
    secondNormProfile W₁ W₂ Φ (fun _ _ => 1) R q =
      secondPoissonProfile W₁ W₂ Φ V R (fun i => Real.log <| q i) := by
  rw [secondPoissonProfile_log W₁ W₂ Φ V R q hq]
  simp only [secondNormProfile, hV, Finset.prod_const_one]

end OAI.SevenEighths.InverseMoment
