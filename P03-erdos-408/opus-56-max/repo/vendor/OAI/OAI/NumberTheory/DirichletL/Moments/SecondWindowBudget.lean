module

public import OAI.NumberTheory.DirichletL.Moments.SecondWindowSource

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.CenteredMomentSecondWindowBudget

open CenteredMomentLogDyadic CenteredMomentHeckeColumnWindow CenteredMomentHeckeWindowEnergy

section
variable (J : ℕ)

def profileMoment  :=
  ∫ w : ℝ,(1+‖w‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth w‖

theorem profileMoment_nonneg : 0≤profileMoment J :=
  integral_nonneg (fun w=>by positivity)

end

section
variable (t : ℝ)

def heightEnvelope  := (1+‖t‖+2*Real.pi)*(1+2*Real.pi)

theorem heightEnvelope_pos : 0<heightEnvelope t := by unfold heightEnvelope;positivity

end

variable (J : ℕ) (t : ℝ)

section
variable (E : ℝ)

def windowBudget  := Real.sqrt E*heightEnvelope t^J*profileMoment J

theorem windowBudget_nonneg : 0≤windowBudget J t E :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (heightEnvelope_pos _).le _))
    (profileMoment_nonneg _)

end

theorem shifted_window_budget (θ E) (hE : 0≤E) :
    E*heightCost t θ^(2*J) *profileMoment J^2≤
      (windowBudget J t E*(1+‖θ‖)^J)^2 := by
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (heightCost_pos _ _).le (show heightCost t θ≤heightEnvelope t*(1+‖θ‖) by
              convert mul_le_mul_of_nonneg_right (show 1+‖t‖+2*Real.pi*‖θ‖≤(1+‖t‖+2*Real.pi)*(1+‖θ‖) by nlinarith [norm_nonneg t,norm_nonneg θ,Real.pi_pos]) (show 0≤1+2*Real.pi by positivity) using 1 <;> simp only [heightCost,heightEnvelope]
              ring) _) hE)
        (sq_nonneg _)
    _ = _ := by
      rw [show 2*J=J*2 by omega,pow_mul]
      simp only [windowBudget,mul_pow,Real.sq_sqrt hE]
      ring
