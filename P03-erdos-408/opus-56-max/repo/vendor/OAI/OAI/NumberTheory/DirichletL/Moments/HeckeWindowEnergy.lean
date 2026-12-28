module

public import OAI.NumberTheory.DirichletL.Moments.HeckeColumnWindow

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.CenteredMomentHeckeWindowEnergy

theorem finite_weighted_integral_energy {κ } [Fintype κ]
    (b : ℝ → ℂ) (φ : κ → ℝ → ℂ) (w : ℝ → ℝ) (hw : ∀ t,0<w t)
    (E) (hE : 0≤E) (hb : Integrable (fun t => w t*‖b t‖))
    (hφ : ∀ k,Integrable (fun t => b t*φ k t))
    (hbound : ∀ t, ∑ k,‖φ k t‖^2 ≤E* w t ^2) :
    ∑ k,‖∫ t : ℝ,b t*φ k t‖^2 ≤E*(∫ t : ℝ,w t*‖b t‖)^2 := by
  have hn (t : ℝ) : (w t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hw t).ne'
  have hnorm (t : ℝ) : ‖(w t:ℂ)‖=w t := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw t)]
  have he (k : κ) (t : ℝ) : (w t:ℂ)*b t *(φ k t/(w t:ℂ))=b t*φ k t := by
    grind
  simpa only [he,norm_mul,hnorm] using CompletedGauss.finite_integral_energy_bound
        (fun t => (w t:ℂ)*b t) (fun k t => φ k t/(w t:ℂ)) E hE
        (by simpa only [norm_mul,hnorm] using hb)
        (fun k => by simpa only [he] using hφ k) (fun t => by
          simp only [norm_div,hnorm,div_pow,← Finset.sum_div]
          exact (div_le_iff₀ (sq_pos_of_pos (hw t))).mpr (hbound t))

variable (t θ : ℝ)

def heightCost  := (1+‖t‖+2*Real.pi*‖θ‖)*(1+2*Real.pi)

theorem heightCost_pos : 0<heightCost t θ := by
  unfold heightCost
  positivity

theorem norm_height_shift (w) :
    1+‖t+2*Real.pi*(w-θ)‖≤heightCost t θ*(1+‖w‖) := by
  have hπ : 0≤2*Real.pi := by positivity
  have hn := norm_add_le t (2*Real.pi*(w-θ))
  rw [norm_mul,Real.norm_of_nonneg hπ] at hn
  have hs := norm_sub_le w θ
  have hr : 1+‖t+2*Real.pi*(w-θ)‖≤1+‖t‖+2*Real.pi*‖θ‖+2*Real.pi*‖w‖ := by
    nlinarith
  have hb : 1≤1+‖t‖+2*Real.pi*‖θ‖ := by
    nlinarith [norm_nonneg t,mul_nonneg hπ (norm_nonneg θ)]
  have hw : 0≤2*Real.pi*‖w‖ := by positivity
  calc
    _ ≤ (1+‖t‖+2*Real.pi*‖θ‖)*(1+2*Real.pi*‖w‖) := by nlinarith
    _ ≤ _ := by
      unfold heightCost
      rw [mul_assoc (1+‖t‖+2*Real.pi*‖θ‖) (1+2*Real.pi) (1+‖w‖)]
      apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one hb)
      nlinarith [Real.pi_pos]
