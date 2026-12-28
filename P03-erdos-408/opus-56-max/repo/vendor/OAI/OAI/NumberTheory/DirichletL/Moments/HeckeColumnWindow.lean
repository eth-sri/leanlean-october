module

public import OAI.NumberTheory.DirichletL.Moments.FirstIdealFamily
public import OAI.NumberTheory.DirichletL.Moments.Smooth

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

open scoped SchwartzMap ContDiff FourierTransform

namespace SevenEighths.CenteredMomentHeckeColumnWindow

open FourierBridge HeckeFamily CenteredMomentSmooth

local notation "O" => ActualEisensteinCubic.O

section
variable (τ : Character)

def heightCoeff (t : ℝ) (I : Ideal O)  :=
  idealCoeff τ I* Ideal.absNorm I ^(Complex.I*t)

section
variable (I : Ideal O) (hI : I≠0) (t : ℝ)
include hI

theorem heightCoeff_add (v) :
    heightCoeff τ (t+v) I=heightCoeff τ t I* Ideal.absNorm I ^(Complex.I*v) := by
  simp only [heightCoeff,Complex.ofReal_add,mul_add,Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI))]
  ring

theorem heightCoeff_phase (θ X) (hX : 0<X) :
    heightCoeff τ t I*logPhase θ (-Real.log (Ideal.absNorm I /X))=
      logPhase θ (Real.log X)*heightCoeff τ (t-2*Real.pi*θ) I := by
  rw [logPhase_norm_ratio _ X θ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)) hX,sub_eq_add_neg,heightCoeff_add τ I hI]
  push_cast
  ring

end

end

section
variable (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V)

def rootProfile  :=
  (hVc.mul_right (f':=fun u => (Real.exp (-u/2):ℂ))).toSchwartzMap
    (hVs.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2))))

def columnDensity : 𝓢(ℝ,ℂ) :=
  𝓕 (rootProfile V hVc hVs)

theorem columnDensity_moments (J) :
    Integrable (fun w => (1+‖w‖)^J*‖columnDensity V hVc hVs w‖) :=
  JointLogSeparation.weighted_schwartz_integrable _ J

theorem rootWindow_integral (u) :
    rootWindow V u=∫ w : ℝ,logPhase w u*columnDensity V hVc hVs w := by
  rw [← show rootProfile V hVc hVs u=rootWindow V u by
      change V u* Real.exp (-u/2) =_
      rw [rootWindow,← Real.exp_half,show -u/2=-(u/2) by ring,Real.exp_neg,
        Complex.ofReal_inv,div_eq_mul_inv]
      ring,schwartz_log_inversion]
  apply integral_congr_ae
  filter_upwards [] with w
  congr 2
  simp only [Real.inner_apply]
  push_cast
  ring

end

theorem phase_combine (w θ u) :
    logPhase w u*logPhase θ (-u)=logPhase (θ-w) (-u) := by
  unfold logPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

variable (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (τ : Character) (I : Ideal O) (hI : I≠0) (t θ X : ℝ) (hX : 0<X)
include hI hX

theorem height_column_integral :
    heightCoeff τ t I*columnPhase V (Real.log (Ideal.absNorm I /X)) θ=
      ∫ w : ℝ,columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        heightCoeff τ (t+2*Real.pi*(w-θ)) I := by
  rw [columnPhase,rootWindow_integral V hVc hVs,← mul_assoc,← integral_const_mul,← integral_mul_const]
  grind [phase_combine, heightCoeff_phase]

theorem height_column_integrable :
    Integrable (fun w => columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
      heightCoeff τ (t+2*Real.pi*(w-θ)) I) := by
  have he (w : ℝ) : logPhase (θ-w) (Real.log X)*heightCoeff τ (t+2*Real.pi*(w-θ)) I=
      heightCoeff τ t I*logPhase (θ-w) (-Real.log (Ideal.absNorm I /X)) := by
    grind [heightCoeff_phase]
  rw [show (fun w => columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)* heightCoeff τ (t+2*Real.pi*(w-θ)) I) = fun w => columnDensity V hVc hVs w*(heightCoeff τ t I* logPhase (θ-w) (-Real.log (Ideal.absNorm I /X))) by grind]
  apply ((columnDensity V hVc hVs).integrable.norm.const_mul ‖heightCoeff τ t I‖).mono'
  · have hp := (logPhase_continuous_left (-Real.log (Ideal.absNorm I /X))).comp
      (show Continuous (fun w => θ-w) from continuous_const.sub continuous_id)
    fun_prop
  · filter_upwards [] with w
    simp only [norm_mul,logPhase_norm,mul_one]
    linarith
