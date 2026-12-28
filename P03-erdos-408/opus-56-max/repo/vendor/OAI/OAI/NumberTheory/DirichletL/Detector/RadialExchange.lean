module

public import OAI.NumberTheory.DirichletL.Detector.RadialMellin
public import OAI.NumberTheory.DirichletL.Detector.HighAbsolute
public import OAI.NumberTheory.DirichletL.Detector.FrequencySupport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open EisensteinSchwartzPoisson

lemma radialFourier_vertical_inverse (W : SchwartzMap ℝ ℂ) (a b) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (σ r) (hσ : 0<σ) (hr : 0<r) :
    paperRadialFourier W r=verticalIntegral σ (fun z=>(r:ℂ)^(-z)*mellin (paperRadialFourier W) z) := by
  have he := mellinInv_mellin_eq σ (paperRadialFourier W) hr
      (OAI.SevenEighths.ProbeRadialMellin.radial_mellin_convergent W σ hσ)
      (OAI.SevenEighths.ProbeRadialMellin.radial_mellin_vertical_integrable W a b ha hW σ hσ)
      (OAI.SevenEighths.ProbeRadialMellin.radial_continuous W).continuousAt
  simpa only [mellinInv,verticalIntegral,Complex.real_smul,smul_eq_mul] using he.symm

lemma radial_sum_exchange {ι } [Countable ι] (W : SchwartzMap ℝ ℂ)
    (a b) (ha : 0<a) (hW : Function.support W⊆Set.Icc a b)
    (σ) (hσ : 0<σ) (c : ι→ℂ) (r : ι→ℝ) (hr : ∀i,0<r i)
    (hc : Summable (fun i=>‖c i‖* r i ^(-σ))) :
    ∑'i,c i*paperRadialFourier W (r i) =
      verticalIntegral σ (fun z=>∑'i,c i*(r i:ℂ)^(-z)*mellin (paperRadialFourier W) z) := by
  let F := fun i (t : ℝ)=>c i*(r i:ℂ)^(-((σ:ℂ)+t*Complex.I))*
    mellin (paperRadialFourier W) ((σ:ℂ)+t*Complex.I)
  have hF (i) : Integrable (F i) := by
    simpa only [F,mul_assoc] using
      (ProbeRadialMellin.radial_mellin_inverse_integrable W a b ha hW σ (r i) hσ (hr i)).const_mul (c i)
  have hn (i) (t : ℝ) : ‖F i t‖= ‖c i‖* r i ^(-σ) *
      ‖mellin (paperRadialFourier W) ((σ:ℂ)+t*Complex.I)‖ := by
    simp only [F,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (hr i)]
    simp
  have hsum : Summable (fun i=>∫t : ℝ,‖F i t‖) := by
    simp only [hn,integral_const_mul]
    exact hc.mul_right _
  have he := integral_tsum_of_summable_integral_norm hF hsum
  simp_rw [radialFourier_vertical_inverse W a b ha hW σ _ hσ (hr _)]
  unfold verticalIntegral
  have hi (i) : c i*(↑(1/(2*Real.pi))* ∫t : ℝ,
      r i ^(-(σ+t*Complex.I))*mellin (paperRadialFourier W) (σ+t*Complex.I))=
      ↑(1/(2*Real.pi)) * ∫t : ℝ,F i t := by
    simp only [F,mul_assoc,integral_const_mul]
    ring
  simp_rw [hi]
  rw [tsum_mul_left,he]
