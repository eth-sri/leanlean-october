module
public import RetunedSmoothDetector
public import MathCollab.Density.Stronger.ShortPoweredHeight

@[expose] public section

open Complex Set Filter
open scoped BigOperators Topology ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector
open MathCollab.Density.Stronger
open MathCollab.Density

def smoothTaylorIndices (a T : ℝ) : Finset (ℤ × ℕ × ℕ) :=
  smoothTaylorIndicesOf (detectorY a T) T

def smoothTaylorMember (a δ T : ℝ) (p : ℤ × ℕ × ℕ) (t : ℝ) : ℂ :=
  smoothTaylorMemberOf (detectorX δ T) (detectorY a T) p t

theorem smoothTaylorIndices_card_le_log {a T : ℝ}
    (hD : ((smoothScaleIndices (detectorY a T*(Real.log T)^2)).card : ℝ) ≤ 6*Real.log T)
    (hlog : 1 ≤ Real.log T) :
    ((smoothTaylorIndices a T).card : ℝ) ≤ 144*(Real.log T)^2 :=
  smoothTaylorIndicesOf_card_le_log hD hlog

theorem shortTaylor_cutoff_error_eventually :
    ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ 1 ≤ Real.log T ∧
      3*T^(-1 : ℝ) ≤ 1/(96*Real.log T) :=
  MathCollab.Density.Stronger.shortTaylor_cutoff_error_eventually

theorem smooth_short_Taylor_cover {σ a δ : ℝ} (hw : QuadraticWindow σ a) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ : ℂ) (j : ℤ),
      σ ≤ ρ.re → ρ.re ≤ 1 →
      j ∈ smoothScaleIndices (detectorY a T*(Real.log T)^2) →
      detectorX δ T/2 < (2 : ℝ)^j →
      (2 : ℝ)^j ≤ T^(smoothingExponent a/2) →
      (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (detectorY a T) j‖ →
      ∃ p ∈ smoothTaylorIndices a T, p.1 = j ∧
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(smoothingExponent a/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMember a δ T p ρ.im‖ :=
  smooth_short_Taylor_cover_of (by linarith [hw.sigma_low]) (smoothingExponent_lt_one hw)
    (fun _ hT => Real.rpow_pos_of_pos hT _)

theorem smooth_long_or_short_Taylor_cover {σ a δ : ℝ}
    (hw : QuadraticWindow σ a) (hsigma : 7/9 ≤ σ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (∃ j ∈ smoothScaleIndices (detectorY a T*(Real.log T)^2),
        T^(smoothingExponent a/2) < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (detectorY a T) j‖) ∨
      (∃ p ∈ smoothTaylorIndices a T,
        detectorX δ T/4 ≤ (smoothHalfScale p.1 p.2.1 : ℝ) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ) ≤ T^(smoothingExponent a/2) ∧
        (smoothHalfScale p.1 p.2.1 : ℝ)^σ/(192*Real.log T) ≤
          ‖smoothTaylorMember a δ T p ρ.im‖) :=
  smooth_long_or_short_Taylor_cover_of (smoothDetector_eventually_large hw hsigma hδ hδ')
    (smooth_short_Taylor_cover (δ := δ) hw)

end Montgomery.RationalMoment.RightDetector
