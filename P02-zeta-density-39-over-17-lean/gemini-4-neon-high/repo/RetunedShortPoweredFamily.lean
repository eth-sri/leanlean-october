module
public import RetunedShortTaylorCover
public import MathCollab.Density.Stronger.ShortPoweredFamily

@[expose] public section

open Real Complex Set Filter
open scoped BigOperators Topology ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment.RightDetector
open MathCollab.Density.Stronger
open MathCollab.Density

def smoothPowerBound (a δ : ℝ) : ℕ := smoothPowerBoundOf a δ

def smoothPoweredFamilyScale (q : (ℤ × ℕ × ℕ) × ℕ × ℕ) : ℕ :=
  MathCollab.Density.Stronger.smoothPoweredFamilyScale q

def smoothPoweredIndices (a δ T : ℝ) : Finset ((ℤ × ℕ × ℕ) × ℕ × ℕ) :=
  smoothPoweredIndicesOf a (smoothingExponent a) (detectorY a T) δ T

def smoothPoweredFamilyCoefficient (η a δ T : ℝ) (q : (ℤ × ℕ × ℕ) × ℕ × ℕ) (n : ℕ) : ℂ :=
  normalizedSmoothPoweredCoefficient η T (detectorX δ T) (detectorY a T)
    q.1.1 q.1.2.1 q.1.2.2 q.2.1 n

theorem mem_smoothPoweredIndices {a δ T : ℝ} {q : (ℤ × ℕ × ℕ) × ℕ × ℕ} :
    q ∈ smoothPoweredIndices a δ T ↔
      q.1 ∈ smoothTaylorIndices a T ∧
      1 ≤ q.2.1 ∧ q.2.1 ≤ smoothPowerBound a δ ∧ q.2.2 < q.2.1 ∧
      T^(a) ≤ (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ∧
      (smoothHalfScale q.1.1 q.1.2.1 : ℝ)^q.2.1 ≤ T^(smoothingExponent a) :=
  mem_smoothPoweredIndicesOf

theorem smoothTaylorIndices_card_eventually {σ a : ℝ} (hw : QuadraticWindow σ a) :
    ∀ᶠ T : ℝ in atTop, ((smoothTaylorIndices a T).card : ℝ) ≤ 144*(Real.log T)^2 :=
  smoothTaylorIndicesOf_card_eventually (smoothingExponent_pos hw) (smoothingExponent_lt_one hw)

theorem smoothPoweredIndices_card_eventually {σ a : ℝ} (hw : QuadraticWindow σ a) (δ : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      ((smoothPoweredIndices a δ T).card : ℝ) ≤
        144*(smoothPowerBound a δ : ℝ)^2*(Real.log T)^2 :=
  smoothPoweredIndicesOf_card_eventually (smoothingExponent_pos hw) (smoothingExponent_lt_one hw) δ

theorem smoothPoweredFamily_admissible {σ a η : ℝ}
    (hw : QuadraticWindow σ a) (hη : 0 < η) (δ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ smoothPoweredIndices a δ T,
      T^(a) ≤ (smoothPoweredFamilyScale q : ℝ) ∧
      (smoothPoweredFamilyScale q : ℝ) ≤ (2 : ℝ)^(smoothPowerBound a δ)*T^(smoothingExponent a) ∧
      (smoothPoweredFamilyScale q : ℝ) ≤ T ∧
      ∀ n : ℕ, ‖smoothPoweredFamilyCoefficient η a δ T q n‖ ≤ 1 :=
  smoothPoweredFamily_admissible_of (smoothingExponent_lt_one hw) hη δ

theorem smooth_long_or_short_powered_cover {σ a δ η : ℝ}
    (hw : QuadraticWindow σ a) (hsigma : 7/9 ≤ σ) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2*T → riemannZeta ρ = 0 →
      (∃ j ∈ smoothScaleIndices (detectorY a T*(Real.log T)^2),
        T^(smoothingExponent a/2) < (2 : ℝ)^j ∧
        (1/(24*Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (detectorX δ T) (detectorY a T) j‖) ∨
      (∃ q ∈ smoothPoweredIndices a δ T,
        (smoothPoweredFamilyScale q : ℝ)^σ*T^(-2*η) ≤
          ‖detectingPolynomial (smoothPoweredFamilyScale q) (smoothPoweredFamilyCoefficient η a δ T q) ρ.im‖) :=
  smooth_long_or_short_powered_cover_of (by unfold smoothingExponent; ring)
    (by linarith [hw.a_low]) hw.sigma_high.le hδ hη
    (smooth_long_or_short_Taylor_cover hw hsigma hδ.le hδ')

end Montgomery.RationalMoment.RightDetector
