module

public import OAI.NumberTheory.DirichletL.Hecke.SignalShift
public import OAI.NumberTheory.DirichletL.Hecke.ReciprocalGrowth

public section

namespace OAI

open MeasureTheory

namespace SevenEighths.HeckeSignalBounds

open HeckeFamily HeckeSignal Continuation

theorem contour_shift_left (χ) (H)
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8<s.re})
    (hb : ∀ s, 7/8<s.re → ‖H s-1‖ ≤ 1/2)
    (c a) (ha : 7/8 <a) (ha2 : a ≤ 2)
    (hβ : HeckeZeroSupremum.beta<a) {x } (hx : 1≤x) :
    signal χ H c x = 1/(2*Real.pi) *
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x (a +y*Complex.I) := by
  obtain ⟨C,hC,hbound⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound χ a hβ
  exact HeckeSignalShift.contour_shift_left χ H hH hb c a C 2 ha ha2 hβ hC
    (fun s hs _ => hbound s hs) hx
