module

public import OAI.NumberTheory.DirichletL.ContinuationPolynomialContour
public import Mathlib.Algebra.Order.Star.Real

public section

namespace OAI

open MeasureTheory Set Complex

namespace SevenEighths.Continuation

theorem vertical_integral_eq_of_shifted_polynomial_gaussian_bound (F : ℂ→ℂ)
    {a b C } (q) (n) (hab : a≤b)
    (hhol : DifferentiableOn ℂ F {s : ℂ | a≤s.re ∧ s.re≤b})
    (hbound : ∀x∈Icc a b,∀t : ℝ,
      ‖F ((x:ℂ)+t*I)‖≤C*polynomialGaussian n (t+q)) :
    ∫t : ℝ,F (a +t*I) =∫t : ℝ,F (b +t*I) := by
  let G : ℂ→ℂ := fun s=>F (s-(q:ℂ)*I)
  have hg : DifferentiableOn ℂ G {s : ℂ | a≤s.re ∧ s.re≤b} := by
    apply hhol.comp (differentiable_id.sub_const ((q:ℂ)*I)).differentiableOn
    intro s hs
    simpa using hs
  have hbnd (x : ℝ) (hx : x∈Icc a b) (t : ℝ) :
      ‖G ((x:ℂ)+t*I)‖≤C*polynomialGaussian n t := by
    have heq : (x:ℂ)+t*I-(q:ℂ)*I=(x:ℂ)+(t-q)*I := by ring
    simpa only [G,heq,sub_add_cancel,Complex.ofReal_sub] using hbound x hx (t-q)
  have heq (x : ℝ) : ∫t : ℝ,G ((x:ℂ)+t*I) =∫t : ℝ,F ((x:ℂ)+t*I) := by
    have hg' : (fun t : ℝ=>G ((x:ℂ)+t*I))= fun t : ℝ=>F ((x:ℂ)+(t+ -q)*I) := by
      funext t
      dsimp [G]
      congr 1
      ring
    rw [hg']
    simpa only [Complex.ofReal_add,Complex.ofReal_neg] using
      integral_add_right_eq_self (fun t : ℝ=>F ((x:ℂ)+t*I)) (-q) (μ:=volume)
  simpa only [heq] using vertical_integral_eq_of_polynomial_gaussian_bound G n hab hg hbnd
