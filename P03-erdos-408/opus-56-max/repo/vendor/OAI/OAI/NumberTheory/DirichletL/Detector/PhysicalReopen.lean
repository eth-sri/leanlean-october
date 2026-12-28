module

public import OAI.NumberTheory.DirichletL.Detector.SpectralSeparation
public import OAI.NumberTheory.DirichletL.Detector.PhysicalAnalytic
public import OAI.NumberTheory.DirichletL.Detector.Windows

public section

namespace OAI.SevenEighths.ProbePhysical

open CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

lemma supportedElement_ne_zero (s : O) (hs : Supported (Ideal.span {s})) : s≠0 := by
  intro h
  apply hs.1
  simp [h]

lemma finite_support_tsum_comm {α β } (f : α → β → ℂ) (S : Finset α)
    (hz : ∀ a, a∉S → ∀ b, f a b=0) (hs : ∀ a∈S, Summable (f a)) :
    ∑' a, ∑' b, f a b = ∑' b, ∑' a, f a b := by
  calc
    _ = _ := tsum_eq_sum (fun a ha => by simp only [hz a ha, tsum_zero])
    _ = _ := (Summable.tsum_finsetSum hs).symm
    _ = _ := by
      apply tsum_congr
      intro b
      exact (tsum_eq_sum (fun a ha => hz a ha b)).symm
