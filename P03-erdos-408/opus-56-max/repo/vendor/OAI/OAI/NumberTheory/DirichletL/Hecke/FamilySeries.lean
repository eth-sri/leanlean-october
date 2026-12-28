module

public import OAI.NumberTheory.DirichletL.Hecke.Family
public import OAI.NumberTheory.DirichletL.Hecke.ThetaSeries
public import OAI.NumberTheory.DirichletL.Continuation

public section

namespace OAI

namespace SevenEighths.HeckeTheta

theorem latticeL_eq_of_coefficients {N M : ℕ} [NeZero N] [NeZero M]
    (w : Fin N × Fin N → ℂ) (v : Fin M × Fin M → ℂ)
    (hcoeff : ∀ n, periodicCoeff w n = periodicCoeff v n)
    {s } (hs : 0 < s.re) (hs₁ : s ≠ 1) : latticeL w s = latticeL v s := by
  have hident := Continuation.product_identity_on_halfPlane 0 1
    (regularizedLatticeL w) (fun _ => 1) (regularizedLatticeL v)
    (by
        apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0)).2
        intro z hz
        exact (regularizedLatticeL_differentiableAt w
          (by intro h; simp [h] at hz)).differentiableWithinAt) analyticOnNhd_const (by
        apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0)).2
        intro z hz
        exact (regularizedLatticeL_differentiableAt v
          (by intro h; simp [h] at hz)).differentiableWithinAt) (by
      intro z hz
      have hz' : 1 < z.re := by simpa using hz
      have hz₀ : z ≠ 0 := by intro h; norm_num [h] at hz'
      have hz₁ : z ≠ 1 := by intro h; norm_num [h] at hz'
      simp only [mul_one, regularizedLatticeL_eq w hz₀ hz₁,
        regularizedLatticeL_eq v hz₀ hz₁,
        by
            have hw := latticeL_hasSum w hz'
            simp_rw [hcoeff] at hw
            exact hw.unique (latticeL_hasSum v hz')]) hs
  have hs₀ : s ≠ 0 := by intro h; simp [h] at hs
  simp only [mul_one, regularizedLatticeL_eq w hs₀ hs₁,
    regularizedLatticeL_eq v hs₀ hs₁] at hident
  grind

end SevenEighths.HeckeTheta

namespace SevenEighths.HeckeFamily

theorem continuedLattice_eq_of_elementCoeff_eq (χ ψ)
    (hχψ : ∀ z, elementCoeff χ z = elementCoeff ψ z)
    {s } (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    continuedLattice χ s = continuedLattice ψ s := by
  apply HeckeTheta.latticeL_eq_of_coefficients _ _ _ hs hs₁
  intro n
  simp only [periodicCoeff_eq_elementCoeff, hχψ]
