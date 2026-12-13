module
public import MathCollab.Density.AbelZetaGrowth

@[expose] public section

namespace GuthMaynard.NativeMoment
open MathCollab.Density.ZetaGrowth

noncomputable abbrev abelZetaKernel := MathCollab.Density.ZetaGrowth.abelZetaKernel
noncomputable abbrev abelZetaRemainder := MathCollab.Density.ZetaGrowth.abelZetaRemainder

theorem integrableOn_abelZetaRemainder_integrand {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) :=
  MathCollab.Density.ZetaGrowth.integrableOn_abelZetaRemainder_integrand hs

theorem abelZetaRemainder_eq_integral {s : ℂ} (hs : 0 < s.re) :
    abelZetaRemainder s =
      ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) :=
  MathCollab.Density.ZetaGrowth.abelZetaRemainder_eq_integral hs

theorem riemannZeta_eq_abel {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * abelZetaRemainder s :=
  MathCollab.Density.ZetaGrowth.riemannZeta_eq_abel hs hs1

end GuthMaynard.NativeMoment
