module

public import OAI.NumberTheory.DirichletL.Hecke.PrincipalResidue
public import OAI.NumberTheory.DirichletL.PrincipalSignalComparison
public import OAI.NumberTheory.DirichletL.Detector.RadialMellin

public section

namespace OAI.SevenEighths.ProbePrincipalNormalizer

open PrincipalMellinResidues

local notation "O" => HeckeFamily.O

theorem sourceResidueConstant_ne_zero (M) [NeZero M]
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hreal0 : ∀y,(W0 y).im=0) (hreal1 : ∀y,(W1 y).im=0)
    (hpos0 : ∀y,0≤(W0 y).re) (hpos1 : ∀y,0≤(W1 y).re) (hne0 : W0≠0) (hne1 : W1≠0) :
    sourceResidueConstant W0 W1 M≠0 := by
  obtain ⟨c,hc,he⟩ := show ∃c : ℝ,0<c ∧ sourceResidueConstant W0 W1 M=(c:ℂ) by
      obtain ⟨hp0,hi0⟩ := show 0<(mellin (OAI.EisensteinSchwartzPoisson.paperRadialFourier W0) (1/6)).re ∧ (mellin (OAI.EisensteinSchwartzPoisson.paperRadialFourier W0) (1/6)).im=0 by
          simpa using OAI.SevenEighths.ProbeRadialMellin.radial_mellin_positive W0 a0 b0 ha0 hW0 hreal0 hpos0 hne0 (1/6)
            (by norm_num) (by norm_num)
      obtain ⟨hp1,hi1⟩ := ProbeRadialMellin.positive_source_mellin W1 a1 b1 ha1 hW1 hreal1 hpos1 hne1 1
      obtain ⟨R,hR,hres⟩ := show ∃ R : ℝ, 0<R ∧ HeckeOrigin.poleRemoved (HeckeRayFamily.character M 1) 1=(R : ℂ) from OAI.SevenEighths.HeckePrincipalResidue.principal_residue_positive _ rfl
      refine ⟨(mellin W1 1).re*(mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) (1/6)).re*R^2/6,?_,?_⟩
      · positivity
      · unfold sourceResidueConstant
        rw [show mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) (1/6)= (mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) (1/6)).re from Complex.ext (by simp) (by simpa using hi0),show mellin W1 1= (mellin W1 1).re from Complex.ext (by simp) (by simpa using hi1),show fixedPrincipalResidue M=R by
            rwa [fixedPrincipalResidue,←HeckeOrigin.poleRemoved_one]]
        push_cast
        rfl
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hc.ne'
