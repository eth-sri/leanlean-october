module

public import OAI.NumberTheory.DirichletL.Hecke.BoundaryIntegration
public import OAI.NumberTheory.DirichletL.Hecke.Origin
public import OAI.NumberTheory.DirichletL.IdealLogDerivative
public import OAI.NumberTheory.DirichletL.RayQuotient

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeLogDerivative
open scoped Classical Topology
open HeckeFamily

def coeff (χ : Character) : ℕ → ℂ := IdealLogDerivative.coeff <| idealCoeff χ

theorem coeff_LSeries_eq (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff χ) s = -deriv (LFunction χ) s / LFunction χ s :=
  IdealLogDerivative.coeff_LSeries_eq_neg_logDeriv_of_eq _ (idealCoeff_norm_le_one χ)
    (LFunction χ) (fun _ hz => LFunction_eq_series χ hz) s hs

end OAI.SevenEighths.HeckeLogDerivative

namespace OAI.SevenEighths.HeckeRayFamily
open scoped Classical
open HeckeFamily
variable (M : Ideal O) [NeZero M]

local instance : Finite <| O ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M
local instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

section
variable (χ : RayOrthogonality.rayCharacters M)

def character : Character :=
  Character.ofResidue M (NeZero.ne M) χ.val <| RayOrthogonality.mem_rayCharacters_iff M χ.val |>.mp χ.property

theorem idealCoeff_character (I : Ideal O) :
    idealCoeff (character M χ) I = RayOrthogonality.idealCharacter M χ I := rfl

theorem principal_iff :
    (character M χ).residue = 1 ↔ χ = 1 := by
  exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

theorem character_entire (hχ : χ ≠ 1) :
    Differentiable ℂ <| LFunction <| character M χ :=
  LFunction_entire_nonprincipal _ fun h => hχ <| principal_iff M χ |>.mp h

theorem character_boundary_ne_zero
    {s : ℂ} (hs : 1 ≤ s.re) (hpole : s ≠ 1 ∨ χ ≠ 1) :
    LFunction (character M χ) s ≠ 0 := by
  apply LFunction_ne_zero_of_one_le_re _ hs
  exact hpole.imp id fun h hn => h <| principal_iff M χ |>.mp hn

end

theorem principal_pole_ne_zero : HeckeOrigin.poleRemoved (character M 1) 1 ≠ 0 :=
  HeckeOrigin.poleRemoved_one_ne_zero _ rfl

end OAI.SevenEighths.HeckeRayFamily
