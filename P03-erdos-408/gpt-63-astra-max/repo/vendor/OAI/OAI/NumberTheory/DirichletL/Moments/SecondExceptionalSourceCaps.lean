module

public import OAI.NumberTheory.DirichletL.Moments.SecondChildRadialWidth

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalFamilyUniform
open scoped Classical Topology
open HeckeFamily CenteredMomentSecondHeightFamily CenteredMomentSecondRadicalBudget
open CenteredMomentSecondExceptionalFamily

def fixedExpandedCost : ℝ :=
  1296*(fixedFactor:ℝ)*⟮fixedBadMask⟯.absNorm*⟮(72:HeckeO)⟯.absNorm

theorem expandedFactor_real (η:Character) :
    (expandedFactor η:ℝ)=fixedExpandedCost*(η.modulus.absNorm:ℝ) := by
  unfold expandedFactor fixedExpandedCost
  push_cast
  ring

end OAI.SevenEighths.CenteredMomentSecondExceptionalFamilyUniform

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalSourceCaps
open scoped Classical
open Filter HeckeFamily CenteredMomentSecondExceptionalFamily
open CenteredMomentSecondExceptionalFamilyUniform

theorem eventually_source_caps :
    ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(η:Character)(R0:HeckeIdeal)(H R B:ℝ),
      0≤B → 0≤H → 0≤R → (η.modulus.absNorm:ℝ)≤Z^B →
      𝒩 R0≤Z^B → H≤Z^B → R≤Z^B →
      H≤Z^(5*B+1) ∧
      (expandedFactor η:ℝ)*R0.absNorm*H^2*(4*R)≤Z^(5*B+1) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (4*fixedExpandedCost)] with Z hZ hfixed
  refine ⟨hZ,?_⟩
  intro η R0 H R B hB hH hR hη hR0 hHN hRN
  have hz :=zero_lt_one.trans hZ
  have hH2 :=pow_le_pow_left₀ hH hHN 2
  have hbig:B≤5*B+1:=by linarith
  refine ⟨hHN.trans <| Real.rpow_le_rpow_of_exponent_le hZ.le hbig,?_⟩
  rw [expandedFactor_real]
  calc
    _=4*fixedExpandedCost*(η.modulus.absNorm:ℝ)*R0.absNorm*H^2*R:=by ring
    _≤Z*Z^B*Z^B*(Z^B)^2*Z^B:=by gcongr
    _=_:=by
      rw [show (Z^B)^2=Z^B*Z^B by ring]
      calc
        _=Z ^ᵣ 1*Z^B*Z^B*(Z^B*Z^B)*Z^B:=by rw [Real.rpow_one]
        _=_:=by
          repeat rw [←Real.rpow_add hz]
          congr 1
          ring

end OAI.SevenEighths.CenteredMomentSecondExceptionalSourceCaps
