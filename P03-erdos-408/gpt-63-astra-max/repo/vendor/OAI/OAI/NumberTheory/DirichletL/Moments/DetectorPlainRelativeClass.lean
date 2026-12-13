module

public import OAI.NumberTheory.DirichletL.Energy.Reindex

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDetectorPlainRelativeClass
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentNaturalFixedRaySource CenteredMomentPrimeSlot
open CenteredMomentHeckeSlots CenteredMomentRetainedEnergy CenteredMomentInductionEnergy
variable (M:HeckeIdeal)[NeZero M]

local instance:Finite <| HeckeO⧸M:=Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M
local instance:IsPrincipalIdealRing HeckeO:=IsCyclotomicExtension.Rat.three_pid K

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

section
variable (η₀:Character) (θ:RayQuotient.Characters M H) (b P:ℝ) (I:HeckeIdeal)

lemma ray_identity (hI:I∈RayQuotient.identityClass M H):
    idealCoeff (HeckeRayQuotient.character M H hH θ) I=1:=by
  rcases hI with ⟨hI,a,ha,u,hu,huH⟩
  rw [HeckeRayQuotient.idealCoeff_character]
  change IdealCharacter.ofResidue M θ (RayQuotient.character_unitInvariant M H hH θ) I=1
  rw [IdealCharacter.ofResidue_of_generator M θ _ hI ha,←hu]
  exact RayOrthogonality.mem_characters_iff H θ |>.mp θ.property u huH

lemma relative_pool (hI:I∈primePool M H b P):
    idealCoeff (relativeCharacter M H hH η₀ θ) I=idealCoeff η₀.inverse I:=by
  rw [relativeCharacter_ideal,ray_identity M H hH θ I (Finset.mem_filter.mp hI).2.2,one_mul]

end
variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (η η₀:Character) (θ:ι→RayQuotient.Characters M H)

omit [DecidableEq ι] in
theorem positive_row (m A z:HeckeO)
    (W₁ W₂:ℝ→ℂ)(b P:ι→ℝ)(β:ι→HeckeIdeal→ℂ)(t X₁ X₂:ℝ):
    positiveSlotRow η m A z W₁ W₂ (fun i=>primePool M H (b i) <| P i)
      (fun i I=>idealCoeff η₀.inverse I*β i I) P t X₁ X₂=
    positiveSlotRow η m A z W₁ W₂ (fun i=>primePool M H (b i) <| P i)
      (fun i I=>idealCoeff (relativeCharacter M H hH η₀ <| θ i) I*β i I) P t X₁ X₂:=by
  unfold positiveSlotRow
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  unfold rowSlot
  apply Finset.sum_congr rfl
  intro I hI
  dsimp only
  rw [relative_pool M H hH η₀ (θ i) (b i) (P i) I hI]

omit [DecidableEq ι] in
theorem energy_eq (m A:HeckeO)
    (W₁ W₂:ℝ→ℂ)(b P:ι→ℝ)(β:ι→HeckeIdeal→ℂ)(t X₁ X₂:ℝ)
    (keep:HeckeO→Prop)(Φ:𝒮ℂ)(K:ℝ):
    energy η m A t W₁ W₂ (fun i=>primePool M H (b i) <| P i)
      (fun i I=>idealCoeff η₀.inverse I*β i I) P X₁ X₂ keep Φ K=
    energy η m A t W₁ W₂ (fun i=>primePool M H (b i) <| P i)
      (fun i I=>idealCoeff (relativeCharacter M H hH η₀ <| θ i) I*β i I) P X₁ X₂ keep Φ K:=by
  unfold energy
  apply tsum_congr
  intro z
  rw [positive_row M H hH η η₀ θ m A z W₁ W₂ b P β t X₁ X₂]

end OAI.SevenEighths.CenteredMomentDetectorPlainRelativeClass
