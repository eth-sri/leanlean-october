module

public import OAI.NumberTheory.DirichletL.Energy.Bands
public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceCharacters

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentDetectorPlainRelativeClass

open HeckeFamily CenteredMomentNaturalFixedRaySource CenteredMomentPrimeSlot CenteredMomentHeckeSlots CenteredMomentRetainedEnergy CenteredMomentInductionEnergy

variable (M:Ideal O)[NeZero M]

local instance:Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

local instance:IsPrincipalIdealRing O:=IsCyclotomicExtension.Rat.three_pid K

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

lemma relative_pool (η₀)(θ:RayQuotient.Characters M H)(b P)
    (I)(hI:I∈primePool M H b P):
    idealCoeff (relativeCharacter M H hH η₀ θ) I=idealCoeff η₀.inverse I :=by
  rw [relativeCharacter_ideal, show idealCoeff (HeckeRayQuotient.character M H hH θ) I=1 by
      have hI := (Finset.mem_filter.mp hI).2.2
      rcases hI with ⟨hI,a,ha,u,hu,huH⟩
      rw [HeckeRayQuotient.idealCoeff_character]
      change IdealCharacter.ofResidue M θ (RayQuotient.character_unitInvariant M H hH θ) I=1
      rw [IdealCharacter.ofResidue_of_generator M θ _ hI ha,←hu]
      exact (RayOrthogonality.mem_characters_iff H θ).mp θ.property u huH,one_mul]

variable {ι:Type*}[Fintype ι][DecidableEq ι]

omit [DecidableEq ι] in
theorem energy_eq (η η₀)(θ:ι→RayQuotient.Characters M H)(m A)
    (W₁ W₂)(b P:ι→ℝ)(β:ι→Ideal O→ℂ)(t X₁ X₂)
    (keep)(Φ)(K):
    energy η m A t W₁ W₂ (fun i=>primePool M H (b i) (P i))
      (fun i I=>idealCoeff η₀.inverse I*β i I) P X₁ X₂ keep Φ K=
    energy η m A t W₁ W₂ (fun i=>primePool M H (b i) (P i))
      (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*β i I) P X₁ X₂ keep Φ K :=by
  unfold energy
  apply tsum_congr
  intro z
  rw [show positiveSlotRow η m A z W₁ W₂ (fun i=>primePool M H (b i) (P i)) (fun i I=>idealCoeff η₀.inverse I*β i I) P t X₁ X₂= positiveSlotRow η m A z W₁ W₂ (fun i=>primePool M H (b i) (P i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*β i I) P t X₁ X₂ by
      unfold positiveSlotRow
      congr 2
      apply Finset.prod_congr rfl
      intro i hi
      unfold rowSlot
      apply Finset.sum_congr rfl
      grind [relative_pool]]
