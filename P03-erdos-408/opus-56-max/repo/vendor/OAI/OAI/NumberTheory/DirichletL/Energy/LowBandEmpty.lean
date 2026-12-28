module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowEmpty

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentEnergyLowBandEmpty

open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyReferenceLowBands CenteredMomentNaturalFixedRaySource CenteredMomentInductionEnergy CenteredMomentRetainedEnergy

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

omit [Fintype α] [DecidableEq α] in
theorem positive_low_zero
    (Wslot)(bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z)
    (η₀)(Q)(degree)(S)(C)
    (h:PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z η₀ Q degree S C):
    ZeroLowAt (internalQ Q η₀) a b bΦ Bmask L Mcap ε Z degree S C :=by
  intro s hQ hs p t X₁ X₂ hX₁ hX₂ hc₁ hc₂ hsmall
  let T:Finset α:=∅
  let θ:T→RayQuotient.Characters M H:=fun i=>False.elim (Finset.notMem_empty _ i.property)
  let w:T→ℝ:=fun _=>0
  have hh:=h T θ w w w t 0 (fun _=>le_rfl)
    (fun i=>False.elim (Finset.notMem_empty _ i.property))
    (fun i=>False.elim (Finset.notMem_empty _ i.property))
    (fun i=>False.elim (Finset.notMem_empty _ i.property)) le_rfl
    (fun _=>by grind) s hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂ (by
        simp only [T,w,Finset.sum_const_zero,mul_zero,add_zero]
        linarith [s.width_nonneg]) (by simpa  using hsmall)
  rw [show energy s.character s.mask 1 t (p.profile 0) (p.profile 1) (fun i=>CenteredMomentPrimeSlot.primePool M H bslot (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (w i) (w i) I) (fun i=>Z^ w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale= s.plainEnergy p t X₁ X₂ by
      simp only [T,energy,positiveSlotRow,NaturalState.plainEnergy,Finset.univ_eq_empty,
        Finset.prod_empty,mul_one]] at hh
  simpa  using hh
