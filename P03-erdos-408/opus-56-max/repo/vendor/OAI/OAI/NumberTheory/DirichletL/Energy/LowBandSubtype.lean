module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowBands
public import OAI.NumberTheory.DirichletL.Energy.Reindex

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyLowBandSubtype

open HeckeFamily CenteredMomentEnergyReferenceLowBands CenteredMomentNaturalFixedRaySource CenteredMomentInductionEnergy CenteredMomentPrimeSlot CenteredMomentEnergyReindex

variable {α : Type*} [Fintype α]

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

omit [Fintype α] in
theorem positiveLowAt_subtype (T : Finset α)
    (W) (bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z)
    (η₀) (Q) (degree) (S) (C)
    (h : PositiveLowAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z
      η₀ Q degree S C) :
    PositiveLowAt (α:=T) M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z
      η₀ Q degree S C :=
  by
      intro T θ w σ v t height hw hwL hσlo hσhi hheight hv s hQ hs p X₁ X₂
        hX₁ hX₂ hcap₁ hcap₂ hcapacity hlow
      let E : T≃T.map ⟨Subtype.val,Subtype.val_injective⟩ := Finset.equivMap ⟨Subtype.val,Subtype.val_injective⟩ T
      let θ' : T.map ⟨Subtype.val,Subtype.val_injective⟩→RayQuotient.Characters M H := θ∘E.symm
      let w' : T.map ⟨Subtype.val,Subtype.val_injective⟩→ℝ := w∘E.symm
      let σ' : T.map ⟨Subtype.val,Subtype.val_injective⟩→ℝ := σ∘E.symm
      let v' : T.map ⟨Subtype.val,Subtype.val_injective⟩→ℝ := v∘E.symm
      have hsum : ∑i:T.map ⟨Subtype.val,Subtype.val_injective⟩,w' i =∑i:T,w i := E.symm.sum_comp w
      have he := energy_reindex E s.character s.mask 1 (p.profile 0) (p.profile 1)
        (fun i=>primePool M H bslot (Z^ w' i))
        (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ' i)) I*
          HeckePrimeAnnular.annularWeight W (Z^ w' i) (σ' i) (v' i) I)
        (fun i=>Z^ w' i) t X₁ X₂ s.radial.keep s.radial.profile s.radial.scale
      exact (show energy s.character s.mask 1 t (p.profile 0) (p.profile 1) (fun i:T=>primePool M H bslot (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) (fun i:T=>Z^ w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale = energy s.character s.mask 1 t (p.profile 0) (p.profile 1) (fun i:T.map ⟨Subtype.val,Subtype.val_injective⟩=>primePool M H bslot (Z^ w' i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ' i)) I* HeckePrimeAnnular.annularWeight W (Z^ w' i) (σ' i) (v' i) I) (fun i:T.map ⟨Subtype.val,Subtype.val_injective⟩=>Z^ w' i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale by simpa only [Function.comp_def,θ',w',σ',v',Equiv.symm_apply_apply] using he).le.trans (h _ θ' w' σ' v' t height
            (fun i=>hw _) (fun i=>hwL _)
            (fun i=>hσlo _) (fun i=>hσhi _)
            hheight (fun i=>hv _) s hQ hs p X₁ X₂ hX₁ hX₂ hcap₁ hcap₂
            (by grind) (by linarith))
