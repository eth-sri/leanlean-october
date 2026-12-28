module

public import OAI.NumberTheory.DirichletL.Energy.SlotHeight

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergyReindex

open HeckeFamily CenteredMomentInductionEnergy CenteredMomentRetainedEnergy

variable {α β:Type*}[Fintype α][Fintype β]

variable (e : α≃β) (η : Character) (m A : O)

lemma positive_reindex (z : O)(W₁ W₂)
    (pool:β→Finset (Ideal O))(coeff:β→Ideal O→ℂ)(P)(t X₁ X₂):
    positiveSlotRow η m A z W₁ W₂ (pool∘e) (coeff∘e) (P∘e) t X₁ X₂=
      positiveSlotRow η m A z W₁ W₂ pool coeff P t X₁ X₂ :=by
  unfold positiveSlotRow
  simp only [Function.comp_apply,e.prod_comp P,
    e.prod_comp (fun i=>CenteredMomentHeckeSlots.rowSlot η m A z (pool i) (coeff i) t)]

theorem energy_reindex(W₁ W₂)
    (pool)(coeff)(P)(t X₁ X₂)
    (keep)(Φ)(K):
    energy η m A t W₁ W₂ (pool∘e) (coeff∘e) (P∘e) X₁ X₂ keep Φ K=
      energy η m A t W₁ W₂ pool coeff P X₁ X₂ keep Φ K :=by
  unfold energy
  apply tsum_congr
  intro z
  rw [positive_reindex]
