module

public import OAI.NumberTheory.DirichletL.Reflection.SlotCoefficients
public import OAI.NumberTheory.DirichletL.Reflection.ActiveProducts

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic InverseMoment

open scoped Classical

noncomputable section

variable {σ φ : Type*} [Fintype σ] [DecidableEq σ]

variable (L : σ→Finset (Ideal Eis)) (F : φ→Ideal Eis)

def fixedSlotTupleSet  :=
  (Fintype.piFinset L).filter fun p => ∀ j i,p i≠F j

lemma mem_fixedSlotTupleSet (p) :
    p∈fixedSlotTupleSet L F ↔ (∀ i,p i∈L i) ∧ ∀ j i,p i≠F j := by
  simp only [fixedSlotTupleSet,Finset.mem_filter,Fintype.mem_piFinset]

lemma fixedSlotTupleSet_product_injective
    (hL : Pairwise (fun i j => Disjoint (L i) (L j))) (hprime : ∀ i,∀ P∈L i,Prime P) :
    Set.InjOn slotTupleProduct (↑(fixedSlotTupleSet L F) : Set (σ→Ideal Eis)) :=
  (show Set.InjOn (slotTupleProduct (ι := σ)) {p | ∀ i, p i ∈ L i} by
      intro p hpL q hqL he
      funext i
      change ∏ i, p i = ∏ i, q i at he
      obtain ⟨j, hj, hd⟩ := ((hprime i _ (hpL i)).dvd_finsetProd_iff q).mp (by
          rw [← he]
          exact Finset.dvd_prod_of_mem p (Finset.mem_univ i))
      have hpq : p i = q j := associated_iff_eq.mp
        ((hprime i _ (hpL i)).associated_of_dvd (hprime j _ (hqL j)) hd)
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hL hne) (hpL i) (hpq.symm ▸ hqL j)
      grind).mono (fun p hp => (mem_fixedSlotTupleSet L F p).mp hp |>.1)

def supportedSlotTupleEquiv (K : Ideal Eis) :
    supportedSlotChoices L F K ≃ {p : fixedSlotTupleSet L F // IsCoprime K (slotTupleProduct p.val)} where
  toFun p := ⟨⟨fun i => (p.val i).val,(mem_fixedSlotTupleSet L F _).mpr ⟨fun i => (p.val i).property,p.property.2⟩⟩,p.property.1⟩
  invFun p := ⟨fun i => ⟨p.val.val i,((mem_fixedSlotTupleSet L F _).mp p.val.property).1 i⟩,
    ⟨p.property,((mem_fixedSlotTupleSet L F _).mp p.val.property).2⟩⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    rfl
  right_inv p := rfl
