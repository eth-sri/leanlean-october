module

public import Erdos821.S2.HistoryProjection
public import Erdos821.P3Clean.CyclicAction
public import Erdos821.P3Clean.Truncation

/-! Uniform small residues and cutoff multiset memory carry a finite translation action. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {P : PrimeGroups}

abbrev PendingState (P : PrimeGroups) := P.SmallResidues × ((g : P.BigGroup) → P.Memory g.val)

def pendingSize (s : PendingState P)  := ∑ g : P.BigGroup, (s.2 g).card

abbrev CutPendingState (P) (B) := {s : PendingState P // pendingSize s ≤ B}

instance finite_cutPendingState (P : PrimeGroups) (B : ℕ) : Finite (CutPendingState P B) := by
  let encode (s : CutPendingState P B) :
      P.SmallResidues × ((g : P.BigGroup) → {z : P.Memory g.val // z.card ≤ B}) :=
    (s.val.1, fun g => ⟨s.val.2 g, by
      exact (Finset.single_le_sum (fun h _ => Nat.zero_le ((s.val.2 h).card))
        (Finset.mem_univ g)).trans s.property⟩)
  apply Finite.of_injective encode
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · grind
  · funext g
    exact congrArg (fun c => (c.2 g).val) h

theorem translateParticle_zero {g : P.Group} (z : P.Particle g) : translateParticle 0 z = z := by
  rcases z with ⟨p, r⟩
  simp [translateParticle]

section
variable (delta : ℤ) (s : PendingState P)

def translatePending : PendingState P :=
  (translateSmallResidues delta s.1, fun g => translateMemory delta (s.2 g))

theorem translatePending_size :
    pendingSize (translatePending delta s) = pendingSize s := by
  simp only [pendingSize, translatePending, translateMemory_card]

end

theorem translatePending_add (a b : ℤ) (s : PendingState P) :
    translatePending a (translatePending b s) = translatePending (a + b) s := by
  apply Prod.ext
  · exact show translateSmallResidues a (translateSmallResidues b s.1) = translateSmallResidues (a + b) s.1 by
      funext g p
      simp only [translateSmallResidues]
      push_cast
      abel
  · funext g
    exact show translateMemory a (translateMemory b (s.2 g)) = translateMemory (a + b) (s.2 g) by
        simp only [translateMemory, Multiset.map_map]
        congr 1
        funext p
        exact show translateParticle a (translateParticle b p) = translateParticle (a + b) p by
            rcases p with ⟨p, r⟩
            simp only [translateParticle]
            congr 1
            push_cast
            abel

theorem translatePending_zero (s : PendingState P) : translatePending 0 s = s := by
  apply Prod.ext
  · exact Erdos821.S2Core.translateSmallResidues_zero s.1
  · funext g
    exact show translateMemory 0 (s.2 g) = s.2 g by
        unfold translateMemory
        simpa only [translateParticle_zero] using Multiset.map_id' (s.2 g)

section
variable (B : ℕ)

def pendingTranslationEquiv (delta : ℤ) : Equiv.Perm (CutPendingState P B) where
  toFun s := ⟨translatePending delta s.val, by simpa only [translatePending_size] using s.property⟩
  invFun s := ⟨translatePending (-delta) s.val, by simpa only [translatePending_size] using s.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    exact (translatePending_add (-delta) delta s.val).trans
      (by simpa only [neg_add_cancel] using translatePending_zero s.val)
  right_inv := by
    intro s
    apply Subtype.ext
    exact (translatePending_add delta (-delta) s.val).trans
      (by simpa only [add_neg_cancel] using translatePending_zero s.val)

def pendingTranslationHom : ℤ →+ Additive (Equiv.Perm (CutPendingState P B)) where
  toFun delta := Additive.ofMul (pendingTranslationEquiv B delta)
  map_zero' := congrArg Additive.ofMul (by
      apply Equiv.ext
      intro s
      apply Subtype.ext
      exact translatePending_zero s.val)
  map_add' a b := congrArg Additive.ofMul (by
      apply Equiv.ext
      intro s
      apply Subtype.ext
      exact (translatePending_add a b s.val).symm)

theorem pendingTranslationEquiv_zpow (delta) :
    pendingTranslationEquiv (P := P) B delta = pendingTranslationEquiv B 1 ^ delta := by
  simpa [zsmul_eq_mul, pendingTranslationHom, toMul_zsmul] using congrArg Additive.toMul ((pendingTranslationHom (P := P) B).map_zsmul delta 1)

end

def pendingMass (F) (n) (s : PendingState P)  :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2 g)
