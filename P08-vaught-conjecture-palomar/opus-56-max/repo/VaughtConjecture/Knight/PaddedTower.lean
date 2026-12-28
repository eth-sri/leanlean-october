/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedLift

/-! # Later padded layers read every earlier layer through one chart -/

@[expose] public section

namespace VaughtConjecture.Knight.Padded
open Transform Value ExtOrd CappedDonor SharpWitnessComposition PairedSlotComparison
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A)
  (hC : C ⊂ A)

/-- Bounded maps compose. -/
theorem _root_.VaughtConjecture.Knight.SharpWitnessComposition.BoundedMap.comp {k l : ℕ}
    {σ τ : ExtOrd → ExtOrd} (hσ : BoundedMap l σ) (hτ : BoundedMap k τ) (h : k ≤ l) :
    BoundedMap k (σ ∘ τ) :=
  ⟨(congrArg _ hτ.bot).trans hσ.bot, hσ.mono.comp hτ.mono, fun x i j hi hj =>
    (congrArg _ (hτ.comm x i j hi hj)).trans (hσ.comm _ i j (hi.trans h) hj)⟩

variable {F hA hB hC} in
/-- A labelling of the successor restricts to the lower sets of the previous layer. -/
theorem Layer.pull {k : ℕ} (P : Layer F hA hB hC k) (hk : 1 ≤ k) (hnext : k + 1 ≤ A.card) {i : ℕ}
    (hi : i ≤ k) {q : Cell (P.nextCarrier hnext) → ExtOrd}
    (hq : RespectsSemanticsBelow (P.nextRows hk hnext) (A, i) fun d => q d.1) :
    RespectsSemanticsBelow P.rows (A, i) fun d => q (P.old hnext d.1) := by
  have hn : ¬ GradedLe (A, k + 1) (A, i) := fun h => by have := h.2; omega
  exact (SeparatedLayerFace.respects_iff _ _ _ _ hnext (P.separated hk) P.rows _
    (P.inherited_row hk hnext) _ hn _).mpr (respects_congr hq fun d => congrArg (q ∘ Subtype.val)
      ((HighLayerBountiful.equiv P.carrier (F.Anchor (k + 1)) _ _ hnext _ hn).apply_symm_apply d))

theorem exists_tower (t : ℕ) (ht : t + 1 ≤ A.card) (r : ℕ) (hr : t + r + 1 ≤ A.card) :
    ∃ up : Cell (build F hA hB hC t ht).carrier → Cell (build F hA hB hC (t + r) hr).carrier,
      (∀ d, (build F hA hB hC (t + r) hr).carrier.cell (up d) =
        (build F hA hB hC t ht).carrier.cell d) ∧
      (∀ d, up ((build F hA hB hC t ht).original d) =
        (build F hA hB hC (t + r) hr).original d) ∧
      (∀ q : Cell (build F hA hB hC (t + r) hr).carrier → ExtOrd,
        RespectsSemanticsBelow (build F hA hB hC (t + r) hr).rows (A, t + 1) (fun d => q d.1) →
        RespectsSemanticsBelow (build F hA hB hC t ht).rows (A, t + 1) fun d => q (up d.1)) ∧
      ∀ {j} (hj : t + r + 1 ≤ j) (S) (hS : F.Adm j S) (hp : ∀ d, S d ≠ ⊤) {G H},
        (∀ z ∈ G, SelfVis (t + r + 1) z) → SelfVis (t + r + 1) H → (∀ d, S d ≤ H) →
        ∃ (i : ℕ) (hi : t + 1 ≤ i) (T : F.Field → ExtOrd) (hT : F.Adm i T) (hp' : ∀ d, T d ≠ ⊤)
          (G' : Finset ExtOrd) (H' : ExtOrd) (τ : ExtOrd → ExtOrd),
          (∀ z ∈ G', SelfVis (t + 1) z) ∧ SelfVis (t + 1) H' ∧ (∀ d, T d ≤ H') ∧
          BoundedMap (t + 1) τ ∧ (∀ f, τ (T f) = S f) ∧ τ H' = H ∧
          ∀ d, (build F hA hB hC (t + r) hr).render hj S hS hp G H (up d) =
            τ ((build F hA hB hC t ht).render hi T hT hp' G' H' d) := by
  induction r with
  | zero => exact ⟨id, fun _ => rfl, fun _ => rfl, fun _ h => h, fun hj S hS hp G H hG hH hb =>
      ⟨_, hj, S, hS, hp, G, H, id, hG, hH, hb, ⟨rfl, monotone_id, fun _ _ _ _ _ => rfl⟩,
        fun _ => rfl, rfl, fun _ => rfl⟩⟩
  | succ r ih =>
    obtain ⟨up, hi, ho, hq, hs⟩ := ih (Nat.le_of_succ_le hr)
    let P := build F hA hB hC (t + r) (Nat.le_of_succ_le hr)
    refine ⟨fun d => P.old hr (up d),
      fun d => (SourceLayerCarrier.cell_toCell _ _ _ _ _ _).trans (hi d),
      fun d => congrArg (P.old hr) (ho d), fun q h => hq (fun d => q (P.old hr d))
        (P.pull (Nat.succ_pos _) hr (by omega) h), fun hj S hS hp G H hG hH hb => ?_⟩
    let a := Layer.nextAnchor hj S hS hp
    obtain ⟨i, hi, T, hT, hp', G', H', τ, hG', hH', hb', hτ, hf, hc, hd⟩ :=
      hs (Nat.le_succ _) a.1 a.2.2 a.ne_top (Layer.grid_mono (X := F.Field))
        (Layer.ceiling_mono (X := F.Field)) a.bound
    exact ⟨i, hi, T, hT, hp', G', H', PairedSlotDecoder.decode _ _ G H ∘ τ, hG', hH', hb',
      (boundedMap_of_witness (PairedSlotDecoder.decode_witness hG hH)).comp hτ (by omega),
      fun f => (congrArg _ (hf f)).trans (PairedSlotDecoder.decode_normalize hG hH hp f),
      (congrArg _ hc).trans (decode_reserved_ceiling hH hb),
      fun d => congrArg (PairedSlotDecoder.decode (t + r + 1 + 1) _ G H)
        ((P.source_old (Nat.succ_pos _) hr a (up d)).trans (hd d))⟩

end
end VaughtConjecture.Knight.Padded
