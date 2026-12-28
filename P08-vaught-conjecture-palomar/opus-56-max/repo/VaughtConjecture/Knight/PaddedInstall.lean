/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedLift
public import VaughtConjecture.Knight.CappedLiftComposition
public import VaughtConjecture.Knight.SeparatedLayerFace
public import VaughtConjecture.Knight.GradeSplice
public import VaughtConjecture.Knight.SourceBlockLocalityTransport
public import VaughtConjecture.Knight.WitnessSplice
public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.Domain
public import VaughtConjecture.Knight.CappedLifting
public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.PairedSlotComparison

/-! # Installed faces, coding and all-cutoff lifts of padded layers -/

@[expose] public section

namespace VaughtConjecture.Knight.Padded
open Transform Value ExtOrd CappedDonor AmalgamationPlan CoatomBoundaryExtension
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} {F : Source I} {hA : 0 < A.card} {hB : B ⊂ A}
  {hC : C ⊂ A} {k : ℕ} (P : Layer F hA hB hC k) (σ : F.Side)

namespace Layer

theorem original_order : StrictMono P.original :=
  P.base_mono.comp (SourceLayerCarrier.old_order _ _ _ _ _)

/-- A semantic face of the boundary persists in every layer. -/
def face {S} {E : CellScheme S} {rows : Semantics E}
    (G : ExactSemanticFace rows I.rows) (hS : ¬ A ⊆ S) : ExactSemanticFace rows P.rows where
  map := G.map.trans ⟨P.original, P.original_order.injective⟩
  index d := (P.original_index _).trans (G.index d)
  exhaustive z hz := by
    rcases P.cases z with ⟨d, rfl⟩ | ⟨hs, _, _⟩
    · have hz' : ((base F hA).cell d).1 ⊆ S := P.base_index d ▸ hz
      rcases RelativeLadderLayer.cell_cases I.boundary hA d with ⟨c, rfl⟩ | ⟨v, rfl⟩
      · rw [RelativeLadderLayer.old_index] at hz'
        obtain ⟨e, rfl⟩ := G.exhaustive c hz'
        simp
      grind [RelativeLadderLayer.added_index]
    grind
  row c d := by
    refine (P.base_row _ (RelativeLadderLayer.ownerEquiv I.boundary hA (proper I hB hC) _
      (G.belowMap c d))).trans ?_
    exact (RelativeLadderLayer.inherited_row I.boundary I.rows hA F.field ..).trans (G.row c d)

/-- The occurrence of a side in a layer. -/
abbrev sideFace : ExactSemanticFace (PointImageSemantics.rows σ.O.scheme σ.place σ.image σ.O.rows)
    P.rows := P.face σ.face σ.lt.not_ge

/-- The lower set of a side as the lower set of its scope in the layer. -/
def sideEquiv (j) : σ.O.scheme.below (Finset.univ, σ.cut j) ≃ P.carrier.below (σ.D, j) :=
  (show σ.O.scheme.below (Finset.univ, σ.cut j) ≃
      (AmalgamatedBoundary.pointImage σ.O.scheme σ.place σ.image).below (σ.D, j) from {
    toFun := fun d => ⟨d.1, (Finset.image_subset_image (Finset.subset_univ _)).trans σ.image.subset,
      d.2.2.trans (σ.cut_le j)⟩
    invFun := fun d => ⟨d.1, Finset.subset_univ _, σ.le_cut _ d.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }).trans ((P.sideFace σ).belowEquiv _ Finset.Subset.rfl)

theorem side_respects (j q) :
    RespectsSemanticsBelow P.rows _ q ↔
      RespectsSemanticsBelow σ.O.rows _ (q ∘ P.sideEquiv σ j) := by
  have h := respects_iff_of_equiv (P.sideEquiv σ j)
    (fun d => (congrArg Prod.snd ((P.sideFace σ).index d.1)).symm) (fun d f => ?_)
    (fun c d _ => ((P.sideFace σ).row c.1
      (PointImageSemantics.belowEquiv σ.O.scheme σ.place σ.image c.1 d)).symm)
    (q ∘ P.sideEquiv σ j)
  · simp_all [Function.comp_def]
  change (σ.O.scheme.cell d.1).1 ⊆ (σ.O.scheme.cell f.1).1 ↔
    (P.carrier.cell ((P.sideFace σ).map d.1)).1 ⊆ (P.carrier.cell ((P.sideFace σ).map f.1)).1
  rw [(P.sideFace σ).index d.1, (P.sideFace σ).index f.1]
  exact (Finset.image_subset_image_iff σ.place.injective).symm

variable {P σ}

theorem Lifts.clause (hP : P.Lifts σ) :
    CappedLift P.rows (show GradedLe (σ.D, k) (A, k) from ⟨σ.lt.subset, le_rfl⟩) := by
  intro p q γ hp hq hγ hag
  obtain ⟨r, hr, hread, hcap⟩ := hP ((P.side_respects σ k p).mp hp) hq hγ
    fun d => hag (P.sideEquiv σ k d)
  refine ⟨r, hr, hcap, fun d => ?_⟩
  obtain ⟨x, rfl⟩ := (P.sideEquiv σ k).surjective d
  exact hread x

variable (P)

theorem step_lift (hk hnext) {U V} (h : GradedLe U V)
    (hv : V.2 ≤ k) (hl : CappedLift P.rows h) : CappedLift (P.successor hk hnext).rows h :=
  SeparatedLayerFace.lift _ _ _ _ _ _ P.rows _ (P.inherited_row hk hnext) h
    (fun h => absurd (h.2.trans hv) k.not_succ_le_self) hl

/-- Lifts inside an installed proper face. -/
theorem side_lift {U V} (f : Face I) (hU : U ∈ Plan.gradedPlan R)
    (hV : V ∈ Plan.gradedPlan R) (h : GradedLe U V) (hv : V.1 ⊆ f.D) : CappedLift P.rows h := by
  by_cases he : U = V
  · subst V; exact lift_refl
  exact (P.face f.face f.lt.not_ge).lift hv (f.graded hU (h.1.trans hv)) (f.graded hV hv) h he
    (PointImageSemantics.bountiful _ _ _ _ f.O.complete f.O.bountiful)

theorem successor_coded (hk hnext) (hc : P.rows.IsCoded) :
    (P.successor hk hnext).rows.IsCoded :=
  CanonicalCodingSupport.layer _ _ _ _ _ _ _ _ hc (P.inherited_row hk hnext)
    fun a d => (P.data hk hnext).row_new (P.controller hnext a) d ▸ CanonicalCodingSupport.supported
      (by grind [CanonicalCodingSupport.grid]) a.coded (P.source_supported hk hnext a d.1)

end Layer

variable (F hA hB hC)

theorem build_plan (t ht) :
    (build F hA hB hC t ht).carrier.plan = R := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih _

theorem build_coded (t ht) : (build F hA hB hC t ht).rows.IsCoded := by
  induction t with
  | zero => exact RelativeLadderLayer.coded _ _ _ _ _ _ I.coded
  | succ t ih => exact Layer.successor_coded _ _ _ (ih _)

theorem build_clause (t ht j) (hj : 1 ≤ j) (hjt : j ≤ t + 1) :
    CappedLift (build F hA hB hC t ht).rows
      (show GradedLe (σ.D, j) (A, j) from ⟨σ.lt.subset, le_rfl⟩) := by
  rcases hjt.eq_or_lt with rfl | h
  · exact (build_lifts σ t ht).clause
  induction t with
  | zero => omega
  | succ t ih =>
    refine Layer.step_lift _ _ _ _ (Nat.le_of_lt_succ h) ?_
    by_cases he : j = t + 1
    · subst he; exact (build_lifts σ t _).clause
    grind

/-- All lifts from a proper scope inside a side to the full scope. -/
theorem build_subface (t ht) {S i j}
    (hS : (S, i) ∈ Plan.gradedPlan R) (hSD : S ⊆ σ.D) (hij : i ≤ j) (hj : j ≤ t + 1) :
    CappedLift (build F hA hB hC t ht).rows
      (show GradedLe (S, i) (A, j) from ⟨hSD.trans σ.lt.subset, hij⟩) := by
  have h := Plan.mem_gradedPlan.mp hS
  exact ((Layer.side_lift _ σ.toFace hS (Plan.mem_gradedPlan.mpr ⟨σ.mem, h.2.1, h.2.2.trans (Finset.card_le_card hSD)⟩ : (σ.D, i) ∈ Plan.gradedPlan R) ⟨hSD, le_rfl⟩ Finset.Subset.rfl).comp
    (build_clause F hA hB hC σ t ht i h.2.1 (hij.trans hj))).raise_target
      (h := hSD.trans σ.lt.subset) hij

theorem build_occupied (t ht j) (hj : 1 ≤ j) (hjt : j ≤ t + 1) :
    ∃ d, (build F hA hB hC t ht).carrier.cell d = (A, j) :=
  ((build F hA hB hC t ht).ceiling_at le_rfl _ (F.zero _) (by simp) (G := ∅) (H := ⊤)
    (by simp) rfl (by simp) j hj hjt).imp (by grind)

end
end VaughtConjecture.Knight.Padded
