/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.OrdinaryPredecessorSupply
public import VaughtConjecture.Knight.WholeDonorAttachment
public import VaughtConjecture.Knight.WholeDonorOrdinarySections
public import VaughtConjecture.Knight.WeightedSourcePrefixLayer
public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.PrivateRowFactorization
public import VaughtConjecture.Knight.FreeDiagonal
public import VaughtConjecture.Knight.SingleFaceTailRestoration
public import VaughtConjecture.Knight.CanonicalFieldLayer
public import VaughtConjecture.Knight.MaximalFullLayer
public import VaughtConjecture.Knight.FullScopeZeroExtension
public import VaughtConjecture.Knight.SourceBlockLocalityTransport
public import VaughtConjecture.Knight.OwnerwiseDecoding
public import VaughtConjecture.Knight.EffectiveGradeLifting
public import VaughtConjecture.Knight.OrderedFaceRestriction
public import VaughtConjecture.Knight.CappedDonorContext
public import VaughtConjecture.Knight.CappedDonorFace
public import VaughtConjecture.Knight.CappedDonorSource
public import VaughtConjecture.Knight.TopSupportReceiving
public import VaughtConjecture.Knight.ReductModel
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.ActualOccurrence
public import VaughtConjecture.Knight.CapObservation

/-! # Finite-cut receiving in a model -/

@[expose] public section

namespace VaughtConjecture.Knight.OrdinaryModelReceiving

open TypeTower StageType KnightRealization Value ExtOrd CappedDonor CappedDonor.Ref
open AmalgamationPlan Transform SourcePrefixRows SourcePrefixLayer OrbitPrefixSupport
open PairedSlotComparison SharpWitnessComposition CanonicalPairedInverse
open CoatomBoundaryExtension WholeDonorAttachment WholeDonorBoundary CellScheme.restrictFace

noncomputable section

theorem privateScope_card {N : ℕ} : (privateScope (N := N)).card = N := by
  rw [privateScope, Finset.card_image_of_injective _ Fin.castSuccEmb.injective, Finset.card_fin]

private theorem cap_of_prefix {ν : ExtOrd → ExtOrd} (hν : Monotone ν)
    {δ γ x y : ExtOrd} (hr : γ ≤ ν δ) (he : min y δ = min x δ) :
    min (ν y) γ = min (ν x) γ := by
  have h (z) : min (ν (min z δ)) γ = min (ν z) γ := by
    rw [hν.map_min, min_assoc, min_eq_right hr]
  exact (h y).symm.trans ((congrArg (fun z => min (ν z) γ) he).trans (h x))

private theorem faceMap_cast {m k : ℕ} (D : SemScheme k) (Q : SemScheme m)
    (f : Fin m ↪ Fin k) (hv : Finset.univ.image f ∈ D.scheme.plan)
    (he : D.restrictFace f hv = Q) (d : Cell Q.scheme) :
    faceMap D Q f hv he d = toCell D.scheme f hv (SemScheme.castCell he.symm d) := by
  subst Q; rfl

private theorem common_alignment {m N : ℕ} (C : SemScheme N) (P : SemScheme (m + 1))
    (Q : SemScheme m) (e : Fin m ↪ Fin N)
    (hvC : Finset.univ.image e ∈ C.scheme.plan)
    (hvP : Finset.univ.image Fin.castSuccEmb ∈ P.scheme.plan)
    (hC : C.restrictFace e hvC = Q) (hP : P.restrictFace Fin.castSuccEmb hvP = Q)
    {AP : Finset (Fin (m + 1))} {AC : Finset (Fin N)} {k : ℕ}
    (φ : P.scheme.below (AP, k) ≃ C.scheme.below (AC, k))
    (hAP : AP = Finset.univ.image Fin.castSuccEmb) (hAC : AC = Finset.univ.image e)
    (hk : k = m) (hφ : HEq φ (commonFace Fin.castSuccEmb hvP hP e hvC hC m))
    (i : Cell Q.scheme) :
    ∃ d : P.scheme.below (AP, k),
      d.1 = faceMap P Q Fin.castSuccEmb hvP hP i ∧
      (φ d).1 = faceMap C Q e hvC hC i := by
  subst AP AC k
  have he : φ = commonFace Fin.castSuccEmb hvP hP e hvC hC m := eq_of_heq hφ
  subst φ
  let q : Q.scheme.below (Finset.univ, m) := ⟨i, Finset.subset_univ _, gradeC_le i⟩
  refine ⟨bP Fin.castSuccEmb hvP m (castBelow hP.symm (Finset.univ, m) q), ?_, ?_⟩
  · change toCell P.scheme Fin.castSuccEmb hvP (castBelow hP.symm (Finset.univ, m) q).1 = _
    rw [castBelow_val]; exact (faceMap_cast P Q Fin.castSuccEmb hvP hP i).symm
  · rw [commonFace_apply, Equiv.symm_apply_apply, castBelow_castBelow_symm]
    change toCell C.scheme e hvC (castBelow hC.symm (Finset.univ, m) q).1 = _
    rw [castBelow_val]; exact (faceMap_cast C Q e hvC hC i).symm

theorem posN {n : ℕ} : 0 < n + 4 := by omega
theorem cardLe {n : ℕ} : n + 4 ≤ (Finset.univ : Finset (Fin (n + 5))).card := by simp
theorem cardEq {n : ℕ} : (Finset.univ : Finset (Fin (n + 5))).card = (n + 4) + 1 := Finset.card_fin _

structure OCtx (I : Type*) [Fintype I] (nP n : ℕ) where
  C : SemScheme (n + 4)
  P : SemScheme (nP + 1)
  Q : SemScheme nP
  e : Fin nP ↪ Fin (n + 4)
  hvC : Finset.univ.image e ∈ C.scheme.plan
  hvP : Finset.univ.image Fin.castSuccEmb ∈ P.scheme.plan
  hC : C.restrictFace e hvC = Q
  hP : P.restrictFace Fin.castSuccEmb hvP = Q
  R : Ref I nP (n + 4) (n + 4) P C
  hA : R.A = Finset.univ.image Fin.castSuccEmb
  hA' : R.A' = Finset.univ.image e
  hK : R.KA = nP
  hface : HEq R.face (commonFace Fin.castSuccEmb hvP hP e hvC hC nP)

namespace OCtx

variable {I : Type*} [Fintype I] {nP n : ℕ} (K : OCtx I nP n)

abbrev W := WholeDonorAttachment.input K.e K.C K.P K.Q K.hvC K.hvP K.hC K.hP
abbrev Member := ↥K.R.Catalogue
instance : Fintype K.Member := K.R.catalogue_finite.fintype
abbrev Node := K.Member × Bool
abbrev grid : Finset ExtOrd := sourceGrid (n + 4) (Fintype.card (Field K.P K.C))
abbrev ceiling : ExtOrd := CanonicalFieldLayer.ceiling (n + 4) (Field K.P K.C)

theorem req_grade_le (d : Cell K.P.scheme) : K.P.scheme.grade d ≤ n + 4 :=
  (Ref.gradeP_le d).trans K.R.arity_lt.le

theorem field_grade_le (f : Field K.P K.C) : f.grade ≤ n + 4 := by
  cases f with
  | req d => exact K.req_grade_le d
  | priv d => exact gradeC_le d
  | gate => exact K.R.one_le_N

theorem profile_present (st : K.R.State (n + 4)) (f : Field K.P K.C) :
    st.sourceProfile f = st.numeric f (K.field_grade_le f) :=
  st.sourceProfile_of_present (K.field_grade_le f)

theorem member_short (a : K.Member) (f : Field K.P K.C) : Short (n + 4) (a.val f) :=
  CanonicalPairedProfiles.inventory_short _ _ a.property.1 f

theorem member_bound (a : K.Member) (f : Field K.P K.C) : a.val f ≤ K.ceiling :=
  (CanonicalPairedProfiles.inventory_bound _ _ a.property.1 f).trans
    (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; omega) le_rfl))

theorem member_coded (a : K.Member) (f : Field K.P K.C) : IsCodedLabel (n + 4) (a.val f) := by
  rcases mem_codedAlphabet_iff.mp
      (CanonicalPairedProfiles.inventory_coded (Field K.P K.C) (n + 4) a.property.1 f) with
    hb | ⟨b, i, _, hi, he⟩
  · exact Or.inl hb
  · exact Or.inr ⟨b, i, hi, he⟩

theorem member_gate_vis (a : K.Member) : SelfVis (n + 4) (a.val .gate) := by
  obtain ⟨st, -, -, hg, he⟩ := a.property.2
  rwa [← he, st.sourceProfile_of_present (f := .gate) K.R.one_le_N]

def seed : K.Member :=
  ⟨PairedSlotEncoding.normalize (n + 4) (fun _ => ⊥),
    (Admitted.zero K.R).normalize_mem_catalogue (fun _ => bot_ne_top)⟩

theorem shared (a : K.Member) (i : Cell K.W.common.scheme) :
    a.val (.priv (K.W.shared.f i)) = a.val (.req (K.W.shared.g i)) := by
  obtain ⟨d, hd, he⟩ := common_alignment K.C K.P K.Q K.e K.hvC K.hvP K.hC K.hP K.R.face
    K.hA K.hA' K.hK K.hface i
  obtain ⟨st, hs, -, -, hp⟩ := a.property.2
  change a.val (.priv (faceMap K.C K.Q K.e K.hvC K.hC i)) =
    a.val (.req (faceMap K.P K.Q Fin.castSuccEmb K.hvP K.hP i))
  rw [← hd, ← he, ← hp, K.profile_present, K.profile_present]
  exact (hs.face d (K.req_grade_le d.1)).symm

def boundary (a : K.Member) : Cell K.W.boundary → ExtOrd :=
  K.W.paste (fun d => a.val (.priv d)) (fun d => a.val (.req d))

theorem boundary_lawful (a : K.Member) : RespectsSemantics K.W.rows (K.boundary a) := by
  obtain ⟨st, hs, -, -, he⟩ := a.property.2
  have hv : RespectsSemantics K.C.rows (fun d => a.val (.priv d)) := by
    convert hs.v_respects.toRespects (fun d => (present_priv_iff (n + 4) d).mpr (gradeC_le d)) using 1
    funext d; rw [← he, K.profile_present]; rfl
  have hu : RespectsSemantics K.P.rows (fun d => a.val (.req d)) := by
    convert hs.u_respects.toRespects (fun d => (present_req_iff (n + 4) d).mpr (K.req_grade_le d)) using 1
    funext d; rw [← he, K.profile_present]; rfl
  exact K.W.paste_respects hv hu (K.shared a)

theorem boundary_bound (a : K.Member) (d : Cell K.W.boundary) : K.boundary a d ≤ K.ceiling :=
  WholeDonorOrdinarySections.paste_bound K.W (fun _ => K.member_bound a _)
    (fun _ => K.member_bound a _) (K.shared a) d

theorem boundary_field (a : K.Member) (d : Cell K.W.boundary) :
    ∃ f : Field K.P K.C, K.boundary a d = a.val f := by
  rcases WholeDonorOrdinarySections.covered K.W d with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨.priv c, K.W.paste_left _ _ c⟩
  · exact ⟨.req c, K.W.paste_right (fun d => a.val (.priv d)) (fun d => a.val (.req d)) (K.shared a) c⟩

def O : OrdinaryPredecessorSupply.Output K.W (n + 4) K.grid K.ceiling :=
  OrdinaryPredecessorSupply.build K.W n private_proper (donor_proper K.e K.R.arity_lt)
    (union K.e) (Finset.card_fin _) privateScope_card ((donor_card K.e).trans_lt K.R.arity_lt)
    (fun _ hz => sourceGrid_visible hz) (sourceGrid_visible (sourceGrid_endpoint le_rfl))
    (ofOrd_ne_top _) (sourceGrid_endpoint le_rfl)

def lower (a : K.Member) : Cell K.O.carrier → ExtOrd :=
  K.O.render (K.boundary_lawful a) (K.boundary_bound a)

theorem lower_priv (a : K.Member) (d : Cell K.C.scheme) :
    K.lower a (K.O.leftFace.map d) = a.val (.priv d) :=
  (congrArg (K.lower a) (K.O.left_map d)).trans
    ((K.O.readback _ _ _).trans (K.W.paste_left _ _ d))

theorem lower_req (a : K.Member) (d : Cell K.P.scheme) :
    K.lower a (K.O.rightFace.map d) = a.val (.req d) :=
  (congrArg (K.lower a) (K.O.right_map d)).trans
    ((K.O.readback _ _ _).trans
      (K.W.paste_right (fun d => a.val (.priv d)) (fun d => a.val (.req d)) (K.shared a) d))

theorem lower_support (a : K.Member) (d : Cell K.O.carrier) :
    Supported (n + 4) (K.grid : Set ExtOrd) a.val (K.lower a d) :=
  (K.O.support _ _ d).substitute (fun _ hz => sourceGrid_visible hz) fun x => by
    obtain ⟨f, hf⟩ := K.boundary_field a x
    exact hf ▸ supported_field _ _ a.val f

theorem separated (d : Cell K.O.carrier) : ¬ GradedLe (Finset.univ, n + 4) (K.O.carrier.cell d) :=
  fun hd => not_le_of_gt (K.O.full_below d (Finset.Subset.antisymm (Finset.subset_univ _) hd.1)) hd.2

abbrev carrier := SourceLayerCarrier.scheme K.O.carrier K.Node (n + 4) posN cardLe
abbrev old (d : Cell K.O.carrier) : Cell K.carrier :=
  SourceLayerCarrier.toCell K.O.carrier K.Node (n + 4) posN cardLe (.inl d)
abbrev added (a : K.Member) (marked : Bool) : Cell K.carrier :=
  SourceLayerCarrier.toCell K.O.carrier K.Node (n + 4) posN cardLe (.inr (a, marked))
abbrev controller := SeparatedSourceLayerCarrier.controller K.O.carrier K.Node (n + 4) posN cardLe
abbrev member :=
  (SeparatedSourceLayerCarrier.controllerEquiv K.O.carrier K.Node (n + 4) posN cardLe K.separated).symm

@[simp] theorem member_controller (a : K.Member) (m : Bool) :
    K.member (K.controller (a, m)) = (a, m) := Equiv.symm_apply_apply _ _
@[simp] theorem old_index (d : Cell K.O.carrier) : K.carrier.cell (K.old d) = K.O.carrier.cell d :=
  SourceLayerCarrier.cell_toCell _ _ _ _ _ _
@[simp] theorem added_index (a : K.Member) (m : Bool) :
    K.carrier.cell (K.added a m) = (Finset.univ, n + 4) :=
  SourceLayerCarrier.cell_toCell _ _ _ _ _ _
theorem old_strictMono : StrictMono K.old :=
  SourceLayerCarrier.old_order K.O.carrier K.Node (n + 4) posN cardLe

abbrev addedAt (a : K.Member) (m : Bool) : K.carrier.below (Finset.univ, n + 4) :=
  ⟨K.added a m, by rw [K.added_index]; exact GradedLe.refl _⟩

abbrev oldAt (d : Cell K.O.carrier) : K.carrier.below (Finset.univ, n + 4) :=
  ⟨K.old d, by rw [K.old_index]; exact ⟨Finset.subset_univ _, K.O.grade_bound d⟩⟩

def lowerVector (a : K.Member) (d : Cell K.carrier) : ExtOrd :=
  match SourceLayerCarrier.toOcc K.O.carrier K.Node (n + 4) posN cardLe d with
  | .inl x => K.lower a x
  | .inr _ => ⊥

theorem lowerVector_old (a : K.Member) (d : Cell K.O.carrier) :
    K.lowerVector a (K.old d) = K.lower a d := by
  simp only [lowerVector, old, SourceLayerCarrier.toOcc_toCell]

def data : SourcePrefixLayer.Data K.carrier (n + 4) (Field K.P K.C) where
  base := SeparatedSourceLayerCarrier.base K.O.carrier K.Node (n + 4) posN cardLe K.separated K.O.rows
  separated c hc := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c hc
    rw [SourceLayerCarrier.cell_toCell]; exact K.separated x
  grid := K.grid
  bot_mem := sourceGrid_bot _ _
  ceiling := K.ceiling
  ceiling_mem := sourceGrid_endpoint le_rfl
  grid_bound _ hh := CanonicalFieldLayer.grid_bound (n + 4) (Field K.P K.C) hh
  grid_visible _ hh := sourceGrid_visible hh
  boundary q := (K.member q).1.val
  lower q := K.lowerVector (K.member q).1
  lower_bound q d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    rw [K.lowerVector_old]; exact K.O.bound _ _ x
  lower_lawful q c hg hc := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c hc
    apply (SeparatedSourceLayerCarrier.base_respects_iff _ _ _ _ _ K.separated K.O.rows x _).mpr
    have hx : GradedLe (K.O.carrier.cell x) (Finset.univ, n + 4) :=
      ⟨Finset.subset_univ _, K.O.grade_bound x⟩
    simpa only [Function.comp_def, SeparatedSourceLayerCarrier.ownerEquiv_val,
      K.lowerVector_old, lower, CellScheme.below.mono] using (K.O.lawful _ _).toBelow _ |>.mono hx
  grid_agreement p q h hh hag d _ hd := by
    obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hd
    rw [K.lowerVector_old, K.lowerVector_old]
    exact K.O.agreement _ _ _ _ hh (CanonicalFieldLayer.grid_bound _ _ hh)
      (WholeDonorOrdinarySections.paste_agreement K.W
        (K.shared (K.member p).1) (K.shared (K.member q).1)
        (fun _ => hag _) (fun _ => hag _)) x

def nodeWeight (v : K.Node) : ExtOrd := if v.2 then v.1.val .gate else K.ceiling
def weight (q : Controller K.carrier (n + 4)) : ExtOrd := K.nodeWeight (K.member q)

theorem weight_visible (q : Controller K.carrier (n + 4)) : SelfVis (n + 4) (K.weight q) := by
  unfold weight nodeWeight; split
  · exact K.member_gate_vis _
  · exact sourceGrid_visible (sourceGrid_endpoint le_rfl)

theorem weight_bound (q : Controller K.carrier (n + 4)) : K.weight q ≤ K.ceiling := by
  unfold weight nodeWeight; split
  · exact K.member_bound _ .gate
  · exact le_rfl

theorem weight_kind (q : Controller K.carrier (n + 4)) :
    K.weight q = K.data.ceiling ∨ ∃ x, K.weight q = K.data.boundary q x := by
  unfold weight nodeWeight; split
  · exact Or.inr ⟨.gate, rfl⟩
  · exact Or.inl rfl

theorem parent (q : Controller K.carrier (n + 4)) :
    ∃ p, K.data.boundary p = K.data.boundary q ∧ K.weight p = K.data.ceiling :=
  ⟨K.controller ((K.member q).1, false),
    by change (K.member (K.controller _)).1.val = _; rw [K.member_controller]; rfl,
    by simp only [weight, member_controller, nodeWeight, Bool.false_eq_true, ↓reduceIte]; rfl⟩

abbrev rows := WeightedSourcePrefixLayer.rows K.data K.weight K.weight_visible
abbrev source (a : K.Member) :=
  WeightedSourcePrefixLayer.master K.data K.weight (K.controller (a, false))

theorem source_lawful (a : K.Member) :
    RespectsSemanticsBelow K.rows (Finset.univ, n + 4) (fun d => K.source a d.1) :=
  WeightedSourcePrefixLayer.master_respects K.data K.weight K.weight_visible K.parent _

theorem source_old (a : K.Member) (d : Cell K.O.carrier) : K.source a (K.old d) = K.lower a d := by
  rw [source, WeightedSourcePrefixLayer.master_old _ _ _
    (SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ K.separated d)]
  change K.lowerVector (K.member (K.controller (a, false))).1 (K.old d) = _
  rw [K.member_controller, K.lowerVector_old]

theorem source_added (a b : K.Member) (m : Bool) :
    K.source a (K.added b m) = min (cut K.grid a.val b.val) (K.nodeWeight (b, m)) := by
  rw [source, show K.added b m = (K.controller (b, m)).1 from rfl,
    WeightedSourcePrefixLayer.master_new]
  simp only [data, weight, member_controller]

theorem source_marked_le (a b : K.Member) : K.source a (K.added b true) ≤ a.val .gate := by
  rw [K.source_added]; change min (cut K.grid a.val b.val) (b.val .gate) ≤ _
  rw [min_comm, (agree_cut (sourceGrid_bot _ _) a.val b.val .gate).symm]
  exact min_le_left _ _

theorem source_own_marked (a : K.Member) : K.source a (K.added a true) = a.val .gate := by
  rw [K.source_added, cut_refl (sourceGrid_endpoint le_rfl)
    (fun _ hh => CanonicalFieldLayer.grid_bound _ _ hh)]
  exact min_eq_right (K.member_bound a .gate)

theorem inherited_row (c : Cell K.O.carrier) (d : K.O.carrier.below (K.O.carrier.cell c)) :
    K.rows.E (K.old c) (SeparatedSourceLayerCarrier.ownerEquiv K.O.carrier K.Node (n + 4)
      posN cardLe K.separated c d) = K.O.rows.E c d := by
  rw [WeightedSourcePrefixLayer.row_old _ _ _
    (SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ K.separated c)]
  exact SeparatedSourceLayerCarrier.base_old _ _ _ _ _ K.separated _ c d

theorem source_supported (a : K.Member) (d : Cell K.carrier) (hd : K.carrier.grade d ≤ n + 4) :
    Supported (n + 4) (K.grid : Set ExtOrd) a.val (K.source a d) := by
  have h := WeightedSourcePrefixLayer.master_supported K.data K.weight K.weight_visible
    K.weight_kind (fun q d _ hn => by
      obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d hn
      change Supported (n + 4) (K.grid : Set ExtOrd) (K.member q).1.val (K.lowerVector _ (K.old x))
      rw [K.lowerVector_old]; exact K.lower_support _ x) (K.controller (a, false)) d hd
  simpa only [source, data, member_controller] using h

theorem source_short (a : K.Member) (d : Cell K.carrier) (hd : K.carrier.grade d ≤ n + 4) :
    Short (n + 4) (K.source a d) := by
  rcases K.source_supported a d hd with hz | hg | ⟨x, i, hi, he⟩
  · exact Or.inl hz
  · exact CanonicalFieldLayer.grid_short _ _ hg
  · rw [he]; exact PrivateRowFactorization.short_replace (K.member_short a x) le_rfl hi

theorem carrier_grade_bound (d : Cell K.carrier) : K.carrier.grade d ≤ n + 4 := by
  obtain ⟨x, rfl⟩ := (SourceLayerCarrier.enumeration K.O.carrier K.Node (n + 4)
    posN cardLe).surjective d
  change (K.carrier.cell (SourceLayerCarrier.toCell _ _ _ _ _ x)).2 ≤ n + 4
  rw [SourceLayerCarrier.cell_toCell]
  cases x with | inl c => exact K.O.grade_bound c | inr _ => exact le_rfl

theorem terminal_display {v : Field K.P K.C → ExtOrd} (hv : K.R.Admitted v) :
    ∃ (a : K.Member) (δ : ExtOrd → ExtOrd),
      Witness (gTop (n + 4)) δ ∧
      RespectsSemanticsBelow K.rows (Finset.univ, n + 4) (fun d => δ (K.source a d.1)) ∧
      ∀ f, δ (a.val f) = v f := by
  obtain ⟨b₀, -, -, hprefix, -, hadm, hcan, δ, hδ, hread⟩ := hv.exists_terminal 0
  let a : K.Member := ⟨PairedSlotEncoding.normalize (n + 4) b₀, hcan, hadm⟩
  have hreflect (f : Field K.P K.C) : δ (a.val f) = ⊥ ↔ a.val f = ⊥ := by
    change δ (PairedSlotEncoding.normalize (n + 4) b₀ f) = ⊥ ↔ _
    rw [hread, PairedSlotEncoding.normalize_bot_iff]
    exact (bottom_pattern_of_cap_agreement (ofOrd_ne_bot 0) hprefix f).symm
  have hlower : RespectsSemanticsBelow K.O.rows (Finset.univ, n + 4)
      (fun d => δ (K.lower a d.1)) := by
    apply map_respects_of_short_or_local ((K.O.lawful _ _).toBelow _) (fun d => d.2.2) hδ
    intro c
    rcases K.O.classification c.1 with hs | ho
    · exact Or.inl hs
    · right
      have hloc := (map_respects_iff_rowBlockBottom (((K.O.lawful _ _).toBelow _).mono c.2)
        (fun d => d.2.2.trans c.2.2) (boundedMap_of_witness hδ)).mpr
        (rowBlockBottom_of_same_pattern
          (rowBlockBottom_of_respects (((K.O.lawful _ _).toBelow _).mono c.2)) fun d => by
          obtain ⟨x, hx⟩ := ho d
          obtain ⟨f, hf⟩ := K.boundary_field a x
          have hval : K.lower a (CellScheme.below.incl c d).1 = a.val f :=
            (congrArg (K.lower a) hx.symm).trans ((K.O.readback _ _ x).trans hf)
          change δ (K.lower a (CellScheme.below.incl c d).1) = ⊥ ↔
            K.lower a (CellScheme.below.incl c d).1 = ⊥
          rw [hval]; exact hreflect f)
      exact hloc.locality ⟨c.1, GradedLe.refl _⟩
  have hr := K.source_lawful a
  refine ⟨a, δ, hδ, ⟨?_, ?_, fun c t hs hg =>
      let ⟨w, hw, hle⟩ := hr.availability c t hs hg; ⟨w, hw, hδ.mono hle⟩⟩, hread⟩
  · intro d
    have hh := hδ.clause5 (K.source a d.1) (K.carrier.grade d.1)
      (by rw [gTop_of_le (show K.carrier.grade d.1 ≤ n + 4 from d.2.2)]; exact le_top)
      (K.carrier.grade d.1) le_rfl
    rwa [← hr.orderly d] at hh
  · intro c
    by_cases hc : K.carrier.cell c.1 = (Finset.univ, n + 4)
    · apply map_capped_locality (X := K.carrier.below (K.carrier.cell c.1))
        (c := (⟨c.1, GradedLe.refl _⟩ : K.carrier.below (K.carrier.cell c.1)))
        (grade := fun d => K.carrier.grade d.1) (E := K.rows.E c.1)
        (p := fun d => K.source a (CellScheme.below.incl c d).1)
        (fun d => d.2.2) c.2.2 _ (hr.orderly c).symm (hr.locality c) hδ
      intro d; change Short (K.carrier.cell c.1).2 (K.rows.E c.1 d); rw [hc]
      let q : Controller K.carrier (n + 4) := ⟨c.1, hc⟩
      change Short (n + 4) (K.rows.E q.1 d)
      rw [WeightedSourcePrefixLayer.row_new]
      have hm : WeightedSourcePrefixLayer.master K.data K.weight q d.1 =
          K.source (K.member q).1 d.1 := by
        unfold source WeightedSourcePrefixLayer.master SourcePrefixLayer.Data.profile
        simp only [data, member_controller]
      rw [hm]
      rcases le_total (K.source (K.member q).1 d.1) (K.weight q) with h | h
      · rw [min_eq_left h]; exact K.source_short _ d.1 (K.carrier_grade_bound d.1)
      · rw [min_eq_right h]
        rcases K.weight_kind q with hw | ⟨x, hw⟩
        · rw [hw]; exact CanonicalFieldLayer.grid_short _ _ (sourceGrid_endpoint le_rfl)
        · rw [hw]; exact K.member_short _ x
    · obtain ⟨x, hx⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c.1 hc
      have ho : RespectsSemanticsBelow K.rows (K.carrier.cell (K.old x))
          (fun d => δ (K.source a d.1)) := by
        apply (WeightedSourcePrefixLayer.old_respects_iff K.data K.weight K.weight_visible
          (SeparatedSourceLayerCarrier.old_not_full _ _ _ _ _ K.separated x)).mpr
        apply (SeparatedSourceLayerCarrier.base_respects_iff _ _ _ _ _ K.separated K.O.rows x _).mpr
        simpa only [Function.comp_def, SeparatedSourceLayerCarrier.ownerEquiv_val,
          K.source_old, CellScheme.below.mono] using
          hlower.mono (show GradedLe (K.O.carrier.cell x) (Finset.univ, n + 4) by
            simpa only [hx, K.old_index] using c.2)
      rcases c with ⟨c, hcl⟩; dsimp only at hx; subst c
      exact ho.locality ⟨K.old x, GradedLe.refl _⟩

theorem exists_serving_chart {v : K.carrier.below (Finset.univ, n + 4) → ExtOrd}
    (hv : RespectsSemanticsBelow K.rows (Finset.univ, n + 4) v)
    (c : K.carrier.below (Finset.univ, n + 4)) (hc : K.carrier.grade c.1 = n + 4) (s : K.Member) :
    ∃ a : K.Member, v c ≤ v (K.addedAt a false) ∧
      ∃ τ : ExtOrd → ExtOrd, Witness (gTop (n + 4)) τ ∧
        (∀ x, τ x ≤ v (K.addedAt a false)) ∧
        ∀ d : K.carrier.below (Finset.univ, n + 4),
          τ (K.source a d.1) = min (v d) (v (K.addedAt a false)) := by
  obtain ⟨e, he, hce⟩ := hv.availability c (K.addedAt s false)
    (by simpa only [CellScheme.scope, addedAt, K.added_index] using c.2.1)
    (by simpa only [CellScheme.grade, addedAt, K.added_index] using hc)
  let q : Controller K.carrier (n + 4) := ⟨e.1, he.trans (K.added_index s false)⟩
  rcases hm : K.member q with ⟨a, marked⟩
  have heq : e = K.addedAt a marked := Subtype.ext <| by
    have hh := (congrArg Subtype.val ((SeparatedSourceLayerCarrier.controllerEquiv K.O.carrier
      K.Node (n + 4) posN cardLe K.separated).apply_symm_apply q)).symm
    change e.1 = K.added (K.member q).1 (K.member q).2 at hh
    simpa only [hm] using hh
  have hle : v e ≤ v (K.addedAt a false) := by
    rw [heq]
    exact WeightedSourcePrefixLayer.le_parent K.data K.weight K.weight_visible K.weight_bound
      (GradedLe.refl _) hv (K.controller (a, marked)) (K.controller (a, false))
      (by change (K.member (K.controller _)).1.val = (K.member (K.controller _)).1.val
          rw [K.member_controller, K.member_controller])
      (by simp only [weight, member_controller, nodeWeight, Bool.false_eq_true, ↓reduceIte]; rfl)
  let c₀ := K.addedAt a false
  have hg : K.carrier.grade c₀.1 = n + 4 := congrArg Prod.snd (K.added_index a false)
  obtain ⟨τ, hτ, hb, hr⟩ := exists_bounded_exact_capped_witness
    (c := (⟨c₀.1, GradedLe.refl _⟩ : K.carrier.below (K.carrier.cell c₀.1)))
    (fun d => d.2.2) (hv.orderly c₀).symm (hv.locality c₀)
  refine ⟨a, hce.trans hle, τ, hg ▸ hτ, hb, fun d => ?_⟩
  let e' : K.carrier.below (K.carrier.cell (K.added a false)) :=
    ⟨d.1, by rw [K.added_index]; exact d.2⟩
  have hleaf : K.rows.E (K.added a false) e' = K.source a d.1 :=
    (WeightedSourcePrefixLayer.row_new K.data K.weight K.weight_visible
      (K.controller (a, false)) e').trans (by
      have hw : K.weight (K.controller (a, false)) = K.data.ceiling := by
        simp only [weight, member_controller, nodeWeight, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hw, min_eq_left (WeightedSourcePrefixLayer.master_bound K.data K.weight _ d.1 d.2.2)])
  exact (congrArg τ hleaf).symm.trans (hr e')

theorem proper_occurrence {S : Finset (Fin (n + 5))} {k : ℕ} (hne : S ≠ Finset.univ)
    (d : K.carrier.below (S, k)) : ∃ x : K.O.carrier.below (S, k), d.1 = K.old x.1 := by
  have hn : K.carrier.cell d.1 ≠ (Finset.univ, n + 4) := fun he =>
    hne (Finset.Subset.antisymm (Finset.subset_univ _) (he ▸ d.2).1)
  obtain ⟨x, hx⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d.1 hn
  exact ⟨⟨x, by simpa only [hx, K.old_index] using d.2⟩, hx⟩

def inheritedBelow (J : Finset (Fin (n + 5)) × ℕ) (hJ : ¬ GradedLe (Finset.univ, n + 4) J) :
    K.O.carrier.below J ≃ K.carrier.below J :=
  Equiv.ofBijective (fun d => ⟨K.old d.1, by rw [K.old_index]; exact d.2⟩) ⟨
    fun _ _ he => Subtype.ext (K.old_strictMono.injective (congrArg Subtype.val he)),
    fun d => by
      obtain ⟨e, he⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ d.1 (fun h => hJ (h ▸ d.2))
      exact ⟨⟨e, by simpa only [he, K.old_index] using d.2⟩, Subtype.ext he.symm⟩⟩

theorem inheritedBelow_respects_iff (J : Finset (Fin (n + 5)) × ℕ)
    (hJ : ¬ GradedLe (Finset.univ, n + 4) J) (p : K.carrier.below J → ExtOrd) :
    RespectsSemanticsBelow K.rows J p ↔
      RespectsSemanticsBelow K.O.rows J (p ∘ K.inheritedBelow J hJ) := by
  have h := respects_iff_of_equiv (sem' := K.O.rows) (sem := K.rows) (K.inheritedBelow J hJ)
    (fun d => (congrArg Prod.snd (K.old_index d.1)).symm)
    (fun d e => by
      change K.O.carrier.scope d.1 ⊆ K.O.carrier.scope e.1 ↔
        (K.carrier.cell (K.old d.1)).1 ⊆ (K.carrier.cell (K.old e.1)).1
      rw [K.old_index, K.old_index]; rfl)
    (fun c d _ => (K.inherited_row c.1 d).symm) (p ∘ K.inheritedBelow J hJ)
  have he : (p ∘ K.inheritedBelow J hJ) ∘ (K.inheritedBelow J hJ).symm = p :=
    funext fun d => congrArg p ((K.inheritedBelow J hJ).apply_symm_apply d)
  rw [he] at h; exact h.symm

theorem inherited_lift {I' J' : Finset (Fin (n + 5)) × ℕ} (h : GradedLe I' J')
    (hJ : ¬ GradedLe (Finset.univ, n + 4) J') (hlift : CappedLift K.O.rows h) :
    CappedLift K.rows h := by
  have hI : ¬ GradedLe (Finset.univ, n + 4) I' := fun he => hJ (he.trans h)
  let eI := K.inheritedBelow I' hI; let eJ := K.inheritedBelow J' hJ
  intro p q γ hp hq hγ hag
  obtain ⟨r, hr, hcaps, hread⟩ := hlift (p ∘ eI) (q ∘ eJ) γ
    ((K.inheritedBelow_respects_iff I' hI p).mp hp)
    ((K.inheritedBelow_respects_iff J' hJ q).mp hq) hγ (fun d => hag (eI d))
  refine ⟨r ∘ eJ.symm, (K.inheritedBelow_respects_iff J' hJ _).mpr ?_,
    fun d => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcaps (eJ.symm d),
    fun d => ?_⟩
  · have he : (r ∘ eJ.symm) ∘ eJ = r := funext fun d => congrArg r (eJ.symm_apply_apply d)
    exact he.symm ▸ hr
  · have he : eJ.symm (CellScheme.below.mono h d) = CellScheme.below.mono h (eI.symm d) :=
      eJ.injective (by
        rw [Equiv.apply_symm_apply]
        change CellScheme.below.mono h d = CellScheme.below.mono h (eI (eI.symm d))
        rw [Equiv.apply_symm_apply])
    rw [Function.comp_apply, he, hread]; exact congrArg p (eI.apply_symm_apply d)

def inheritedFace {S : Finset (Fin (n + 5))} {D₀ : CellScheme S} {sem₀ : Semantics D₀}
    (hne : S ≠ Finset.univ) (E : ExactSemanticFace sem₀ K.O.rows) :
    ExactSemanticFace sem₀ K.rows where
  map := ⟨K.old ∘ E.map, K.old_strictMono.injective.comp E.map.injective⟩
  index d := (K.old_index (E.map d)).trans (E.index d)
  exhaustive z hz := by
    obtain ⟨d, hd⟩ := K.proper_occurrence hne (⟨z, hz, le_rfl⟩ : K.carrier.below (S, K.carrier.grade z))
    obtain ⟨e, he⟩ := E.exhaustive d.1 d.2.1
    exact ⟨e, (congrArg K.old he).trans hd.symm⟩
  row c d := (K.inherited_row (E.map c) (E.belowMap c d)).trans (E.row c d)

def privEquiv : K.C.scheme.below (effC (n + 4) (n + 4)) ≃ K.carrier.below (privateScope, n + 4) :=
  let E := K.inheritedFace private_proper K.O.leftFace
  Equiv.ofBijective (fun d => ⟨E.map d.1, by
    rw [E.index d.1]; exact ⟨Finset.image_subset_image (Finset.subset_univ _), gradeC_le d.1⟩⟩) ⟨
    fun _ _ he => Subtype.ext (E.map.injective (congrArg Subtype.val he)),
    fun d => by
      obtain ⟨c, hc⟩ := E.exhaustive d.1 d.2.1
      exact ⟨⟨c, Finset.subset_univ _, le_min (gradeC_le c) (gradeC_le c)⟩, Subtype.ext hc⟩⟩

theorem privEquiv_grade (d : K.C.scheme.below (effC (n + 4) (n + 4))) :
    K.carrier.grade (K.privEquiv d).1 = K.C.scheme.grade d.1 :=
  congrArg Prod.snd ((K.inheritedFace private_proper K.O.leftFace).index d.1)

theorem privEquiv_respects_iff (p : K.carrier.below (privateScope, n + 4) → ExtOrd) :
    RespectsSemanticsBelow K.rows (privateScope, n + 4) p ↔
      RespectsSemanticsBelow K.C.rows (effC (n + 4) (n + 4)) (p ∘ K.privEquiv) := by
  let E := K.inheritedFace private_proper K.O.leftFace
  have h := respects_iff_of_equiv (sem' := K.C.rows) (sem := K.rows) K.privEquiv
    (fun d => (K.privEquiv_grade d).symm)
    (fun d e => by
      change K.C.scheme.scope d.1 ⊆ K.C.scheme.scope e.1 ↔
        (K.carrier.cell (E.map d.1)).1 ⊆ (K.carrier.cell (E.map e.1)).1
      rw [E.index d.1, E.index e.1]
      exact (Finset.image_subset_image_iff Fin.castSuccEmb.injective).symm)
    (fun c d _ => ((E.row c.1 (PointImageSemantics.belowEquiv K.C.scheme Fin.castSuccEmb rfl c.1 d)).trans
      (PointImageSemantics.row K.C.scheme Fin.castSuccEmb rfl K.C.rows c.1 d)).symm)
    (p ∘ K.privEquiv)
  have he : (p ∘ K.privEquiv) ∘ K.privEquiv.symm = p :=
    funext fun d => congrArg p (K.privEquiv.apply_symm_apply d)
  rw [he] at h; exact h.symm

theorem priv_lift (hlift : CappedLift K.O.rows
    (show GradedLe (privateScope, n + 3) (Finset.univ, n + 3) from ⟨Finset.subset_univ _, le_rfl⟩)) :
    CappedLift K.rows (show GradedLe (privateScope, n + 4) (Finset.univ, n + 4) from
      ⟨Finset.subset_univ _, le_rfl⟩) := by
  classical
  have hlow : CappedLift K.rows (show GradedLe (privateScope, n + 3) (Finset.univ, n + 3) from
      ⟨Finset.subset_univ _, le_rfl⟩) :=
    K.inherited_lift _ (fun he => by have := he.2; omega) hlift
  intro p q γ hp hq hγ hag
  let pn := p ∘ K.privEquiv
  have hpn : RespectsSemanticsBelow K.C.rows (effC (n + 4) (n + 4)) pn :=
    (K.privEquiv_respects_iff p).mp hp
  by_cases hbot : γ = ⊥
  · obtain ⟨a₀, ha₀, hprivate, -, -⟩ := bottom_supply (R := K.R) hpn
    obtain ⟨b, δ, -, hv, hread⟩ := K.terminal_display ha₀
    refine ⟨fun d => δ (K.source b d.1), hv,
      fun _ => by simp only [hbot, min_eq_right bot_le], fun d => ?_⟩
    obtain ⟨x, rfl⟩ := K.privEquiv.surjective d
    change δ (K.source b (K.old (K.O.leftFace.map x.1))) = pn x
    rw [K.source_old, K.lower_priv, hread, hprivate]
  by_cases hhigh : ∀ e : K.carrier.below (privateScope, n + 4),
      K.carrier.grade e.1 = n + 4 → p e ≤ γ
  · exact SingleFaceTailRestoration.exists_inactive K.rows (Finset.subset_univ _) hlow
      hp hq hγ hag hhigh
  push Not at hhigh
  obtain ⟨e₀, he₀, hpe₀⟩ := hhigh
  let : Fintype (Cell K.C.scheme) := Fintype.ofFinite _
  let s := Finset.univ.filter (fun c : Cell K.C.scheme => K.C.scheme.grade c = n + 4)
  have hs : (K.privEquiv.symm e₀).1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← K.privEquiv_grade, K.privEquiv.apply_symm_apply, he₀]⟩
  obtain ⟨c, hc, hm⟩ := Finset.exists_max_image s
    (fun c => pn (privCell c (gradeC_le c))) ⟨(K.privEquiv.symm e₀).1, hs⟩
  have hcn : K.C.scheme.grade c = n + 4 := (Finset.mem_filter.mp hc).2
  have hpc : γ < pn (privCell c (gradeC_le c)) := by
    have he : pn (privCell (K.privEquiv.symm e₀).1 (gradeC_le _)) = p e₀ := by
      change p (K.privEquiv (K.privEquiv.symm e₀)) = p e₀; rw [K.privEquiv.apply_symm_apply]
    exact hpe₀.trans_le (he ▸ hm _ hs)
  have hpos : ⊥ < γ := bot_lt_iff_ne_bot.mpr hbot
  -- Owner-capped lift via serving chart + PrivateRowFactorization + positive_cap_repair
  let c' : K.carrier.below (Finset.univ, n + 4) :=
    CellScheme.below.mono (show GradedLe (privateScope, n + 4) (Finset.univ, n + 4) from
      ⟨Finset.subset_univ _, le_rfl⟩) (K.privEquiv (privCell c (gradeC_le c)))
  have hc' : K.carrier.grade c'.1 = n + 4 := (K.privEquiv_grade _).trans hcn
  have hreach : γ ≤ q c' := min_eq_right_iff.mp
    ((hag (K.privEquiv (privCell c (gradeC_le c)))).trans (min_eq_right hpc.le))
  obtain ⟨a, hca, τ, hτ, -, hchart0⟩ := K.exists_serving_chart hq c' hc' K.seed
  let σ := fun x => min (τ x) γ
  have hσ : Witness (gTop (n + 4)) σ := FreeDiagonal.clip_witness hτ hγ
  have hchart (d : K.carrier.below (Finset.univ, n + 4)) : σ (K.source a d.1) = min (q d) γ :=
    (congrArg (fun x => min x γ) (hchart0 d)).trans
      (by rw [min_assoc, min_eq_right (hreach.trans hca)])
  -- Owner factorization
  have hi : K.C.scheme.cell c = effC (n + 4) (n + 4) := by
    have hs : K.C.scheme.scope c = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hh := K.C.scheme.grade_le_card_scope c; rw [hcn] at hh
      exact le_antisymm (Finset.card_le_univ _) (by simpa using hh)
    exact Prod.ext hs (hcn.trans (min_self _).symm)
  let toEff := CellScheme.below.mono (D := K.C.scheme)
    (show GradedLe (K.C.scheme.cell c) (effC (n + 4) (n + 4)) from hi ▸ GradedLe.refl _)
  let fromEff := CellScheme.below.mono (D := K.C.scheme)
    (show GradedLe (effC (n + 4) (n + 4)) (K.C.scheme.cell c) from hi ▸ GradedLe.refl _)
  obtain ⟨st, hst, -, -, hprofile⟩ := a.property.2
  have hsource (e : K.C.scheme.below (K.C.scheme.cell c)) : st.v (toEff e) = a.val (.priv e.1) :=
    (K.profile_present st (.priv e.1)).symm.trans (congrFun hprofile (.priv e.1))
  obtain ⟨δ, hδ, hδpos, -, -, ⟨fac⟩⟩ := PrivateRowFactorization.exists_factorization c
    (Fintype.card (Field K.P K.C)) (hst.v_respects.mono _) (hpn.mono _)
    (fun e => by rw [hsource, hcn]; exact CanonicalPairedProfiles.inventory_coded _ _ a.property.1 _)
    (fun e => by rw [hsource, hcn]; exact K.member_short a _)
    (by simpa only [hcn] using hσ) (by simpa only [hcn] using hγ) hpos hpc
    (fun e => by
      change min (σ (st.v (toEff e))) γ = _
      rw [hsource]
      have hch := hchart (CellScheme.below.mono
        (show GradedLe (privateScope, n + 4) (Finset.univ, n + 4) from
          ⟨Finset.subset_univ _, le_rfl⟩) (K.privEquiv (toEff e)))
      have hsc : K.source a (K.old (K.O.leftFace.map e.1)) = a.val (.priv e.1) :=
        (K.source_old a _).trans (K.lower_priv a e.1)
      have hσe : σ (a.val (.priv e.1)) = min (q _) γ := hsc ▸ hch
      rw [min_eq_left (min_le_right _ _)]
      exact hσe.trans (hag (K.privEquiv (toEff e))))
  rw [hcn] at hδ
  rcases Finset.mem_insert.mp hδ with hz | hmB
  · exact (not_lt_of_ge (le_of_eq hz) hδpos).elim
  obtain ⟨B, hB, heB⟩ := Finset.mem_image.mp hmB
  change CanonicalPairedInverse.grid (n + 4) B = δ at heB; subst δ
  have hBF : CanonicalPairedInverse.grid (n + 4) B ∈ K.grid :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
  -- Positive cap repair
  obtain ⟨b₀, -, -, hprivate, hprefix, hcat, hnorm, κ, hκ, hreadκ, hfix, hreachκ, -⟩ :=
    positive_cap_repair a.property (fac.lawful.mono _) (fun d => fac.proper (fromEff d))
      (fun d => (fac.prefix_eq (fromEff d)).trans
        (congrArg (fun x => min x _) (hsource _)))
  let b : K.Member := ⟨PairedSlotEncoding.normalize (n + 4) b₀, hcat⟩
  have hfixFields : ∀ f, a.val f < CanonicalPairedInverse.grid (n + 4) B → κ (a.val f) = a.val f :=
    fun f hf =>
      (congrArg κ (PairedSlotEncoding.eq_of_cap_eq_lt (hnorm f).symm hf)).trans
        ((hreadκ f).trans (PairedSlotEncoding.eq_of_cap_eq_lt (hprefix f).symm hf).symm)
  obtain ⟨-, hsourceκ⟩ := OrbitPrefixSupport.decode_respects_of_positive_cut hκ
    (K.source_lawful a) (K.source_lawful b) (fun d => d.2.2) (sourceGrid_visible hBF)
    (ofOrd_ne_bot _) hreachκ (fix_sourceGrid hκ.bot hfix _) hfixFields
    (fun d => K.source_supported a d.1 d.2.2)
    (WeightedSourcePrefixLayer.master_prefix K.data K.weight hBF
      (by intro f; simpa only [data, member_controller] using hnorm f))
  have hν : Witness (gTop (n + 4)) fac.outgoing := by simpa only [hcn] using fac.witness
  have hνcaps : ∀ x, Short (n + 4) x → min (fac.outgoing x) γ = min (σ x) γ := by
    simpa only [hcn] using fac.caps
  let u := fun d : K.carrier.below (Finset.univ, n + 4) => fac.outgoing (κ (K.source b d.1))
  have hcaps (d : K.carrier.below (Finset.univ, n + 4)) : min (u d) γ = min (q d) γ :=
    (cap_of_prefix hν.mono fac.reaches (hsourceκ d)).trans
      ((hνcaps _ (K.source_short a d.1 d.2.2)).trans
        (by rw [hchart d, min_assoc, min_self]))
  have hu : RespectsSemanticsBelow K.rows (Finset.univ, n + 4) u :=
    map_respects_of_positive_cap_agreement (K.source_lawful b) hq (fun d => d.2.2)
      (bounded_comp hκ hν le_rfl) hpos.ne' hcaps
  have hread' (d : K.carrier.below (privateScope, n + 4)) :
      u (CellScheme.below.mono (show GradedLe (privateScope, n + 4) (Finset.univ, n + 4) from
        ⟨Finset.subset_univ _, le_rfl⟩) d) = min (p d) (pn (privCell c (gradeC_le c))) := by
    obtain ⟨x, rfl⟩ := K.privEquiv.surjective d
    change fac.outgoing (κ (K.source b (K.old (K.O.leftFace.map x.1)))) = _
    rw [K.source_old, K.lower_priv, (hreadκ (.priv x.1)).trans (hprivate x)]
    exact fac.readback (fromEff x)
  have hhigh' (d : K.carrier.below (privateScope, n + 4)) (hd : K.carrier.grade d.1 = n + 4) :
      p d ≤ pn (privCell c (gradeC_le c)) := by
    obtain ⟨x, rfl⟩ := K.privEquiv.surjective d
    exact hm x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (K.privEquiv_grade x).symm.trans hd⟩)
  have hM : SelfVis (n + 4) (pn (privCell c (gradeC_le c))) := by
    have hh : SelfVis (K.C.scheme.grade c) (pn (privCell c (gradeC_le c))) :=
      (hpn.orderly (privCell c (gradeC_le c))).symm
    rwa [hcn] at hh
  obtain ⟨r, hr, hpriv, hcap, -⟩ :=
    SingleFaceTailRestoration.exists_restore K.rows (Finset.subset_univ _) hlow
      hp hu hM hread' hhigh'
  exact ⟨r, hr, fun d => (GradeTailRestoration.cap_below (hcap d) hpc.le).trans (hcaps d), hpriv⟩

theorem pred_lift (CI BJ : Finset (Fin (n + 5)) × ℕ)
    (hi : CI ∈ Plan.gradedPlan K.O.carrier.plan) (hj : BJ ∈ Plan.gradedPlan K.O.carrier.plan)
    (h : GradedLe CI BJ) (hne : ¬ GradedLe (Finset.univ, n + 4) BJ) :
    CappedLift K.O.rows h := by
  rw [K.O.plan] at hi hj
  by_cases hs : BJ.1 = Finset.univ
  · exact K.O.lower_lift CI BJ hi hj h (by by_contra hn; exact hne ⟨hs ▸ Finset.Subset.refl _, by omega⟩)
  · exact K.O.proper_lift CI BJ hi hj hs h

theorem bountiful : K.rows.IsBountiful := by
  apply EffectiveGradeLifting.bountiful_of_same_grade
  intro B B' i hB hB' hsub
  by_cases hBB : B = B'
  · subst hBB; exact lift_refl
  by_cases hJ : GradedLe (Finset.univ, n + 4) (B', i)
  · have hB'A : Finset.univ = B' := (Finset.Subset.antisymm (Finset.subset_univ _) hJ.1).symm
    subst hB'A
    have hBcard : B.card ≤ n + 4 := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hBB⟩)
      rw [Finset.card_fin] at this; omega
    have hiN : n + 4 = i := (le_antisymm ((Plan.mem_gradedPlan.mp hB).2.2.trans hBcard) hJ.2).symm
    subst hiN
    have hlift : CappedLift K.O.rows
        (show GradedLe (B, n + 3) (Finset.univ, n + 3) from ⟨hsub, le_rfl⟩) :=
      K.pred_lift (B, n + 3) (Finset.univ, n + 3)
        (Plan.mem_gradedPlan.mpr ⟨(Plan.mem_gradedPlan.mp hB).1, by omega,
          by have := (Plan.mem_gradedPlan.mp hB).2.2; dsimp at this ⊢; omega⟩)
        (Plan.mem_gradedPlan.mpr ⟨K.O.carrier.isPlan.domain_mem, by omega, by simp⟩)
        ⟨hsub, le_rfl⟩ (fun h => by have := h.2; omega)
    by_cases hBS : privateScope = B
    · subst hBS; exact K.priv_lift hlift
    · intro p q γ hp hq hγ hag
      refine SingleFaceTailRestoration.exists_inactive K.rows hsub
        (K.inherited_lift _ (fun h => by have := h.2; omega) hlift) hp hq hγ hag fun e he => ?_
      obtain ⟨x, hx⟩ := K.proper_occurrence hBB e
      have hxg : K.O.carrier.grade x.1 = n + 4 := by
        have h := congrArg Prod.snd (K.old_index x.1)
        change K.carrier.grade (K.old x.1) = K.O.carrier.grade x.1 at h
        rw [← hx, he] at h; exact h.symm
      have hxS : K.O.carrier.scope x.1 ≠ privateScope := fun hxs => hBS <|
        Finset.eq_of_subset_of_card_le (hxs ▸ x.2.1) (by rw [privateScope_card]; exact hBcard)
      have hdiag : K.rows.E e.1 ⟨e.1, GradedLe.refl _⟩ = ⊥ := by
        rcases e with ⟨e, hE⟩; change e = K.old x.1 at hx; subst hx
        have h := K.inherited_row x.1 ⟨x.1, GradedLe.refl _⟩
        rw [K.O.mute x.1 hxg hxS] at h; exact h
      rw [hp.eq_bot_of_diagonal e hdiag]; exact bot_le
  · exact K.inherited_lift (I' := (B, i)) (J' := (B', i)) ⟨hsub, le_rfl⟩ hJ
      (K.pred_lift (B, i) (B', i) hB hB' ⟨hsub, le_rfl⟩ hJ)

-- Mute apex completion
abbrev apexScheme := MaximalFullLayer.scheme K.carrier (n + 4) (n + 5) (Nat.lt_succ_self _) cardEq.ge
abbrev apexOld := MaximalFullLayer.old K.carrier (n + 4) (n + 5) (Nat.lt_succ_self _) cardEq.ge
abbrev apexRows := MaximalFullLayer.base K.carrier K.rows (n + 4) (n + 5)
  K.carrier_grade_bound (Nat.lt_succ_self _) cardEq.ge

def semScheme : SemScheme (n + 5) where
  scheme := K.apexScheme
  rows := K.apexRows
  rows_coded := MaximalFullLayer.coded _ _ _ _ _ _ _ <|
    CanonicalCodingSupport.layer K.O.carrier K.Node (n + 4) posN cardLe K.separated
      K.O.rows K.rows K.O.coded K.inherited_row fun ⟨a, m⟩ d => by
        have hm : WeightedSourcePrefixLayer.master K.data K.weight (K.controller (a, m)) d.1 =
            K.source a d.1 := by
          unfold source WeightedSourcePrefixLayer.master SourcePrefixLayer.Data.profile
          simp only [data, member_controller]
        change IsCodedLabel (n + 4) (K.rows.E (K.controller (a, m)).1 d)
        rw [show K.rows.E (K.controller (a, m)).1 d =
            min (K.source a d.1) (K.nodeWeight (a, m)) from
          (WeightedSourcePrefixLayer.row_new K.data K.weight K.weight_visible
            (K.controller (a, m)) d).trans (by rw [hm]; simp only [weight, member_controller])]
        have hs : IsCodedLabel (n + 4) (K.source a d.1) := CanonicalCodingSupport.supported
          (fun _ hz => CanonicalCodingSupport.grid (n + 4) _ hz) (K.member_coded a)
          (K.source_supported a d.1 (K.carrier_grade_bound d.1))
        have hw : IsCodedLabel (n + 4) (K.nodeWeight (a, m)) := by
          unfold nodeWeight; split
          · exact K.member_coded a .gate
          · exact CanonicalCodingSupport.grid (n + 4) _ (sourceGrid_endpoint le_rfl)
        rcases le_total (K.source a d.1) (K.nodeWeight (a, m)) with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
  consistent := MaximalFullLayer.consistent _ _ _ _ _ _ _ <|
    WeightedSourcePrefixLayer.consistent K.data K.weight K.weight_visible K.parent fun c hc => by
      obtain ⟨x, rfl⟩ := SourceLayerCarrier.old_occurrence _ _ _ _ _ c hc
      apply (SeparatedSourceLayerCarrier.base_respects_iff _ _ _ _ _ K.separated K.O.rows x _).mpr
      simpa only [Function.comp_def, data, SeparatedSourceLayerCarrier.base_old] using K.O.consistent x
  bountiful := MaximalFullLayer.bountiful _ _ _ _ _ _ _ posN K.bountiful
  complete := MaximalFullLayer.complete K.carrier (n + 4) (n + 5) (Nat.lt_succ_self _) cardEq.ge
    fun J hJ hne => by
      have hJN : J.2 ≤ n + 4 := by
        obtain ⟨hmem, _, hj⟩ := Plan.mem_gradedPlan.mp hJ
        have hs := Finset.subset_univ J.1
        have hc := Finset.card_le_card hs
        by_contra hn
        have he : J.1 = Finset.univ :=
          Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_fin] at hc ⊢; omega)
        exact hne (Prod.ext he (by rw [Finset.card_fin] at hc; omega))
      by_cases he : J = (Finset.univ, n + 4)
      · exact ⟨K.added K.seed false, (K.added_index K.seed false).trans he.symm⟩
      · obtain ⟨d, hd⟩ := K.O.complete J (by
          change J ∈ Plan.gradedPlan K.O.carrier.plan at hJ; rwa [K.O.plan] at hJ) (by
          by_cases hs : J.1 = Finset.univ
          · right; by_contra hn; exact he (Prod.ext hs (by omega))
          · exact Or.inl hs)
        exact ⟨K.old d, (K.old_index d).trans hd⟩

def apexFace {S : Finset (Fin (n + 5))} {D₀ : CellScheme S} {sem₀ : Semantics D₀}
    (hne : S ≠ Finset.univ) (E : ExactSemanticFace sem₀ K.O.rows) :
    ExactSemanticFace sem₀ K.semScheme.rows where
  map := ⟨K.apexOld ∘ (K.inheritedFace hne E).map,
    (SourceLayerCarrier.old_order _ _ _ _ _).injective.comp (K.inheritedFace hne E).map.injective⟩
  index d := (MaximalFullLayer.old_index K.carrier (n + 4) (n + 5) (Nat.lt_succ_self _)
    cardEq.ge _).trans ((K.inheritedFace hne E).index d)
  exhaustive z hz := by
    have hn : K.apexScheme.cell z ≠ (Finset.univ, n + 5) := fun he => hne <|
      Finset.Subset.antisymm (Finset.subset_univ _) (by
        change (K.apexScheme.cell z).1 ⊆ S at hz; simpa only [he] using hz)
    obtain ⟨x, hx⟩ := SourceLayerCarrier.old_occurrence K.carrier Unit (n + 5)
      (by omega) cardEq.ge z hn
    have hs : K.carrier.scope x ⊆ S := by
      change (K.apexScheme.cell z).1 ⊆ S at hz
      rwa [hx, MaximalFullLayer.old_index] at hz
    obtain ⟨d, hd⟩ := (K.inheritedFace hne E).exhaustive x hs
    exact ⟨d, (congrArg K.apexOld hd).trans hx.symm⟩
  row c d := (MaximalFullLayer.inherited_row K.carrier K.rows (n + 4) (n + 5)
    K.carrier_grade_bound (Nat.lt_succ_self _) cardEq.ge
    ((K.inheritedFace hne E).map c) ((K.inheritedFace hne E).belowMap c d)).trans
    ((K.inheritedFace hne E).row c d)

abbrev privateFace := K.apexFace private_proper K.O.leftFace
abbrev requestFace := K.apexFace (donor_proper K.e K.R.arity_lt) K.O.rightFace
abbrev gate (a : K.Member) : Cell K.semScheme.scheme := K.apexOld (K.added a true)

theorem private_order : StrictMono K.privateFace.map :=
  (SourceLayerCarrier.old_order _ _ _ _ _).comp (K.old_strictMono |>.comp K.O.left_order)
theorem request_order : StrictMono K.requestFace.map :=
  (SourceLayerCarrier.old_order _ _ _ _ _).comp (K.old_strictMono |>.comp K.O.right_order)
theorem private_plan : Plan.restrictPlan K.semScheme.scheme.plan privateScope =
    K.C.scheme.plan.image (Finset.image Fin.castSuccEmb) := by
  change Plan.restrictPlan K.O.carrier.plan privateScope = _; rw [K.O.plan]; exact K.W.planLeft
theorem request_plan : Plan.restrictPlan K.semScheme.scheme.plan (donorScope K.e) =
    K.P.scheme.plan.image (Finset.image (onePointProj K.e)) := by
  change Plan.restrictPlan K.O.carrier.plan (donorScope K.e) = _; rw [K.O.plan]; exact K.W.planRight

theorem private_visible : Finset.univ.image Fin.castSuccEmb ∈ K.semScheme.scheme.plan :=
  OrderedFaceRestriction.visible K.C _ Fin.castSuccEmb rfl K.private_plan
theorem request_visible : Finset.univ.image (onePointProj K.e) ∈ K.semScheme.scheme.plan :=
  OrderedFaceRestriction.visible K.P _ (onePointProj K.e) rfl K.request_plan
theorem private_restrict : K.semScheme.restrictFace Fin.castSuccEmb K.private_visible = K.C :=
  OrderedFaceRestriction.restrict_eq_of_face K.C K.semScheme Fin.castSuccEmb rfl
    K.privateFace K.private_order K.private_plan
theorem request_restrict : K.semScheme.restrictFace (onePointProj K.e) K.request_visible = K.P :=
  OrderedFaceRestriction.restrict_eq_of_face K.P K.semScheme (onePointProj K.e) rfl
    K.requestFace K.request_order K.request_plan
theorem private_toCell (d : Cell K.C.scheme) :
    toCell K.semScheme.scheme Fin.castSuccEmb K.private_visible
      (SemScheme.castCell K.private_restrict.symm d) = K.privateFace.map d :=
  OrderedFaceRestriction.toCell_eq K.C _ _ Fin.castSuccEmb rfl
    K.privateFace K.private_order K.private_plan d
theorem request_toCell (d : Cell K.P.scheme) :
    toCell K.semScheme.scheme (onePointProj K.e) K.request_visible
      (SemScheme.castCell K.request_restrict.symm d) = K.requestFace.map d :=
  OrderedFaceRestriction.toCell_eq K.P _ _ (onePointProj K.e) rfl
    K.requestFace K.request_order K.request_plan d

theorem gate_grade (a : K.Member) : K.semScheme.scheme.grade (K.gate a) = n + 4 :=
  congrArg Prod.snd ((MaximalFullLayer.old_index K.carrier (n + 4) (n + 5)
    (Nat.lt_succ_self _) cardEq.ge (K.added a true)).trans (K.added_index a true))

theorem exists_raw_display :
    ∃ (a : K.Member) (r : Cell K.semScheme.scheme → ExtOrd),
      RespectsSemantics K.semScheme.rows r ∧
      (∀ d : Cell K.C.scheme, r (K.privateFace.map d) = K.R.vact d) ∧ r (K.gate a) = ⊤ := by
  let st := resync (K.R.actualState (n + 4))
  have hadm : K.R.Admitted st.sourceProfile :=
    ⟨st, (K.R.actual_admissible (n + 4)).resync, resync_synchronized (K.R.actual_admissible (n + 4)),
      TopSupport.selfVis_top_ext (n + 4), rfl⟩
  obtain ⟨a, δ, -, hlaw, hread⟩ := K.terminal_display hadm
  let p := fun d : K.carrier.below (Finset.univ, n + 4) => δ (K.source a d.1)
  let leq : K.carrier.below (Finset.univ, n + 4) ≃ K.apexScheme.below (Finset.univ, n + 4) :=
    HighLayerBountiful.equiv K.carrier Unit (n + 5) (by omega) cardEq.ge (Finset.univ, n + 4)
      (fun h => (Nat.not_succ_le_self (n + 4)) h.2)
  have hdisp (d : K.carrier.below (Finset.univ, n + 4)) :
      CellScheme.zeroAbove (p ∘ leq.symm) (K.apexOld d.1) = p d := by
    change CellScheme.zeroAbove (p ∘ leq.symm) (leq d).1 = p d
    rw [CellScheme.zeroAbove_low]; exact congrArg p (leq.symm_apply_apply d)
  refine ⟨a, CellScheme.zeroAbove (p ∘ leq.symm),
    RespectsSemanticsBelow.zeroAbove <|
      (HighLayerBountiful.respects_iff K.carrier Unit (n + 5) (by omega) cardEq.ge (n + 4)
        K.carrier_grade_bound (Nat.lt_succ_self _) K.rows K.apexRows
        (MaximalFullLayer.inherited_row _ _ _ _ _ _ _) (Finset.univ, n + 4)
        (fun h => (Nat.not_succ_le_self (n + 4)) h.2) p).mp hlaw,
    fun d => ?_, ?_⟩
  · exact (hdisp (K.oldAt (K.O.leftFace.map d))).trans <| by
      change δ (K.source a (K.old (K.O.leftFace.map d))) = K.R.vact d
      rw [K.source_old, K.lower_priv, hread, K.profile_present]; rfl
  · exact (hdisp (K.addedAt a true)).trans <| by
      change δ (K.source a (K.added a true)) = ⊤
      rw [K.source_own_marked, hread, K.profile_present]; rfl

theorem readback_below {q : Cell K.semScheme.scheme → ExtOrd}
    (hq : RespectsSemantics K.semScheme.rows q)
    (hretain : ∀ d : Cell K.C.scheme, q (K.privateFace.map d) = K.R.vact d)
    (a₀ : K.Member) (hg : q (K.gate a₀) ≠ ⊥)
    {δ : ExtOrd} (hδ : δ ≤ K.R.cut K.R.vactL) (d : Cell K.P.scheme) :
    min (q (K.requestFace.map d)) δ = min (K.R.p d) δ := by
  let v : K.carrier.below (Finset.univ, n + 4) → ExtOrd := fun x => q (K.apexOld x.1)
  have hret (e : Cell K.C.scheme) : q (K.apexOld (K.old (K.O.leftFace.map e))) = K.R.vact e :=
    hretain e
  have hv : RespectsSemanticsBelow K.rows (Finset.univ, n + 4) v :=
    HighLayerBountiful.pullback_respects K.carrier Unit (n + 5) (by omega) cardEq.ge (n + 4)
      K.carrier_grade_bound (Nat.lt_succ_self _) K.rows K.apexRows
      (MaximalFullLayer.inherited_row _ _ _ _ _ _ _)
      (fun h => (Nat.not_succ_le_self (n + 4)) h.2) (hq.toBelow (Finset.univ, n + 4))
  let c := K.oldAt (K.O.leftFace.map K.R.cap)
  have hc : K.carrier.grade c.1 = n + 4 :=
    (congrArg Prod.snd (K.old_index _)).trans
      ((congrArg Prod.snd (K.O.leftFace.index K.R.cap)).trans (congrArg Prod.snd K.R.cap_cell))
  obtain ⟨a, hca, τ, hτ, -, hr⟩ := K.exists_serving_chart hv c hc a₀
  have hm : K.R.vact K.R.cap ≤ v (K.addedAt a false) := by simpa only [v, c, hret] using hca
  have hpos : v (K.addedAt a false) ≠ ⊥ := fun he =>
    ne_bot_of_gt K.R.cap_pos (le_bot_iff.mp (hm.trans_eq he))
  have hga : a.val .gate ≠ ⊥ := fun hzero => by
    have hs : K.source a (K.added a₀ true) = ⊥ :=
      le_bot_iff.mp ((K.source_marked_le a a₀).trans_eq hzero)
    have he := hr (K.addedAt a₀ true)
    rw [show K.source a (K.addedAt a₀ true).1 = ⊥ from hs, hτ.bot] at he
    exact min_ne_bot hg hpos he.symm
  obtain ⟨st, hst, -, -, hp⟩ := a.property.2
  have hsu (e : K.P.scheme.below (effP nP (n + 4))) : a.val (.req e.1) = st.u e :=
    (congrFun hp (.req e.1)).symm.trans (K.profile_present st (.req e.1))
  have hsv (e : K.C.scheme.below (effC (n + 4) (n + 4))) : a.val (.priv e.1) = st.v e :=
    (congrFun hp (.priv e.1)).symm.trans (K.profile_present st (.priv e.1))
  have hread (e : K.C.scheme.below (effC (n + 4) (n + 4))) (he : K.R.vact e.1 ≤ K.R.vact K.R.cap) :
      τ (st.v e) = K.R.vact e.1 := by
    have hr' := hr (K.oldAt (K.O.leftFace.map e.1))
    simpa only [oldAt, K.source_old, K.lower_priv, hsv, v, hret,
      min_eq_left (he.trans hm)] using hr'
  have hg' : st.gate ≠ ⊥ := by
    have he : a.val .gate = st.gate :=
      (congrFun hp .gate).symm.trans (K.profile_present st .gate)
    exact he ▸ hga
  exact GradeTailRestoration.cap_below
    (Ref.capped_readback le_rfl hst le_rfl hτ hm
      (fun e => by
        have he := hr (K.oldAt (K.O.rightFace.map e.1))
        simpa only [oldAt, K.source_old, K.lower_req, hsu] using he)
      (hread (K.R.capC le_rfl) le_rfl)
      (fun i => hread (CellScheme.below.mono (K.R.capLe le_rfl) (K.R.lowRef i))
        (K.R.ref_lt_cap i).le) hg' (reqCell d (K.req_grade_le d))) hδ

end OCtx

universe w
variable {M : Type w} {α : LimitStage} {R : KnightRealization α M}

private theorem fc_of_reference (hM : R.IsModel) {n : ℕ} {t : Fin n ↪ M} {p : S α.1 n}
    (q : S α.1 (n + 1)) {I : Type*} [Fintype I] {N J : ℕ} (hJ : J = N) (hN : 4 ≤ N)
    {u : Fin J ↪ M} {p₀ : S α.1 J} (hu : R.eval u = some p₀)
    (e : Fin n ↪ Fin J) (hut : e.trans u = t)
    (Rf : Ref I n N J q.scheme p₀.scheme) (hRp : Rf.p = q.label) (hRv : Rf.vact = p₀.label)
    (hK : Rf.KA = n) (hA' : Rf.A' = Finset.univ.image e)
    (hA : Rf.A = Finset.univ.image Fin.castSuccEmb)
    (hface : ∃ (hvP : Finset.univ.image Fin.castSuccEmb ∈ q.scheme.scheme.plan)
      (hP : q.scheme.restrictFace Fin.castSuccEmb hvP = p.scheme)
      (hvC : Finset.univ.image e ∈ p₀.scheme.scheme.plan)
      (hC : p₀.scheme.restrictFace e hvC = p.scheme),
      HEq Rf.face (commonFace Fin.castSuccEmb hvP hP e hvC hC n))
    {δ : ExtOrd} (hδ : δ ≤ Rf.cut Rf.vactL) :
    ∃ (y : M) (hy : y ∉ Set.range t) (q' : S α.1 (n + 1)), R.eval (snoc t y hy) = some q' ∧
      ∃ h : q'.scheme = q.scheme,
        ∀ d, min (q'.label d) δ = min (q.label (SemScheme.castCell h d)) δ := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  subst hJ; subst hut
  obtain ⟨hvP, hP, hvC, hC, hface⟩ := hface
  let K : OCtx I n k := ⟨p₀.scheme, q.scheme, p.scheme, e, hvC, hvP, hC, hP, Rf, hA, hA', hK, hface⟩
  let D := K.semScheme
  obtain ⟨a, r, hr, hrv, hg⟩ := K.exists_raw_display
  obtain ⟨y, hy, q₁, ⟨h₁, hpat⟩, hcof, hev⟩ := hM.bottomPattern u p₀ hu D
    ⟨K.private_visible, K.private_restrict⟩ r hr fun d => by
      rw [ExtendsDomain.cellOf, K.private_toCell d, hrv d, hRv]
  let qq : Cell D.scheme → ExtOrd := fun c => q₁.label (SemScheme.castCell h₁.symm c)
  have hqq : RespectsSemantics D.rows qq := by
    obtain ⟨s, l, hb, hr₁⟩ := q₁; dsimp only at h₁; subst h₁; exact hr₁
  let t' : S α.1 (k + 5) := ⟨D, qq, fun c => q₁.label_bound _, hqq⟩
  have ht' : q₁ = t' := by
    obtain ⟨s, l, hb, hr₁⟩ := q₁; dsimp only at h₁; subst h₁; exact StageType.ext rfl HEq.rfl
  rw [ht'] at hcof hev
  have hretain (d : Cell p₀.scheme.scheme) : qq (K.privateFace.map d) = Rf.vact d := by
    have key := (typeMap_eq_some_iff_labels Fin.castSuccEmb t' p₀
      K.private_visible K.private_restrict).mp hcof (SemScheme.castCell K.private_restrict.symm d)
    rw [K.private_toCell d] at key; rw [hRv]; exact key
  have hgate : qq (K.gate a) ≠ ⊥ := fun hb =>
    top_ne_bot (hg ▸ (hpat ⟨_, Finset.subset_univ _, (K.gate_grade a).le⟩).mp hb)
  have hy' : y ∉ Set.range (e.trans u) := fun ⟨j, hj⟩ => hy ⟨e j, hj⟩
  refine ⟨y, hy', t'.restrictFace (onePointProj e) K.request_visible, ?_, K.request_restrict, fun d => ?_⟩
  · have h := hM.consistent (snoc u y hy) t' (onePointProj e) hev
    rw [onePointProj_trans_snoc e u y hy hy'] at h
    rw [h]; exact typeMap_eq_some (onePointProj e) t' K.request_visible
  · have key := K.readback_below hqq hretain a hgate hδ (SemScheme.castCell K.request_restrict d)
    rwa [← K.request_toCell (SemScheme.castCell K.request_restrict d), hRp] at key

theorem finiteCutReceiving (hM : R.IsModel) : FiniteCutReceiving R := by
  intro n t p hp q hq δ hδbot hδα
  obtain ⟨ν, rfl, hν⟩ : ∃ ν : Ordinal.{0}, δ = ofOrd ν ∧ ν < α.1 := by
    rcases ExtOrd.cases δ with rfl | rfl | ⟨ν, rfl⟩
    · exact absurd hδbot (lt_irrefl _)
    · exact absurd hδα (not_lt.mpr le_top)
    · exact ⟨ν, rfl, ofOrd_lt_ofOrd.mp hδα⟩
  obtain ⟨C, -, Rf, hRp, hRv, -, hK, hA', hA, -, -, -, -, hface, hm, hNmin, -, hlt, -⟩ :=
    exists_ref_above_cut_min hM p hp q hq ν hν 3
  exact fc_of_reference hM q hm (by omega) C.eval_ctx C.proj C.proj_ctx Rf hRp hRv hK hA' hA
    hface hlt.le

end
end VaughtConjecture.Knight.OrdinaryModelReceiving
