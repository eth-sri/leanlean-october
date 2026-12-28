/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CappedDonorLowHighNormalization
public import VaughtConjecture.Knight.CappedDonorSource
public import VaughtConjecture.Knight.PairedSlotIncoming
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.CanonicalPairedInverse
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.RowReadback
public import VaughtConjecture.Knight.WholeDonorBoundary
public import VaughtConjecture.Knight.RelativeLadderRankRendering
public import VaughtConjecture.Knight.ReceivingCatalogueRanks
public import VaughtConjecture.Knight.RungTableRendering
public import VaughtConjecture.Knight.CanonicalFieldLayer

/-! # Admissible profile sources over a donor boundary

The padded layer construction only needs a finite field set read by the donor boundary, a
notion of admissible label profile closed under bottom-reflecting decoders, and, for each
installed face, a cap-preserving repair of admissible profiles. The growth and the LOW families
are the two instances; both donor and private faces are `Source.Side`s.
-/

@[expose] public section

namespace VaughtConjecture.Knight.Padded
open Transform Value ExtOrd AmalgamationPlan CappedDonor CappedDonor.Ref CanonicalPairedInverse
  SharpWitnessComposition PairedSlotEncoding
open LadderScalarRendering (fieldRank)
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}

theorem proper (I : WholeDonorBoundary.Input A B C R m n J) (hB : B ⊂ A) (hC : C ⊂ A)
    (d) : I.boundary.scope d ≠ A := by
  rcases OrderedFaceBoundaryRows.covered I.leftScheme I.rightScheme I.shared R I.isPlan
      I.leftPlan_le I.rightPlan_le d with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact fun he => hB.not_ge (he.symm.trans (congrArg Prod.fst (I.leftFace.index d)) ▸
      I.leftScheme.isPlan.subset_of_mem (I.leftScheme.scope_mem_plan d))
  exact fun he => hC.not_ge (he.symm.trans (congrArg Prod.fst (I.rightFace.index d)) ▸
    I.rightScheme.isPlan.subset_of_mem (I.rightScheme.scope_mem_plan d))

theorem respects_congr {D : CellScheme A} {sem : Semantics D} {V p q} (hp : RespectsSemanticsBelow sem V p) (h : ∀ d, q d = p d) :
    RespectsSemanticsBelow sem V q := funext h ▸ hp

section Pair
variable (I : WholeDonorBoundary.Input A B C R m n J) {X : Type*}
  (l : Cell I.left.scheme → X) (r : Cell I.right.scheme → X)

/-- Read a boundary cell through one of its two original occurrences. -/
def pairField (d : Cell I.boundary) : X :=
  match (OrderedFaceBoundary.enumeration I.leftScheme I.rightScheme I.shared).symm d with
  | .inl c => l c
  | .inr c => r c.1

theorem pairField_read (S d) :
    S (pairField I l r d) = I.paste (S ∘ l) (S ∘ r) d := by
  unfold pairField WholeDonorBoundary.Input.paste OrderedFaceBoundarySemantics.paste
  change S _ = ProfileFaceUnion.paste I.shared.g ..
  aesop

theorem pairField_left (S : X → ExtOrd) (d) : S (pairField I l r (I.leftFace.map d)) = S (l d) :=
  (pairField_read I l r S _).trans (I.paste_left _ _ d)

variable {S : X → ExtOrd} (hs : ∀ i, S (l (I.shared.f i)) = S (r (I.shared.g i)))
include hs

theorem pairField_right (d) : S (pairField I l r (I.rightFace.map d)) = S (r d) :=
  (pairField_read I l r S _).trans (I.paste_right _ _ hs d)

/-- Lawful original readings agreeing on the shared face are lawful on the boundary. -/
theorem pairField_lawful {j a} (hl : ∀ d, I.left.scheme.grade d ≤ j → I.left.scheme.grade d ≤ a)
    (hr : ∀ d, I.right.scheme.grade d ≤ j → I.right.scheme.grade d ≤ a)
    (hu : RespectsSemanticsBelow I.left.rows (Finset.univ, a) fun d => S (l d.1))
    (hv : RespectsSemanticsBelow I.right.rows (Finset.univ, a) fun d => S (r d.1)) :
    RespectsSemanticsBelow I.rows (A, j) fun d => S (pairField I l r d.1) := by
  let u := CellScheme.zeroAbove fun d : I.left.scheme.below (Finset.univ, a) => S (l d.1)
  let v := CellScheme.zeroAbove fun d : I.right.scheme.below (Finset.univ, a) => S (r d.1)
  have hlow {d} (h : I.left.scheme.grade d ≤ a) : u d = S _ :=
    CellScheme.zeroAbove_low _ ⟨d, Finset.subset_univ _, h⟩
  have hlow' {d} (h : I.right.scheme.grade d ≤ a) : v d = S _ :=
    CellScheme.zeroAbove_low _ ⟨d, Finset.subset_univ _, h⟩
  have hshared (i) : u (I.shared.f i) = v (I.shared.g i) := by
    have hg : I.left.scheme.grade _ = I.right.scheme.grade _ :=
      congrArg (fun x : Finset ι × ℕ => x.2) (I.shared.shared i)
    grind [CellScheme.zeroAbove_high]
  convert (I.paste_respects hu.zeroAbove hv.zeroAbove hshared).toBelow _ using 2 with d
  rcases OrderedFaceBoundaryRows.covered I.leftScheme I.rightScheme I.shared R I.isPlan
      I.leftPlan_le I.rightPlan_le d.1 with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hg := (congrArg Prod.snd (I.leftFace.index c)).ge.trans (hc ▸ d.2.2)
    rw [← hc]
    exact (pairField_left I l r S c).trans ((hlow (hl c hg)).symm.trans (I.paste_left u v c).symm)
  have hg := (congrArg Prod.snd (I.rightFace.index c)).ge.trans (hc ▸ d.2.2)
  rw [← hc]
  exact (pairField_right I l r hs c).trans
    ((hlow' (hr c hg)).symm.trans (I.paste_right u v hshared c).symm)

end Pair

/-- An installed face of a donor boundary. -/
structure Face (I : WholeDonorBoundary.Input A B C R m n J) where
  {s : ℕ}
  O : SemScheme s
  D : Finset ι
  place : Fin s ↪ ι
  image : Finset.univ.image place = D
  face : ExactSemanticFace (PointImageSemantics.rows O.scheme place image O.rows) I.rows
  order : StrictMono face.map
  lt : D ⊂ A
  mem : D ∈ R
  plan : Plan.restrictPlan R D = O.scheme.plan.image (Finset.image place)
  graded : ∀ {J}, J ∈ Plan.gradedPlan R → J.1 ⊆ D →
    J ∈ Plan.gradedPlan (AmalgamatedBoundary.pointImage O.scheme place image).plan

namespace Face
variable (I : WholeDonorBoundary.Input A B C R m n J)

abbrev left (hB : B ⊂ A) : Face I := ⟨I.left, B, I.placeLeft, I.imageLeft, I.leftFace,
  I.left_order, hB, I.leftPlan_le I.leftScheme.isPlan.domain_mem, I.planLeft, I.left_mem⟩

abbrev right (hC : C ⊂ A) : Face I := ⟨I.right, C, I.placeRight, I.imageRight, I.rightFace,
  I.right_order, hC, I.rightPlan_le I.rightScheme.isPlan.domain_mem, I.planRight, I.right_mem⟩

variable {I} (f : Face I)

abbrev map (d : Cell f.O.scheme) : Cell I.boundary := f.face.map d

theorem grade (d : Cell f.O.scheme) : I.boundary.grade (f.map d) = f.O.scheme.grade d :=
  congrArg Prod.snd (f.face.index d)

end Face

/-- Admissible label profiles on a finite field set reading a donor boundary. -/
structure Source (I : WholeDonorBoundary.Input A B C R m n J) where
  Field : Type
  [fin : Fintype Field]
  field : Cell I.boundary → Field
  Adm : ℕ → (Field → ExtOrd) → Prop
  zero : ∀ j, Adm j fun _ => ⊥
  visible : ∀ {j S}, 1 ≤ j → Adm j S → ∀ f, SelfVis 1 (S f)
  down : ∀ {i j S}, 1 ≤ j → i ≤ j → Adm j S → Adm i S
  map : ∀ {j S σ}, 1 ≤ j → Adm j S → Witness (gTop j) σ → (∀ f, σ (S f) = ⊥ → S f = ⊥) →
    Adm j fun f => σ (S f)
  lawful : ∀ {j S}, Adm j S → RespectsSemanticsBelow I.rows (A, j) fun d => S (field d.1)

attribute [instance] Source.fin

namespace Source
variable {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) {i j b : ℕ}
  {S : F.Field → ExtOrd}

/-- The finite catalogue of canonical admissible profiles. -/
abbrev Anchor (j) :=
  {a // a ∈ CanonicalPairedProfiles.inventory F.Field j ∧ F.Adm j a}

abbrev fields (j : ℕ) (a : F.Anchor j) : F.Field → ExtOrd := a.1

instance finAnchor (j) : Fintype (F.Anchor j) :=
  ((CanonicalPairedProfiles.inventory_finite F.Field j).subset
    (t := {a | a ∈ CanonicalPairedProfiles.inventory F.Field j ∧ F.Adm j a}) (by simp)).fintype

variable {F}

theorem Adm.normalize (hj : 1 ≤ j) (h : F.Adm j S) : F.Adm j (normalize j S) :=
  funext (PairedSlotIncoming.encoder_profile j S) ▸ F.map hj h
    (PairedSlotIncoming.encoder_witness j _) fun _ => PairedSlotIncoming.encoder_reflects_bottom j _ _

/-- The canonical catalogue member of a proper admissible profile. -/
def normalized (hi : 1 ≤ i) (hij : i ≤ j) (h : F.Adm j S) (hp : ∀ f, S f ≠ ⊤) : F.Anchor i :=
  ⟨normalize i S, CanonicalPairedProfiles.normalize_mem_inventory _ _ hp,
    Adm.normalize hi (F.down (hi.trans hij) hij h)⟩

namespace Anchor
variable (a : F.Anchor j) (f : F.Field)

theorem ne_top : a.1 f ≠ ⊤ := a.2.1.2 f

theorem bound : a.1 f ≤ CanonicalFieldLayer.ceiling j F.Field :=
  (CanonicalPairedProfiles.inventory_bound _ _ a.2.1 f).trans
    (ofOrd_le_ofOrd.mpr (by simp [add_le_add]))

theorem short : Short j (a.1 f) := CanonicalPairedProfiles.inventory_short _ _ a.2.1 f

theorem coded : IsCodedLabel j (a.1 f) := by
  rcases mem_codedAlphabet_iff.mp (CanonicalPairedProfiles.inventory_coded _ j a.2.1 f)
    with hb | ⟨b, i, _, hi, he⟩
  · exact .inl hb
  exact .inr (by grind)

theorem code : a.1 f = ⊥ ∨ ∃ b i : ℕ, b ≤ 2 * Fintype.card F.Field ∧ i ≤ j ∧
    a.1 f = ofOrd (Ordinal.omega0 * b + i) := by
  rcases mem_codedAlphabet_iff.mp (CanonicalPairedProfiles.inventory_coded _ j a.2.1 f)
    with hb | ⟨b, i, hb, _, he⟩
  · grind
  refine .inr ⟨b, i, hb, ?_, he⟩
  have hs := a.short f
  rw [he] at hs
  obtain ⟨_, h, hs⟩ := (hs.resolve_left (ofOrd_ne_bot _)).resolve_left (ofOrd_ne_top _)
  rwa [← ofOrd_inj.mp h, finitePart_mul_add] at hs

end Anchor

/-- A fresh visible cap above every ordinal value of a profile and a given ordinal. -/
theorem exists_fresh_cap (S : F.Field → ExtOrd) (h j) :
    ∃ l : Ordinal.{0}, limitPart l = l ∧ SelfVis j (ofOrd (l + j)) ∧ h < l ∧
      ofOrd l ≤ ofOrd (l + j) ∧ ∀ d, S d < ofOrd l ∨ S d = ⊤ := by
  have hlt {a} (ha : a ∈ insert h (values S)) :
      a < Ordinal.omega0 * ((insert h (values S)).sup id + 1) :=
    (Order.lt_add_one_iff.mpr (by grind [Finset.le_sup])).trans_le
      (Ordinal.le_mul_right _ Ordinal.omega0_pos)
  have hl := limitPart_omega0_mul ((insert h (values S)).sup id + 1)
  exact ⟨_, hl, by
    have := finitePart_limitPart_add_nat (Ordinal.omega0 * ((insert h (values S)).sup id + 1)) j
    rw [hl] at this
    exact selfVis_ofOrd_iff.mpr this.ge, by grind, ofOrd_le_ofOrd.mpr le_self_add, fun d => by
    rcases ExtOrd.cases (S d) with hb | ht | ⟨a, ha⟩
    · grind [bot_lt_ofOrd]
    · grind
    exact .inl (ha ▸ ofOrd_lt_ofOrd.mpr
      (hlt (Finset.mem_insert_of_mem (mem_values.mpr (by grind)))))⟩

/-- Every admissible profile is decoded from a canonical one, reflecting bottom. -/
theorem exists_decoder (hj : 1 ≤ j) (hS : F.Adm j S) :
    ∃ (Q : F.Anchor j) (δ : ExtOrd → ExtOrd), Witness (gTop j) δ ∧
      (∀ d, δ (Q.1 d) = S d) ∧ ∀ d, δ (Q.1 d) = ⊥ → Q.1 d = ⊥ := by
  obtain ⟨l, hl, hv, -, hlβ, hS'⟩ := exists_fresh_cap S 0 j
  have hp (d) : min (S d) (ofOrd (l + j)) ≠ ⊤ := by simp
  have hr (d) : collapseBlock l (PairedSlotDecoder.decode j
      (values fun d => min (S d) (ofOrd (l + j))) {} (ofOrd (l + j))
      (normalize j (fun d => min (S d) (ofOrd (l + j))) d)) = S d := by
    grind [PairedSlotDecoder.decode_normalize, collapseBlock_min]
  exact ⟨normalized hj le_rfl (F.map hj hS (capWitness hv (ofOrd_ne_bot _))
    (by simp)) hp, _, Witness.comp_of_bottom_reflecting
    (by grind [PairedSlotDecoder.decode_witness]) (collapseBlock_witness j hl) le_rfl
    (collapseBlock_reflects_bottom l), hr, fun d hd => (normalize_bot_iff j (fun d => min ..) d).mpr
    (by rw [(hr d).symm.trans hd, min_bot_left])⟩

/-- Every admissible profile has a canonical profile with the same field ranks. -/
theorem exists_rank_anchor (hj : 1 ≤ j) (hS : F.Adm j S) :
    ∃ a : F.Anchor j, ∀ d, fieldRank a.1 d = fieldRank S d := by
  obtain ⟨l, hl, hv, -, hlβ, hS'⟩ := exists_fresh_cap S 0 j
  have hp (d) : min (S d) (ofOrd (l + j)) ≠ ⊤ := by simp
  exact ⟨normalized hj le_rfl (F.map hj hS (capWitness hv (ofOrd_ne_bot _))
    (by simp)) hp, fun d => (ReceivingCatalogueRanks.fieldRank_normalize j _ hp d).trans
    (ReceivingCatalogueRanks.fieldRank_of_leftInverse S (fun _ _ h => min_le_min_right _ h)
      (collapseBlock_witness j hl).mono rfl rfl
      (by grind [collapseBlock_min]) d)⟩

/-- A canonical re-encoding of `S` agreeing with `a` below a grid cut, with its decoder. -/
structure Repair (a S : F.Field → ExtOrd) (j b) where
  anchor : F.Anchor j
  prefix_eq : ∀ d, min (anchor.1 d) (grid j b) = min (a d) (grid j b)
  decoder : ExtOrd → ExtOrd
  witness : Witness (gTop j) decoder
  readback : ∀ d, decoder (anchor.1 d) = S d
  grid_fixed : ∀ z ∈ PairedSlotComparison.sourceGrid j (Fintype.card F.Field), z < grid j b →
    decoder z = z
  reaches : grid j b ≤ decoder (grid j b)
  boundary_fixed : ∀ d, a d < grid j b → decoder (a d) = a d

theorem exists_repair (hj : 1 ≤ j) (a : F.Anchor j) (hS : F.Adm j S)
    (hag : ∀ d, min (a.1 d) (grid j b) = min (S d) (grid j b)) : Nonempty (Repair a.1 S j b) := by
  obtain ⟨l, hl, hv, hh, hlβ, hS'⟩ := exists_fresh_cap S _ j
  have hh' : grid j b < ofOrd l := ofOrd_lt_ofOrd.mpr hh
  have hp (d) : min (S d) (ofOrd (l + j)) ≠ ⊤ := by simp
  have hagV (d) : min (a.1 d) (grid j b) = min (min (S d) (ofOrd (l + j))) (grid j b) := by
    grind
  obtain ⟨κ, hw, hread, hfix, hreach, _⟩ := exists_supported_inverse a.2.1 hp hagV
  let Q := normalized hj le_rfl (F.map hj hS (capWitness hv (ofOrd_ne_bot _))
    (by simp)) hp
  have hpre (d) : min (Q.1 d) (grid j b) = min _ (grid j b) :=
    CanonicalPairedProfiles.normalize_cap _ j a.2.1 hagV d
  have hr (d) : collapseBlock l (κ (Q.1 d)) = S d :=
    (congrArg _ (hread d)).trans (by grind [collapseBlock_min])
  exact ⟨Q, hpre, collapseBlock l ∘ κ, by grind [Witness.comp_of_bottom_reflecting, collapseBlock_witness, collapseBlock_reflects_bottom], hr, fun z hz hd => by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (congrArg _ hw.bot).trans rfl
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
      exact (congrArg _ (hfix c (by
        by_contra hn
        exact hd.not_ge (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; omega) le_rfl))))).trans (collapseBlock_of_lt (hd.trans hh')),
    (collapseBlock_of_lt hh').ge.trans ((collapseBlock_witness j hl).mono hreach), fun d hd => by grind⟩

variable (F)

/-- A boundary face with a cap-preserving repair of admissible profiles. The cutoff function
`cut` allows the lower sets of the face to be truncated at its arity. -/
structure Side extends Face I where
  cut : ℕ → ℕ
  cut_le : ∀ j, cut j ≤ j
  le_cut : ∀ {j} d, O.scheme.grade d ≤ j → O.scheme.grade d ≤ cut j
  cut_mono : Monotone cut
  lawful : ∀ {j S}, F.Adm j S →
    RespectsSemanticsBelow O.rows (Finset.univ, cut j) fun d => S (F.field (face.map d.1))
  repair : ∀ {j S}, j ≤ s → F.Adm j S → ∀ {p},
    RespectsSemanticsBelow O.rows (Finset.univ, cut j) p → ∀ {γ}, SelfVis j γ →
    (∀ d, min (p d) γ = min (S (F.field (face.map d.1))) γ) →
    ∃ T, F.Adm j T ∧ (∀ d, T (F.field (face.map d.1)) = p d) ∧ ∀ f, min (T f) γ = min (S f) γ

/-- Every scope inside an original face lies inside a side of the source. -/
def Covered : Prop := ∀ ⦃S ⦄, S ⊆ B ∨ S ⊆ C →
  ∃ σ : F.Side, S ⊆ σ.D ∧ (σ.D ⊆ B ∨ σ.D ⊆ C)

end Source
end
end VaughtConjecture.Knight.Padded
