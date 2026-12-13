/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CappedDonorReceiving
public import VaughtConjecture.Knight.PositiveNormalization
public import VaughtConjecture.Knight.PairedSlotIncoming
public import VaughtConjecture.Knight.PairedSlotDecoder
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.SourceBlockLocalityTransport

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd AmalgamationPlan

/-! ## Visibility, cap, limit-block, and gluing lemmas -/

theorem lt_evr_of_selfVis_lt {k i : ℕ} {a x : ExtOrd} (ha : SelfVis k a) (hax : a < x) :
    a < extVisibilityReplace x k i := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨β, rfl⟩
  · exact absurd hax not_lt_bot
  · rwa [extVisibilityReplace_top]
  · rw [extVisibilityReplace_ofOrd]; unfold visibilityReplace; split_ifs with hβ
    · unfold ordinalReplace; rcases ExtOrd.cases a with rfl | rfl | ⟨α, rfl⟩
      · exact bot_lt_iff_ne_bot.mpr (ofOrd_ne_bot _)
      · exact absurd hax not_top_lt
      · rw [selfVis_ofOrd_iff] at ha; rw [ofOrd_lt_ofOrd] at hax ⊢
        apply lt_of_limitPart_lt; rw [limitPart_limitPart_add_nat]; by_contra hle
        have h1 : limitPart β + (k : Ordinal) ≤ α :=
          ((add_le_add_left (not_lt.mp hle) _).trans
            ((add_le_add_iff_left _).mpr (Nat.cast_le.mpr ha))).trans_eq (decomposition α)
        have h2 : β < limitPart β + (k : Ordinal) := by
          conv_lhs => rw [← decomposition β]
          exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hβ)
        exact not_lt.mpr hax.le (h2.trans_le h1)
    · exact hax

theorem evr_le_of_le_selfVis {K k i : ℕ} {b x : ExtOrd} (hb : SelfVis K b) (hk : k ≤ K)
    (hi : i ≤ k) (hx : x ≤ b) : extVisibilityReplace x k i ≤ b :=
  extVisibilityReplace_le_of_le_selfVis hi (hb.mono hk) hx

theorem eq_of_capAgree_of_lt {x y γ : ExtOrd} (h : min x γ = min y γ) (hx : x < γ) : y = x := by
  rw [min_eq_left hx.le] at h
  rcases le_total y γ with hy | hy
  · rw [min_eq_left hy] at h; exact h.symm
  · rw [min_eq_right hy] at h; exact absurd h hx.ne

theorem le_of_capAgree_of_le {x y γ : ExtOrd} (h : min x γ = min y γ) (hx : γ ≤ x) : γ ≤ y := by
  rw [min_eq_right hx] at h; exact h.symm ▸ min_le_left _ _

theorem evr_lt_of_lt_limit {l : Ordinal.{0}} (hl : limitPart l = l) {x : ExtOrd}
    (hx : x < ofOrd l) (k i : ℕ) : extVisibilityReplace x k i < ofOrd l := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨α, rfl⟩
  · rwa [extVisibilityReplace_bot]
  · exact absurd hx not_top_lt
  · rw [extVisibilityReplace_ofOrd]; unfold visibilityReplace; split_ifs with hf
    · unfold ordinalReplace; rw [ofOrd_lt_ofOrd] at hx ⊢
      exact (((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 i)).trans_le
        (limitPart_add_omega0_le (hl.symm ▸ (limitPart_le α).trans_lt hx))).trans_le hl.le
    · exact hx

theorem le_evr_of_limit_le {l : Ordinal.{0}} (hl : limitPart l = l) {x : ExtOrd}
    (hx : ofOrd l ≤ x) (k i : ℕ) : ofOrd l ≤ extVisibilityReplace x k i := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨α, rfl⟩
  · exact absurd hx (not_le.mpr (bot_lt_iff_ne_bot.mpr (ofOrd_ne_bot _)))
  · rw [extVisibilityReplace_top]; exact le_top
  · rw [extVisibilityReplace_ofOrd]; unfold visibilityReplace; split_ifs with hf
    · unfold ordinalReplace; rw [ofOrd_le_ofOrd] at hx ⊢
      exact (hl ▸ limitPart_mono hx).trans le_self_add
    · exact hx

theorem capWitness {j : ℕ} {β : ExtOrd} (hβ : SelfVis j β) (hβbot : β ≠ ⊥) :
    Witness (gTop j) (fun x => min x β) where
  anti := (witness_id j).anti
  vis := (witness_id j).vis
  bot := min_bot_left _
  mono _ _ h := min_le_min_right _ h
  clause5 x kk hle i hi := by
    by_cases hkk : kk ≤ j
    · exact (evr_min_of_selfVis hβ hkk hi x).symm
    · rw [gTop_of_gt (not_le.mp hkk), le_bot_iff] at hle
      rw [(min_eq_bot.mp hle).resolve_right hβbot, extVisibilityReplace_bot, min_bot_left, extVisibilityReplace_bot]

theorem capWitness_reflects_bottom {β : ExtOrd} (hβbot : β ≠ ⊥) (x : ExtOrd)
    (h : min x β = ⊥) : x = ⊥ := (min_eq_bot.mp h).resolve_right hβbot

noncomputable def collapseBlock (l : Ordinal.{0}) (x : ExtOrd) : ExtOrd :=
  if ofOrd l ≤ x then ⊤ else x

private theorem collapseBlock_of_le {l : Ordinal.{0}} {x : ExtOrd} (h : ofOrd l ≤ x) :
    collapseBlock l x = ⊤ := by unfold collapseBlock; rw [ite_eq_left h]

private theorem collapseBlock_of_lt {l : Ordinal.{0}} {x : ExtOrd} (h : x < ofOrd l) :
    collapseBlock l x = x := by unfold collapseBlock; rw [ite_eq_right (not_le.mpr h)]

private theorem collapseBlock_reflects_bottom (l : Ordinal.{0}) (x : ExtOrd) (h : collapseBlock l x = ⊥) :
    x = ⊥ := by unfold collapseBlock at h; split_ifs at h; exacts [absurd h top_ne_bot, h]

theorem collapseBlock_witness (j : ℕ) {l : Ordinal.{0}} (hl : limitPart l = l) :
    Witness (gTop j) (collapseBlock l) where
  anti := (witness_id j).anti
  vis := (witness_id j).vis
  bot := collapseBlock_of_lt (bot_lt_iff_ne_bot.mpr (ofOrd_ne_bot _))
  mono x y hxy := by
    by_cases hx : ofOrd l ≤ x
    · rw [collapseBlock_of_le hx, collapseBlock_of_le (hx.trans hxy)]
    · rw [collapseBlock_of_lt (not_le.mp hx)]
      by_cases hy : ofOrd l ≤ y
      · rw [collapseBlock_of_le hy]; exact le_top
      · rw [collapseBlock_of_lt (not_le.mp hy)]; exact hxy
  clause5 x kk _ i _ := by
    by_cases hx : ofOrd l ≤ x
    · rw [collapseBlock_of_le hx, collapseBlock_of_le (le_evr_of_limit_le hl hx kk i), extVisibilityReplace_top]
    · rw [collapseBlock_of_lt (not_le.mp hx), collapseBlock_of_lt (evr_lt_of_lt_limit hl (not_le.mp hx) kk i)]

theorem collapseBlock_min {l : Ordinal.{0}} {β x : ExtOrd} (hβ : ofOrd l ≤ β)
    (hx : x < ofOrd l ∨ x = ⊤) : collapseBlock l (min x β) = x := by
  rcases hx with hx | rfl
  · rw [min_eq_left (hx.le.trans hβ), collapseBlock_of_lt hx]
  · rw [min_top_left, collapseBlock_of_le hβ]

noncomputable def freshFloor {X : Type*} [Fintype X] (p : X → ExtOrd) (h : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.omega0 * ((insert h (PairedSlotEncoding.values p)).sup id + 1)

private theorem lt_freshFloor {X : Type*} [Fintype X] (p : X → ExtOrd) (h : Ordinal.{0}) {a : Ordinal.{0}}
    (ha : a ∈ insert h (PairedSlotEncoding.values p)) : a < freshFloor p h :=
  (Order.lt_add_one_iff.mpr (Finset.le_sup (f := id) ha)).trans_le (Ordinal.le_mul_right _ Ordinal.omega0_pos)

theorem profile_lt_freshFloor {X : Type*} [Fintype X] (p : X → ExtOrd) (h : Ordinal.{0}) (d : X) :
    p d < ofOrd (freshFloor p h) ∨ p d = ⊤ := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · exact Or.inl (hb ▸ bot_lt_iff_ne_bot.mpr (ofOrd_ne_bot _))
  · exact Or.inr ht
  · exact Or.inl (ha ▸ ofOrd_lt_ofOrd.mpr (lt_freshFloor p h (Finset.mem_insert_of_mem (PairedSlotEncoding.mem_values.mpr ⟨d, ha⟩))))

theorem exists_terminal_block_decoder {X : Type*} [Fintype X] (p : X → ExtOrd) (j : ℕ) (h : Ordinal.{0}) :
    ∃ β : ExtOrd, SelfVis j β ∧ β ≠ ⊥ ∧ (∀ d, min (p d) β ≠ ⊤) ∧
      (∀ d, min (p d) (ofOrd h) = min (min (p d) β) (ofOrd h)) ∧
      (∀ d, p d ≠ ⊤ → min (p d) β = p d) ∧
      ∃ δ : ExtOrd → ExtOrd, Witness (gTop j) δ ∧
        (∀ d, δ (PairedSlotEncoding.normalize j (fun x => min (p x) β) d) = p d) ∧
        ∀ x, OrbitPrefixSupport.Supported j ({⊤} : Set ExtOrd) p (δ x) := by
  let l := freshFloor p h; have hlim : limitPart l = l := limitPart_omega0_mul _
  let β : ExtOrd := ofOrd (l + j)
  have hβvis : SelfVis j β := selfVis_ofOrd_iff.mpr (by have he := finitePart_limitPart_add_nat l j; rw [hlim] at he; exact he.ge)
  have hlβ : ofOrd l ≤ β := ofOrd_le_ofOrd.mpr le_self_add
  have hproper (d : X) : min (p d) β ≠ ⊤ := fun ht => ofOrd_ne_top _ (min_eq_top.mp ht).2
  have hG : ∀ z ∈ ({β} : Finset ExtOrd), SelfVis j z := fun _ hz => (Finset.mem_singleton.mp hz) ▸ hβvis
  refine ⟨β, hβvis, ofOrd_ne_bot _, hproper,
    fun d => by rw [min_assoc, min_eq_right ((ofOrd_le_ofOrd.mpr (lt_freshFloor p h (Finset.mem_insert_self _ _)).le).trans hlβ)],
    fun d hd => min_eq_left (((profile_lt_freshFloor p h d).resolve_right hd).le.trans hlβ),
    collapseBlock l ∘ PairedSlotDecoder.decode j (PairedSlotEncoding.values (fun x => min (p x) β)) {β} β,
    Witness.comp_of_bottom_reflecting (PairedSlotDecoder.decode_witness hG hβvis)
      (collapseBlock_witness j hlim) le_rfl (collapseBlock_reflects_bottom l),
    fun d => by rw [Function.comp_apply, PairedSlotDecoder.decode_normalize hG hβvis hproper d]; exact collapseBlock_min hlβ (profile_lt_freshFloor p h d),
    fun x => by
      rw [Function.comp_apply]
      rcases PairedSlotDecoder.decode_supported (j := j) (K := j) (p := fun x => min (p x) β)
          le_rfl (Finset.mem_singleton_self β) x with hz | hβ | ⟨d, i, hi, he⟩
      · rw [hz]; exact Or.inl (collapseBlock_witness j hlim).bot
      · rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hβ), collapseBlock_of_le hlβ]; exact Or.inr (Or.inl (Set.mem_singleton _))
      · rw [he]; dsimp only
        rcases profile_lt_freshFloor p h d with hlt | ht
        · rw [min_eq_left (hlt.le.trans hlβ), collapseBlock_of_lt (evr_lt_of_lt_limit hlim hlt j i)]
          exact Or.inr (Or.inr ⟨d, i, hi, rfl⟩)
        · rw [ht, min_top_left, evr_eq_self_of_selfVis hβvis i, collapseBlock_of_le hlβ]
          exact Or.inr (Or.inl (Set.mem_singleton _))⟩

theorem exists_protected_block_decoder {X : Type*} [Fintype X] (j B : ℕ) {a p : X → ExtOrd}
    (ha : a ∈ CanonicalPairedProfiles.inventory X j)
    (hag : ∀ d, min (a d) (CanonicalPairedInverse.grid j B) = min (p d) (CanonicalPairedInverse.grid j B)) :
    ∃ β : ExtOrd, SelfVis j β ∧ β ≠ ⊥ ∧ (∀ d, min (p d) β ≠ ⊤) ∧
      (∀ d, min (PairedSlotEncoding.normalize j (fun x => min (p x) β) d) (CanonicalPairedInverse.grid j B) =
        min (a d) (CanonicalPairedInverse.grid j B)) ∧
      ∃ δ : ExtOrd → ExtOrd, Witness (gTop j) δ ∧
        (∀ d, δ (PairedSlotEncoding.normalize j (fun x => min (p x) β) d) = p d) ∧
        (∀ b < B, δ (CanonicalPairedInverse.grid j b) = CanonicalPairedInverse.grid j b) ∧
        CanonicalPairedInverse.grid j B ≤ δ (CanonicalPairedInverse.grid j B) ∧
        ∀ d, a d < CanonicalPairedInverse.grid j B → δ (a d) = a d := by
  let h : Ordinal.{0} := Ordinal.omega0 * B + j
  let l := freshFloor p h; have hlim : limitPart l = l := limitPart_omega0_mul _
  let β : ExtOrd := ofOrd (l + j)
  have hh : CanonicalPairedInverse.grid j B < ofOrd l := ofOrd_lt_ofOrd.mpr (lt_freshFloor p h (Finset.mem_insert_self _ _))
  have hβ : SelfVis j β := selfVis_ofOrd_iff.mpr (by have he := finitePart_limitPart_add_nat l j; rw [hlim] at he; exact he.ge)
  have hlβ : ofOrd l ≤ β := ofOrd_le_ofOrd.mpr le_self_add
  have hproper (d : X) : min (p d) β ≠ ⊤ := fun ht => ofOrd_ne_top _ (min_eq_top.mp ht).2
  have hagV (d : X) : min (a d) (CanonicalPairedInverse.grid j B) = min (min (p d) β) (CanonicalPairedInverse.grid j B) := by
    rw [min_assoc, min_eq_right (hh.le.trans hlβ)]; exact hag d
  obtain ⟨κ, hw, hread, hfix, hreach, _⟩ := CanonicalPairedInverse.exists_supported_inverse ha hproper hagV
  have hprefix := CanonicalPairedProfiles.normalize_cap X j ha hagV
  let δ := collapseBlock l ∘ κ
  have hδread (d : X) : δ (PairedSlotEncoding.normalize j (fun x => min (p x) β) d) = p d := by
    dsimp only [δ, Function.comp_apply]; rw [hread]; exact collapseBlock_min hlβ (profile_lt_freshFloor p h d)
  refine ⟨β, hβ, ofOrd_ne_bot _, hproper, hprefix, δ,
    Witness.comp_of_bottom_reflecting hw (collapseBlock_witness j hlim) le_rfl (collapseBlock_reflects_bottom l),
    hδread, fun b hb => by
      dsimp only [δ, Function.comp_apply]; rw [hfix b hb]
      exact collapseBlock_of_lt ((ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl)).trans_lt hh),
    (collapseBlock_of_lt hh).symm.trans_le ((collapseBlock_witness j hlim).mono hreach),
    fun d hd => (congrArg δ (PairedSlotEncoding.eq_of_cap_eq_lt (hprefix d).symm hd)).trans
      ((hδread d).trans (PairedSlotEncoding.eq_of_cap_eq_lt (hag d) hd).symm)⟩

section Glue

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} {sem : Semantics D}

open Classical in
noncomputable def glueSection {CI BJ : Finset ι × ℕ} (w : D.below CI → ExtOrd)
    (q : D.below BJ → ExtOrd) (d : D.below BJ) : ExtOrd :=
  if hd : GradedLe (D.cell d.1) CI then w ⟨d.1, hd⟩ else q d

theorem glueSection_of_le {CI BJ : Finset ι × ℕ} (w : D.below CI → ExtOrd) (q : D.below BJ → ExtOrd)
    {d : D.below BJ} (hd : GradedLe (D.cell d.1) CI) : glueSection w q d = w ⟨d.1, hd⟩ := by
  unfold glueSection; rw [dite_eq_left hd]

theorem glueSection_of_not_le {CI BJ : Finset ι × ℕ} (w : D.below CI → ExtOrd) (q : D.below BJ → ExtOrd)
    {d : D.below BJ} (hd : ¬ GradedLe (D.cell d.1) CI) : glueSection w q d = q d := by
  unfold glueSection; rw [dite_eq_right hd]

theorem RespectsSemanticsBelow.glue {CI BJ : Finset ι × ℕ} (h : GradedLe CI BJ) (hscope : CI.1 = BJ.1)
    {q : D.below BJ → ExtOrd} (hq : RespectsSemanticsBelow sem BJ q)
    {w : D.below CI → ExtOrd} (hw : RespectsSemanticsBelow sem CI w)
    (hcompat : ∀ Sig : D.below BJ, ¬ GradedLe (D.cell Sig.1) CI →
      ∀ (d : D.below (D.cell Sig.1)) (hd : GradedLe (D.cell d.1) CI),
        min (w ⟨d.1, hd⟩) (q Sig) = min (q (CellScheme.below.incl Sig d)) (q Sig)) :
    RespectsSemanticsBelow sem BJ (glueSection w q) where
  orderly d := by
    by_cases hd : GradedLe (D.cell d.1) CI
    · rw [glueSection_of_le w q hd]; exact hw.orderly ⟨d.1, hd⟩
    · rw [glueSection_of_not_le w q hd]; exact hq.orderly d
  locality Sig := by
    by_cases hS : GradedLe (D.cell Sig.1) CI
    · convert hw.locality ⟨Sig.1, hS⟩ using 1; funext d
      rw [glueSection_of_le w q hS, glueSection_of_le w q (d.2.trans hS)]; rfl
    · convert hq.locality Sig using 1; funext d; rw [glueSection_of_not_le w q hS]
      by_cases hd : GradedLe (D.cell d.1) CI
      · rw [glueSection_of_le w q (d := CellScheme.below.incl Sig d) hd]; exact hcompat Sig hS d hd
      · rw [glueSection_of_not_le w q (d := CellScheme.below.incl Sig d) hd]
  availability Sig Xi₀ hs hg := by
    by_cases hS : GradedLe (D.cell Sig.1) CI
    · have hX : GradedLe (D.cell Xi₀.1) CI := ⟨hscope ▸ Xi₀.2.1, show D.grade Xi₀.1 ≤ CI.2 by rw [← hg]; exact hS.2⟩
      obtain ⟨Xi, hcell, hle⟩ := hw.availability ⟨Sig.1, hS⟩ ⟨Xi₀.1, hX⟩ hs hg
      exact ⟨⟨Xi.1, Xi.2.trans h⟩, hcell, by rwa [glueSection_of_le w q hS, glueSection_of_le w q (d := ⟨Xi.1, Xi.2.trans h⟩) Xi.2]⟩
    · obtain ⟨Xi, hcell, hle⟩ := hq.availability Sig Xi₀ hs hg
      have hX : ¬ GradedLe (D.cell Xi.1) CI := fun hX => hS ⟨hscope ▸ Sig.2.1,
        show D.grade Sig.1 ≤ CI.2 by have h1 : D.grade Xi.1 = D.grade Xi₀.1 := congrArg Prod.snd hcell; rw [hg, ← h1]; exact hX.2⟩
      exact ⟨Xi, hcell, by rwa [glueSection_of_not_le w q hS, glueSection_of_not_le w q hX]⟩

end Glue

namespace CappedDonor

/-! ## Field inventory -/

inductive Field {nP J : ℕ} (P : SemScheme (nP + 1)) (C : SemScheme J)
  | req (d : Cell P.scheme)
  | priv (d : Cell C.scheme)
  | gate

variable {nP J : ℕ} {P : SemScheme (nP + 1)} {C : SemScheme J}

def Field.grade : Field P C → ℕ
  | .req d => P.scheme.grade d
  | .priv d => C.scheme.grade d
  | .gate => 1

def Field.equivSum : Field P C ≃ Cell P.scheme ⊕ Cell C.scheme ⊕ Unit where
  toFun | .req d => .inl d | .priv d => .inr (.inl d) | .gate => .inr (.inr ())
  invFun | .inl d => .req d | .inr (.inl d) => .priv d | .inr (.inr _) => .gate
  left_inv f := by cases f <;> rfl
  right_inv s := by rcases s with _ | _ | ⟨⟩ <;> rfl

instance : Fintype (Field P C) := Fintype.ofEquiv _ Field.equivSum.symm

theorem present_req_iff (j : ℕ) (d : Cell P.scheme) :
    GradedLe (P.scheme.cell d) (effP nP j) ↔ P.scheme.grade d ≤ j :=
  ⟨fun h => h.2.trans (min_le_left _ _), fun h => ⟨Finset.subset_univ _, le_min h (Ref.gradeP_le d)⟩⟩

theorem present_priv_iff (j : ℕ) (d : Cell C.scheme) :
    GradedLe (C.scheme.cell d) (effC J j) ↔ C.scheme.grade d ≤ j :=
  ⟨fun h => h.2.trans (min_le_left _ _), fun h => ⟨Finset.subset_univ _, le_min h (gradeC_le d)⟩⟩

theorem floor_min {b b' e e' γ : ExtOrd} (hb : min b' γ = min b γ) (he : min e' γ = min e γ) :
    min (max b' e') γ = min (max b e) γ := by
  rw [min_max_distrib_right, min_max_distrib_right, hb, he]

namespace Ref

variable {I : Type*} [Fintype I] {N : ℕ} {R : Ref I nP N J P C}

def State.numeric {j : ℕ} (st : R.State j) : (f : Field P C) → f.grade ≤ j → ExtOrd
  | .req d, h => st.u ⟨d, (present_req_iff j d).mpr h⟩
  | .priv d, h => st.v ⟨d, (present_priv_iff j d).mpr h⟩
  | .gate, _ => st.gate

def State.persistent {j : ℕ} (st : R.State j) : Field P C → ExtOrd
  | .req d => st.shadowP d
  | .priv d => st.shadowC d
  | .gate => st.gate

theorem effC_mono {j' j : ℕ} (h : j' ≤ j) : GradedLe (effC J j') (effC J j) :=
  ⟨Finset.Subset.refl _, min_le_min_right _ h⟩

private theorem cut_congr {v₁ v₂ : R.Low → ExtOrd} (hcap : v₁ R.capL = v₂ R.capL)
    (href : ∀ i, v₁ (R.lowRef i) = v₂ (R.lowRef i)) : R.cut v₁ = R.cut v₂ := by
  unfold cut; simp only [hcap, href]

private theorem sel_congr {v₁ v₂ : R.Low → ExtOrd} (hcap : v₁ R.capL = v₂ R.capL)
    (href : ∀ i, v₁ (R.lowRef i) = v₂ (R.lowRef i)) (d : Cell P.scheme) : R.sel v₁ d = R.sel v₂ d := by
  by_cases h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤
  · rw [R.sel_of_proper h, R.sel_of_proper h, cut_congr hcap href, href]
  by_cases hb : R.p d = ⊥
  · rw [R.sel_of_bot hb, R.sel_of_bot hb]
  · have ht := not_not.mp fun ht => h ⟨hb, ht⟩; rw [R.sel_of_top ht, R.sel_of_top ht, cut_congr hcap href]

/-! ## Source profiles, resynchronization, and normalization -/

def reqCell {j : ℕ} (d : Cell P.scheme) (h : P.scheme.grade d ≤ j) : P.scheme.below (effP nP j) :=
  ⟨d, (present_req_iff j d).mpr h⟩

def privCell {j : ℕ} (d : Cell C.scheme) (h : C.scheme.grade d ≤ j) : C.scheme.below (effC J j) :=
  ⟨d, (present_priv_iff j d).mpr h⟩

noncomputable def State.sourceProfile {j : ℕ} (st : R.State j) (f : Field P C) : ExtOrd :=
  if h : f.grade ≤ j then st.numeric f h else st.persistent f

theorem State.sourceProfile_of_present {j : ℕ} (st : R.State j) {f : Field P C} (h : f.grade ≤ j) :
    st.sourceProfile f = st.numeric f h := by unfold State.sourceProfile; rw [dite_eq_left h]

theorem State.sourceProfile_of_future {j : ℕ} (st : R.State j) {f : Field P C} (h : ¬ f.grade ≤ j) :
    st.sourceProfile f = st.persistent f := by unfold State.sourceProfile; rw [dite_eq_right h]

def Synchronized {j : ℕ} (st : R.State j) : Prop :=
  ∀ f : Field P C, st.persistent f = extVisibilityReplace (st.sourceProfile f) 1 1

noncomputable def resync {j : ℕ} (st : R.State j) : R.State j where
  u := st.u
  v := st.v
  gate := st.gate
  shadowP d := if h : P.scheme.grade d ≤ j then extVisibilityReplace (st.u (reqCell d h)) 1 1 else st.shadowP d
  shadowC d := if h : C.scheme.grade d ≤ j then extVisibilityReplace (st.v (privCell d h)) 1 1 else st.shadowC d

private theorem resync_shadowP_ne_bot {j : ℕ} {st : R.State j} (hst : R.Admissible st) (d : Cell P.scheme) :
    (resync st).shadowP d ≠ ⊥ ↔ st.shadowP d ≠ ⊥ := by
  dsimp only [resync]; split_ifs with h
  · exact (not_congr (evr_eq_bot_iff 1 1)).trans (hst.shadowP_iff (reqCell d h)).symm
  · rfl

private theorem resync_shadowC_ne_bot {j : ℕ} {st : R.State j} (hst : R.Admissible st) (d : Cell C.scheme) :
    (resync st).shadowC d ≠ ⊥ ↔ st.shadowC d ≠ ⊥ := by
  dsimp only [resync]; split_ifs with h
  · exact (not_congr (evr_eq_bot_iff 1 1)).trans (hst.shadowC_iff (privCell d h)).symm
  · rfl

theorem Admissible.resync {j : ℕ} {st : R.State j} (hst : R.Admissible st) : R.Admissible (resync st) where
  u_respects := hst.u_respects
  v_respects := hst.v_respects
  face := hst.face
  gate_vis := hst.gate_vis
  shadowP_vis d := by change SelfVis 1 (if h : _ then _ else _); split_ifs; exacts [TopSupport.selfVis_evr_self 1 _, hst.shadowP_vis d]
  shadowC_vis d := by change SelfVis 1 (if h : _ then _ else _); split_ifs; exacts [TopSupport.selfVis_evr_self 1 _, hst.shadowC_vis d]
  shadowP_iff d := by
    change (if h : P.scheme.grade d.1 ≤ j then _ else _) ≠ ⊥ ↔ _
    rw [dite_eq_left ((present_req_iff j d.1).mp d.2)]; exact not_congr (evr_eq_bot_iff 1 1)
  shadowC_iff d := by
    change (if h : C.scheme.grade d.1 ≤ j then _ else _) ≠ ⊥ ↔ _
    rw [dite_eq_left ((present_priv_iff j d.1).mp d.2)]; exact not_congr (evr_eq_bot_iff 1 1)
  support hg hc := let ⟨href, hsupp⟩ := hst.support hg ((resync_shadowC_ne_bot hst R.cap).mp hc)
    ⟨fun i => (resync_shadowC_ne_bot hst _).mpr (href i), fun d => (resync_shadowP_ne_bot hst d).trans (hsupp d)⟩
  relation := hst.relation

theorem resync_synchronized {j : ℕ} {st : R.State j} (hst : R.Admissible st) : Synchronized (resync st) := by
  intro f; by_cases h : f.grade ≤ j
  · rw [(resync st).sourceProfile_of_present h]
    cases f with
    | req d => dsimp only [Field.grade] at h; dsimp only [State.persistent, State.numeric, resync]; rw [dite_eq_left h]; rfl
    | priv d => dsimp only [Field.grade] at h; dsimp only [State.persistent, State.numeric, resync]; rw [dite_eq_left h]; rfl
    | gate => exact hst.gate_vis.symm
  · rw [(resync st).sourceProfile_of_future h]
    cases f with
    | req d => exact (hst.resync.shadowP_vis d).symm
    | priv d => exact (hst.resync.shadowC_vis d).symm
    | gate => exact hst.gate_vis.symm

include R in
theorem resync_capReceipts {j : ℕ} {st st₁ : R.State j} (hs : Synchronized st) {γ : ExtOrd}
    (hγ : SelfVis (effC J j).2 γ) (hu : ∀ d, min (st₁.u d) γ = min (st.u d) γ)
    (hv : ∀ d, min (st₁.v d) γ = min (st.v d) γ) (hrec : R.CapReceipts γ st st₁) :
    R.CapReceipts γ st (resync st₁) := by
  have hJ : 1 ≤ J := (Nat.succ_pos _).trans_le (R.arity_lt.le.trans R.N_le)
  refine ⟨hrec.1, fun d => ?_, fun d => ?_⟩
  · dsimp only [resync]; split_ifs with h
    · have h1 := hγ.mono (le_min ((P.scheme.grade_pos d).trans_le h) hJ)
      have hsd := hs (.req d); rw [st.sourceProfile_of_present (f := .req d) h] at hsd
      change st.shadowP d = _ at hsd
      change min (extVisibilityReplace (st₁.u (reqCell d h)) 1 1) γ = min (st.shadowP d) γ
      rw [hsd, ← evr_min_of_selfVis h1 le_rfl le_rfl, ← evr_min_of_selfVis h1 le_rfl le_rfl]; exact congrArg (fun x => extVisibilityReplace x 1 1) (hu (reqCell d h))
    · exact hrec.2.1 d
  · dsimp only [resync]; split_ifs with h
    · have h1 := hγ.mono (le_min ((C.scheme.grade_pos d).trans_le h) hJ)
      have hsd := hs (.priv d); rw [st.sourceProfile_of_present (f := .priv d) h] at hsd
      change st.shadowC d = _ at hsd
      change min (extVisibilityReplace (st₁.v (privCell d h)) 1 1) γ = min (st.shadowC d) γ
      rw [hsd, ← evr_min_of_selfVis h1 le_rfl le_rfl, ← evr_min_of_selfVis h1 le_rfl le_rfl]; exact congrArg (fun x => extVisibilityReplace x 1 1) (hv (privCell d h))
    · exact hrec.2.2 d

def mapState {j : ℕ} (σ : ExtOrd → ExtOrd) (st : R.State j) : R.State j where
  u d := σ (st.u d)
  v d := σ (st.v d)
  gate := σ st.gate
  shadowP d := σ (st.shadowP d)
  shadowC d := σ (st.shadowC d)

theorem sourceProfile_map (σ : ExtOrd → ExtOrd) {j : ℕ} (st : R.State j) (f : Field P C) :
    (mapState σ st).sourceProfile f = σ (st.sourceProfile f) := by
  by_cases h : f.grade ≤ j
  · rw [State.sourceProfile_of_present _ h, State.sourceProfile_of_present _ h]; cases f <;> rfl
  · rw [State.sourceProfile_of_future _ h, State.sourceProfile_of_future _ h]; cases f <;> rfl

section Map

variable {K : ℕ} {σ : ExtOrd → ExtOrd} (hσ : Witness (gTop K) σ)
include hσ

theorem map_comm {k : ℕ} (hk : k ≤ K) (x : ExtOrd) {i : ℕ} (hi : i ≤ k) :
    σ (extVisibilityReplace x k i) = extVisibilityReplace (σ x) k i :=
  hσ.clause5 x k (by rw [gTop_of_le hk]; exact le_top) i hi

theorem selfVis_map {k : ℕ} (hk : k ≤ K) {x : ExtOrd} (h : SelfVis k x) : SelfVis k (σ x) := by
  change extVisibilityReplace (σ x) k k = σ x; rw [← map_comm hσ hk x le_rfl, h]

private theorem cut_map (hN : N ≤ K) (v : R.Low → ExtOrd) : R.cut (fun d => σ (v d)) = σ (R.cut v) := by
  unfold cut
  rw [hσ.mono.map_min, Finset.apply_sup_eq_sup_comp σ (fun _ _ => hσ.mono.map_max) hσ.bot]
  congr 2; funext i; exact (map_comm hσ hN _ le_rfl).symm

private theorem sel_map (hN : N ≤ K) (v : R.Low → ExtOrd) (d : Cell P.scheme) :
    R.sel (fun d => σ (v d)) d = σ (R.sel v d) := by
  by_cases h : R.p d ≠ ⊥ ∧ R.p d ≠ ⊤
  · rw [R.sel_of_proper h, R.sel_of_proper h, cut_map hσ hN, hσ.mono.map_min, map_comm hσ hN _ (R.poff_lt d h).le]
  by_cases hb : R.p d = ⊥
  · rw [R.sel_of_bot hb, R.sel_of_bot hb, hσ.bot]
  · have ht := not_not.mp fun ht => h ⟨hb, ht⟩; rw [R.sel_of_top ht, R.sel_of_top ht, cut_map hσ hN]

theorem Admissible.map {j : ℕ} (hK : (effC J j).2 ≤ K) (h1 : 1 ≤ K)
    (hbot : ∀ x, σ x = ⊥ → x = ⊥) {st : R.State j} (hst : R.Admissible st) :
    R.Admissible (mapState σ st) :=
  let hnb (x : ExtOrd) : σ x ≠ ⊥ ↔ x ≠ ⊥ := not_congr ⟨hbot x, fun h => h ▸ hσ.bot⟩
  { u_respects := FiniteOrbitEmbedding.map_respects hst.u_respects
      (fun d => d.2.2.trans ((R.effP_snd_le_effC j).trans hK)) hσ hbot
    v_respects := FiniteOrbitEmbedding.map_respects hst.v_respects (fun d => d.2.2.trans hK) hσ hbot
    face := fun a h => congrArg σ (hst.face a h)
    gate_vis := selfVis_map hσ h1 hst.gate_vis
    shadowP_vis := fun d => selfVis_map hσ h1 (hst.shadowP_vis d)
    shadowC_vis := fun d => selfVis_map hσ h1 (hst.shadowC_vis d)
    shadowP_iff := fun d => (hnb _).trans ((hst.shadowP_iff d).trans (hnb _).symm)
    shadowC_iff := fun d => (hnb _).trans ((hst.shadowC_iff d).trans (hnb _).symm)
    support := fun hg hc => let ⟨href, hsupp⟩ := hst.support ((hnb _).mp hg) ((hnb _).mp hc)
      ⟨fun i => (hnb _).mpr (href i), fun d => (hnb _).trans (hsupp d)⟩
    relation := fun hj hg hc d => by
      have hN : N ≤ K := (le_min hj R.N_le).trans hK
      have h := hst.relation hj ((hnb _).mp hg) ((hnb _).mp hc) d
      change min (σ (st.u d)) (R.cut (fun e => σ (R.lowC hj st.v e))) = R.sel (fun e => σ (R.lowC hj st.v e)) d.1
      rw [cut_map hσ hN, sel_map hσ hN, ← hσ.mono.map_min, h] }

theorem Synchronized.map (hK : 1 ≤ K) {j : ℕ} {st : R.State j} (hs : Synchronized st) :
    Synchronized (mapState σ st) := fun f => by
  rw [sourceProfile_map σ, ← map_comm hσ hK _ le_rfl, ← hs f]; cases f <;> rfl

end Map

noncomputable def State.inventory {j : ℕ} (st : R.State j) : Finset Ordinal.{0} :=
  PairedSlotEncoding.values st.sourceProfile

noncomputable def State.encoder {j : ℕ} (st : R.State j) : ExtOrd → ExtOrd :=
  PairedSlotIncoming.encoder j st.inventory

theorem State.encoder_witness {j : ℕ} (st : R.State j) : Witness (gTop j) st.encoder :=
  PairedSlotIncoming.encoder_witness j st.inventory

theorem State.encoder_reflects_bottom {j : ℕ} (st : R.State j) (x : ExtOrd) (h : st.encoder x = ⊥) :
    x = ⊥ := PairedSlotIncoming.encoder_reflects_bottom j st.inventory x h

noncomputable def normalizeState {j : ℕ} (st : R.State j) : R.State j := mapState st.encoder st

theorem sourceProfile_normalizeState {j : ℕ} (st : R.State j) (f : Field P C) :
    (normalizeState st).sourceProfile f = PairedSlotEncoding.normalize j st.sourceProfile f := by
  rw [normalizeState, sourceProfile_map]; exact PairedSlotIncoming.encoder_profile j st.sourceProfile f

theorem normalizeState_admissible {j : ℕ} (hj : 1 ≤ j) {st : R.State j} (hst : R.Admissible st) :
    R.Admissible (normalizeState st) :=
  hst.map st.encoder_witness (min_le_left j J) hj st.encoder_reflects_bottom

theorem normalizeState_synchronized {j : ℕ} (hj : 1 ≤ j) {st : R.State j} (hs : Synchronized st) :
    Synchronized (normalizeState st) := hs.map st.encoder_witness hj

/-! ## Capped readback, release shifter, and retarget shifter -/

theorem capped_readback {j : ℕ} (hj : N ≤ j) {st : R.State j} (hst : R.Admissible st)
    {Kσ : ℕ} (hK : N ≤ Kσ) {σ : ExtOrd → ExtOrd} (hσ : Witness (gTop Kσ) σ)
    {m : ExtOrd} (hm : R.vact R.cap ≤ m) {u : P.scheme.below (effP nP j) → ExtOrd}
    (hu : ∀ d, σ (st.u d) = min (u d) m)
    (hcap : σ (st.v (R.capC hj)) = R.vact R.cap)
    (href : ∀ i, σ (st.v (CellScheme.below.mono (R.capLe hj) (R.lowRef i))) = R.vact (R.ref i))
    (hg : st.gate ≠ ⊥) (d : P.scheme.below (effP nP j)) :
    min (u d) (R.cut R.vactL) = min (R.p d.1) (R.cut R.vactL) := by
  have hvcap : st.v (R.capC hj) ≠ ⊥ := fun hz => (ne_bot_of_gt R.cap_pos) (by rw [← hcap, hz, hσ.bot])
  have h := congrArg σ (hst.relation hj hg hvcap d)
  rw [hσ.mono.map_min, hu, ← cut_map hσ hK, cut_congr (v₁ := fun e => σ (R.lowC hj st.v e)) (v₂ := R.vactL) hcap href, ← sel_map hσ hK,
    sel_congr (v₁ := fun e => σ (R.lowC hj st.v e)) (v₂ := R.vactL) hcap href, sel_actual] at h
  rwa [min_assoc, min_eq_right ((cut_actual_lt_cap (R := R)).le.trans hm)] at h

namespace LowRef

noncomputable def releaseShifter (τ : ExtOrd → ExtOrd) (h γ : ExtOrd) (x : ExtOrd) : ExtOrd :=
  if x ≤ h then min (τ x) γ else τ x

theorem releaseShifter_of_le {τ : ExtOrd → ExtOrd} {h γ x : ExtOrd} (hx : x ≤ h) :
    releaseShifter τ h γ x = min (τ x) γ := by unfold releaseShifter; rw [ite_eq_left hx]

theorem releaseShifter_of_lt {τ : ExtOrd → ExtOrd} {h γ x : ExtOrd} (hx : h < x) :
    releaseShifter τ h γ x = τ x := by unfold releaseShifter; rw [ite_eq_right (not_le.mpr hx)]

theorem releaseShifter_eq_bot_iff {τ : ExtOrd → ExtOrd} {h γ : ExtOrd} (hγ : γ ≠ ⊥) (x : ExtOrd) :
    releaseShifter τ h γ x = ⊥ ↔ τ x = ⊥ := by
  unfold releaseShifter; split_ifs; exacts [by simp [hγ], Iff.rfl]

theorem releaseShifter_witness {K : ℕ} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop K) τ) {h γ : ExtOrd}
    (hh : SelfVis K h) (hγ : SelfVis K γ) (hγpos : γ ≠ ⊥) :
    Witness (gTop K) (releaseShifter τ h γ) where
  anti := hτ.anti
  vis := hτ.vis
  bot := by rw [releaseShifter_of_le bot_le, hτ.bot, min_bot_left]
  mono x y hxy := by
    by_cases hy : y ≤ h
    · rw [releaseShifter_of_le (hxy.trans hy), releaseShifter_of_le hy]; exact min_le_min_right _ (hτ.mono hxy)
    · rw [releaseShifter_of_lt (not_le.mp hy)]
      exact (by unfold releaseShifter; split_ifs; exacts [min_le_left _ _, le_rfl] : releaseShifter τ h γ x ≤ τ x).trans (hτ.mono hxy)
  clause5 x kk hle i hi := by
    by_cases hkk : kk ≤ K
    · have h1 := hτ.clause5 x kk (by rw [gTop_of_le hkk]; exact le_top) i hi
      by_cases hx : x ≤ h
      · rw [releaseShifter_of_le hx, releaseShifter_of_le (evr_le_of_le_selfVis hh hkk hi hx), h1, evr_min_of_selfVis hγ hkk hi]
      · rw [releaseShifter_of_lt (not_le.mp hx), releaseShifter_of_lt (lt_evr_of_selfVis_lt (hh.mono hkk) (not_le.mp hx)), h1]
    · rw [gTop_of_gt (not_le.mp hkk), le_bot_iff] at hle
      have hx := (releaseShifter_eq_bot_iff hγpos x).mp hle
      rw [hle, extVisibilityReplace_bot, releaseShifter_eq_bot_iff hγpos,
        hτ.clause5 x kk (by rw [gTop_of_gt (not_le.mp hkk), hx]) i hi, hx, extVisibilityReplace_bot]

end LowRef

noncomputable def retargetShifter (τ : ExtOrd → ExtOrd) (a η : ExtOrd) (x : ExtOrd) : ExtOrd :=
  if τ x = ⊥ then ⊥ else if x ≤ a then τ x else η

theorem retargetShifter_of_bot {τ : ExtOrd → ExtOrd} {a η x : ExtOrd} (h : τ x = ⊥) :
    retargetShifter τ a η x = ⊥ := by unfold retargetShifter; rw [ite_eq_left h]

theorem retargetShifter_of_le {τ : ExtOrd → ExtOrd} {a η x : ExtOrd} (hx : x ≤ a) :
    retargetShifter τ a η x = τ x := by
  unfold retargetShifter; by_cases h : τ x = ⊥; exacts [by rw [ite_eq_left h, h], by rw [ite_eq_right h, ite_eq_left hx]]

theorem retargetShifter_of_lt {τ : ExtOrd → ExtOrd} {a η x : ExtOrd} (h : τ x ≠ ⊥) (hx : a < x) :
    retargetShifter τ a η x = η := by unfold retargetShifter; rw [ite_eq_right h, ite_eq_right (not_le.mpr hx)]

theorem retargetShifter_witness {k : ℕ} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop k) τ)
    {a b η : ExtOrd} (ha : SelfVis k a) (hτa : τ a ≤ b) (hbη : b ≤ η) (hη : SelfVis k η)
    (hηpos : ⊥ < η) : Witness (gTop k) (retargetShifter τ a η) where
  anti := hτ.anti
  vis := hτ.vis
  bot := retargetShifter_of_bot hτ.bot
  mono x y hxy := by
    by_cases hx : τ x = ⊥
    · rw [retargetShifter_of_bot hx]; exact bot_le
    have hy : τ y ≠ ⊥ := fun hy => hx (le_bot_iff.mp (hy ▸ hτ.mono hxy))
    by_cases hya : y ≤ a
    · rw [retargetShifter_of_le (hxy.trans hya), retargetShifter_of_le hya]; exact hτ.mono hxy
    · rw [retargetShifter_of_lt hy (not_le.mp hya)]
      by_cases hxa : x ≤ a
      · rw [retargetShifter_of_le hxa]; exact (hτ.mono hxa).trans (hτa.trans hbη)
      · rw [retargetShifter_of_lt hx (not_le.mp hxa)]
  clause5 x kk hle i hi := by
    by_cases hkk : kk ≤ k
    · have h1 := hτ.clause5 x kk (by rw [gTop_of_le hkk]; exact le_top) i hi
      by_cases hx : τ x = ⊥
      · rw [retargetShifter_of_bot hx, retargetShifter_of_bot (by rw [h1, hx, extVisibilityReplace_bot]), extVisibilityReplace_bot]
      · by_cases hxa : x ≤ a
        · rw [retargetShifter_of_le hxa, retargetShifter_of_le (evr_le_of_le_selfVis ha hkk hi hxa), h1]
        · rw [retargetShifter_of_lt hx (not_le.mp hxa),
            retargetShifter_of_lt (h1 ▸ extVisibilityReplace_ne_bot hx _ _) (lt_evr_of_selfVis_lt (ha.mono hkk) (not_le.mp hxa)),
            evr_eq_self_of_selfVis (hη.mono hkk) i]
    · rw [gTop_of_gt (not_le.mp hkk), le_bot_iff] at hle
      have hx : τ x = ⊥ := by
        by_contra hx; unfold retargetShifter at hle; rw [ite_eq_right hx] at hle
        split_ifs at hle; exacts [hx hle, absurd hle (ne_bot_of_gt hηpos)]
      rw [hle, retargetShifter_of_bot (by rw [hτ.clause5 x kk (by rw [gTop_of_gt (not_le.mp hkk), hx]) i hi, hx, extVisibilityReplace_bot]),
        extVisibilityReplace_bot]

/-! ## Ordinary catalogue and scalar repair package -/

noncomputable section

private def zeroState (R : Ref I nP N J P C) (j : ℕ) : R.State j where
  u _ := ⊥; v _ := ⊥; gate := ⊥; shadowP _ := ⊥; shadowC _ := ⊥

private theorem zeroState_admissible (j : ℕ) : R.Admissible (zeroState R j) where
  u_respects := RespectsSemanticsBelow.bot _ _
  v_respects := RespectsSemanticsBelow.bot _ _
  face _ _ := rfl
  gate_vis := extVisibilityReplace_bot _ _
  shadowP_vis _ := extVisibilityReplace_bot _ _
  shadowC_vis _ := extVisibilityReplace_bot _ _
  shadowP_iff _ := Iff.rfl
  shadowC_iff _ := Iff.rfl
  support hg := absurd rfl hg
  relation _ hg := absurd rfl hg

variable (R) in
def Admitted (a : Field P C → ExtOrd) : Prop :=
  ∃ st : R.State N, R.Admissible st ∧ Synchronized st ∧ SelfVis N st.gate ∧ st.sourceProfile = a

theorem one_le_N (R : Ref I nP N J P C) : 1 ≤ N := by have := R.arity_lt; omega

theorem Admitted.normalize {a : Field P C → ExtOrd} (h : R.Admitted a) :
    R.Admitted (PairedSlotEncoding.normalize N a) := by
  obtain ⟨st, hst, hs, hg, rfl⟩ := h
  exact ⟨normalizeState st, normalizeState_admissible R.one_le_N hst,
    normalizeState_synchronized R.one_le_N hs, selfVis_map st.encoder_witness le_rfl hg,
    funext (sourceProfile_normalizeState st)⟩

theorem Admitted.cap {a : Field P C → ExtOrd} (h : R.Admitted a) {β : ExtOrd}
    (hβ : SelfVis N β) (hβbot : β ≠ ⊥) : R.Admitted (fun f => min (a f) β) := by
  obtain ⟨st, hst, hs, hg, rfl⟩ := h
  exact ⟨mapState (fun x => min x β) st,
    hst.map (capWitness hβ hβbot) (min_le_left _ _) R.one_le_N (capWitness_reflects_bottom hβbot),
    hs.map (capWitness hβ hβbot) R.one_le_N, selfVis_map (capWitness hβ hβbot) le_rfl hg,
    funext (sourceProfile_map _ st)⟩

variable (R) in
theorem Admitted.zero : R.Admitted (fun _ => ⊥) :=
  have hsp (f : Field P C) : (zeroState R N).sourceProfile f = ⊥ := by
    by_cases hf : f.grade ≤ N
    · rw [State.sourceProfile_of_present _ hf]; cases f <;> rfl
    · rw [State.sourceProfile_of_future _ hf]; cases f <;> rfl
  ⟨zeroState R N, zeroState_admissible N, fun f => by rw [hsp, extVisibilityReplace_bot]; cases f <;> rfl,
    extVisibilityReplace_bot _ _, funext hsp⟩

theorem Admitted.private_repair {a : Field P C → ExtOrd} (h : R.Admitted a)
    {v₁ : C.scheme.below (effC J N) → ExtOrd} (hv₁ : RespectsSemanticsBelow C.rows (effC J N) v₁)
    {γ : ExtOrd} (hγ : SelfVis N γ) (hγbot : γ ≠ ⊥)
    (hagree : ∀ d, min (v₁ d) γ = min (a (.priv d.1)) γ) :
    ∃ b : Field P C → ExtOrd, R.Admitted b ∧
      (∀ d : C.scheme.below (effC J N), b (.priv d.1) = v₁ d) ∧
      ∀ f, min (b f) γ = min (a f) γ := by
  obtain ⟨st, hst, hs, hg, rfl⟩ := h
  have hγ' : SelfVis (effC J N).2 γ := selfVis_mono hγ (min_le_left _ _)
  have hagree' : ∀ d, min (v₁ d) γ = min (st.v d) γ := fun d => by
    rw [hagree d, st.sourceProfile_of_present (f := .priv d.1) ((present_priv_iff N d.1).mp d.2)]; rfl
  obtain ⟨st₁, hst₁, hv, hu, hrec, hlit⟩ := R.exists_private_lift hst hv₁ hγ' hagree'
  obtain ⟨hgate, -, -⟩ := hlit hγbot
  have hrec' := resync_capReceipts (R := R) hs hγ' hu (fun d => by rw [hv]; exact hagree' d) hrec
  refine ⟨(resync st₁).sourceProfile,
    ⟨resync st₁, hst₁.resync, resync_synchronized hst₁, by change SelfVis N st₁.gate; rwa [hgate], rfl⟩,
    fun d => by
      rw [State.sourceProfile_of_present _ ((present_priv_iff N d.1).mp d.2)]
      change st₁.v ⟨d.1, _⟩ = v₁ d; rw [hv]; exact congrArg v₁ (Subtype.ext rfl),
    fun f => by
      by_cases hf : f.grade ≤ N
      · rw [State.sourceProfile_of_present _ hf, State.sourceProfile_of_present _ hf]
        cases f with
        | req d => exact hu _
        | priv d => change min (st₁.v _) γ = min (st.v _) γ; rw [hv]; exact hagree' _
        | gate => change min st₁.gate γ = min st.gate γ; rw [hgate]
      · rw [State.sourceProfile_of_future _ hf, State.sourceProfile_of_future _ hf]
        cases f with
        | req d => exact hrec'.2.1 d
        | priv d => exact hrec'.2.2 d
        | gate => exact hrec'.1⟩

theorem Admitted.exists_terminal {a : Field P C → ExtOrd} (h : R.Admitted a) (hh : Ordinal.{0}) :
    ∃ b₀ : Field P C → ExtOrd, R.Admitted b₀ ∧ (∀ f, b₀ f ≠ ⊤) ∧
      (∀ f, min (b₀ f) (ofOrd hh) = min (a f) (ofOrd hh)) ∧ (∀ f, a f ≠ ⊤ → b₀ f = a f) ∧
      R.Admitted (PairedSlotEncoding.normalize N b₀) ∧
      PairedSlotEncoding.normalize N b₀ ∈ CanonicalPairedProfiles.inventory (Field P C) N ∧
      ∃ δ : ExtOrd → ExtOrd, Witness (gTop N) δ ∧
        ∀ f, δ (PairedSlotEncoding.normalize N b₀ f) = a f := by
  obtain ⟨β, hβvis, hβbot, hproper, hpre, hlit, δ, hδ, hread, -⟩ := exists_terminal_block_decoder a N hh
  have hcap := h.cap hβvis hβbot
  exact ⟨_, hcap, hproper, fun f => (hpre f).symm, hlit, hcap.normalize,
    CanonicalPairedProfiles.normalize_mem_inventory _ _ hproper, δ, hδ, hread⟩

variable (R) in
def Catalogue : Set (Field P C → ExtOrd) :=
  {a | a ∈ CanonicalPairedProfiles.inventory (Field P C) N ∧ R.Admitted a}

variable (R) in
theorem catalogue_finite : (R.Catalogue).Finite :=
  (CanonicalPairedProfiles.inventory_finite (Field P C) N).subset fun _ h => h.1

theorem Admitted.normalize_mem_catalogue {a : Field P C → ExtOrd} (h : R.Admitted a)
    (hproper : ∀ f, a f ≠ ⊤) : PairedSlotEncoding.normalize N a ∈ R.Catalogue :=
  ⟨CanonicalPairedProfiles.normalize_mem_inventory _ _ hproper, h.normalize⟩

theorem fix_sourceGrid {κ : ExtOrd → ExtOrd} (hbot : κ ⊥ = ⊥) {B : ℕ}
    (hfix : ∀ b < B, κ (CanonicalPairedInverse.grid N b) = CanonicalPairedInverse.grid N b)
    (n : ℕ) : ∀ z ∈ PairedSlotComparison.sourceGrid N n, z < CanonicalPairedInverse.grid N B →
      κ z = z := by
  classical
  intro z hz hlt
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hbot
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
    exact hfix b (lt_of_not_ge fun hle => not_le.mpr hlt
      (ofOrd_le_ofOrd.mpr (add_le_add_left (omul_le_omul hle) _)))

theorem positive_cap_repair {a : Field P C → ExtOrd} (ha : a ∈ R.Catalogue)
    {v₁ : C.scheme.below (effC J N) → ExtOrd} (hv₁ : RespectsSemanticsBelow C.rows (effC J N) v₁)
    (hv₁p : ∀ d, v₁ d ≠ ⊤) {B : ℕ}
    (hagree : ∀ d, min (v₁ d) (CanonicalPairedInverse.grid N B) =
      min (a (.priv d.1)) (CanonicalPairedInverse.grid N B)) :
    ∃ b₀ : Field P C → ExtOrd, R.Admitted b₀ ∧ (∀ f, b₀ f ≠ ⊤) ∧
      (∀ d : C.scheme.below (effC J N), b₀ (.priv d.1) = v₁ d) ∧
      (∀ f, min (b₀ f) (CanonicalPairedInverse.grid N B) =
        min (a f) (CanonicalPairedInverse.grid N B)) ∧
      PairedSlotEncoding.normalize N b₀ ∈ R.Catalogue ∧
      (∀ f, min (PairedSlotEncoding.normalize N b₀ f) (CanonicalPairedInverse.grid N B) =
        min (a f) (CanonicalPairedInverse.grid N B)) ∧
      ∃ κ : ExtOrd → ExtOrd, Witness (gTop N) κ ∧
        (∀ f, κ (PairedSlotEncoding.normalize N b₀ f) = b₀ f) ∧
        (∀ b < B, κ (CanonicalPairedInverse.grid N b) = CanonicalPairedInverse.grid N b) ∧
        CanonicalPairedInverse.grid N B ≤ κ (CanonicalPairedInverse.grid N B) ∧
        ∀ f, a f < CanonicalPairedInverse.grid N B → ∀ k ≤ N, ∀ i ≤ k,
          κ (extVisibilityReplace (a f) k i) = extVisibilityReplace (a f) k i := by
  obtain ⟨hinv, hadm⟩ := ha
  obtain ⟨b₁, hb₁, hpriv₁, hrec₁⟩ := hadm.private_repair hv₁ (CanonicalPairedInverse.grid_visible N B) (ofOrd_ne_bot _) hagree
  obtain ⟨b₀, hb₀, hprop, hpre, hlit, -, -, -⟩ := hb₁.exists_terminal (Ordinal.omega0 * B + N)
  have hpre' (f : Field P C) := (hpre f).trans (hrec₁ f)
  have hag (f : Field P C) := (hpre' f).symm
  exact ⟨b₀, hb₀, hprop, fun d => by rw [hlit _ (hpriv₁ d ▸ hv₁p d), hpriv₁ d], hpre',
    hb₀.normalize_mem_catalogue hprop, CanonicalPairedProfiles.normalize_cap (Field P C) N hinv hag,
    CanonicalPairedInverse.exists_supported_inverse hinv hprop hag⟩

theorem bottom_supply {v₁ : C.scheme.below (effC J N) → ExtOrd}
    (hv₁ : RespectsSemanticsBelow C.rows (effC J N) v₁) :
    ∃ a : Field P C → ExtOrd, R.Admitted a ∧
      (∀ d : C.scheme.below (effC J N), a (.priv d.1) = v₁ d) ∧ a .gate = ⊥ ∧
      ∃ b₀ : Field P C → ExtOrd, R.Admitted b₀ ∧ (∀ f, b₀ f ≠ ⊤) ∧
        PairedSlotEncoding.normalize N b₀ ∈ R.Catalogue ∧
        ∃ δ : ExtOrd → ExtOrd, Witness (gTop N) δ ∧
          ∀ f, δ (PairedSlotEncoding.normalize N b₀ f) = a f := by
  obtain ⟨st₁, hst₁, hv, -, -, -⟩ := R.exists_private_lift (zeroState_admissible N) hv₁
    (selfVis_bot _) (fun _ => by simp only [min_bot_right])
  let st₂ : R.State N := { resync st₁ with gate := ⊥ }
  have hadm₂ : R.Admissible st₂ :=
    { hst₁.resync with
      gate_vis := extVisibilityReplace_bot _ _
      support := fun hg => absurd rfl hg
      relation := fun _ hg => absurd rfl hg }
  have hadm : R.Admitted st₂.sourceProfile :=
    ⟨st₂, hadm₂,
      fun f => by
        cases f with
        | gate =>
          change (⊥ : ExtOrd) = extVisibilityReplace (st₂.sourceProfile .gate) 1 1
          rw [State.sourceProfile_of_present _ R.one_le_N]; rfl
        | req d => exact resync_synchronized hst₁ (.req d)
        | priv d => exact resync_synchronized hst₁ (.priv d),
      extVisibilityReplace_bot _ _, rfl⟩
  obtain ⟨b₀, hb₀, hprop, -, -, hnorm, hmem, δ, hδ, hread⟩ := hadm.exists_terminal 0
  exact ⟨st₂.sourceProfile, hadm, fun d => by
      rw [State.sourceProfile_of_present _ ((present_priv_iff N d.1).mp d.2)]
      change st₁.v ⟨d.1, _⟩ = v₁ d; rw [hv]; exact congrArg v₁ (Subtype.ext rfl),
    by rw [State.sourceProfile_of_present _ (show (Field.gate : Field P C).grade ≤ N from R.one_le_N)]; rfl,
    b₀, hb₀, hprop, ⟨hmem, hnorm⟩, δ, hδ, hread⟩

end
end Ref
end CappedDonor
end VaughtConjecture.Knight
