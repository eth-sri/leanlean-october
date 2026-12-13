/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ReceivingCutDecoder
public import VaughtConjecture.Knight.RelativeLadderAmbient
public import VaughtConjecture.Knight.AlignedCutEncoding
public import VaughtConjecture.Knight.CanonicalPairedProfiles

/-! # Literal lower readback by a cap-preserving rank table

The low rank segment retains the actual ambient chart. The high segment is
the finite maximum of the prescribed values already encountered. Distinct
prescriptions and literal top are retained without synchronizing physical
sections with raw receiving fields.
-/

@[expose] public section

namespace VaughtConjecture.Knight.ReceivingRankLift
open Transform Value ExtOrd SharpWitnessComposition FullRowLifting
open LadderScalarRendering
noncomputable section

/-- Every occupied rank has an actual field representative. -/
theorem exists_field_rank {X : Type*} [Fintype X] (a : X → ExtOrd) {i : ℕ}
    (hi : 0 < i) (hic : i ≤ (values a).card) : ∃ f, fieldRank a f = i := by
  classical
  let S := values a
  have he : S.image (rank S) = Finset.Icc 1 S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨rank_pos hx, rank_le_card _ _⟩
    · have hinj : Set.InjOn (rank S) S := by
        intro x hx y hy hxy
        rcases lt_trichotomy x y with h | h | h
        · exact ((rank_strict hy h).ne hxy).elim
        · exact h
        · exact ((rank_strict hx h).ne hxy.symm).elim
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
  have hm : i ∈ S.image (rank S) := by rw [he]; exact Finset.mem_Icc.mpr ⟨hi, hic⟩
  obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hm
  obtain ⟨_, f, hf⟩ := mem_values.mp hx
  exact ⟨f, by change rank S (a f) = i; rw [hf]; exact hxi⟩

open Classical in
def table {X : Type*} [Fintype X] (r : X → ℕ) (p : X → ExtOrd)
    (f : ℕ → ExtOrd) (k : ℕ) (γ : ExtOrd) (i : ℕ) : ExtOrd :=
  if i < k then f i else max γ ((Finset.univ.filter (fun d => r d ≤ i)).sup p)

/-- Ordered private requirements have a literal extension of the frozen rank
prefix. Every high rank stays above the original cap. -/
theorem exists_table {X : Type*} [Finite X] (a b : X → ℕ) (p : X → ExtOrd)
    (f : ℕ → ExtOrd) {k : ℕ} {γ : ExtOrd}
    (hk : 0 < k) (hf : Monotone f) (h0 : f 0 = ⊥)
    (hfv : ∀ i, SelfVis 1 (f i)) (hpv : ∀ d, SelfVis 1 (p d)) (hγ : SelfVis 1 γ)
    (hlow : ∀ i, i < k → f i < γ) (hreach : γ ≤ f k)
    (hprefix : ∀ d, min (a d) k = min (b d) k)
    (hag : ∀ d, min (f (a d)) γ = min (p d) γ)
    (horder : ∀ d e, b d ≤ b e → p d ≤ p e) :
    ∃ g, Monotone g ∧ g 0 = ⊥ ∧ (∀ i, SelfVis 1 (g i)) ∧
      (∀ i, i < k → g i = f i) ∧ γ ≤ g k ∧ ∀ d, g (b d) = p d := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let g := table b p f k γ
  have glow (i) (hi : i < k) : g i = f i := ite_eq_left hi
  have ghigh (i) (hi : k ≤ i) :
      g i = max γ ((Finset.univ.filter (fun d => b d ≤ i)).sup p) := ite_eq_right (not_lt.mpr hi)
  have gh (i) (hi : k ≤ i) : γ ≤ g i := by rw [ghigh i hi]; exact le_max_left _ _
  refine ⟨g, ?_, (glow 0 hk).trans h0, ?_, glow, gh k le_rfl, ?_⟩
  · intro i j hij
    by_cases hj : j < k
    · rw [glow i (hij.trans_lt hj), glow j hj]; exact hf hij
    · by_cases hi : i < k
      · rw [glow i hi]; exact (hlow i hi).le.trans (gh j (not_lt.mp hj))
      · rw [ghigh i (not_lt.mp hi), ghigh j (not_lt.mp hj)]
        apply max_le_max_left
        apply Finset.sup_le
        intro d hd
        exact Finset.le_sup (f := p) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.trans hij⟩)
  · intro i
    by_cases hi : i < k
    · rw [glow i hi]; exact hfv i
    · rw [ghigh i (not_lt.mp hi)]
      apply selfVis_max hγ
      exact Finset.sup_induction (selfVis_bot 1) (fun _ ha _ hb => selfVis_max ha hb)
        (fun d _ => hpv d)
  · intro d
    by_cases hd : b d < k
    · have he : a d = b d := by have := hprefix d; omega
      rw [glow _ hd]
      exact PairedSlotEncoding.eq_of_cap_eq_lt (he ▸ hag d) (hlow _ hd)
    · have ha : k ≤ a d := by have := hprefix d; omega
      have hpd : γ ≤ p d := by
        apply min_eq_right_iff.mp
        exact (hag d).symm.trans (min_eq_right (hreach.trans (hf ha)))
      rw [ghigh _ (not_lt.mp hd)]
      apply le_antisymm
      · exact max_le hpd (Finset.sup_le (fun e he => horder e d (Finset.mem_filter.mp he).2))
      · exact (Finset.le_sup (s := Finset.univ.filter (fun e => b e ≤ b d)) (f := p)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ d, le_rfl⟩)).trans
          (le_max_right _ _)

/-- A bounded grade-one map reads every actual rung, including the long tip.
Lawfulness of its physical image is subsequently obtained by positive-cap
transport, not by claiming arbitrary faithful composition. -/
theorem exists_rank_decoder (H : ℕ) (g : ℕ → ExtOrd) (hg : Monotone g)
    (h0 : g 0 = ⊥) (hv : ∀ i, SelfVis 1 (g i)) :
    ∃ τ, BoundedMap 1 τ ∧ ∀ i, i ≤ H → τ (SupportLadderRows.source H i) = g i := by
  let s : Fin (H + 1) → ExtOrd := fun i => SupportLadderRows.source H i
  let v : Fin (H + 1) → ExtOrd := fun i => g i
  have ho : ∀ i j, s i ≤ s j → v i ≤ v j := by
    intro i j h
    have hh := (SupportLadderRows.source_le_iff H i j).mp h
    rw [min_eq_left (by omega : i.val ≤ H), min_eq_left (by omega : j.val ≤ H)] at hh
    exact hg hh
  have hz : ∀ i, s i = ⊥ → v i = ⊥ := by
    intro i h
    have hh := (SupportLadderRows.source_bot_iff H i).mp h
    rw [min_eq_left (by omega : i.val ≤ H)] at hh
    exact (congrArg g hh).trans h0
  refine ⟨orderInterpolate s v,
    orderInterpolate_bounded (fun i => SupportLadderRows.source_visible _ _) (fun i => hv i), ?_⟩
  intro i hi
  exact orderInterpolate_read ho hz ⟨i, by omega⟩

open CanonicalPairedInverse RelativeLadderLayer in
/-- A positive visible canonical grade-one field is an actual grid endpoint. -/
theorem grid_one_of_inventory {X : Type*} [Fintype X] {a : X → ExtOrd}
    (hinv : a ∈ CanonicalPairedProfiles.inventory X 1) (hvis : ∀ x, SelfVis 1 (a x))
    (x : X) (hx : a x ≠ ⊥) : ∃ B, grid 1 B = a x := by
  rcases ExtOrd.mem_codedAlphabet_iff.mp (CanonicalPairedProfiles.inventory_coded _ _ hinv x)
    with hz | ⟨b, i, _, _, he⟩
  · exact (hx hz).elim
  have hv := hvis x; have hs := CanonicalPairedProfiles.inventory_short _ _ hinv x
  rw [he, selfVis_ofOrd_iff] at hv; rw [he] at hs
  simp only [Short, ofOrd_ne_bot, ofOrd_ne_top, false_or, ofOrd_inj] at hs
  obtain ⟨_, rfl, hs⟩ := hs
  have hf : finitePart (Ordinal.omega0 * b + i) = i := by
    simpa only [limitPart_omega0_mul] using finitePart_limitPart_add_nat (Ordinal.omega0 * b) i
  rw [hf] at hv hs; have hi : i = 1 := le_antisymm hs hv; subst hi; exact ⟨b, he.symm⟩

open CanonicalPairedInverse RelativeLadderLayer in
/-- Unified positive-cap active rank-table lift on any `RelativeLadderLayer`. -/
theorem exists_ladder_positive_lift {ι ι' X Q : Type*} [DecidableEq ι] [DecidableEq ι']
    [Fintype X] [Fintype Q] {A : Finset ι} {A' : Finset ι'}
    (D : CellScheme A) (sem : Semantics D) (hA : 0 < A.card)
    (field : Cell D → X) (fields : Q → X → ExtOrd) (hproper : ∀ d, D.scope d ≠ A)
    (seed : Q)
    (hinv : ∀ a : Q, fields a ∈ CanonicalPairedProfiles.inventory X 1)
    (hvis : ∀ a : Q, ∀ x, SelfVis 1 (fields a x))
    (hboundary : ∀ a : Q, RespectsSemanticsBelow sem (A, 1) (fun d => fields a (field d.1)))
    {O : CellScheme A'} (semO : Semantics O) {J : Finset ι' × ℕ} (hJ : J.2 ≤ 1)
    (incl : O.below J → D.below (A, 1)) (pick : Cell O → X)
    (hfield : ∀ a : Q, ∀ d : O.below J, fields a (field (incl d).1) = fields a (pick d.1))
    (hslawful : ∀ a : Q, RespectsSemanticsBelow semO J (fun d => fields a (pick d.1)))
    (hrepair : ∀ (a : Q) (B : ℕ) (p' : O.below J → ExtOrd),
      RespectsSemanticsBelow semO J p' →
      (∀ d, min (p' d) (grid 1 B) = min (fields a (pick d.1)) (grid 1 B)) →
      ∃ (b : Q) (dec : ExtOrd → ExtOrd), Witness (gTop 1) dec ∧
        (∀ d, dec (fields b (pick d.1)) = p' d) ∧
        ∀ f, min (fields a f) (grid 1 B) = min (fields b f) (grid 1 B))
    {p : O.below J → ExtOrd}
    {q : (carrier D hA (X := X) (Q := Q)).below (A, 1) → ExtOrd}
    (hp : RespectsSemanticsBelow semO J p)
    (hq : RespectsSemanticsBelow (rows D sem hA field fields hproper) (A, 1) q)
    {γ : ExtOrd} (hγ : SelfVis 1 γ) (hpos : ⊥ < γ)
    (hag : ∀ d, min (q ⟨old D hA (incl d).1, by rw [old_index]; exact (incl d).2⟩) γ = min (p d) γ) :
    ∃ w : (carrier D hA (X := X) (Q := Q)).below (A, 1) → ExtOrd,
      RespectsSemanticsBelow (rows D sem hA field fields hproper) (A, 1) w ∧
      (∀ d, w ⟨old D hA (incl d).1, by rw [old_index]; exact (incl d).2⟩ = p d) ∧
      ∀ d, min (w d) γ = min (q d) γ := by
  classical
  let : Fintype (O.below J) := Fintype.ofFinite _
  by_cases hsmall : ∀ d, p d ≤ γ
  · exact ⟨fun d => min (q d) γ, hq.cap hγ,
      fun d => (hag d).trans (min_eq_left (hsmall d)), fun _ => by rw [min_assoc, min_self]⟩
  obtain ⟨c, hact0⟩ := not_forall.mp hsmall
  have hactive : γ < p c := not_le.mp hact0
  let H := rungs (X := X)
  let src (a : Q) (d : Cell (carrier D hA (X := X) (Q := Q))) : ExtOrd :=
    image D hA field fields a (SupportLadderRows.source H) d
  have hsrc_eq (a : Q) (d) : src a d = ladderRow D hA field fields (SupportLadderRows.leaf (Nat.succ_pos _) a) d := rfl
  have hsrc_face (a : Q) (d : O.below J) :
      src a (old D hA (incl d).1) = SupportLadderRows.source H (fieldRank (fields a) (pick d.1)) := by
    simp only [src, image, rankIndex_old, ranks, fieldRank, hfield a d]
  obtain ⟨a, σ, hσ, _, hread⟩ := exists_capped_leaf_chart D sem hA field fields hproper seed hq hγ
  have hpr (d : O.below J) :
      min (σ (SupportLadderRows.source H (fieldRank (fields a) (pick d.1)))) γ = min (p d) γ := by
    rw [← hsrc_face a d, hsrc_eq, hread ⟨old D hA (incl d).1, by rw [old_index]; exact (incl d).2⟩,
      min_assoc, min_self]
    exact hag d
  let v : X → ExtOrd := fun f => σ (SupportLadderRows.source H (fieldRank (fields a) f))
  have hbot (x) (hx : fields a x = ⊥) : v x = ⊥ := by
    simp only [v, fieldRank, hx, rank_bot (bot_not_values _), SupportLadderRows.source_zero, hσ.bot]
  have hact : γ ≤ v (pick c.1) := min_eq_right_iff.mp ((hpr c).trans (min_eq_right hactive.le))
  obtain ⟨f₀, hf₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun f => γ ≤ v f)) (fields a)
    ⟨pick c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩⟩
  have hfg : γ ≤ v f₀ := (Finset.mem_filter.mp hf₀).2
  obtain ⟨B, hB⟩ := grid_one_of_inventory (hinv a) (hvis a) f₀
    (fun hz => hpos.not_ge (hfg.trans_eq (hbot f₀ hz)))
  have hcut (d : X) : fields a d < grid 1 B ↔ v d < γ := by
    rw [hB]; constructor
    · intro hd; by_contra hn
      exact hd.not_ge (hmin d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hn⟩))
    · intro hd; by_contra hn
      exact hd.not_ge (hfg.trans (hσ.mono (SupportLadderRows.source_mono H
        (rank_mono (values (fields a)) (not_lt.mp hn)))))
  let s : O.below J → ExtOrd := fun d => fields a (pick d.1)
  have halign (d) (hd : γ < p d) : grid 1 B ≤ s d := not_lt.mp fun hl => by
    have hh := (hcut (pick d.1)).mp hl; have he := hpr d
    rw [min_eq_left hh.le, min_eq_right hd.le] at he; exact hh.ne he
  have hroom : grid 1 B < ofOrd (Ordinal.omega0 * (↑(B + 1) : Ordinal)) :=
    ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr (Nat.lt_succ_self B)) 1)
  let p' := AlignedCutEncoding.encode s p 1 (B + 1) (grid 1 B) γ
  have hp' : RespectsSemanticsBelow semO J p' :=
    AlignedCutEncoding.encode_respects (hslawful a) hp (fun d => d.2.2.trans hJ)
      (grid_visible 1 B) (ofOrd_ne_bot _) hγ hroom halign
  obtain ⟨b, dec, hdec, hdecread, hpref⟩ := hrepair a B p' hp' (AlignedCutEncoding.encode_cap s p hroom halign)
  obtain ⟨τ₀, hτ₀, hτ₀cut, hτ₀read⟩ := ReceivingCutDecoder.exists_chart (hvis a)
    (fun f => CappedDonor.Ref.selfVis_map hσ le_rfl (SupportLadderRows.source_visible _ _))
    (grid_visible 1 B) (ofOrd_ne_bot _) hγ
    (fun _ _ h => hσ.mono (SupportLadderRows.source_mono H (rank_mono (values (fields a)) h))) hbot hcut
  let μ := PaddedSourceDecoder.extend (RelativePrefixEncoding.inventory p γ) 1 (B + 1) τ₀ γ
  have hμ : BoundedMap 1 μ := ReceivingCutDecoder.extend_bounded _ hτ₀ hγ
  have hμread (d) : μ (p' d) = p d := AlignedCutEncoding.decode_encode s p (K := 1) hτ₀.mono hroom hτ₀cut.ge
    (fun e => by
      have hh := hτ₀read (pick e.1); change τ₀ (s e) = min (v (pick e.1)) γ at hh
      rw [hh, min_assoc, min_self]; exact hpr e) d
  have hνread (d) : μ (dec (fields b (pick d.1))) = p d := (congrArg μ (hdecread d)).trans (hμread d)
  let δ := grid 1 B; let k := next (values (fields a)) δ
  let f : ℕ → ExtOrd := fun i => σ (SupportLadderRows.source H i)
  have hf : Monotone f := hσ.mono.comp (SupportLadderRows.source_mono H)
  have hf0 : f 0 = ⊥ := by simp only [f, SupportLadderRows.source_zero, hσ.bot]
  have hfv (i) : SelfVis 1 (f i) :=
    CappedDonor.Ref.selfVis_map hσ le_rfl (SupportLadderRows.source_visible _ _)
  have hcmem : fields a (pick c.1) ∈ values (fields a) :=
    mem_values.mpr ⟨ne_of_gt ((bot_lt_iff_ne_bot.mpr (ofOrd_ne_bot _)).trans_le (halign c hactive)), _, rfl⟩
  have hkc : k ≤ (values (fields a)).card :=
    (not_lt.mp fun h => ((rank_lt_next hcmem).mp h).not_ge (halign c hactive)).trans (rank_le_card _ _)
  have hkpos : 0 < k := Nat.succ_pos _
  have hkbound : k ≤ H := hkc.trans ((values_card_le (fields a)).trans (Nat.le_succ _))
  have hab : FiniteProfileControllers.Agree (fieldRank (fields a)) (fieldRank (fields b)) k :=
    fieldRank_agreement (bot_lt_iff_ne_bot.mpr (ofOrd_ne_bot _)) hpref
  have hlow (i) (hi : i < k) : f i < γ := by
    by_cases hz : i = 0
    · rw [hz, hf0]; exact hpos
    obtain ⟨d, hd⟩ := exists_field_rank (fields a) (Nat.pos_of_ne_zero hz) (hi.le.trans hkc)
    have hdb : fields a d ≠ ⊥ := fun he => hz (hd.symm.trans (by simp only [fieldRank, he, rank_bot (bot_not_values _)]))
    have hr : fieldRank (fields a) d < next (values (fields a)) δ := hd ▸ hi
    simpa only [v, f, hd] using (hcut d).mp ((rank_lt_next (mem_values.mpr ⟨hdb, d, rfl⟩)).mp hr)
  have hreach : γ ≤ f k := by
    obtain ⟨d, hd⟩ := exists_field_rank (fields a) hkpos hkc
    refine not_lt.mp fun hl => (lt_irrefl k) ?_
    have hdb : fields a d ≠ ⊥ := fun he => by
      have hr0 : fieldRank (fields a) d = 0 := by simp only [fieldRank, he, rank_bot (bot_not_values _)]
      omega
    have hr := (rank_lt_next (mem_values.mpr ⟨hdb, d, rfl⟩)).mpr ((hcut d).mpr (by simpa only [v, f, hd] using hl))
    change fieldRank (fields a) d < k at hr; rwa [show fieldRank (fields a) d = k from hd] at hr
  have hpvis (d : O.below J) : SelfVis 1 (p d) :=
    (le_antisymm (d.2.2.trans hJ) (O.grade_pos d.1)) ▸ (hp.orderly d).symm
  have horder (d e : O.below J) (h : fieldRank (fields b) (pick d.1) ≤ fieldRank (fields b) (pick e.1)) :
      p d ≤ p e := by
    rw [← hνread d, ← hνread e]; apply hμ.mono; apply hdec.mono; refine not_lt.mp fun hh => ?_
    exact (rank_strict (mem_values.mpr ⟨ne_of_gt (bot_le.trans_lt hh), _, rfl⟩) hh).not_ge h
  obtain ⟨g, hg, hg0, hgv, hglow, hgreach, hgread⟩ := exists_table
    (fun d : O.below J => fieldRank (fields a) (pick d.1))
    (fun d : O.below J => fieldRank (fields b) (pick d.1)) p f
    hkpos hf hf0 hfv hpvis hγ hlow hreach (fun d => hab (pick d.1)) hpr horder
  obtain ⟨τ, hτ, hτread⟩ := exists_rank_decoder H g hg hg0 hgv
  have hread' (d) : σ (src a d.1) = min (q d) γ := by rw [hsrc_eq]; exact hread d
  have hcaps (d : (carrier D hA (X := X) (Q := Q)).below (A, 1)) :
      min (τ (src b d.1)) γ = min (q d) γ := by
    change min (τ (SupportLadderRows.source H (rankIndex D hA field fields b d.1))) γ = _
    rw [hτread _ (rankIndex_bound D hA field fields b d.1), ← hread' d]
    change min (g _) γ = f _
    have hc := FiniteProfileControllers.le_cut hkbound hab
    have hh := rankIndex_agreement D hA field fields a b d.1
    change min (rankIndex D hA field fields a d.1)
        (FiniteProfileControllers.cut H (fieldRank (fields a)) (fieldRank (fields b))) =
      min (rankIndex D hA field fields b d.1)
        (FiniteProfileControllers.cut H (fieldRank (fields a)) (fieldRank (fields b))) at hh
    by_cases hia : rankIndex D hA field fields a d.1 < k
    · rw [show rankIndex D hA field fields b d.1 = rankIndex D hA field fields a d.1 by omega,
        hglow _ hia, min_eq_left (hlow _ hia).le]
    · rw [min_eq_right (hgreach.trans (hg (by omega)))]
      exact le_antisymm (hreach.trans (hf (not_lt.mp hia)))
        (by change σ (src a d.1) ≤ γ; rw [hread']; exact min_le_right _ _)
  exact ⟨fun d => τ (src b d.1),
    map_respects_of_positive_cap_agreement
      (ladder_respects D sem hA field fields hproper hboundary (SupportLadderRows.leaf (Nat.succ_pos _) b))
      hq (fun d => d.2.2) hτ (ne_of_gt hpos) hcaps,
    fun d => (congrArg τ (hsrc_face b d)).trans ((hτread _ (Nat.le_succ_of_le (fieldRank_le _ _))).trans (hgread d)),
    hcaps⟩

end
end VaughtConjecture.Knight.ReceivingRankLift
