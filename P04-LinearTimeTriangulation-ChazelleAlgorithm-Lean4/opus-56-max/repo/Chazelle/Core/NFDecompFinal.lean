module

public import Chazelle.Auto
public import Chazelle.Core.NFDecompStep3

/-!
# Tree decomposition (WP-C), part 8: start, loop test and the final decomposition

* `rinv_init`: the round invariant holds for the initial state `rs0`;
* `fin_lt_iff`: the loop test `fin < R` holds iff an active component remains, and then
  `j ≤ rounds D K` (`le_rounds_of_active`);
* `lowSide_iff`: the low side of a chord in the normal form's record tree, in terms of the rooted
  tree;
* `isDecomp_final`: when no active component remains, the arrays of the state form a valid tree
  decomposition of depth `decDepth D K`.
-/

namespace Chazelle.Core.Dec

@[expose] public section

open Relation Finset

section init

variable {R K D : ℕ} {up dn ord pos prg pch isdn chOf : ℕ → ℕ}
variable (h : Rooted R K up dn ord pos prg pch)
include h

end init

section loop

variable {R K D : ℕ} {up dn ord pos prg pch isdn chOf : ℕ → ℕ}
variable (h : Rooted R K up dn ord pos prg pch)
variable {j : ℕ} {σ : RS} {gc : ℕ → Finset ℕ} {cr : ℕ → ℕ}
variable (hI : RInv R K D prg pch isdn chOf j σ gc cr)
include h hI

/-- **The loop test**: fewer than `R` finished leaves iff an active component remains. -/
theorem fin_lt_iff : σ.fin < R ↔ ∃ t, t < R ∧ IsTop pch σ.rem t ∧ σ.act t = 1 := by
  classical
  rw [hI.i9]
  constructor
  · intro hlt
    have hne : ¬ (range R ⊆ (range R).filter fun t => IsTop pch σ.rem t ∧ σ.act t ≠ 1) := by
      intro hsub
      have := Finset.card_le_card hsub
      grind
    rw [Finset.not_subset] at hne
    obtain ⟨u, hu, hnu⟩ := hne
    rw [Finset.mem_range] at hu
    obtain ⟨t, htop, htu⟩ := exists_top h (rem := σ.rem) hu
    have ht := (auto AncX.pos_le).1
    by_cases htu' : t = u
    · grind
    · refine ⟨t, ht, htop, ?_⟩
      by_contra hact
      have := (auto hI.i5 t).1
      have hmem : u ∈ sub R prg pch σ.rem t := auto (mem_sub).2
      grind
  · rintro ⟨t, ht⟩
    have := Finset.card_lt_card (show (range R).filter (fun t => IsTop pch σ.rem t ∧ σ.act t ≠ 1) ⊂ range R by
        grind)
    grind

/-- While a component is active, the round index is at most `rounds D K`. -/
theorem le_rounds_of_active {t : ℕ} (ht : t < R) (htop : IsTop pch σ.rem t) (hact : σ.act t = 1) :
    j ≤ rounds D K := by
  rcases (auto hI.i6 t).2 with hj | hj
  · omega
  · have := lt_rounds hj
    omega

end loop

/-! ## The low and high sides of a chord in the record tree -/

section sides

variable {R K : ℕ} {up dn ord pos prg pch chOf : ℕ → ℕ}
variable (h : Rooted R K up dn ord pos prg pch)
variable (hch : ∀ e, e < K → chOf e < R ∧ chOf e ≠ 0 ∧ pch (chOf e) = e)
include h hch

/-- Adjacent in the record tree through a chord other than `k`. -/
def AdjAv (K : ℕ) (up dn : ℕ → ℕ) (k r r' : ℕ) : Prop :=
  ∃ i, i < K ∧ i ≠ k ∧ (up i = r ∧ dn i = r' ∨ up i = r' ∧ dn i = r)

theorem adjAv_symm {k r r' : ℕ} (hh : AdjAv K up dn k r r') : AdjAv K up dn k r' r := by
  grind [AdjAv]

theorem rtg_adjAv_symm {k r r' : ℕ} (hh : ReflTransGen (AdjAv K up dn k) r r') :
    ReflTransGen (AdjAv K up dn k) r' r := by
  induction hh with
  | refl => grind
  | tail _ hbc ih => exact ReflTransGen.head (auto adjAv_symm) ih

theorem chOf_pch' {s : ℕ} (hs : s < R) (h0 : s ≠ 0) : chOf (pch s) = s := by
  obtain ⟨h1, h2, h3⟩ := hch (pch s) (h.pch_lt s hs h0)
  exact auto h.pch_inj

/-- A tree edge other than the parent chord of `c`. -/
theorem adjAv_of_child {k y s : ℕ} (_hk : k < K) (hs : s < R) (hs0 : s ≠ 0) (hy : prg s = y)
    (hne : s ≠ chOf k) : AdjAv K up dn k y s := by
  refine ⟨pch s, h.pch_lt s hs hs0, fun e => hne ?_, ?_⟩
  · rw [← e]; exact (auto chOf_pch').symm
  · rcases h.ends s hs hs0 with ⟨a1⟩ | ⟨a1⟩
    all_goals omega

/-- Below `a`, the tree path to `r` avoids chord `k` if it does not pass through `chOf k`. -/
theorem rtg_of_anc {k a r : ℕ} (hk : k < K) (har : AncX R prg pch rem0 a r)
    (hav : ∀ w, AncX R prg pch rem0 a w → AncX R prg pch rem0 w r → w ≠ a → w ≠ chOf k) :
    ReflTransGen (AdjAv K up dn k) a r := by
  induction har with
  | refl => grind
  | tail hay hyr ih =>
    rename_i y s
    obtain ⟨hs, hs0, hps, -⟩ := hyr
    refine (ih fun w h1 h2 h3 => hav w h1 (h2.tail ⟨hs, hs0, hps, by grind⟩) h3).tail ?_
    refine adjAv_of_child h hch hk hs hs0 hps (hav s (hay.tail ⟨hs, hs0, hps, by grind⟩) ReflTransGen.refl ?_)
    intro e
    rw [← e] at hay
    have := (AncX.pos_le h hay (hps ▸ h.prg_lt s hs hs0)).2.1
    have := h.pos_prg s hs hs0
    grind

/-- **Reachability avoiding a chord**: from `x`, the regions reachable without chord `k` are
those on the same side of `k` (inside or outside the subtree of its child endpoint). -/
theorem rtg_adjAv_iff {k x r : ℕ} (hk : k < K) (hx : x < R) :
    ReflTransGen (AdjAv K up dn k) x r ↔
      r < R ∧ (AncX R prg pch rem0 (chOf k) r ↔ AncX R prg pch rem0 (chOf k) x) := by
  constructor
  · intro hh
    induction hh with
    | refl => grind
    | tail hxy hbc ih =>
      rename_i y r'
      obtain ⟨i, hi, hik⟩ := hbc
      obtain ⟨s, hs, hs0, hsi⟩ := h.pch_surj i hi
      have hpair : (y = prg s ∧ r' = s) ∨ (y = s ∧ r' = prg s) := by
        rcases h.ends s hs hs0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> grind <;>
          omega
        all_goals omega
      have hstep : AncX R prg pch rem0 (chOf k) s ↔ AncX R prg pch rem0 (chOf k) (prg s) := by
        rw [AncX.back_iff h]
        grind
      have hpR := h.prg_lt s hs hs0
      grind
  · rintro ⟨hr, hiff⟩
    -- both on the subtree side, or both outside
    by_cases hcx : AncX R prg pch rem0 (chOf k) x
    · exact (rtg_adjAv_symm h hch ((fun v hv => auto rtg_of_anc) x hcx)).trans ((fun v hv => auto rtg_of_anc) r (hiff.2 hcx))
    · have hav : ∀ v, v < R → ¬ AncX R prg pch rem0 (chOf k) v →
          ReflTransGen (AdjAv K up dn k) 0 v := fun v hv hnv =>
        auto rtg_of_anc h hch hk (anc_root h hv)
      exact (rtg_adjAv_symm h hch (hav x hx hcx)).trans (auto hav r)

end sides

/-! ## The final decomposition -/

section final

variable {R K D : ℕ} {ord pos prg pch isdn chOf : ℕ → ℕ}

/-- The normal form with the decomposition of the state `σ`. -/
def withDec (N : NF) (K R : ℕ) (σ : RS) : NF :=
  NF.mk N.chords N.arcs N.regions N.seq
    ((List.range K).map fun k => (⟨σ.dpar k, σ.dlo k, σ.dhi k⟩ : DNode)) σ.root
    ((List.range R).map σ.lpar)

variable {N : NF} (hK : N.nChords = K) (hRR : N.nRegions = R)
variable (h : Rooted R K (fun i => (N.chord i).up) (fun i => (N.chord i).dn) ord pos prg pch)
variable (hch : ∀ e, e < K → chOf e < R ∧ chOf e ≠ 0 ∧ pch (chOf e) = e)
variable (hisdn : ∀ s, s < R → s ≠ 0 → (isdn s = 1 ↔ (N.chord (pch s)).dn = s))
variable {j : ℕ} {σ : RS} {gc : ℕ → Finset ℕ} {cr : ℕ → ℕ}
variable (hI : RInv R K D prg pch isdn chOf j σ gc cr)
variable (hna : ∀ t, t < R → IsTop pch σ.rem t → σ.act t ≠ 1)
include hK hRR h hch hisdn hI hna

theorem withDec_dnode {k : ℕ} (hk : k < K) :
    (withDec N K R σ).dnode k = ⟨σ.dpar k, σ.dlo k, σ.dhi k⟩ := by
  grind [NF.dnode, withDec]

theorem withDec_lpar {r : ℕ} (hr : r < R) : (withDec N K R σ).lpar.getD r (withDec N K R σ).root =
    σ.lpar r := by
  grind [withDec]

/-- All chords are removed and nothing is pending. -/
theorem final_cut {e : ℕ} (he : e < K) : σ.rem e = 1 ∧ σ.pend e ≠ 1 := by
  obtain ⟨c1, c2⟩ := hch e he
  obtain ⟨t, htop, htc⟩ := exists_top h (rem := σ.rem) c1
  have ht := (auto AncX.pos_le).1
  have hsing := (hI.i5 t ht htop (hna t ht htop)).1
  have hmem : chOf e ∈ sub R prg pch σ.rem t := auto (mem_sub).2
  refine ⟨by
      grind [IsTop], fun hp => ?_⟩
  obtain ⟨t', ht', htop', hact', -⟩ := auto (hI.i3 e he hp).2 0
  grind

theorem final_j : 1 ≤ j := by
  by_contra hj
  exact hna 0 h.R_pos (Or.inl rfl) ((auto hI.i7).2.1)

/-- A placed code is in range. -/
theorem valid_range {x : ℕ} (hx : ValidC R K pch σ x) :
    (x % 2 = 0 ∧ x / 2 < K) ∨ (x % 2 = 1 ∧ x / 2 < R) := by
  grind [ValidC]

theorem valid_of_range {x : ℕ} (hx : (x % 2 = 0 ∧ x / 2 < K) ∨ (x % 2 = 1 ∧ x / 2 < R)) :
    ValidC R K pch σ x := by
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩
  · grind [ValidC, final_cut]
  · have htop : IsTop pch σ.rem (x / 2) := by
      by_cases h0 : x / 2 = 0
      · exact Or.inl h0
      · right
        exact (final_cut hK hRR h hch hisdn hI hna (auto h.pch_lt)).1
    grind [ValidC]

/-- The parent code of the decomposition is `pcode` on placed codes. -/
theorem parentCode_eq {x : ℕ} (hx : ValidC R K pch σ x) :
    (withDec N K R σ).parentCode x = pcode σ x := by
  unfold NF.parentCode pcode
  rcases auto valid_range with ⟨a⟩ | ⟨a⟩
  all_goals grind [withDec_dnode, withDec_lpar]

/-- Parents of placed codes are placed codes containing them. -/
theorem up_step {x : ℕ} (hx : ValidC R K pch σ x) :
    ValidC R K pch σ (pcode σ x) ∧ compOf gc x ⊆ compOf gc (pcode σ x) := by
  rcases hx with ⟨a, b, c⟩ | ⟨a, b, c, d⟩
  · obtain ⟨-, -, -, -, -, h6⟩ := auto hI.i1
    have hp : pcode σ x = σ.dpar (x / 2) := by grind [pcode]
    rcases h6 with ⟨e1, -⟩ | ⟨p, hp', hrp, e1, -, e3⟩
    · grind [ValidC]
    · rw [hp, e1]
      have h3 : 2 * p / 2 = p := by omega
      grind [compOf, ValidC]
  · obtain ⟨-, h2⟩ := auto hI.i5
    have hp : pcode σ x = σ.lpar (x / 2) := by grind [pcode]
    rcases h2 with ⟨e1, -⟩ | ⟨p, hp', hrp, e1, -, e3⟩
    · grind [compOf, ValidC]
    · rw [hp, e1]
      have h3 : 2 * p / 2 = p := by omega
      grind [compOf, ValidC]

/-- The chain of parents from a leaf stays among placed codes containing the leaf. -/
theorem chain_mem {r : ℕ} (hr : r < R) (i : ℕ) :
    ValidC R K pch σ ((withDec N K R σ).parentCode^[i] (2 * r + 1)) ∧
      r ∈ compOf gc ((withDec N K R σ).parentCode^[i] (2 * r + 1)) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id]
    grind [compOf, valid_of_range]
  | succ i ih =>
    rw [Function.iterate_succ_apply', parentCode_eq hK hRR h hch hisdn hI hna ih.1]
    grind [up_step]

/-- The slots of a chord split its component. -/
theorem slot_facts {k s : ℕ} (hk : k < K) (hs : s ≤ 1) :
    ValidC R K pch σ (if s = 0 then σ.dlo k else σ.dhi k) ∧
    compOf gc (if s = 0 then σ.dlo k else σ.dhi k) = gc k ∩ sideSet R prg pch isdn chOf s k ∧
    pcode σ (if s = 0 then σ.dlo k else σ.dhi k) = 2 * k := by
  obtain ⟨hr, hp⟩ := auto final_cut
  exact hI.i2 k hk hr hp s hs
