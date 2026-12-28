module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranWt

/-!
# WP-F, part 4: what a valid normal form tells the granularity procedure

For a valid normal form `N` (`IsNF M Q N`, region correspondence `reg`) of a model satisfying the
walk axioms:

* chords: `cs M Q N i` is the chord of record `i`; `mem_F_iff`, `cs_inj`;
* attachments: a chord of a record is attached exactly at the keys of its two walk positions
  `lpos`, `rpos` (`attach_keys`), which differ (`lkey_ne_rkey`); a subfamily given by a set of
  record indices has exactly these keys as cuts (`isCut_fam_iff`);
* the **arc ring**: the start keys `pk i` of the arcs in the order of the sequence table are
  strictly increasing (`pk_strict`), are cuts (`pk_cut`), and every cut is one of them
  (`cut_pk`);
* regions: the exit chords, degree and weight of region `r` are stored in its record
  (`deg_region`, `wt_region`), and chord `i` touches exactly the regions `up` and `dn` of its
  record (`touch_iff_side`, `up_ne_dn`).
-/

namespace Chazelle.Core.Gran

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc ChordSystem freeIn regionsIn TouchesIn)

variable {i i' p j j' r : ℕ} {t k : ℝ}

variable {M : Model} {Q : Polygon} {N : NF}

/-- The chord of record `i`. -/
noncomputable def cs (M : Model) (Q : Polygon) (N : NF) (i : ℕ) : Set Point :=
  (N.chord i).toSet M Q

/-- The start key of the arc at position `i` of the sequence table. -/
noncomputable def pk (M : Model) (Q : Polygon) (N : NF) (i : ℕ) : ℝ :=
  M.key Q (N.arc (N.seq.getD i 0)).s

/-- The subfamily of the records with indices in `L`. -/
def fam (M : Model) (Q : Polygon) (N : NF) (L : Set ℕ) : Set (Set Point) :=
  {c | ∃ i ∈ L, i < N.nChords ∧ c = cs M Q N i}

theorem mem_F_iff {c : Set Point} : c ∈ N.F M Q ↔ ∃ i, i < N.nChords ∧ c = cs M Q N i := by
  constructor
  · rintro_r
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hr
    refine_i_2
    grind [NF.chord, cs]
  grind [NF.chord, NF.nChords, cs, NF.F]

theorem cs_mem (hi : i < N.nChords) : cs M Q N i ∈ N.F M Q := auto mem_F_iff.2

theorem fam_univ : fam M Q N univ = N.F M Q := by
  grind [mem_F_iff, fam]

theorem fam_sub (L : Set ℕ) : fam M Q N L ⊆ N.F M Q := by
  grind [fam, cs_mem]

section valid

variable (hN : M.IsNF Q N)
include hN

theorem cs_inj (hi : i < N.nChords) (hi' : i' < N.nChords)
    (h : cs M Q N i = cs M Q N i') : i = i' :=
  hN.2.1 i i' hi hi' h

theorem F_adm : N.F M Q ⊆ M.Adm := hN.1.2.1

theorem F_finite : (N.F M Q).Finite := hN.1.1

section
variable (L : Set ℕ)

theorem fam_adm : fam M Q N L ⊆ M.Adm := (fam_sub L).trans (F_adm hN)

theorem fam_finite : (fam M Q N L).Finite := (F_finite hN).subset (fam_sub L)

theorem fam_chordFamily : M.ChordFamily Q (fam M Q N L) :=
  ⟨fam_finite hN L, fam_adm hN L, fun c hc => hN.1.2.2 c (fam_sub L hc)⟩

end

section
variable (hi : i < N.nChords)
include hi

/-- The record's left position is an attachment of its chord. -/
theorem attach_l :
    M.W.SideAttach (cs M Q N i) (N.chord i).lp (M.param Q (N.chord i).lpos) :=
  (hN.2.2.1 i hi).1

theorem attach_r :
    M.W.SideAttach (cs M Q N i) (N.chord i).rp (M.param Q (N.chord i).rpos) :=
  (hN.2.2.1 i hi).2

end

omit hN in
theorem key_lpos (i : ℕ) :
    M.key Q (N.chord i).lpos = ((N.chord i).lp) + M.param Q (N.chord i).lpos := rfl

omit hN in
theorem key_rpos (i : ℕ) :
    M.key Q (N.chord i).rpos = ((N.chord i).rp) + M.param Q (N.chord i).rpos := rfl

omit hN in
/-- The point of a walk position is the side point at its parameter. -/
theorem pos_eq_sidePt (x : WPos) : M.pos Q x = M.W.sidePt x.edge (M.param Q x) := rfl

section
variable (hM : WalkAx M) (hi : i < N.nChords)
include hM hi

/-- The two attachments of a record's chord have distinct points. -/
theorem lpt_ne_rpt :
    M.W.sidePt (N.chord i).lp (M.param Q (N.chord i).lpos) ≠
      M.W.sidePt (N.chord i).rp (M.param Q (N.chord i).rpos) := by
  intro he
  obtain ⟨a, b, hab, hcab, -⟩ := hM.ends _ (F_adm hN (cs_mem hi))
  -- the chord is `hseg y x₁ x₂` with `x₁ = x₂`: a single point
  have hset : cs M Q N i = Visibility.hseg (Q.vtx (N.chord i).h).2
      (M.pos Q (N.chord i).lpos).1 (M.pos Q (N.chord i).rpos).1 := rfl
  have hx : (M.pos Q (N.chord i).lpos).1 = (M.pos Q (N.chord i).rpos).1 := by
    exact congrArg Prod.fst he
  have ha : a ∈ cs M Q N i := by rw [hcab]; exact Geometry.left_mem_segment a b
  have hb : b ∈ cs M Q N i := by rw [hcab]; exact Geometry.right_mem_segment a b
  grind [Visibility.hseg]

/-- **The attachments of a record's chord** are at the keys of its two positions. -/
theorem attach_keys
    (hA : M.W.SideAttach (cs M Q N i) p t) :
    p + t = M.key Q (N.chord i).lpos ∨ p + t = M.key Q (N.chord i).rpos := by
  have hc := F_adm hN (cs_mem hi)
  have hL := attach_l hN hi
  have hR := attach_r hN hi
  obtain ⟨hceq, -, hopen, -⟩ := hM.attach_seg hc hL hR (lpt_ne_rpt hN hM hi)
  have hA' := hA
  rw [hceq] at hA'
  rcases hM.attach_endpoint hopen hA' with h | h
  · obtain ⟨e1⟩ := WalkAx.attach_unique hM hc hA hL h
    grind [key_lpos]
  · obtain ⟨e1⟩ := WalkAx.attach_unique hM hc hA hR h
    grind [key_rpos]

/-- The two keys of a record differ. -/
theorem lkey_ne_rkey :
    M.key Q (N.chord i).lpos ≠ M.key Q (N.chord i).rpos := by
  exact WalkAx.key_ne_of_pt_ne (attach_l hN hi) (attach_r hN hi) (lpt_ne_rpt hN hM hi)

end

/-- **The cuts of a subfamily** are the keys of the positions of its records. -/
theorem isCut_fam_iff (hM : WalkAx M) (L : Set ℕ) (k : ℝ) :
    M.IsCut (fam M Q N L) k ↔ ∃ i ∈ L, i < N.nChords ∧
      (k = M.key Q (N.chord i).lpos ∨ k = M.key Q (N.chord i).rpos) := by
  constructor
  · grind [attach_keys, fam, Model.IsCut]
  · rintro ⟨i, hiL, hi, h | h⟩
    · exact ⟨cs M Q N i, ⟨i, hiL, hi, rfl⟩, _, _, attach_l hN hi, h⟩
    · exact ⟨cs M Q N i, ⟨i, hiL, hi, rfl⟩, _, _, attach_r hN hi, h⟩

/-! ### The arc ring -/

theorem seq_nodup : N.seq.Nodup := by
  obtain ⟨-, -, -, hS⟩ := NFLoc.isNF_arcs hN
  exact hS.1.nodup_iff.2 List.nodup_range

theorem seq_inj (hi : i < N.arcs.length) (hi' : i' < N.arcs.length)
    (h : N.seq.getD i 0 = N.seq.getD i' 0) : i = i' := by
  have hl := NFLoc.seq_length hN
  grind [seq_nodup]

section
variable (hne : (N.F M Q).Nonempty)
include hne

/-- Distinct arcs of a nonempty submap start at distinct keys. -/
theorem start_inj (hj : j < N.arcs.length)
    (hj' : j' < N.arcs.length) (h : M.key Q (N.arc j).s = M.key Q (N.arc j').s) : j = j' := by
  obtain ⟨-, -, -, reg, hRC, -, hAO, -⟩ := hN
  obtain ⟨hr, ha⟩ := hAO.1 j hj
  obtain ⟨hr', ha'⟩ := hAO.1 j' hj'
  rw [h] at ha
  obtain ⟨-, hreg⟩ := arc_start_unique hne (hRC.1 _ hr) (hRC.1 _ hr') ha ha'
  exact hAO.2.1 j j' hj hj' (auto hRC.2.1) h

/-- The start keys along the sequence table are cuts. -/
theorem pk_cut (hi : i < N.arcs.length) :
    M.IsCut (N.F M Q) (pk M Q N i) := by
  obtain ⟨U, hU⟩ := NFLoc.isArc_of_listed hN (NFLoc.seq_lt hN hi)
  exact (WalkAx.arc_cuts hne hU).1

/-- **The start keys are strictly increasing along the sequence table.** -/
theorem pk_strict (hii : i < i')
    (hi' : i' < N.arcs.length) : pk M Q N i < pk M Q N i' := by
  refine lt_of_le_of_ne (NFLoc.seq_sorted hN hii.le hi') fun h => ?_
  have := start_inj hN hne (NFLoc.seq_lt hN (by omega)) (NFLoc.seq_lt hN hi') h
  have := seq_inj hN (by omega) hi' this
  omega

theorem pk_inj (hi : i < N.arcs.length)
    (hi' : i' < N.arcs.length) (h : pk M Q N i = pk M Q N i') : i = i' := by
  rcases lt_trichotomy i i' with h' | h' | h'
  · exact absurd h (ne_of_lt (auto pk_strict))
  · omega
  · exact absurd h.symm (ne_of_lt (auto pk_strict))

end

/-- **Every cut is a start key** (from the arc cover `arcCover`). -/
theorem cut_pk (hGM : M.GoodModel) (hk : M.IsCut (N.F M Q) k) :
    ∃ i, i < N.arcs.length ∧ pk M Q N i = k := by
  obtain ⟨-, hcov⟩ := arcCover M Q (N.F M Q) hGM hN.1
  obtain ⟨U, hU, b, hab⟩ := hcov k hk
  obtain ⟨j, hj, hs, -⟩ := auto NFLoc.listed_of_isArc
  obtain ⟨i, hi, hij⟩ := NFLoc.seq_surj hN hj
  exact ⟨i, hi, by grind [pk]⟩

/-! ### Regions -/

variable {reg : ℕ → Set Point}

section
variable (hNF : M.IsNF Q N)
include hNF

omit hN in
/-- The degree of region `r` is the length of its chord list. -/
theorem deg_region (_hRC : RegionCorr M Q N reg)
    (hRO : RegionsOK M Q N reg) (hr : r < N.nRegions) :
    M.deg (N.F M Q) (reg r) = (N.region r).chords.length := by
  obtain ⟨hmem, hnd, -⟩ := hRO r hr
  unfold Model.deg
  rw [show {c | c ∈ N.F M Q ∧ TouchesIn M.D c (reg r)} =
      (fun i => cs M Q N i) '' {i | i ∈ (N.region r).chords} by
      grind [mem_F_iff, cs], (show Set.InjOn (fun i => cs M Q N i) {i | i ∈ (N.region r).chords} by
      intro i hi i' hi' h
      grind [cs_inj]).ncard_image, show {i | i ∈ (N.region r).chords} = ((N.region r).chords.toFinset : Set ℕ) by
    ext; simp]
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

omit hN in
/-- **Chord `i` touches exactly the regions `up` and `dn` of its record**, which differ. -/
theorem touch_iff_side (hM : WalkAx M) (hRC : RegionCorr M Q N reg)
    (hCS : ChordSidesOK M Q N reg) (hi : i < N.nChords) :
    (N.chord i).up ≠ (N.chord i).dn ∧ ∀ r, r < N.nRegions →
      (TouchesIn M.D (cs M Q N i) (reg r) ↔ r = (N.chord i).up ∨ r = (N.chord i).dn) := by
  obtain ⟨U, V, hU, hV, hUV, hside, htouch⟩ := Chazelle.Core.chordSides_of_system (hM.sys _ (F_adm hNF) (F_finite hNF)) (cs_mem hi)
  obtain ⟨hup, hdn, hCSi⟩ := hCS i hi
  -- a point of the open part of the chord
  obtain ⟨a, b, -, hcab, -, hopen, -⟩ := hM.ends _ (F_adm hNF (cs_mem hi))
  set z := Geometry.lerp a b (1 / 2) with hz
  have hzc : z ∈ cs M Q N i := by
    grind [segment]
  obtain ⟨ε₀, hε₀, hε⟩ := auto hCSi z
  obtain ⟨δ, ⟨h1⟩, hδ0⟩ := ((auto hside z).and (Ioo_mem_nhdsGT hε₀)).exists
  have hUup : U = reg (N.chord i).up := by
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint hU (hRC.1 _ hup) with h | h
    all_goals grind
  have hVdn : V = reg (N.chord i).dn := by
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint hV (hRC.1 _ hdn) with h | h
    all_goals grind
  refine ⟨by grind, fun r hr => ?_⟩
  rw [htouch _ (hRC.1 r hr), hUup, hVdn]
  constructor
  · rintro (h | h)
    · exact Or.inl (auto hRC.2.1)
    · exact Or.inr (auto hRC.2.1)
  grind
