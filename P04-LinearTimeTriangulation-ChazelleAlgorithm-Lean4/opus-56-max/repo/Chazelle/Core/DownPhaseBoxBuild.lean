module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildCmp

/-!
# WP-M (B3′, part 5): congruence of `buildNF`

`buildNF M Q L E` depends on the model `M` only through the order of the keys of the chord
endpoints of `L`, the weights of the arcs between them, and (for the comparator `codeLe`) the
direction of the walk edges carrying them.  If two models agree on these (`KeyCongr`), they
compute **the same normal-form record** (`buildNF_eq`) from the same event order, and the event
order sorted for one is sorted for the other (`codeLe_iff`).

This is model-independent; it is used for twin chains (box transport, design
`docs/design-downphase.md`, finding M6).
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open List BuildNF
open BuildSort (Ev kap)
open BuildRegions (eL eR crec kl kr lo hi e1)

variable {c c' i m r d γ : ℕ} {x y : ℝ}

variable {M M' : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)}

/-- **Two models agree on a chord list**: the keys of the chord endpoints compare alike, the arcs
between them weigh alike, and their walk edges go down alike. -/
structure KeyCongr (M M' : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) : Prop where
  lt : ∀ c c', c < 2 * L.length → c' < 2 * L.length →
    (M'.key Q (wposOf L c) < M'.key Q (wposOf L c') ↔
      M.key Q (wposOf L c) < M.key Q (wposOf L c'))
  wt : ∀ c c', c < 2 * L.length → c' < 2 * L.length →
    M'.arcWt (M'.key Q (wposOf L c)) (M'.key Q (wposOf L c')) =
      M.arcWt (M.key Q (wposOf L c)) (M.key Q (wposOf L c'))
  wt0 : L = [] → M'.arcWt (M'.key Q ⟨0, 0⟩) (M'.key Q ⟨0, 0⟩) =
    M.arcWt (M.key Q ⟨0, 0⟩) (M.key Q ⟨0, 0⟩)
  dir : ∀ c, c < 2 * L.length →
    ((M'.wb (wposOf L c).edge).2 < (M'.wa (wposOf L c).edge).2 ↔
      (M.wb (wposOf L c).edge).2 < (M.wa (wposOf L c).edge).2)

/-- The index of an image in a mapped list, for a map injective at the element. -/
theorem idxOf_map_of_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β)
    (l : List α) (a : α) (h : ∀ x ∈ l, f x = f a → x = a) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    grind

theorem wposOf_even (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : wposOf L (2 * i) = (crec L i).lpos := by
  simp [wposOf]

theorem wposOf_odd (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : wposOf L (2 * i + 1) = (crec L i).rpos := by
  grind [wposOf]

theorem kl_eq (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    kl M Q L i = M.key Q (wposOf L (2 * i)) := by
  rw [wposOf_even]; rfl

theorem kr_eq (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    kr M Q L i = M.key Q (wposOf L (2 * i + 1)) := by
  rw [wposOf_odd]; rfl

/-- The keys of the chord endpoints. -/
def InS (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (x : ℝ) : Prop :=
  ∃ c, c < 2 * L.length ∧ M.key Q (wposOf L c) = x

/-- The key map from `M` to `M'` on the keys of the chord endpoints. -/
noncomputable def gmap (M M' : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (x : ℝ) : ℝ := by
  classical
  exact if h : InS M Q L x then M'.key Q (wposOf L h.choose) else x

/-- The map of events. -/
noncomputable def mapEv (g : ℝ → ℝ) (e : Ev) : Ev := (e.1, g e.2.1, g e.2.2)

namespace KeyCongr

variable (hK : KeyCongr M M' Q L)
include hK

section
variable (hc : c < 2 * L.length)
include hc

theorem eq_iff (hc' : c' < 2 * L.length) :
    M'.key Q (wposOf L c) = M'.key Q (wposOf L c') ↔
      M.key Q (wposOf L c) = M.key Q (wposOf L c') := by
  have h1 := hK.lt c c' hc hc'
  grind [lt]

theorem gmap_key :
    gmap M M' Q L (M.key Q (wposOf L c)) = M'.key Q (wposOf L c) := by
  have h : InS M Q L (M.key Q (wposOf L c)) := ⟨c, hc, rfl⟩
  unfold gmap
  rw [dite_eq_left h]
  exact (hK.eq_iff h.choose_spec.1 hc).2 h.choose_spec.2

end

section
variable (hx : InS M Q L x) (hy : InS M Q L y)
include hx hy

theorem gmap_lt :
    gmap M M' Q L x < gmap M M' Q L y ↔ x < y := by
  grind [lt, gmap]

theorem gmap_inj
    (e : gmap M M' Q L x = gmap M M' Q L y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact absurd e ((hK.gmap_lt hx hy).2 l).ne
  · omega
  · exact absurd e ((hK.gmap_lt hy hx).2 l).ne'

end

section
variable (hi : i < L.length)
include hi

omit hK in
theorem inS_kl : InS M Q L (kl M Q L i) :=
  ⟨2 * i, by omega, (kl_eq M Q L i).symm⟩

omit hK in
theorem inS_kr : InS M Q L (kr M Q L i) :=
  ⟨2 * i + 1, by omega, (kr_eq M Q L i).symm⟩

theorem kl' : kl M' Q L i = gmap M M' Q L (kl M Q L i) := by
  rwd [kl_eq, kl_eq, hK.gmap_key]

theorem kr' : kr M' Q L i = gmap M M' Q L (kr M Q L i) := by
  grind [gmap_key, kr_eq]

theorem klr_lt_iff : kl M' Q L i < kr M' Q L i ↔ kl M Q L i < kr M Q L i := by
  grind [inS_kr, inS_kl, gmap_lt, kr', kl']

end

theorem evOf_eq (hc : c < 2 * L.length) :
    evOf M' Q L c = mapEv (gmap M M' Q L) (evOf M Q L c) := by
  grind [eR, mapEv, eL, kr', kl', evOf]

theorem e1_eq (hi : i < L.length) : e1 M' Q L i = mapEv (gmap M M' Q L) (e1 M Q L i) := by
  have hlt := hK.klr_lt_iff hi
  simp only [e1, mapEv, lo, BuildRegions.hi]
  grind [kr', kl']

omit hK in
/-- The keys of the events of codes. -/
theorem evOf_inS (hc : c < 2 * L.length) :
    InS M Q L (evOf M Q L c).2.1 ∧ InS M Q L (evOf M Q L c).2.2 := by
  grind [eR, inS_kr, inS_kl, eL, evOf]

omit hK in
theorem e1_inS (hi : i < L.length) :
    InS M Q L (e1 M Q L i).2.1 ∧ InS M Q L (e1 M Q L i).2.2 := by
  simp only [e1, lo, BuildRegions.hi]
  grind [inS_kr, inS_kl]

variable {E : List ℕ} (hE : ∀ c ∈ E, c < 2 * L.length)
include hE

theorem evs_eq : evs M' Q L E = (evs M Q L E).map (mapEv (gmap M M' Q L)) := by
  unfold evs
  rw [map_map]
  exact map_congr_left fun c hc => hK.evOf_eq (hE c hc)

theorem word_eq : word M' Q L E = word M Q L E := by
  unfold word
  rw [hK.evs_eq hE, map_map]
  rfl

section
variable (hi : i < L.length)
include hi

theorem outside_eq : outside M' Q L E i = outside M Q L E i := by
  unfold outside
  rw [hK.word_eq hE, hK.evs_eq hE, hK.e1_eq hi, idxOf_map_of_inj]
  grind [gmap_inj, mapEv, evOf_inS, e1_inS, evs]

theorem chordRec_eq : chordRec M' Q L E i = chordRec M Q L E i := by
  unfold chordRec
  rw [hK.outside_eq hE hi]
  simp only [hK.klr_lt_iff hi]

end

theorem kap_eq' (hm : m < E.length) :
    kap (evs M' Q L E) m = gmap M M' Q L (kap (evs M Q L E) m) ∧
      InS M Q L (kap (evs M Q L E) m) := by
  grind [mapEv, evOf_inS, evs_eq, kap, evs]

theorem gapStarts_eq : M'.gapStarts Q L E = M.gapStarts Q L E := by
  grind [Core.Model.gapStarts, gmap_lt, kap_eq', kap, evs]

theorem arcList_eq : arcList M' Q L E = arcList M Q L E := by
  unfold arcList arcRec
  rw [hK.gapStarts_eq hE, hK.word_eq hE]

theorem regArcs_eq (r : ℕ) : regArcs M' Q L E r = regArcs M Q L E r := by
  grind [arcList_eq, regArcs]

theorem regChords_eq (r : ℕ) : regChords M' Q L E r = regChords M Q L E r := by
  apply filter_congr
  grind [chordRec_eq]

theorem arcW_eq {a : ARec} (ha : a ∈ arcList M Q L E) : arcW M' Q a = arcW M Q a := by
  unfold arcList at ha
  grind [arcRec, wt, wt0, arcW]

theorem regWt_eq (r : ℕ) : regWt M' Q L E r = regWt M Q L E r := by
  unfold regWt
  rw [hK.regArcs_eq hE, hK.arcList_eq hE]
  congr 1
  apply map_congr_left
  grind [arcW_eq, regArcs]

/-- **Congruence of `buildNF`**: models that agree on the chord list compute the same normal
form from the same event order. -/
theorem buildNF_eq : buildNF M' Q L E = buildNF M Q L E := by
  unfold buildNF
  rw [hK.arcList_eq hE]
  congr 1
  · exact map_congr_left fun i hi => hK.chordRec_eq hE (mem_range.1 hi)
  grind [regArcs_eq, regChords_eq, regWt_eq]

omit hE

section
variable (hc : c < 2 * L.length)
include hc

theorem tieBit_eq : tieBit M' L c = tieBit M L c := by
  unfold tieBit
  simp only [hK.dir c hc]

/-- **The comparators agree** on the event codes. -/
theorem codeLe_iff (hc' : c' < 2 * L.length) :
    M'.codeLe Q L c c' ↔ M.codeLe Q L c c' := by
  grind [lt, tieBit_eq, Core.Model.codeLe]

end

/-- An event order sorted for `M` is sorted for `M'`. -/
theorem sorted {E : List ℕ} (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (M.codeLe Q L)) : E.Pairwise (M'.codeLe Q L) := by
  apply hsort.imp_of_mem
  grind [codeLe_iff]

end KeyCongr

/-! ## Degrees and weights from the records -/

namespace IsNFRec

variable {N : NF}

/-- The exit chords of a region are the chords of the indices listed in its record. -/
theorem exits_eq {reg : ℕ → Set Point} (hN : ∀ i i', i < N.nChords → i' < N.nChords →
      (N.chord i).toSet M Q = (N.chord i').toSet M Q → i = i')
    (hR : RegionsOK M Q N reg) (hr : r < N.nRegions) :
    {c | c ∈ N.F M Q ∧ Chazelle.Chain.TouchesIn M.D c (reg r)}.ncard =
      (N.region r).chords.length := by
  obtain ⟨hmem, hnd, -⟩ := hR r hr
  have hinj : Set.InjOn (fun i => (N.chord i).toSet M Q) {i | i ∈ (N.region r).chords} :=
    fun i hi i' hi' e => by grind
  rw [show {c | c ∈ N.F M Q ∧ Chazelle.Chain.TouchesIn M.D c (reg r)} =
      (fun i => (N.chord i).toSet M Q) '' {i | i ∈ (N.region r).chords} by
      ext c
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ht⟩
        obtain_i_5
        grind [NF.chord, NF.nChords]
      grind [NF.chord, NF.nChords, NF.F], hinj.ncard_image]
  rw [show {i | i ∈ (N.region r).chords} = ((N.region r).chords.toFinset) by
      ext; simp, Set.ncard_coe_finset, toFinset_card_of_nodup hnd]

section
variable (h : M.IsNF Q N)
include h

/-- **Bounded degree from the records.** -/
theorem degLe_iff (d : ℕ) :
    M.DegLe (N.F M Q) d ↔ ∀ r, r < N.nRegions → (N.region r).chords.length ≤ d := by
  obtain ⟨-, hinj, -, reg, hC, -, -, hR, -⟩ := h
  constructor
  · intro hD r hr
    rw [← auto exits_eq]
    exact hD _ (hC.1 r hr)
  · intro hD U hU
    obtain ⟨r, hr, rfl⟩ := hC.2.2 U hU
    grind [exits_eq, Model.deg]

/-- **Semigranularity from the records.** -/
theorem semigranular_iff (γ : ℕ) :
    M.Semigranular (N.F M Q) γ ↔ ∀ r, r < N.nRegions → (N.region r).wt ≤ γ := by
  obtain ⟨-, -, -, reg, hC, -, -, hR, -⟩ := h
  constructor
  · intro hS r hr
    rw [(hR r hr).2.2.2]
    exact hS _ (hC.1 r hr)
  · intro hS U hU
    obtain ⟨r, hr, rfl⟩ := hC.2.2 U hU
    rw [← (hR r hr).2.2.2]
    grind

end

/-- **Transfer of degree and weight bounds** between two models in which the same record is a
valid normal form. -/
theorem transfer {N : NF} (h : M.IsNF Q N) (h' : M'.IsNF Q N)
    (hd : M.DegLe (N.F M Q) d) (hγ : M.Semigranular (N.F M Q) γ) :
    M'.DegLe (N.F M' Q) d ∧ M'.Semigranular (N.F M' Q) γ :=
  (by grind [degLe_iff, semigranular_iff])
