module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsFullDegInt
public import Chazelle.Core.SpecKernels
public import Chazelle.Merge.Augmented

/-!
# Down phase, A1 (math, part 1): which interior chord records are vertex chords

The interior walk of `Q` is `Q` itself (if `LeftInside Q`) or `Q` reversed; its edge `p` starts at
the input vertex `wStart li n p`.  A chord triple `x = (h, lp, rp)` is **kept** (`keepX`) when one
of its walk edges starts at the vertex `h`.

**`mem_full_iff`**: for `Q` simple with distinct heights and an attached admissible record of the
interior model, the chord is a vertex chord (`∈ (interiorModel Q).Full = chords Q`) iff the triple
is kept:
* kept: the end is the vertex `h` (parameter `0`), so the chord is the vertex chord of `h` in its
  direction (`FullDegInt.eq_of_common`);
* vertex chord `chordSet Q i σ`: `i = h` (distinct heights), `Q.vtx h` is a boundary point of the
  chord, hence one of its ends `pos ⟨p, h + 1⟩`; a parameter `t ∈ (0, 1)` would put `Q.vtx h` on
  a non-incident edge (simplicity) or at the end of the edge (`t = 1`), so `t = 0` and the edge
  starts at `h` (`start_of_pos`).

Design: `docs/design-downphase-nf.md` §3.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (IsHChordIn)
open Chazelle.Visibility (hseg chords chordSet rayPt)
open Chazelle.Geometry (lerp point_ext)

namespace DownBase

variable {p n h : ℕ}

/-- The input vertex at the start of interior walk edge `p` (`li`: the `LeftInside` bit). -/
def wStart (li : Bool) (n p : ℕ) : ℕ := if li then p else n - 1 - p

/-- The input vertex at the end of interior walk edge `p`. -/
def wEnd (li : Bool) (n p : ℕ) : ℕ := wStart li n ((p + 1) % n)

/-- **A kept triple**: one of its walk edges starts at the height vertex. -/
def keepX (li : Bool) (n : ℕ) (x : ℕ × ℕ × ℕ) : Bool :=
  decide (x.1 = wStart li n x.2.1) || decide (x.1 = wStart li n x.2.2)

attribute [grind =] keepX

theorem keepX_iff (li : Bool) (n : ℕ) (x : ℕ × ℕ × ℕ) :
    keepX li n x = true ↔ x.1 = wStart li n x.2.1 ∨ x.1 = wStart li n x.2.2 := by
  grind

variable {Q : Polygon} {li : Bool}

theorem interiorWalk_n (Q : Polygon) : Q.interiorWalk.n = Q.n := by
  grind [Polygon.n, Polygon.interiorWalk]

theorem rev_vtx (Q : Polygon) (hp : p < Q.n) :
    Polygon.vtx ⟨Q.vertices.reverse⟩ p = Q.vtx (Q.n - 1 - p) := by
  grind [Polygon.n, Polygon.vtx]

theorem walk_vtx (hli : li = true ↔ Q.LeftInside) (hp : p < Q.n) :
    Q.interiorWalk.vtx p = Q.vtx (wStart li Q.n p) := by
  grind [wStart, rev_vtx, Polygon.interiorWalk]

theorem mod_lt' (hp : p < n) : (p + 1) % n < n := auto Nat.mod_lt

theorem walk_vtx_succ (hli : li = true ↔ Q.LeftInside) (hp : p < Q.n) :
    Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n) = Q.vtx (wEnd li Q.n p) := by
  rw [interiorWalk_n]
  exact walk_vtx hli (mod_lt' hp)

section
variable (hp : p < n)
include hp

theorem wStart_lt : wStart li n p < n := by
  grind [wStart]

theorem wEnd_lt : wEnd li n p < n := wStart_lt (mod_lt' hp)

end

theorem wStart_ne_wEnd (hn : 2 ≤ n) (hp : p < n) : wStart li n p ≠ wEnd li n p := by
  unfold wEnd wStart
  have : (p + 1) % n = if p + 1 < n then p + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw_p
  grind

/-! ## Positions on the interior walk -/

variable (hQ : Q.Simple) (hDH : Q.DistinctHeights) (hli : li = true ↔ Q.LeftInside)
include hQ hDH hli

section
variable (_hQ : Q.Simple) (_hDH : Q.DistinctHeights)
include _hQ _hDH

omit hQ hDH hli in
theorem wa_eq (hli : li = true ↔ Q.LeftInside)
 (hp : p < Q.n) : Q.interiorModel.wa p = Q.vtx (wStart li Q.n p) :=
  walk_vtx hli hp

omit hQ hDH hli in
theorem wb_eq (hli : li = true ↔ Q.LeftInside)
 (hp : p < Q.n) : Q.interiorModel.wb p = Q.vtx (wEnd li Q.n p) :=
  walk_vtx_succ hli hp

end

section
variable (hp : p < Q.n)
include hp

theorem wa_wb_snd_ne :
    (Q.interiorModel.wa p).2 ≠ (Q.interiorModel.wb p).2 := by
  rw [auto wa_eq, auto wb_eq]
  exact hDH _ _ (wStart_lt hp) (wEnd_lt hp) (wStart_ne_wEnd (by have := hQ.1; omega) hp)

theorem param_eq :
    Q.interiorModel.param Q ⟨p, h + 1⟩ =
      ((Q.vtx h).2 - (Q.interiorModel.wa p).2) /
        ((Q.interiorModel.wb p).2 - (Q.interiorModel.wa p).2) := by
  grind [Model.param]

/-- The point of a position lies at the height of its vertex. -/
theorem pos_snd :
    (Q.interiorModel.pos Q ⟨p, h + 1⟩).2 = (Q.vtx h).2 := by
  have hne := wa_wb_snd_ne hQ hDH hli hp
  grind [Model.pos, Model.param]

/-- A position whose edge starts at its vertex is that vertex. -/
theorem pos_start (hh : h = wStart li Q.n p) :
    Q.interiorModel.pos Q ⟨p, h + 1⟩ = Q.vtx h := by
  grind [Model.pos, wa_eq, Model.param]

/-- **A position at a vertex, with parameter in `[0, 1)`, is on an edge starting there.** -/
theorem start_of_pos (hh : h < Q.n)
    (ht0 : 0 ≤ Q.interiorModel.param Q ⟨p, h + 1⟩)
    (ht1 : Q.interiorModel.param Q ⟨p, h + 1⟩ < 1)
    (hpos : Q.interiorModel.pos Q ⟨p, h + 1⟩ = Q.vtx h) : h = wStart li Q.n p := by
  set t := Q.interiorModel.param Q ⟨p, h + 1⟩ with ht
  set j := wStart li Q.n p with hj
  set j' := wEnd li Q.n p with hj'
  have hjn : j < Q.n := wStart_lt hp
  have hj'n : j' < Q.n := wEnd_lt hp
  have hpos' : lerp (Q.vtx j) (Q.vtx j') t = Q.vtx h := by
    grind [wb_eq, Model.pos, wa_eq]
  by_contra hne
  have inj := hQ.2.1
  -- `t ≠ 0`
  have hj'h : h ≠ j' := by
    intro e
    have hne' := hDH _ _ hjn hj'n (wStart_ne_wEnd (by omega) hp)
    grind
  -- the `Q` edge carrying the position
  obtain ⟨e, hen, hee⟩ : ∃ e, e < Q.n ∧ (e = j ∧ (e + 1) % Q.n = j' ∨
      e = j' ∧ (e + 1) % Q.n = j) ∧ Q.vtx h ∈ Q.edge e := by
    have hmod : ∀ q, q < Q.n → (q + 1) % Q.n = if q + 1 < Q.n then q + 1 else 0 := fun q hq => by
      split_ifs with h1
      · exact Nat.mod_eq_of_lt h1
      · rw [show q + 1 = Q.n by omega, Nat.mod_self]
    cases hb : li
    · -- reversed walk: edge `j'` runs from `j'` to `j`
      have hj1 : j = Q.n - 1 - p := by grind [wStart]
      have hj'1 : j' = Q.n - 1 - (p + 1) % Q.n := by rw [hj']; simp [wEnd, wStart, hb]
      refine ⟨j', hj'n, Or.inr ⟨rfl, ?_⟩, ?_⟩
      · rwd [hj1, hj'1, hmod p hp, hmod]
        split_ifs <;> omega
      · have hjs : (j' + 1) % Q.n = j := by
          rwd [hj1, hj'1, hmod p hp, hmod]
          split_ifs <;> omega
        refine ⟨1 - t, by linarith, by linarith, ?_⟩
        grind
    · have hj1 : j = p := by grind [wStart]
      have hj'1 : j' = (p + 1) % Q.n := by rw [hj']; simp [wEnd, wStart, hb]
      refine ⟨j, hjn, by grind, ?_⟩
      refine ⟨t, ht0, ht1.le, ?_⟩
      grind
  have hmh : Q.vtx h ∈ Q.edge h := ⟨0, le_rfl, zero_le_one, by simp⟩
  have hcap := hQ.2.2 h e hh hen (show e ≠ h by
      omega).symm
  have hin : Q.vtx h ∈ Q.edge h ∩ Q.edge e := by grind
  grind [Polygon.commonEndpoints]

end

omit hQ hDH hli in
theorem vtx_not_mem_dom (hh : h < Q.n) : Q.vtx h ∉ Q.filled \ Q.boundary := fun hm =>
  hm.2 ⟨h, hh, 0, le_rfl, zero_le_one, by simp⟩

/-! ## Vertex chords among the records -/

/-- **A record of the interior model is a vertex chord iff its triple is kept.** -/
theorem mem_full_iff {x : ℕ × ℕ × ℕ} (hx : (recOf x).Attached Q.interiorModel Q)
    (hadm : (recOf x).toSet Q.interiorModel Q ∈ Q.interiorModel.Adm) (hh : x.1 < Q.n) :
    (recOf x).toSet Q.interiorModel Q ∈ Q.interiorModel.Full ↔ keepX li Q.n x = true := by
  obtain ⟨h, lp, rp⟩ := x
  set I := Q.interiorModel with hI
  set y := (Q.vtx h).2 with hy
  set a := (I.pos Q ⟨lp, h + 1⟩).1 with ha
  set b := (I.pos Q ⟨rp, h + 1⟩).1 with hb
  rw [show (recOf (h, lp, rp)).toSet I Q = hseg y a b from rfl] at hadm ⊢
  rw [keepX_iff]
  simp only
  obtain ⟨hA1, hA2⟩ := hx
  obtain ⟨hlp, hl0, hl1, -⟩ := hA1
  obtain ⟨hrp, hr0, hr1, -⟩ := hA2
  rw [show I.W.n = Q.n from interiorWalk_n Q] at hlp hrp
  -- the chord of the domain
  obtain ⟨y', a', b', hch, heq⟩ := hadm
  obtain ⟨rfl, rfl, rfl⟩ := Merge.hseg_inj (by
      have : ((a', y') : Point) ∈ hseg y a b := heq ▸ (⟨rfl, le_rfl, hch.lt.le⟩ :
        ((a', y') : Point) ∈ hseg y' a' b')
      exact this.2.1.trans this.2.2) heq
  have hL : I.pos Q ⟨lp, h + 1⟩ = (a, y) := point_ext rfl (auto pos_snd)
  have hR : I.pos Q ⟨rp, h + 1⟩ = (b, y) := point_ext rfl (auto pos_snd)
  constructor
  · -- a vertex chord: the vertex is an end
    intro hmem
    obtain ⟨i, σ, hi, hσ, hdir, hcs, -⟩ := Visibility.chords_spec hQ hmem
    have hvi : Q.vtx i ∈ hseg y a b := by
      rw [hcs, auto Visibility.chordSet_eq_openChordSet_union]
      grind
    have hih : i = h := by
      by_contra hne
      exact hDH _ _ hi hh hne hvi.1
    subst hih
    obtain ⟨-, h1, h2⟩ := hvi
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact absurd (by
          have := auto hch.open_mem
          omega) (vtx_not_mem_dom hi)
      · right
        exact auto start_of_pos
    · left
      exact auto start_of_pos
  · -- a kept triple: the chord is the vertex chord of `h`
    have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (∀ t, 0 < t → t < b - a → rayPt (Q.vtx h) σ t ∈ Q.filled \ Q.boundary) →
        (∀ t, 0 < t → t < b - a → rayPt (Q.vtx h) σ t ∈ hseg y a b) →
        hseg y a b ∈ chords Q := by
      intro σ hσ hin hon
      have hba : 0 < b - a := sub_pos.2 hch.lt
      have e1 : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 (b - a) := Ioo_mem_nhdsGT hba
      have hdir : Visibility.DirInterior Q h σ := auto e1.mono
      have hmem : chordSet Q h σ ∈ chords Q := ⟨h, σ, hh, hσ, hdir, rfl⟩
      have hpar := Visibility.chordParam_pos hQ hh hdir
      set s := min (Visibility.chordParam Q h σ / 2) ((b - a) / 2) with hs
      have heq := FullDegInt.eq_of_common (FullDegInt.hc_full hQ hmem) ⟨y, a, b, hch, rfl⟩ (by
          rw [auto Visibility.chordSet_eq_openChordSet_union]
          grind [Visibility.openChordSet])
        (auto hon s) (auto hin s)
      grind
    rintro (e | e)
    · -- left end at the vertex
      refine key 1 (Or.inl rfl) (fun t ht1 ht2 => ?_) fun t ht1 ht2 => ?_
      · have := hch.open_mem (a + t) (by linarith) (by linarith)
        grind [recOf, pos_start]
      grind [hseg, recOf, pos_start]
    · -- right end at the vertex
      refine key (-1) (Or.inr rfl) (fun t ht1 ht2 => ?_) fun t ht1 ht2 => ?_
      · have := hch.open_mem (b - t) (by linarith) (by linarith)
        grind [recOf, pos_start]
      grind [hseg, recOf, pos_start]
