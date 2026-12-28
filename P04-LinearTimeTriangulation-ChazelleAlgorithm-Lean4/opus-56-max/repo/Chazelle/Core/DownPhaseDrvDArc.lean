module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvSplice
public import Chazelle.Core.RestoreSearchArc

/-!
# Down-phase restoration rounds (D8), part 1: the arcs of `buildNF` and the buckets of new events

The restoration rounds of a down-phase level (design `docs/design-downphase-driver.md` §4.3)
splice the events of the new chords into the sorted event list `E` with the splice of the level
driver (`DrvR.splice_meets`), which sorts the new codes by **buckets**: a bucket number per new
event code, such that a smaller bucket means an earlier event (`codeLe`), with a bounded number of
codes per bucket.  The bucket of a new chord end `x` is read off the arc of `N = buildNF M Q L E`
on which `x` lies (`A` arcs, the last one wrapping around the start of the walk):

* `0`: `key x` at most the end of the last arc (the first event key);
* `j + 1` (`j + 1 < A`): `x` on the closed arc `j`;
* `A`: `key x` at least the start of the last arc (the last event key).

`BktKey` is this condition.  Main results:

* `kE_mono`: the event keys are nondecreasing along `E`;
* `arc_s`, `arc_e`, `key_s_lt_e`, `key_e_last`, `key_s_last`: the arcs of `buildNF` are the gaps of
  `E` (S-M1, `DownDrv.buildNF_arc`) in key order, the last one wrapping;
* `bktKey_le`: a smaller bucket has a smaller key, through an event key of `E`;
* `three_attach`: three admissible chords attached at one walk position are not distinct;
* **`codeLe_of_bkt`**: for the codes of the new chords `L₂` appended to `L`, a smaller bucket
  means `codeLe` (equal keys are impossible: the old event in between would be a third chord
  attached at the same position).
-/

namespace Chazelle.Core.DrvD

@[expose] public section

open BuildNF (wposOf tieBit buildNF arcRec arcList evs evOf)
open Chazelle.Geometry (point_ext)

variable {m i i' j j' b b' p a a' k : ℕ} {x y t : ℝ}

variable {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-! ## Event keys -/

/-- The key of the event at index `i` of the event list. -/
noncomputable def kE (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (i : ℕ) : ℝ :=
  M.key Q (wposOf L (E.getD i 0))

theorem kap_evs (hm : m < E.length) :
    BuildSort.kap (evs M Q L E) m = kE M Q L E m := by
  have_hm_3
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  split_ifs <;> rfl

/-- **The event keys are nondecreasing** along a `codeLe`-sorted list. -/
theorem kE_mono (hsort : E.Pairwise (M.codeLe Q L)) (hii : i ≤ i')
    (hi' : i' < E.length) : kE M Q L E i ≤ kE M Q L E i' := by
  rcases Nat.eq_or_lt_of_le hii with rfl | hlt
  · grind
  · have h := auto List.pairwise_iff_getElem.1 hsort i i'
    grind [Core.Model.codeLe, kE]

/-! ## The gap starts -/

/-- The start index (in `E`) of gap `j`. -/
noncomputable def gs (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (j : ℕ) : ℕ :=
  (M.gapStarts Q L E).getD j 0

theorem mem_gapStarts : m ∈ M.gapStarts Q L E ↔ m < E.length ∧
    (m + 1 = E.length ∨ BuildSort.kap (evs M Q L E) m < BuildSort.kap (evs M Q L E) (m + 1)) := by
  unfold Core.Model.gapStarts
  simp

theorem gapStarts_pairwise : (M.gapStarts Q L E).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

section
variable (hj : j < (M.gapStarts Q L E).length)
include hj

theorem gs_eq :
    gs M Q L E j = (M.gapStarts Q L E)[j] := by
  grind [gs]

theorem gs_mem :
    gs M Q L E j ∈ M.gapStarts Q L E := by
  grind [gs_eq]

theorem gs_lt_len : gs M Q L E j < E.length :=
  (mem_gapStarts.1 (gs_mem hj)).1

end

theorem gs_lt_gs (hjj : j < j') (hj' : j' < (M.gapStarts Q L E).length) :
    gs M Q L E j < gs M Q L E j' := by
  rwd [gs_eq, gs_eq hj']
  exact auto List.pairwise_iff_getElem.1 gapStarts_pairwise j j'

section
variable (hE : 0 < E.length)
include hE

/-- **The last gap starts at the last event.** -/
theorem gs_last :
    0 < (M.gapStarts Q L E).length ∧
      gs M Q L E ((M.gapStarts Q L E).length - 1) = E.length - 1 := by
  have hmem : E.length - 1 ∈ M.gapStarts Q L E := auto mem_gapStarts.2
  obtain ⟨j₀, hj₀, hj₀e⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨by omega, ?_⟩
  by_contra hne
  have h1 := auto gs_lt_gs (M := M) (Q := Q) (L := L) (E := E) (show j₀ < (M.gapStarts Q L E).length - 1 by
      grind [gs_eq])
  have h2 := auto gs_lt_len (M := M) (Q := Q) (L := L) (E := E)
    (j := (M.gapStarts Q L E).length - 1)
  grind [gs_eq]

/-- **A gap other than the last one** ends at the next event, with a larger key. -/
theorem gs_succ (hj : j + 1 < (M.gapStarts Q L E).length) :
    gs M Q L E j + 1 < E.length ∧ kE M Q L E (gs M Q L E j) < kE M Q L E (gs M Q L E j + 1) := by
  grind [gs_mem, gs_last, kap_evs, mem_gapStarts, BuildSort.kap, evs, gs_lt_gs]

end

/-! ## The arcs of `buildNF` -/

section
variable (hK : 0 < L.length)
include hK

theorem arcs_length :
    (buildNF M Q L E).arcs.length = (M.gapStarts Q L E).length := by
  rw [DownDrv.buildNF_arcs hK, List.length_map]

theorem arc_s (hj : j < (M.gapStarts Q L E).length) :
    ((buildNF M Q L E).arc j).s = wposOf L (E.getD (gs M Q L E j) 0) := by
  unfold NF.arc
  rw [DownDrv.buildNF_arc hK hj]
  rfl

theorem arc_e (hj : j < (M.gapStarts Q L E).length) :
    ((buildNF M Q L E).arc j).e = wposOf L (E.getD ((gs M Q L E j + 1) % E.length) 0) := by
  unfold NF.arc
  rw [DownDrv.buildNF_arc hK hj]
  rfl

theorem key_s (hj : j < (M.gapStarts Q L E).length) :
    M.key Q ((buildNF M Q L E).arc j).s = kE M Q L E (gs M Q L E j) := by
  rw [arc_s hK hj]; rfl

/-- The end of an arc other than the last one is the next event. -/
theorem key_e (hE : 0 < E.length)
    (hj : j + 1 < (M.gapStarts Q L E).length) :
    M.key Q ((buildNF M Q L E).arc j).e = kE M Q L E (gs M Q L E j + 1) := by
  rwd [arc_e, Nat.mod_eq_of_lt (gs_succ hE hj).1]; rfl

/-- **An arc other than the last one does not wrap.** -/
theorem key_s_lt_e (hE : 0 < E.length)
    (hj : j + 1 < (M.gapStarts Q L E).length) :
    M.key Q ((buildNF M Q L E).arc j).s < M.key Q ((buildNF M Q L E).arc j).e := by
  grind [gs_succ, key_e, kE, key_s]

/-- The last arc ends at the first event. -/
theorem key_e_last (hE : 0 < E.length) :
    M.key Q ((buildNF M Q L E).arc ((M.gapStarts Q L E).length - 1)).e = kE M Q L E 0 := by
  obtain ⟨hA, hlast⟩ := gs_last (M := M) (Q := Q) (L := L) hE
  rwd [arc_e, hlast, Nat.sub_add_cancel hE, Nat.mod_self]; rfl

/-- The last arc starts at the last event. -/
theorem key_s_last (hE : 0 < E.length) :
    M.key Q ((buildNF M Q L E).arc ((M.gapStarts Q L E).length - 1)).s =
      kE M Q L E (E.length - 1) := by
  grind [gs_last, key_s]

end

/-! ## Buckets -/

/-- **The bucket condition** of a key `x` for the bucket `b` of the normal form `N` (`A` arcs):
`b = 0`: `x` at most the end of the last arc; `1 ≤ b < A`: `x` on the closed arc `b - 1`;
`b = A`: `x` at least the start of the last arc. -/
def BktKey (M : Model) (Q : Polygon) (N : NF) (x : ℝ) (b : ℕ) : Prop :=
  (b = 0 ∧ x ≤ M.key Q (N.arc (N.arcs.length - 1)).e) ∨
  (1 ≤ b ∧ b < N.arcs.length ∧ M.key Q (N.arc (b - 1)).s ≤ x ∧
    x ≤ M.key Q (N.arc (b - 1)).e) ∨
  (b = N.arcs.length ∧ M.key Q (N.arc (N.arcs.length - 1)).s ≤ x)

theorem BktKey.le {N : NF} (h : BktKey M Q N x b) : b ≤ N.arcs.length := by
  grind [BktKey]

/-- **A smaller bucket has a smaller key**, through an event key of `E`. -/
theorem bktKey_le (hK : 0 < L.length) (hE : 0 < E.length) (hsort : E.Pairwise (M.codeLe Q L))
 (hx : BktKey M Q (buildNF M Q L E) x b)
    (hy : BktKey M Q (buildNF M Q L E) y b') (hbb : b < b') :
    ∃ i, i < E.length ∧ x ≤ kE M Q L E i ∧ kE M Q L E i ≤ y := by
  have hA := arcs_length (M := M) (Q := Q) (E := E) hK
  obtain ⟨hA0⟩ := gs_last (M := M) (Q := Q) (L := L) hE
  -- the lower bound of `y`'s bucket
  have hlow : ∀ i, (b' < (M.gapStarts Q L E).length → i ≤ gs M Q L E (b' - 1)) →
      i ≤ E.length - 1 → 1 ≤ b' → kE M Q L E i ≤ y := by
    intro i hi hi' hb1
    rcases hy with ⟨rfl, -⟩ | ⟨-, hb2, hs, -⟩ | ⟨hbA, hs⟩
    · omega
    · rw [hA] at hb2
      rwd [key_s] at hs
      exact le_trans (kE_mono hsort (hi hb2) (auto gs_lt_len)) hs
    · rw [hA, key_s_last hK hE] at hs
      exact le_trans (auto kE_mono) hs
  grind [key_e, BktKey, key_e_last, gs_lt_gs]

/-! ## Three chords at one position -/

/-- **Three admissible chords attached at one walk position are not distinct**: each leaves the
position horizontally, to the east or to the west, and two leaving in the same direction are equal
(`Restore.ray_eq`). -/
theorem three_attach (hM : WalkAx M) {c₁ c₂ c₃ : Set Point} (h₁ : c₁ ∈ M.Adm) (h₂ : c₂ ∈ M.Adm)
    (h₃ : c₃ ∈ M.Adm) (a₁ : M.W.SideAttach c₁ p t) (a₂ : M.W.SideAttach c₂ p t)
    (a₃ : M.W.SideAttach c₃ p t) : c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  obtain ⟨o₁, ho₁, ho₁2, hc₁, ho₁D, ho₁o⟩ := Restore.attach_ray hM h₁ a₁
  obtain ⟨o₂, ho₂, ho₂2, hc₂, ho₂D, ho₂o⟩ := Restore.attach_ray hM h₂ a₂
  obtain ⟨o₃, ho₃, ho₃2, hc₃, ho₃D, ho₃o⟩ := auto Restore.attach_ray
  set w := M.W.sidePt p t
  have hd : ∀ o : Point, o ≠ w → o.2 = w.2 → o.1 - w.1 ≠ 0 := by grind
  have d₁ := hd o₁ ho₁ ho₁2
  rcases lt_or_gt_of_ne (mul_ne_zero d₁ (hd o₂ ho₂ ho₂2)) with h12 | h12
  · rcases lt_or_gt_of_ne (mul_ne_zero d₁ (hd o₃ ho₃ ho₃2)) with h13 | h13
    · right; right
      rw [hc₂, hc₃, auto Restore.ray_eq ho₂2 ho₃2 (by
          have := mul_pos_of_neg_of_neg h12 h13
          rw [show (o₁.1 - w.1) * (o₂.1 - w.1) * ((o₁.1 - w.1) * (o₃.1 - w.1)) =
          (o₁.1 - w.1) ^ 2 * ((o₂.1 - w.1) * (o₃.1 - w.1)) by ring] at this
          exact pos_of_mul_pos_right this (sq_nonneg _))]
    · right; left
      rw [hc₁, hc₃, Restore.ray_eq ho₁2 ho₃2 h13 ho₁D ho₃D ho₁o ho₃o]
  · left
    rw [hc₁, hc₂, Restore.ray_eq ho₁2 ho₂2 h12 ho₁D ho₂D ho₁o ho₂o]

section
variable (hok : M.ChordTriplesOK Q L)
include hok

/-- **Equal keys of event positions are equal positions** (edge and parameter). -/
theorem pos_eq_of_key (ha : a < 2 * L.length)
    (ha' : a' < 2 * L.length) (h : M.key Q (wposOf L a) = M.key Q (wposOf L a')) :
    (wposOf L a).edge = (wposOf L a').edge ∧ M.param Q (wposOf L a) = M.param Q (wposOf L a') := by
  obtain ⟨-, t0, t1, -⟩ := BuildNF.attach_wposOf hok ha
  obtain ⟨-, t0', t1', -⟩ := BuildNF.attach_wposOf hok ha'
  unfold Model.key at h
  have h1' : (wposOf L a).edge < (wposOf L a').edge + 1 := by exact_mod_cast (show ((wposOf L a).edge : ℝ) < (wposOf L a').edge + 1 by linarith)
  have h2' : (wposOf L a').edge < (wposOf L a).edge + 1 := by exact_mod_cast (show ((wposOf L a').edge : ℝ) < (wposOf L a).edge + 1 by linarith)
  grind

/-- The chords of a valid list are admissible. -/
theorem chordSet_adm (hk : k < L.length) :
    BuildOrder.chordSet M Q L k ∈ M.Adm :=
  hok.1.2.1 ⟨L.getD k (0, 0, 0), BuildOrder.getD_mem hk, rfl⟩

end

/-- **A smaller bucket means an earlier event** for the codes of new chords `L₂` appended to `L`:
the keys are ordered through an event key of `E`; equal keys would put three distinct chords (or
both ends of one chord) at one walk position. -/
theorem codeLe_of_bkt (hM : WalkAx M) {L₂ : List (ℕ × ℕ × ℕ)} (hok : M.ChordTriplesOK Q (L ++ L₂))
    (hK : 0 < L.length) (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (M.codeLe Q L)) (ha : 2 * L.length ≤ a)
    (ha2 : a < 2 * (L ++ L₂).length) (ha' : 2 * L.length ≤ a') (ha2' : a' < 2 * (L ++ L₂).length)
    (hx : BktKey M Q (buildNF M Q L E) (M.key Q (wposOf (L ++ L₂) a)) b)
    (hy : BktKey M Q (buildNF M Q L E) (M.key Q (wposOf (L ++ L₂) a')) b') (hbb : b < b') :
    M.codeLe Q (L ++ L₂) a a' := by
  have hElen : E.length = 2 * L.length := by rw [hperm.length_eq, List.length_range]
  obtain ⟨i, hi, hxi, hiy⟩ := auto bktKey_le hK _ hsort hx hy hbb
  rcases lt_or_eq_of_le (hxi.trans hiy) with hlt | heq
  · exact Or.inl hlt
  by_cases haa : a = a'
  · subst haa; grind [Core.Model.codeLe]
  exfalso
  have hlen : (L ++ L₂).length = L.length + L₂.length := List.length_append
  -- the old event
  have hc₀ : E.getD i 0 < 2 * L.length := by
    have hmem : E.getD i 0 ∈ E := by
      grind
    grind
  have hc₀' : E.getD i 0 < 2 * (L ++ L₂).length := by omega
  have hkc : M.key Q (wposOf (L ++ L₂) (E.getD i 0)) = kE M Q L E i := by
    rw [DownDrv.wposOf_append hc₀]; rfl
  have hxa : M.key Q (wposOf (L ++ L₂) a) = M.key Q (wposOf (L ++ L₂) (E.getD i 0)) := by
    grind
  have hya : M.key Q (wposOf (L ++ L₂) a') = M.key Q (wposOf (L ++ L₂) (E.getD i 0)) := by
    grind
  obtain ⟨e1, p1⟩ := pos_eq_of_key hok ha2 hc₀' hxa
  obtain ⟨e2, p2⟩ := pos_eq_of_key hok ha2' hc₀' hya
  by_cases hii : a / 2 = a' / 2
  · -- the two ends of one chord are distinct points
    have hlt := auto BuildNF.pos_lt' hM hok (i := a / 2)
    grind [wposOf, Model.pos]
  · have A₀ := BuildNF.attach_wposOf hok hc₀'
    have A₁ := BuildNF.attach_wposOf hok ha2
    have A₂ := BuildNF.attach_wposOf hok ha2'
    rw [e1, p1] at A₁
    rw [e2, p2] at A₂
    rcases three_attach hM (auto chordSet_adm) (auto chordSet_adm)
        (auto chordSet_adm) A₀ A₁ A₂ with h | h | h
    · have := BuildOrder.chordSet_inj hok (by omega) (by omega) h; omega
    · have := BuildOrder.chordSet_inj hok (by omega) (by omega) h; omega
    · exact hii (auto BuildOrder.chordSet_inj)
