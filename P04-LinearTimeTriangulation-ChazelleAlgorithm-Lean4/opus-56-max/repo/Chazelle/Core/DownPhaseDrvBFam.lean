module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBEmit

/-!
# Down-phase base (D9): the new chord list of the base case

For the current interior normal form `N = buildNF I Q L E` (`K = |L| > 0`), the base emits, region
by region, the records `regList` of the missing vertex chords (`newL`); for `K = 0` the whole
interior walk is the only region (`newL0`).

* `newL_ok`: `L ++ newL` is a valid chord list (`ChordTriplesOK`): the new chords are vertex chords
  of `Q` not in `S`, distinct within a region (`regList_nodup`) and across regions (their domain
  parts lie in distinct regions);
* `newL_full`: every vertex chord of `Q` is a chord of `L ++ newL` (B-M1 `full_in_region` and the
  completeness of the regions);
* `newL_length`: at most `2 n` new chords (they are distinct vertex chords);
* the same for `newL0` (`K = 0`).
-/

namespace Chazelle.Core.DrvB

@[expose] public section

open Set
open Chazelle.Visibility (DirInterior chordEnd chordSet chords OpenEdgePt)
open DrvR (ivB qE walkItems regHost)
open BuildNF (buildNF)

/-! ## The family of a chord list -/

variable {c : Set Point} {n r : ℕ}

/-- The chords of a list of triples. -/
def famL (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) : Set (Set Point) :=
  {c | ∃ x ∈ L, c = (recOf x).toSet M Q}

theorem famL_append (M : Model) (Q : Polygon) (L L₂ : List (ℕ × ℕ × ℕ)) :
    famL M Q (L ++ L₂) = famL M Q L ∪ famL M Q L₂ := by
  ext c; grind [famL]

/-- **The chords of `buildNF` are those of its list.** -/
theorem F_build (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) :
    (buildNF M Q L E).F M Q = famL M Q L := by
  ext c
  simp only [NF.F, BuildNF.buildNF, List.mem_map, List.mem_range, famL]
  constructor
  · rintro ⟨r, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨_, BuildOrder.getD_mem hi, rfl⟩
  · rintro_x
    unfold BuildNF.chordRec
    rw_getD
    rfl

/-- A vertex chord meets the interior. -/
theorem chord_dom_nonempty {Q : Polygon} (hQ : Q.Simple) (hc : c ∈ chords Q) :
    (c ∩ Q.interiorModel.D).Nonempty := by
  obtain_i_6
  have hpos := auto Visibility.chordParam_pos
  refine ⟨Visibility.rayPt (Q.vtx i) σ (Visibility.chordParam Q i σ / 2), ?_, ?_⟩
  · rw [auto Visibility.chordSet_eq_image]
    grind
  · exact (auto Visibility.chord_spec).2.2 _ (by linarith) (by linarith)

/-- The chords of `Q` are admissible chords of its interior model, at vertex heights. -/
theorem chords_family {Q : Polygon} (hQ : Q.Simple) (hc : c ∈ chords Q) :
    c ∈ Q.interiorModel.Adm := FullDegInt.hc_full hQ hc

/-! ## Points of a well-formed host -/

theorem host_pts_lt (hn : 0 < n) {H : Host} (hH : HostWF n H) :
    ∀ s ∈ H.pts n, s.Lt n := by
  intro s hs
  simp only [Host.pts, List.mem_flatMap] at hs
  obtain ⟨it, hit, hs⟩ := hs
  have hwf := hH it hit
  cases it with
  | run a ℓ =>
    simp only [HostItem.pts, List.mem_map, List.mem_range] at hs
    obtain ⟨k, -, rfl⟩ := hs
    exact Nat.mod_lt _ hn
  | pt x =>
    grind [HostItem.pts]

theorem wlist_mem {li : Bool} {pts : List SymPt} {s : SymPt} (h : s ∈ wlist li pts) : s ∈ pts := by
  unfold wlist at h; grind

/-! ## The new chords (`K > 0`) -/

/-- The walk-order points of the host of region `r`. -/
noncomputable def regPts (li : Bool) (n : ℕ) (N : NF) (r : ℕ) : List SymPt :=
  wlist li ((regHost li n N r).pts n)

/-- **The new chords of the base case** (`K > 0`): the records emitted by the regions. -/
noncomputable def newL (li : Bool) (Q : Polygon) (N : NF) : List (ℕ × ℕ × ℕ) :=
  (List.range N.nRegions).flatMap fun r => regList li Q (regPts li Q.n N r)

section K

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {li : Bool}

/-- The facts of one region. -/
theorem region_facts (X : DownMath.RegCtx Q L E reg r) (hli : li = true ↔ Q.LeftInside) :
    RegOK Q ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r)
      (polyOf Q (regPts li Q.n (buildNF Q.interiorModel Q L E) r)) ∧
      ∀ s ∈ regPts li Q.n (buildNF Q.interiorModel Q L E) r, s.Lt Q.n := by
  refine ⟨regOK_host X hli, fun s hs => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hwf⟩ := DownMath.walk_rep X hli
  exact host_pts_lt (by have := X.hQ.1; omega) (by grind [regHost, HostWF]) s (wlist_mem hs)

/-- The context of the base case (`K > 0`). -/
structure BaseCtx (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (reg : ℕ → Set Point)
    (li : Bool) : Prop where
  hQ : Q.Simple
  hdh : Q.DistinctHeights
  hL : Q.interiorModel.ChordTriplesOK Q L
  hperm : E.Perm (List.range (2 * L.length))
  hsort : E.Pairwise (Q.interiorModel.codeLe Q L)
  hK : 0 < L.length
  hregs : Q.interiorModel.NFRegs Q (buildNF Q.interiorModel Q L E) reg
  hli : li = true ↔ Q.LeftInside

section
variable (B : BaseCtx Q L E reg li)
include B

theorem BaseCtx.rc
    (hr : r < (buildNF Q.interiorModel Q L E).nRegions) : DownMath.RegCtx Q L E reg r :=
  ⟨B.hQ, B.hdh, B.hL, B.hperm, B.hsort, B.hK, B.hregs, hr⟩

theorem BaseCtx.fam :
    Q.interiorModel.ChordFamily Q ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) :=
  (DownMath.isNF_build B.hQ B.hL B.hperm B.hsort).1

/-- The facts of a new chord. -/
theorem newL_mem {x : ℕ × ℕ × ℕ}
    (hx : x ∈ newL li Q (buildNF Q.interiorModel Q L E)) :
    ∃ r, r < (buildNF Q.interiorModel Q L E).nRegions ∧
      x ∈ regList li Q (regPts li Q.n (buildNF Q.interiorModel Q L E) r) ∧
      (recOf x).toSet Q.interiorModel Q ∈ chords Q ∧
      (recOf x).toSet Q.interiorModel Q ∉ famL Q.interiorModel Q L ∧
      (recOf x).toSet Q.interiorModel Q ∩ Q.interiorModel.D ⊆ reg r ∧
      (recOf x).Attached Q.interiorModel Q ∧
      Q.interiorModel.ProperPos Q Q.n (recOf x).lpos ∧
      Q.interiorModel.ProperPos Q Q.n (recOf x).rpos ∧ x.1 < Q.n := by
  obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
  rw [List.mem_range] at hr
  obtain_hR_2
  have := auto regList_sound B.hQ B.hdh B.hli B.fam
  rw [F_build] at this
  grind

/-- **The new chord list is valid** with the old one. -/
theorem newL_ok :
    Q.interiorModel.ChordTriplesOK Q (L ++ newL li Q (buildNF Q.interiorModel Q L E)) := by
  have hL := B.hL
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- finite
    rw [show {c | ∃ x ∈ L ++ newL li Q (buildNF Q.interiorModel Q L E), c = (recOf x).toSet Q.interiorModel Q} =
        (fun x => (recOf x).toSet Q.interiorModel Q) '' {x | x ∈ L ++ newL li Q (buildNF Q.interiorModel Q L E)} by
        grind]
    exact (List.finite_toSet _).image _
  · rintro_c_5
    rcases List.mem_append.1 hx with hx | hx
    · exact hL.1.2.1 (by grind)
    · obtain ⟨-, -, -, h, -⟩ := newL_mem B hx
      exact chords_family B.hQ h
  · rintro_c_5
    rcases List.mem_append.1 hx with hx | hx
    · exact auto hL.1.2.2
    · obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := newL_mem B hx
      exact ⟨x.1, h, _, _, rfl⟩
  · -- distinct
    rw [List.map_append, List.nodup_append]
    refine ⟨hL.2.1, ?_, ?_⟩
    · unfold newL
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [List.mem_range] at hr
        obtain_hR_2
        exact regList_nodup B.hQ B.hdh B.hli B.fam hR hl
      · refine List.nodup_range.pairwise_of_forall_ne fun r hr r' hr' hrr => ?_
        rw [List.mem_range] at hr hr'
        refine List.disjoint_left.2 fun c hc hc' => hrr ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
        obtain ⟨x', hx', hxx⟩ := List.mem_map.1 hc'
        obtain_hR_2
        obtain ⟨hR', hl'⟩ := region_facts (B.rc hr') B.hli
        obtain ⟨hcQ, -, hcR, -⟩ := regList_sound B.hQ B.hdh B.hli B.fam hR hl hx
        obtain ⟨-, -, hcR', -⟩ := auto regList_sound B.hQ B.hdh B.hli B.fam
        obtain ⟨z⟩ := chord_dom_nonempty B.hQ hcQ
        rcases Chazelle.Chain.regionsIn_eq_or_disjoint (B.hregs.1.1 r hr) (B.hregs.1.1 r' hr') with h | h
        · exact auto B.hregs.1.2.1 r r'
        grind
    · intro c hc c' hc' hcc
      subst hcc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      obtain ⟨x', hx', hxx⟩ := List.mem_map.1 hc'
      obtain ⟨-, -, -, -, h, -⟩ := newL_mem B hx'
      exact h ⟨x, hx, hxx⟩
  · intro_x_3
    · exact hL.2.2.1 x hx
    · obtain ⟨-, -, -, -, -, -, h, -⟩ := newL_mem B hx
      omega
  · intro_x_3
    · exact hL.2.2.2 x hx
    · obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := newL_mem B hx
      omega

/-- **Every vertex chord of `Q` is a chord of the completed list.** -/
theorem newL_full :
    chords Q ⊆ famL Q.interiorModel Q (L ++ newL li Q (buildNF Q.interiorModel Q L E)) := by
  intro c hc
  rw [famL_append]
  by_cases hcS : c ∈ famL Q.interiorModel Q L
  · grind
  right
  have hFam := B.fam
  rw [F_build] at hFam
  obtain ⟨R, hR, hcR, -⟩ := auto DownDrv.full_in_region B.hQ
  rw [← F_build (E := E)] at hR
  obtain ⟨r, hr, rfl⟩ := B.hregs.1.2.2 R hR
  obtain ⟨hRo, hl⟩ := region_facts (B.rc hr) B.hli
  rw [F_build] at hRo
  obtain ⟨x, hx, hxc⟩ := auto regList_complete B.hQ B.hdh B.hli
  exact ⟨x, auto List.mem_flatMap.2, hxc.symm⟩

end

end K

/-! ## The new chords (`K = 0`) -/

/-- **The new chords of the base case** (`K = 0`): the records emitted by the whole walk. -/
noncomputable def newL0 (li : Bool) (Q : Polygon) : List (ℕ × ℕ × ℕ) :=
  regList li Q (wlist li (Host.pts Q.n [HostItem.run 0 (Q.n - 1)]))

section K0

variable {Q : Polygon} {li : Bool}

section
variable (hQ : Q.Simple)
include hQ

theorem run_pts_lt :
    ∀ s ∈ wlist li (Host.pts Q.n [HostItem.run 0 (Q.n - 1)]), s.Lt Q.n := by
  intro s hs
  have hn : 0 < Q.n := by have := hQ.1; omega
  refine host_pts_lt hn ?_ s (wlist_mem hs)
  grind [HostWF]

theorem regOK0 (hli : li = true ↔ Q.LeftInside) :
    RegOK Q ∅ Q.interiorModel.D (polyOf Q (wlist li (Host.pts Q.n [HostItem.run 0 (Q.n - 1)]))) := by
  rw [polyOf_wlist_run hQ hli]; exact regOK_empty hQ hli

/-- **The new chord list is valid** (`K = 0`). -/
theorem newL0_ok (hDH : Q.DistinctHeights)
    (hli : li = true ↔ Q.LeftInside) :
    Q.interiorModel.ChordTriplesOK Q (newL0 li Q) := by
  have hFam : Q.interiorModel.ChordFamily Q (∅) :=
    ⟨finite_empty, empty_subset _, by grind⟩
  have hR := regOK0 hQ hli
  have hl := run_pts_lt (li := li) hQ
  refine ⟨⟨?_, ?_, ?_⟩, auto regList_nodup, fun x hx => ?_, fun x hx => ?_⟩
  · rw [show {c | ∃ x ∈ newL0 li Q, c = (recOf x).toSet Q.interiorModel Q} =
        (fun x => (recOf x).toSet Q.interiorModel Q) '' {x | x ∈ newL0 li Q} by
        grind]
    exact (List.finite_toSet _).image _
  · rintro_c_5
    exact chords_family hQ (auto regList_sound).1
  · rintro_c_5
    exact ⟨x.1, (auto regList_sound).2.2.2.2.2.2, _, _, rfl⟩
  · exact (auto regList_sound).2.2.2.1
  · exact (auto regList_sound).2.2.2.2.2.2

/-- **Every vertex chord of `Q` is emitted** (`K = 0`). -/
theorem newL0_full (hDH : Q.DistinctHeights)
    (hli : li = true ↔ Q.LeftInside) :
    chords Q ⊆ famL Q.interiorModel Q (newL0 li Q) := by
  intro c hc
  obtain ⟨x, hx, hxc⟩ := auto regList_complete hQ hDH hli (regOK0 hQ hli) (run_pts_lt hQ) hc
    (notMem_empty c)
  exact ⟨x, hx, hxc.symm⟩

end

end K0

/-! ## The number of new chords -/

/-- **A valid list of vertex chords has at most `2 n` chords.** -/
theorem length_le_of_chords {Q : Polygon} {L₂ : List (ℕ × ℕ × ℕ)}
    (hnd : (L₂.map fun x => (recOf x).toSet Q.interiorModel Q).Nodup)
    (hc : ∀ x ∈ L₂, (recOf x).toSet Q.interiorModel Q ∈ chords Q) : L₂.length ≤ 2 * Q.n := by
  have h3 := Set.ncard_le_ncard (show ((L₂.map fun x => (recOf x).toSet Q.interiorModel Q).toFinset : Set (Set Point)) ⊆
      chords Q by
      intro c hc'
      simp only [List.coe_toFinset, mem_ofPred_eq, List.mem_map] at hc'
      grind) (Visibility.chords_finite Q)
  rw [Set.ncard_coe_finset, show (L₂.map fun x => (recOf x).toSet Q.interiorModel Q).toFinset.card = L₂.length by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]] at h3
  exact h3.trans (Visibility.chords_ncard_le Q)
