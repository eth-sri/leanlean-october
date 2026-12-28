module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvDLoc
public import Chazelle.Core.RestoreRound

/-!
# Down-phase restoration rounds (D8), part 3: the mathematics of one round

After the region loop of a round on `N = buildNF M Q L E`, the new chords `newL` (pairs of a high
region and the triple found for it, `Restore.NewOK`) are appended to `L`, and every new event code
`2 |L| + q` has a bucket `bk q` with the bucket condition on an arc of its own region (`BktOK`).

* `round_ok`: the list `L ++ L₂` is valid, the buckets are at most `A` (the number of arcs),
  ordered (`codeLe`), and of at most two codes each — the precondition of the splice;
* `round_family`: the normal form of `L ++ L₂` (for any sorted event list) has a family containing
  the old one, with degree `≤ max D (d - 1)`, still `γ`-semigranular, and
  `|L ++ L₂| + 1 ≤ 2 (|L| + 1)`.
-/

namespace Chazelle.Core.DrvD

@[expose] public section

open BuildNF (wposOf buildNF)
open Restore (FoundOK NewOK newSet highList degOf oldL)

variable {newL : List (ℕ × (ℕ × ℕ × ℕ))} {q i r D d γ : ℕ} {reg : ℕ → Set Point}

variable {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-- The walk position of end `s` (`0` left, `1` right) of a chord triple. -/
def endPos (t : ℕ × ℕ × ℕ) (s : ℕ) : WPos :=
  if s = 0 then ⟨t.2.1, t.1 + 1⟩ else ⟨t.2.2, t.1 + 1⟩

/-- The default pair of `newL`. -/
abbrev dflt : ℕ × (ℕ × ℕ × ℕ) := (0, 0, 0, 0)

theorem getD_map_snd (i : ℕ) :
    (newL.map Prod.snd).getD i (0, 0, 0) = (newL.getD i dflt).2 := by
  grind

/-- The positions of the new event codes. -/
theorem wposOf_new {L₂ : List (ℕ × ℕ × ℕ)} (_hq : q < 2 * L₂.length) :
    wposOf (L ++ L₂) (2 * L.length + q) = endPos (L₂.getD (q / 2) (0, 0, 0)) (q % 2) := by
  grind [CRec.rpos, recOf, wposOf, BuildRegions.crec, CRec.lpos, endPos]

/-- **The buckets of the new events** written by the region loop: for every new code `q` the
bucket condition of its position, on an arc of the region of its chord. -/
structure BktOK (M : Model) (Q : Polygon) (N : NF) (newL : List (ℕ × (ℕ × ℕ × ℕ)))
    (bk : ℕ → ℕ) : Prop where
  key : ∀ q, q < 2 * newL.length →
    BktKey M Q N (M.key Q (endPos (newL.getD (q / 2) dflt).2 (q % 2))) (bk q)
  arc : ∀ q, q < 2 * newL.length →
    arcOfB N.arcs.length (bk q) ∈ (N.region (newL.getD (q / 2) dflt).1).arcs

theorem getD_mem' (hi : i < newL.length) :
    newL.getD i dflt ∈ newL := by
  grind

/-- The region records of `buildNF`. -/
theorem region_buildNF (hr : r < L.length + 1) :
    (buildNF M Q L E).region r =
      ⟨BuildNF.regArcs M Q L E r, BuildNF.regChords M Q L E r, BuildNF.regWt M Q L E r⟩ := by
  grind [NF.region, buildNF]

/-- Without chords there are no high regions. -/
theorem newL_nil
    (hnew : NewOK M Q (buildNF M Q L E) reg D newL) (hK : L.length = 0) : newL = [] := by
  rcases newL with _ | ⟨p, newL⟩
  · rfl
  · exfalso
    have hp : p.1 ∈ (p :: newL).map Prod.fst := by simp
    rw [hnew.fst, Restore.mem_highList] at hp
    grind [NF.nRegions, degOf, region_buildNF, buildNF, BuildNF.regChords]

set_option hygiene false

local macro "have_hM_5" : tactic => `(tactic| (
    have hM := walkAx_of_goodModel hGM
    obtain ⟨hNF, hmap, -⟩ := auto BuildNF.isNF_goodModel
    have holdL : oldL (buildNF M Q L E) = L := hmap))

section
variable (hGM : M.GoodModel) (hok : M.ChordTriplesOK Q L)
  (hperm : E.Perm (List.range (2 * L.length))) (hsort : E.Pairwise (M.codeLe Q L))
  (hregs : M.NFRegs Q (buildNF M Q L E) reg) (hnew : NewOK M Q (buildNF M Q L E) reg D newL)
include hGM hok hperm hsort hregs hnew

/-- **The precondition of the splice after the region loop of a round.** -/
theorem round_ok
    {bk : ℕ → ℕ} (hbk : BktOK M Q (buildNF M Q L E) newL bk) :
    M.ChordTriplesOK Q (L ++ newL.map Prod.snd) ∧
    (∀ q, q < 2 * (newL.map Prod.snd).length → bk q ≤ (buildNF M Q L E).arcs.length) ∧
    (∀ q q', q < 2 * (newL.map Prod.snd).length → q' < 2 * (newL.map Prod.snd).length →
      bk q < bk q' →
      M.codeLe Q (L ++ newL.map Prod.snd) (2 * L.length + q) (2 * L.length + q')) ∧
    (∀ b, DrvR.bcnt bk (2 * (newL.map Prod.snd).length) b ≤ 2) := by
  have_hM_5
  have hok' : M.ChordTriplesOK Q (L ++ newL.map Prod.snd) := by
    have := auto Restore.round_list_ok
    grind
  rw [List.length_map]
  have hkey : ∀ q, q < 2 * newL.length →
      M.key Q (wposOf (L ++ newL.map Prod.snd) (2 * L.length + q)) =
        M.key Q (endPos (newL.getD (q / 2) dflt).2 (q % 2)) := by
    grind [wposOf_new]
  refine ⟨hok', fun q hq => (hbk.key q hq).le, fun q q' hq hq' hbb => ?_, fun b => ?_⟩
  · rcases Nat.eq_zero_or_pos L.length with hK | hK
    · grind [newL_nil]
    · have hlen : (L ++ newL.map Prod.snd).length = L.length + newL.length := by simp
      refine codeLe_of_bkt hM hok' hK hperm hsort (by omega) (by omega) (by omega)
        (by omega) ?_ ?_ hbb
      all_goals grind [BktOK.key]
  · refine bcnt_le_two fun q q' hq hq' hb hb' => ?_
    have ha := hbk.arc q hq
    have ha' := hbk.arc q' hq'
    rw [hb] at ha
    rw [hb'] at ha'
    have e1 := ((hregs.2.2.1.2.2.2 _ ((fun q hq => hnew.lt (by grind)) q hq) _).1 ha).2
    have e2 := ((hregs.2.2.1.2.2.2 _ ((fun q hq => hnew.lt (by grind)) q' hq') _).1 ha').2
    exact (hnew.nodup_fst.getElem_inj_iff).1 (show (newL.map Prod.fst)[q / 2]'(by grind) =
        (newL.map Prod.fst)[q' / 2]'(by grind) by
        grind)

/-- **The family after a round.** -/
theorem round_family
    (hdeg : M.DegLe ((buildNF M Q L E).F M Q) d)
    (hsg : M.Semigranular ((buildNF M Q L E).F M Q) γ) (E' : List ℕ)
    (hperm' : E'.Perm (List.range (2 * (L ++ newL.map Prod.snd).length)))
    (hsort' : E'.Pairwise (M.codeLe Q (L ++ newL.map Prod.snd))) :
    (buildNF M Q L E).F M Q ⊆ (buildNF M Q (L ++ newL.map Prod.snd) E').F M Q ∧
      M.DegLe ((buildNF M Q (L ++ newL.map Prod.snd) E').F M Q) (max D (d - 1)) ∧
      M.Semigranular ((buildNF M Q (L ++ newL.map Prod.snd) E').F M Q) γ ∧
      (L ++ newL.map Prod.snd).length + 1 ≤ 2 * (L.length + 1) := by
  have_hM_5
  obtain ⟨-, hmap', -⟩ := BuildNF.isNF_goodModel hGM (by
      have := auto Restore.round_list_ok
      grind) hperm' hsort'
  have hdata := auto Restore.round_data
  have hlenNew : newL.length ≤ L.length + 1 := by
    have := congrArg List.length hnew.fst
    grind [NF.nRegions, highList, buildNF]
  rw [show (buildNF M Q (L ++ newL.map Prod.snd) E').F M Q =
      (buildNF M Q L E).F M Q ∪ newSet M Q newL by
      rw [Gran.F_of_map hmap', ← Restore.round_lset, holdL]]
  refine ⟨Set.subset_union_left, Restore.round_degLe hM hNF.1.2.1 hNF.1.1 hdata hdeg (Restore.round_all hNF hregs hnew), Restore.semigranular_mono hM Set.subset_union_left
    (Set.union_subset hNF.1.2.1 hdata.adm) (hNF.1.1.union hdata.fin) hsg, ?_⟩
  grind
