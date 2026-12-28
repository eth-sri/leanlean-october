module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseMathWalk

/-!
# Down phase, math (H-R1): the symbolic points the driver writes for one arc

For a region `r` of `N = buildNF I Q L E` (`RegCtx`): the point `DrvR.ptI li n x isEnd` written
for a chord position `x` represents its host key when `isEnd` is set exactly at arc ends
(`ptSym_rep`; `start_rep`, `end_rep`, `junc_rep`), and the run items of an arc represent its inner
walk vertices (`run_rep`).
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open DownHost
open BuildNF (buildNF)
open DrvR (ivB qE atVtx ptI runCnt runItems arcItems walkItems regHost)

variable {R : Set Point} {i : ℕ} {li isEnd : Bool}

/-- **The setting of a region record of `buildNF`** (the hypotheses of `DrvR.HostR1Spec`). -/
structure RegCtx (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (reg : ℕ → Set Point)
    (r : ℕ) : Prop where
  hQ : Q.Simple
  hdh : Q.DistinctHeights
  hL : Q.interiorModel.ChordTriplesOK Q L
  hperm : E.Perm (List.range (2 * L.length))
  hsort : E.Pairwise (Q.interiorModel.codeLe Q L)
  hK : 0 < L.length
  hregs : Q.interiorModel.NFRegs Q (buildNF Q.interiorModel Q L E) reg
  hr : r < (buildNF Q.interiorModel Q L E).nRegions

/-- The symbolic point inside `DrvR.ptI`. -/
def ptSym (li : Bool) (n : ℕ) (x : WPos) (isEnd : Bool) : SymPt :=
  .onEdge (qE li n (if isEnd && atVtx li n x then (x.edge + n - 1) % n else x.edge)) (x.hgt - 1)

theorem ptI_eq (li : Bool) (n : ℕ) (x : WPos) (isEnd : Bool) :
    ptI li n x isEnd = .pt (ptSym li n x isEnd) := rfl

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {r : ℕ}

/-- An arc end is preceded by an arc gap. -/
theorem arcGap_prev_of_end {S : Set (Set Point)} (hQ : Q.Simple)
    (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
    (hR : R ∈ Q.interiorModel.regions S) (hi : i < nk Q.interiorModel S R) {a : ℝ}
    (harc : Q.interiorModel.IsArc S R a (hk Q.interiorModel S R i)) :
    ArcGap Q.interiorModel S R (prevIdx (nk Q.interiorModel S R) i) := by
  have h3 := auto three_le_nk
  obtain ⟨i_l, d, hD⟩ := auto arc_keys (walkAx_interiorModel hQ) hFam.2.1 hFam.1
  have hidx := hk_inj (walkAx_interiorModel hQ) hFam.2.1 hFam.1 (auto Nat.mod_lt) hi hD.hr
  have hd0 := hD.hd0
  rw [show prevIdx (nk Q.interiorModel S R) i = (i_l + (d - 1)) % nk Q.interiorModel S R by
      rw [show i = ((i_l + (d - 1)) % nk Q.interiorModel S R + 1) % nk Q.interiorModel S R by
          grind]; exact prevIdx_succ (auto Nat.mod_lt)]
  exact auto arcData_gap

/-- **The symbolic point of a chord position represents its host key**, when `isEnd` marks
exactly the vertex keys after an arc gap. -/
theorem ptSym_rep {N : NF} (hN : Q.interiorModel.IsNF Q N)
    (hdh : Q.DistinctHeights) (hli : li = true ↔ Q.LeftInside) {x : WPos}
    (hx : ChordPos N x)
    (hki : hk Q.interiorModel (N.F Q.interiorModel Q) R i = Q.interiorModel.key Q x)
    (hex : hk Q.interiorModel (N.F Q.interiorModel Q) R i ∈
      exitKeys Q.interiorModel (N.F Q.interiorModel Q) R)
    (hend : Q.interiorModel.key Q x = ⌊Q.interiorModel.key Q x⌋₊ →
      (isEnd = true ↔ ArcGap Q.interiorModel (N.F Q.interiorModel Q) R
        (prevIdx (nk Q.interiorModel (N.F Q.interiorModel Q) R) i))) :
    RepPt li Q (N.F Q.interiorModel Q) R i (ptSym li Q.n x isEnd) := by
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨-, hA, ek, eh, hh⟩ := auto chordPos_attach
  have hfl : ⌊Q.interiorModel.key Q x⌋₊ = x.edge := by rw [ek, floor_add hA.2.1 hA.2.2.1]
  right
  refine ⟨hex, x.hgt - 1, by omega, ?_, ?_⟩
  · rw [hki, ek, hostPt_eq _ hA.2.1 hA.2.2.1, eh, Nat.add_sub_cancel]; grind
  · rw [hki]
    by_cases hb : (isEnd && atVtx li Q.n x) = true
    · have hb' := hb
      simp only [Bool.and_eq_true] at hb'
      have hint := (atVtx_iff hN hdh hli ⟨c, hc, hxc⟩).1 hb'.2
      left
      refine ⟨hint, by grind, ?_⟩
      grind [ptSym]
    · right
      refine ⟨fun ⟨hint, hAp⟩ => hb ?_, ?_⟩
      · simp only [Bool.and_eq_true]
        exact ⟨by grind, (atVtx_iff hN hdh hli ⟨c, hc, hxc⟩).2 hint⟩
      grind [ptSym]
