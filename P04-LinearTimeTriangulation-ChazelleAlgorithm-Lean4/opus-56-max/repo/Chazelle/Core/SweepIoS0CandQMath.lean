module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandAux

/-!
# The sweep RAM (WP-D), answers: the side-0 stop and table candidates of a query (mathematics)

For a query point `z` of `C₁` (not the shared vertex, not above the top of `C₂`) with its
arrival position `x = (zP, zPh)` in the walk of `C`:

* `query_h6`: a height code `0` of `x` is on a tour edge (`callOff` accepts `x`);
* `log_sorted`, `log_mono`: the log keys increase strictly in offset (the predicate of the binary
  search is downward closed);
* `search_eq`: the result of the binary search is a log record with the position `x`, if any;
* `bits_eq`: two positions with equal offsets are equal;
* `stop_match`, `tab_match`: a stop record or a regular table entry at `x` gives a log record
  with the position `x` whose slot is flagged, and a candidate origin for `z`;
* `slot_eq`: the origin in the slot is that candidate origin.
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set Programs SweepRam WalkEmbed Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {z o : Point} {σ : ℝ} {e h i j t B AL s zp zh : ℕ} {x y : WPos}

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {E : ℕ} {c₀ : Config}

/-! ## Small facts -/

theorem dS_eq (s : ℕ) : dS s = 1 ∨ dS s = -1 := by grind [dS]

/-- The slot of the query direction code `d`: the candidates point in direction `-dirOf d`. -/
def qS (d : ℕ) : ℕ := if d = 1 then 1 else 0

attribute [grind =] qS

theorem qS_le (d : ℕ) : qS d ≤ 1 := by grind

/-! ## The query position -/

/-- **A query position with height code `0` is on a tour edge.** -/
theorem query_h6 (hz : z ∈ J.left.set)
    (harr : Arrival J.whole.model.W z σ e (J.whole.model.param P.sheared ⟨e, h⟩))
    (h0 : h = 0) : 6 ≤ e := by
  subst h0
  by_contra h6
  have hbox := J.left.set_subset_box hz
  have hpt := harr.2.2.2.1
  have hp0 : J.whole.model.param P.sheared ⟨e, 0⟩ = 0 := rfl
  have hW : J.whole.model.W = J.whole.sideWalk J.whole.sideBeta := rfl
  obtain ⟨b0, b1, b2, b3, b4, b5, -⟩ := J.whole.sidePt_box J.whole.sideBeta 0
  have hR : J.left.radius = J.whole.radius := rfl
  obtain ⟨hx⟩ := hbox
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5) with he | he | he | he | he | he <;>
    grind
  all_goals grind

/-! ## The log in memory -/

section
variable (hA : AEnv P W X Ok J H N₁ N₂ E c₀)
include hA

/-- `AEnv` gives the base of the offsets at `sw 40`. -/
theorem aenv_gW : c₀.nreg (sw 40) = gW J := by
  obtain_h40
  grind [cstR, gW]

/-- **The log keys increase strictly in offset.** -/
theorem log_sorted (hij : i < j)
    (hj : j < rd c₀ bSweep 301) :
    off J.whole.model.W.n (c₀.nreg (sw 40))
        (J.whole.model.key P.sheared (logPos c₀.nmem (rd c₀ bSweep 300) i)) <
      off J.whole.model.W.n (c₀.nreg (sw 40))
        (J.whole.model.key P.sheared (logPos c₀.nmem (rd c₀ bSweep 300) j)) := by
  obtain ⟨-, ls, -, -, -, -, hlsl, hls, hL, -⟩ := hA.hout
  have hi : i < ls.length := by omega
  have hj' : j < ls.length := by omega
  have hsort := hL.2.2.2.1
  have hlen : (logOf J P.sheared N₂ ls).length = ls.length := by unfold logOf; simp
  have hp := auto List.pairwise_iff_getElem.1 hsort i j
  rw [← List.getD_eq_getElem _ (0, 0, ∅), ← List.getD_eq_getElem _ (0, 0, ∅)] at hp
  obtain ⟨a1, a2⟩ := logOf_getD J P.sheared N₂ hi
  obtain ⟨b1, b2⟩ := logOf_getD J P.sheared N₂ hj'
  rw [a1, a2, b1, b2] at hp
  obtain ⟨m1, m2, -⟩ := hls i hi
  obtain ⟨n1, n2, -⟩ := hls j hj'
  rw [aenv_gW hA]
  unfold logPos Model.key
  simp only
  rwa [m1, m2, n1, n2]

/-- The PosW facts of the log records. -/
theorem log_posW (hi : i < rd c₀ bSweep 301) :
    P.PosW J (c₀.nmem (rd c₀ bSweep 300 + 7 * i))
      (c₀.nmem (rd c₀ bSweep 300 + 7 * i + 1)) := by
  obtain ⟨-, ls, -, -, -, -, hlsl, hls, -, hlsW, -⟩ := hA.hout
  obtain ⟨m1, m2, -⟩ := auto hls i
  grind

/-! ## The binary search -/

/-- **The result of the search is the log record at the target**, if there is one. -/
theorem search_eq
    (ht1 : ∀ j, j < t → lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) x j)
    (ht2 : ∀ j, t ≤ j → j < rd c₀ bSweep 301 →
      ¬ lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) x j)
    (hi : i < rd c₀ bSweep 301)
    (hkey : J.whole.model.key P.sheared (logPos c₀.nmem (rd c₀ bSweep 300) i) =
      J.whole.model.key P.sheared x) : t = i := by
  by_contra hne
  have hlt : t < i := by grind [lsPr, logPos]
  apply ht2 t le_rfl (by omega)
  unfold lsPr
  rw [← hkey]
  exact auto log_sorted

/-- The predicate of the search is downward closed. -/
theorem log_mono (x : WPos) (hij : i ≤ j)
    (hj : j < rd c₀ bSweep 301)
    (h : lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) x j) :
    lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) x i := by
  rcases hij.lt_or_eq with hlt | rfl
  · exact lt_trans (auto log_sorted) h
  omega

/-- **Equal offsets give equal positions** (proper positions of the walk of `C`). -/
theorem bits_eq
    (hx : x.edge < J.whole.model.W.n) (hy : y.edge < J.whole.model.W.n)
    (hpx : J.whole.model.ProperPos P.sheared P.n x)
    (hpy : J.whole.model.ProperPos P.sheared P.n y)
    (h1 : ¬ off J.whole.model.W.n (c₀.nreg (sw 40)) (J.whole.model.key P.sheared x) <
      off J.whole.model.W.n (c₀.nreg (sw 40)) (J.whole.model.key P.sheared y))
    (h2 : ¬ off J.whole.model.W.n (c₀.nreg (sw 40)) (J.whole.model.key P.sheared y) <
      off J.whole.model.W.n (c₀.nreg (sw 40)) (J.whole.model.key P.sheared x)) :
    x.edge = y.edge ∧ J.whole.model.param P.sheared x =
      J.whole.model.param P.sheared y := by
  have heq := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  rw [aenv_gW hA] at heq
  have kx0 : 0 ≤ J.whole.model.key P.sheared x := by
    unfold Model.key; have := hpx.1; positivity
  have ky0 : 0 ≤ J.whole.model.key P.sheared y := by
    unfold Model.key; have := hpy.1; positivity
  have kxn : J.whole.model.key P.sheared x < J.whole.model.W.n := by
    unfold Model.key; have := hpx.2.1
    have : (x.edge : ℝ) + 1 ≤ J.whole.model.W.n := by exact_mod_cast hx
    linarith
  have kyn : J.whole.model.key P.sheared y < J.whole.model.W.n := by
    unfold Model.key; have := hpy.2.1
    have : (y.edge : ℝ) + 1 ≤ J.whole.model.W.n := by exact_mod_cast hy
    linarith
  exact key_split hpx.1 hpx.2.1 hpy.1 hpy.2.1 (auto off_inj (by positivity) (gW_lt J))

end

/-! ## Matches -/

/-- **The origin in a flagged slot** at a log record with the point `z` is the candidate origin
of `z` in the direction of the slot. -/
theorem slot_eq (hP : J.P.Simple) {m : ℕ → ℕ}
    (hslot : SlotOK P J m B AL i s) (hf : m (slotA B i s) = 1) (hpt : logPt P J m AL i = z)
    (hz : z ∈ J.left.set) (hzs : z ≠ J.shared) (hz2 : z.2 ≤ J.right.top.2)
    (ho : CandAt J o (dS s) z) :
    J.right.model.pos P.sheared ⟨m (slotA B i s + 1), m (slotA B i s + 2)⟩ = o := by
  obtain ⟨-, -, hc⟩ := hslot.2 hf
  rw [hpt] at hc
  exact cand_unique (dS_eq s) hc ho (auto z_mem_right_dom) (z_not_mem_whole_dom hz)

section
variable (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hX : AuxCore P J N₂ c₀)
  (harr : Arrival J.whole.model.W z σ zp (J.whole.model.param P.sheared ⟨zp, zh⟩))
include hA hX harr

/-- **A stop record at the query position** is attached at a log record with that position,
whose slot (of its direction) is flagged, and its origin is a candidate origin of `z`. -/
theorem stop_match
    {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hrsl : rs.length = rd c₀ bSweep 201)
    (hrs : StopRecsAt c₀.nmem (rd c₀ bSweep 200) rs) {r : ℕ × ℕ × ℕ × ℕ × ℕ} (hr : r ∈ rs)
    (hr1 : r.1 = zp)
    (hr2 : J.whole.model.param P.sheared ⟨r.1, r.2.1⟩ =
      J.whole.model.param P.sheared ⟨zp, zh⟩) :
    ∃ i, i < rd c₀ bSweep 301 ∧
      logPos c₀.nmem (rd c₀ bSweep 300) i = ⟨zp, (logPos c₀.nmem (rd c₀ bSweep 300) i).hgt⟩ ∧
      J.whole.model.param P.sheared (logPos c₀.nmem (rd c₀ bSweep 300) i) =
        J.whole.model.param P.sheared ⟨zp, zh⟩ ∧
      c₀.nmem (slotA (c₀.nreg sB) i (sOf r.2.2.2.2)) = 1 ∧
      CandAt J (stopOrig J P.sheared N₂ r.2.2.1 r.2.2.2.1 r.2.2.2.2) (dirOf r.2.2.2.2) z := by
  obtain ⟨rs₀, ls₀, hl0, hrs0, hS, hW0, -⟩ := hA.hout
  have heq := stopRecs_unique hrs hrs0 (by omega)
  subst heq
  obtain ⟨x, hx, hxr⟩ := List.getElem_of_mem hr
  have hfx := hrs x hx
  rw [auto List.getD_eq_getElem, hxr] at hfx
  obtain ⟨f1, f2, -, -, f5⟩ := hfx
  obtain ⟨-, -, -, -, -, hst, -⟩ := hX
  obtain ⟨i, hi, e1, e2, e3⟩ := auto hst x
  rw [f1, f2] at e2
  rw [f1, hr1] at e1
  rw [f5] at e3
  obtain ⟨-, hk, -, hk1⟩ := hW0 r hr
  obtain ⟨hc, -⟩ := auto stop_cand J hA.hNF₂
  refine ⟨i, hi, ?_, e2.trans hr2, e3, ?_⟩
  · grind [logPos]
  · rw [hr2, hr1, harr.2.2.2.1] at hc; omega

/-- **A regular table entry at the query position** is attached at a log record with that
position, whose slot (of its direction) is flagged; its origin is a candidate origin of `z`. -/
theorem tab_match
    (hj : j < 2 * N₂.nChords)
    (hT : tabOf J P.sheared c₀.nmem (rd c₀ bSweep 302) j =
      some (zp, J.whole.model.param P.sheared ⟨zp, zh⟩))
    (hv : ValidO J P.sheared N₂ j) :
    ∃ i, i < rd c₀ bSweep 301 ∧
      logPos c₀.nmem (rd c₀ bSweep 300) i = ⟨zp, (logPos c₀.nmem (rd c₀ bSweep 300) i).hgt⟩ ∧
      J.whole.model.param P.sheared (logPos c₀.nmem (rd c₀ bSweep 300) i) =
        J.whole.model.param P.sheared ⟨zp, zh⟩ ∧
      c₀.nmem (slotA (c₀.nreg sB) i (j % 2)) = 1 ∧
      CandAt J (J.endOrigin P.sheared N₂ j) (endDir j) z := by
  obtain ⟨rs₀, ls₀, -, -, -, -, -, -, -, -, hTab, -⟩ := hA.hout
  have hflag : c₀.nmem (rd c₀ bSweep 302 + 3 * j) = 1 := by
    unfold tabOf at hT; grind
  have hT' := hT
  unfold tabOf at hT'
  rw [ite_eq_left hflag] at hT'
  simp only [Option.some.injEq, Prod.mk.injEq] at hT'
  obtain ⟨g1, g2⟩ := hT'
  obtain ⟨-, -, -, -, -, -, htb⟩ := hX
  obtain ⟨i, hi, e1, e2, e3⟩ := auto htb j
  rw [g1] at e1
  rw [g2] at e2
  obtain ⟨hc, -⟩ := tab_cand J hTab hj hv.1 hv.2.1 hv.2.2 hT
  refine ⟨i, hi, ?_, e2, e3, ?_⟩
  · grind [logPos]
  · rw [harr.2.2.2.1] at hc; omega
