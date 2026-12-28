module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopFace2

/-!
# The sweep (WP-D), stage 2: the regions faced at a position of the walk of `C₂` (task F, RAM 2)

`frTail pe ph dst ye yh src` (after `frLoc pe ph`): normalise the arc end `(ye, yh)`, set
`dst := lR1` (the region of the arc at `j`), and if the position `x = (pe, ph)` is a walk vertex
of the tour (edge `≥ 6`, normalised height code `0`) and the arc end is that vertex, `dst := src`
(the region of the arc at `j + 1` for the end, at `j - 1` for the start).  `frTail_irs`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {dst ye yh src pe ph : ℕ}

def frGE : ℕ := sw 1206
def frGH : ℕ := sw 1207

attribute [grind =] frGE frGH

/-- `dst := src` if `x` (normalised in `frGE, frGH`) is a vertex and equals the end `(ye, yh)`. -/
def frChk (dst ye yh src : ℕ) : Stmt :=
  .ifLtN K0 frGH .skip (.ifLtN ye frGE .skip (.ifLtN frGE ye .skip
    (.ifLtN K0 yh .skip (block [.copyN dst src]))))

/-- The tail of one side. -/
def frTail (pe ph dst ye yh src : ℕ) : Stmt :=
  normS (sw 21) ye yh fO ;; block [.copyN dst lR1] ;;
    .ifLtN pe K6 .skip (block [.copyN frGE pe, .copyN frGH ph] ;;
      normS (sw 21) frGE frGH fO ;; frChk dst ye yh src)

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem frChk_irs (hI : IInv W c₀ c) (hk0 : c.nreg K0 = 0)
    (hd : 240700 ≤ dst ∧ dst < 250000) :
    IRS P W c₀ (frChk dst ye yh src) c 9 (fun c' =>
      c'.nreg dst = (if c.nreg frGH = 0 ∧ c.nreg ye = c.nreg frGE ∧ c.nreg yh = 0 then c.nreg src
        else c.nreg dst) ∧
      keeps c' c [dst] ∧ c'.nmem = c.nmem) := by
  unfold frChk
  by_cases h0 : c.nreg K0 < c.nreg frGH
  · refine (IRS.ifT h0 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩)).mono (by omega)
      fun _ h => h
    rwd [ite_eq_right]
  by_cases h1 : c.nreg ye < c.nreg frGE
  · refine (IRS.ifF h0 (IRS.ifT h1 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩))).mono
      (by omega) fun _ h => h
    rwd [ite_eq_right]
  by_cases h2 : c.nreg frGE < c.nreg ye
  · refine (IRS.ifF h0 (IRS.ifF h1 (IRS.ifT h2 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩))))
      |>.mono (by omega) fun _ h => h
    rwd [ite_eq_right]
  by_cases h3 : c.nreg K0 < c.nreg yh
  · refine (IRS.ifF h0 (IRS.ifF h1 (IRS.ifF h2 (IRS.ifT h3
      (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩))))) |>.mono (by omega) fun _ h => h
    rwd [ite_eq_right]
  · refine (IRS.ifF h0 (IRS.ifF h1 (IRS.ifF h2 (IRS.ifF h3 (IRS.block [.copyN dst src] hI
      ⟨iscr_sw hd.1 hd.2, trivial⟩))))).mono (by simp) ?_
    rintro_c_2
    · simp only [regB, regI, upd, ite_true]
      grind
    · simp only [regB, regI, upd, ite_eq_right hr]

/-- `nhgt` vanishes exactly at parameter `0`. -/
theorem nhgt_zero_iff {M : Model} {Q : Polygon} (x : WPos) :
    nhgt M Q x = 0 ↔ M.param Q x = 0 := by
  grind [nhgt, Model.param, Core.Model.normOf]

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The tail of one side.** -/
theorem frTail_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hpe : sw 4110 ≤ pe ∧ pe ≤ sw 4113) (hph : sw 4110 ≤ ph ∧ ph ≤ sw 4113)
    (hdst : dst = sw 4114 ∨ dst = sw 4115) (hye : sw 1200 ≤ ye ∧ ye ≤ sw 1203)
    (hyh : sw 1200 ≤ yh ∧ yh ≤ sw 1203) (hyy : ye ≠ yh) (hsrc : src = lR0 ∨ src = lR2)
    {Y : WPos} (vye : c.nreg ye = Y.edge) (vyh : c.nreg yh = Y.hgt)
    (hYpp : J.right.model.ProperPos P.sheared P.n Y)
    (hYe : Y.edge < J.right.model.W.n)
    (hYy : Y.edge < 6 → Y.edge ≠ 0 → Y.edge ≠ 2 → Y.edge ≠ 4 →
      |(J.right.model.pos P.sheared Y).2| < J.right.radius)
    (hxe : c.nreg pe < J.right.model.W.n)
    (hxpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg pe, c.nreg ph⟩)
    (hroom : c.nreg ALLOC + 22100 ≤ W) :
    IRS P W c₀ (frTail pe ph dst ye yh src) c 22100 (fun c' =>
      c'.nreg dst = (if 6 ≤ c.nreg pe ∧
          nhgt J.right.model P.sheared ⟨c.nreg pe, c.nreg ph⟩ = 0 ∧
          Y.edge = c.nreg pe ∧ nhgt J.right.model P.sheared Y = 0
        then c.nreg src else c.nreg lR1) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ dst → (r < sw 1200 ∨ sw 1207 < r) → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hfO : fO = sw 1204 := rfl
  have hfrGE : frGE = sw 1206 := rfl
  have hfrGH : frGH = sw 1207 := rfl
  have hd : 240700 ≤ dst ∧ dst < 250000 := by grind
  refine IRS.mono (K := 11015 + (1 + (11015 + 2 + 7 + 9 + 2))) (IRS.seq
    (auto normS_irs hI (E.hK.fix hI) (E.ctx2' hI)
      _
      _
      _ (by rw [vye, vyh]; omega) (by rw [vye, vyh]; omega)) ?_) (by norm_num) fun _ h => h
  rintro c₁ hI₁ - hA₁' ⟨v1e, v1h, k1, hA1, hm1⟩
  rw [vye, vyh] at v1h
  rw [vye] at v1e
  have keep1 : agreesOn r c₁ c, bandOf r ∉ oracleBands → (r < sw 1200 ∨ sw 1207 < r) → r ≠ ALLOC := fun r h1 h2 h3 =>
    auto k1 r
  have nsw : ∀ q, (sw 4000 ≤ q ∧ q < sw 5000) ∨ (sw 600 ≤ q ∧ q < sw 700) ∨
      (sw 1100 ≤ q ∧ q < sw 1200) → bandOf q ∉ oracleBands ∧ (q < sw 1200 ∨ sw 1207 < q) ∧
      q ≠ ALLOC := by
    intro q hq
    refine ⟨not_oracle_sw (by grind) (by grind),
      by grind⟩
  refine IRS.seq (IRS.block [.copyN dst lR1] hI₁ ⟨iscr_sw hd.1 hd.2, trivial⟩) ?_
  rintro c₂ hI₂ hA₂ hA₂' hc2
  have v2 : c₂.nreg dst = c.nreg lR1 := by
    rw [hc2]; simp only [regB, regI, upd, ite_true]
    grind
  have k2 : keeps c₂ c₁ [dst] := fun r hr => by
    rw [hc2]; simp only [regB, regI, upd, ite_eq_right hr]
  have hm2 : c₂.nmem = c₁.nmem := by grind
  have hdpe : pe ≠ dst := by rcases hdst with rfl | rfl <;> grind <;> omega
  have hdph : ph ≠ dst := by rcases hdst with rfl | rfl <;> grind <;> omega
  have e2pe : c₂.nreg pe = c.nreg pe := by
    grind
  have e2K6 := (E.hK.fix hI₂).2.2.1
  by_cases hb : c₂.nreg pe < c₂.nreg K6
  · -- a box position: the default
    refine (IRS.ifT hb (IRS.skip (K := 0) hI₂ ⟨?_, by grind, ?_, ?_⟩)).mono (by omega)
      fun _ h => h
    all_goals grind
  refine IRS.mono (IRS.ifF hb ?_) (K := 2 + (11015 + 9) + 2) (by omega) fun _ h => h
  rw [e2pe, e2K6] at hb
  -- 3. copy `x` and normalise it
  refine IRS.seq (IRS.block [.copyN frGE pe, .copyN frGH ph] hI₂
    ⟨auto iscr_sw,
      auto iscr_sw, trivial⟩) ?_
  rintro c₃ hI₃ hA₃ hA₃' hc3
  have hfrGEph : frGE ≠ ph := by grind
  have v3E : c₃.nreg frGE = c.nreg pe := by
    rw [hc3]; exact e2pe
  have v3H : c₃.nreg frGH = c.nreg ph := by
    rw [hc3]; simp only [regB, regI, upd, ite_true]
    grind
  have k3 : keeps c₃ c₂ [frGE, frGH] := fun r h1 h2 => by
    rw [hc3]; simp only [regB, regI, upd, ite_eq_right h1, ite_eq_right h2]
  refine IRS.seq (auto normS_irs hI₃
    (E.hK.fix hI₃) (E.ctx2' hI₃)
    _
    ⟨by grind, by grind,
      by grind, by grind,
      by grind, by grind,
      by grind⟩) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨v4E, v4H, k4, hA4, hm4⟩
  rw [v3E] at v4E
  rw [v3E, v3H] at v4H
  have nO : agreesOn q c₄ c₂, (q < sw 1204 ∨ sw 1207 < q) → q ≠ frGE → q ≠ frGH → bandOf q ∉ oracleBands →
      q ≠ ALLOC := fun q h1 h2 h3 h4 h5 => by
    rw [auto k4 q, k3 q h2 h3]
  have ry : agreesOn q c₄ c₁, sw 1200 ≤ q → q ≤ sw 1203 := fun q h1 h2 => by
    rw [auto nO q _ _
      _ (not_oracle_sw (by grind)
        (by grind))]
    exact k2 q (by rcases hdst with rfl | rfl <;> grind <;> omega)
  have hsrcR : sw 1109 ≤ src ∧ src ≤ sw 1111 := by
    rcases hsrc with rfl | rfl <;> grind <;> simp [lR0, lR2, sw]
  have r4src : c₄.nreg src = c.nreg src := by
    rw [auto nO src,
      k2 _ (by rcases hdst with rfl | rfl <;> grind <;> omega)]
    grind
  refine (frChk_irs hI₄ ((E.hK.fix hI₄).1) hd).mono le_rfl ?_
  rintro c₅ ⟨v5, k5, hm5⟩
  have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := auto k3
  have hA2 : c₂.nreg ALLOC = c₁.nreg ALLOC := auto k2
  have hA5 : c₅.nreg ALLOC = c₄.nreg ALLOC := auto k5
  refine ⟨?_, fun r h1 h2 h3 h4 => ?_, by omega, fun a ha => ?_⟩
  · rw [v5, v4H, show c₄.nreg ye = Y.edge by grind, show c₄.nreg yh = nhgt J.right.model P.sheared Y by rw [ry yh hyh.1 hyh.2, v1h], v4E, r4src, show c₄.nreg dst = c.nreg lR1 by
        rw [auto nO dst (Or.inr (by rcases hdst with rfl | rfl <;> grind <;> omega))
          (by rcases hdst with rfl | rfl <;> grind <;> omega)
          (by rcases hdst with rfl | rfl <;> grind <;> omega)
          (not_oracle_sw (by omega) (by omega)), v2]]
    by_cases hc : nhgt J.right.model P.sheared ⟨c.nreg pe, c.nreg ph⟩ = 0 ∧
        Y.edge = c.nreg pe ∧ nhgt J.right.model P.sheared Y = 0
    · grind
    · rwd [ite_eq_right hc, ite_eq_right]
  · rw [k5 r h2, auto nO r]
    grind
  · rwd [hm5, hm4, show c₃.nmem = c₂.nmem by grind, hm2, hm1 a ha]
